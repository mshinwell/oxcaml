(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* What is known, beyond their kinds, of the variables in scope in a term.

   This file is to be reviewed: the definitions and the statements at
   the end. The proofs are in FlambdaStatedScopeProofs.v, which needs no
   review.

   A binder may state of a parameter a [param_subkind]: whether its
   value may be null, and its subkind. The machine has no step where a
   handler is applied, or the body of code entered, with a value that
   is not of what the parameter states (FlambdaSubkindSpec.value_at;
   decision D25, at parameters). A rewrite of the term after Simplify
   that takes such an application away takes that test away too. The
   rewrites of the validation that do so ask that the test cannot fail:
   each argument is known to be of what the parameter states.

   What is known comes from the term, going down it ([stated_in_scope],
   the most recently bound first): the parameters of a handler or of
   code are of what it states of them ([params_stated], [code_stated]),
   and a variable bound by a [Let] is of what its defining expression
   makes ([stated_of_named]). [are_stated] is the test of a rewrite.

   The statements say that the step of a [Let], the application of a
   handler, the entry into code and the growth of the static environment
   keep the invariant [stated_hold]: the values of the variables are of
   what the scope says. Where it holds, the machine accepts
   the values of arguments that [are_stated] accepts
   ([are_stated_sound_statement]). The statements are of single steps. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitiveSpec
  FlambdaSubkindSpec
  FlambdaSubkindOrderSpec FlambdaSemanticsSpec FlambdaWellFormedSpec
  FlambdaSubkindBinderSpec.
Import ListNotations.

Definition stated_in_scope : Type := list (variable * param_subkind).

Definition stated_of_var (S : stated_in_scope) (x : variable)
    : param_subkind :=
  match lookup x S with
  | Some ps => ps
  | None => any_value
  end.

Definition not_null : param_subkind := (false, Subkind_anything).

Definition tagged : param_subkind := (false, Subkind_tagged_immediate).

(* What is known of the value of a [Simple]. A tagged immediate in
   range is known as the variant with just that constant constructor,
   which implies [tagged] and any variant that has the constructor. *)
Definition stated_of_simple (S : stated_in_scope) (s : simple)
    : param_subkind :=
  match s with
  | Var x => stated_of_var S x
  | Symbol _ => not_null
  | Const (Tagged_immediate i) =>
    if is_tagged_immediate (Value_const (Tagged_immediate i))
    then (false, Subkind_variant [i] Shapes_nil)
    else any_value
  | Const _ => any_value
  end.

(* What is known of the fields of a block made of these arguments. *)
Fixpoint fields_stated (S : stated_in_scope) (args : list simple)
    : field_subkinds :=
  match args with
  | [] => Fields_nil
  | s :: args =>
    let ps := stated_of_simple S s in
    Fields_cons (fst ps) (snd ps) (fields_stated S args)
  end.

(* What is known of a field of a value of this subkind, where the
   subkind is of blocks of one tag with the fields given. Its constant
   constructors are ignored: a load from one has no value. *)
Definition stated_of_field (ps : param_subkind) (field : Z)
    : param_subkind :=
  match snd ps with
  | Subkind_variant _ (Shape_determined _ fields Shapes_nil) =>
    if Z.leb 0 field
    then
      match field_subkind_at fields (Z.to_nat field) with
      | Some ps' => ps'
      | None => any_value
      end
    else any_value
  | _ => any_value
  end.

(* What the value of a defining expression is known to be, where it
   has one. A load of a field of kind [Immediate], or an array load at
   [Load_immediates], that has a value gives a tagged immediate. *)
Definition stated_of_named (S : stated_in_scope) (d : named)
    : param_subkind :=
  match d with
  | Simple s => stated_of_simple S s
  | Prim (Unary Tag_immediate) _ => tagged
  | Prim (Unary Boolean_not) _ => tagged
  | Prim (Unary (Unary_int_arith Standard_tagged_immediate _)) _ => tagged
  | Prim (Binary (Int_arith Standard_tagged_immediate _)) _ => tagged
  | Prim (Binary (Int_shift Standard_tagged_immediate _)) _ => tagged
  | Prim (Unary (Box_number n)) _ => (false, Subkind_boxed_number n)
  | Prim (Variadic (Make_block (Block_kind_values tag))) args =>
    (false,
     Subkind_variant []
       (Shape_determined tag (fields_stated S args) Shapes_nil))
  | Prim (Unary (Block_load (Block_access_values _ _ field_kind) _ field))
      args =>
    let ps :=
      match args with
      | [Var b] => stated_of_field (stated_of_var S b) field
      | _ => any_value
      end
    in
    match field_kind with
    | Immediate => if param_says_at_least ps tagged then ps else tagged
    | Any_value => ps
    end
  | Prim (Binary (Array_load _ Load_immediates _)) _ => tagged
  | Prim (Unary (Opaque_identity _)) [s] => stated_of_simple S s
  | Prim (Unary (Array_length _)) _ => tagged
  | Prim (Unary (Num_conv _ Standard_tagged_immediate)) _ => tagged
  | Prim (Variadic (Make_immutable_array _)) _ => not_null
  | Prim (Heap (Make_block_with_identity _ _)) _ => not_null
  | Prim (Heap (Make_mutable_array _)) _ => not_null
  | Set_of_closures _ _ => not_null
  | Closure_of_set _ _ _ => not_null
  | Project_function_slot _ _ _ => not_null
  | _ => any_value
  end.

(* Adds the parameters of a binder with what it states of them, the
   last parameter first; a parameter with no entry gets [any_value]. *)
Fixpoint params_stated (params : list variable) (sks : list param_subkind)
    (S : stated_in_scope) : stated_in_scope :=
  match params with
  | [] => S
  | param :: params =>
    match sks with
    | ps :: sks => params_stated params sks ((param, ps) :: S)
    | [] => params_stated params [] ((param, any_value) :: S)
    end
  end.

(* Whether a [Simple] is known to be of what a binder states. *)
Definition is_stated (S : stated_in_scope) (ps : param_subkind) (s : simple)
    : bool :=
  match s with
  | Const c => value_at empty_static_env ps (Value_const c)
  | Var _ | Symbol _ => param_says_at_least (stated_of_simple S s) ps
  end.

(* Whether the arguments are known to be of what is stated, one for
   one. Like FlambdaSubkindSpec.values_of_subkinds, it stops where either
   list ends. *)
Fixpoint are_stated (S : stated_in_scope) (args : list simple)
    (sks : list param_subkind) {struct sks} : bool :=
  match sks, args with
  | ps :: sks, s :: args => is_stated S ps s && are_stated S args sks
  | _, _ => true
  end.

(* What is known where the body of code is entered: [my_closure], if the
   code says that it is used, at [not_null], then the parameters at what
   the code states of them, as FlambdaSemanticsCallSpec.call_code tests. *)
Definition code_stated (params : list variable) (my_closure : variable)
    (metadata : code_metadata) : stated_in_scope :=
  params_stated params (cm_params_subkinds metadata)
    (my_closure_bound (cm_is_my_closure_used metadata) my_closure not_null).

(* Whether a [Simple] is known to be of what the list states at a
   position; nothing is asked where the list has no entry there. *)
Definition is_stated_at (S : stated_in_scope) (sks : list param_subkind)
    (i : nat) (s : simple) : bool :=
  match nth_error sks i with
  | Some ps => is_stated S ps s
  | None => true
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What is known holds in an environment: every variable of the scope
   that the environment binds has a value of what the scope says of it.
   In both lists the entry bound last, which comes first, counts. *)
Definition stated_hold (statics : static_env) (S : stated_in_scope)
    (vars : env) : Prop :=
  ∀ (x : variable) (ps : param_subkind) (v : value),
    lookup x S = Some ps ->
    lookup x vars = Some v ->
    value_at statics ps v = true.

(* ---- The test of the machine on one value ------------------------------ *)

(* Every value passes the test at [any_value]. *)
Definition value_at_any_value_statement : Prop :=
  ∀ (statics : static_env) (v : value),
    value_at statics any_value v = true.

(* The test of a constant reads no static environment. *)
Definition value_at_const_statement : Prop :=
  ∀ (statics : static_env) (ps : param_subkind) (c : const),
    value_at statics ps (Value_const c)
    = value_at empty_static_env ps (Value_const c).

(* FlambdaSubkindOrderSpec.values_of_subkinds_weaken_statement for one
   value. *)
Definition value_at_weaken_statement : Prop :=
  ∀ (statics : static_env) (a b : param_subkind) (v : value),
    param_says_at_least a b = true ->
    value_at statics a v = true ->
    value_at statics b v = true.

(* FlambdaSubkindBinderSpec.values_of_subkinds_extend_statement for one
   value. *)
Definition value_at_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (ps : param_subkind) (v : value),
    statics_extend statics statics' ->
    value_at statics ps v = true ->
    value_at statics' ps v = true.

(* ---- The machine keeps what is known ----------------------------------- *)

Definition stated_hold_extend_statement : Prop :=
  ∀ (statics statics' : static_env) (S : stated_in_scope) (vars : env),
    statics_extend statics statics' ->
    stated_hold statics S vars ->
    stated_hold statics' S vars.

Definition stated_of_simple_sound_statement : Prop :=
  ∀ (statics : static_env) (S : stated_in_scope) (vars : env) (s : simple)
    (v : value),
    stated_hold statics S vars ->
    eval_simple vars s = Some v ->
    value_at statics (stated_of_simple S s) v = true.

(* The value that the machine gives a defining expression is of what
   [stated_of_named] says, whatever the heap. *)
Definition stated_of_named_sound_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (S : stated_in_scope) (vars : env) (d : named) (v : value),
    stated_hold statics S vars ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    value_at statics (stated_of_named S d) v = true.

(* The step of a [Let] keeps what is known, with an entry for the bound
   variable added in front. *)
Definition stated_hold_let_statement : Prop :=
  ∀ (S : stated_in_scope) (x : variable) (kind : flambda_kind) (d : named)
    (body : expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record) (s : state),
    stated_hold statics S vars ->
    step (State (Let x kind d body) vars conts statics hp rd) = Step s ->
    stated_hold (state_statics s) ((x, stated_of_named S d) :: S)
      (state_vars s).

(* A handler that is applied runs with its parameters bound to values
   of what it states, on top of what was known where it was bound. *)
Definition params_stated_hold_statement : Prop :=
  ∀ (S : stated_in_scope) (params : list variable)
    (metadata : handler_metadata) (handler : expr) (def_vars : env)
    (def_conts : cont_env)
    (recursive : list (continuation * continuation_handler))
    (vs : list value) (statics : static_env) (hp : heap) (rd : read_record)
    (s : state),
    stated_hold statics S def_vars ->
    apply_cont_value
      (Closure (Handler params metadata handler) def_vars def_conts recursive)
      vs statics hp rd
    = Step s ->
    stated_hold (state_statics s)
      (params_stated params (hm_params_subkinds metadata) S) (state_vars s).

(* On entry to code, [stated_hold] holds of [code_stated]. The theorem
   assumes that the closure is neither null nor poison, which
   [call_code] does not test. *)
Definition code_stated_hold_statement : Prop :=
  ∀ (closure : value) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata) (body : expr)
    (vs : list value) (args_arity return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record) (s : state),
    value_at statics not_null closure = true ->
    call_code closure (Code params my_closure ret exn metadata body) vs
      args_arity return_arity return_to exn_to statics hp rd
    = Step s ->
    stated_hold (state_statics s) (code_stated params my_closure metadata)
      (state_vars s).

(* ---- The test of a rewrite implies the test of the machine ------------- *)

Definition is_stated_sound_statement : Prop :=
  ∀ (statics : static_env) (S : stated_in_scope) (vars : env)
    (ps : param_subkind) (s : simple) (v : value),
    stated_hold statics S vars ->
    is_stated S ps s = true ->
    eval_simple vars s = Some v ->
    value_at statics ps v = true.

Definition are_stated_sound_statement : Prop :=
  ∀ (statics : static_env) (S : stated_in_scope) (vars : env)
    (args : list simple) (sks : list param_subkind) (vs : list value),
    stated_hold statics S vars ->
    are_stated S args sks = true ->
    eval_simples vars args = Some vs ->
    values_of_subkinds statics vs sks = true.

Definition is_stated_at_sound_statement : Prop :=
  ∀ (statics : static_env) (S : stated_in_scope) (vars : env)
    (sks : list param_subkind) (i : nat) (ps : param_subkind) (s : simple)
    (v : value),
    stated_hold statics S vars ->
    is_stated_at S sks i s = true ->
    nth_error sks i = Some ps ->
    eval_simple vars s = Some v ->
    value_at statics ps v = true.
