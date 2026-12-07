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


(* Simplifying primitives using the types of their arguments.

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/simplify/simplify_primitive.ml,
   simplify_unary_primitive.ml and simplify_binary_primitive.ml.
   Refinement relative to a typing environment is
   FlambdaTypingEnvRefinementSpec.v; the provers and what their answers
   mean are FlambdaProvers.v and FlambdaProversSpec.v; the primitives
   are FlambdaPrimitiveSpec.v.

   A prover's answer about the types of the arguments can justify
   replacing a primitive by a constant, or its [Let] by [Invalid], under a
   typing environment: the first rewrite is a refinement
   ([expr_refines_under]), the second an equivalence
   ([expr_equivalent_under]). The README.md of middle_end/flambda2/rocq/
   explains these terms.

   The rewrites under a typing environment assume that the variables and
   the static environment of the state satisfy the typing environment
   strictly ([env_satisfies_strictly]), with no name exempt because it
   holds poison (decision D26), as the statements of the provers do. The
   statements about a comparison of tagged immediates and about physical
   equality assume, as the statements of those provers do, that the types
   of the arguments and of the environment are well formed
   ([well_formed_input], FlambdaProversSpec.v); Simplify makes no such
   test.

   The statements are about the arguments of a primitive, the two general
   conclusions ([let_constant_statement], [let_invalid_statement]),
   [Is_int], [Get_tag], [Is_null], a comparison of tagged immediates and
   physical equality, with two small examples. The proofs are in
   FlambdaSimplifyPrimitivesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec FlambdaTypingEnvRefinementSpec
  FlambdaProvers FlambdaProversSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The type of an argument                                                  *)
(* ======================================================================== *)

(* The type that Simplify has for an argument of a primitive
   ([Simplify_simple.simplify_simple]): the type that the environment
   answers for it at the normal name mode, the alias type of its canonical
   element. The environment must know the argument at that mode. *)
Definition argument_type (tenv : Typing_env.t) (arg : simple)
    (ty : flambda_type) : Prop :=
  Typing_env.mem_simple (Some Name_mode.normal) tenv arg = true
  ∧ ∃ canonical : simple,
      Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) arg
      = Some (Some (ty, canonical)).

(* In a state that satisfies the environment strictly, the value of an
   argument has the type of the argument, under some valuation that
   satisfies the environment strictly and agrees with the machine on the
   variables in scope at the normal name mode. *)
Definition argument_type_satisfied_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (arg : simple)
    (ty : flambda_type) (v : value),
    env_satisfies_strictly tenv statics vars ->
    argument_type tenv arg ty ->
    eval_simple vars arg = Some v ->
    ∃ valuation : env,
      typing_env_satisfied_strictly statics valuation tenv
      ∧ agrees_in_terms tenv valuation vars
      ∧ type_satisfied statics valuation v ty.

(* ======================================================================== *)
(* The type of an argument, computed                                        *)
(* ======================================================================== *)

(* At the normal name mode, [Simplify_simple.simplify_simple] returns the
   type of an argument ([argument_type]) and its canonical element. The
   model returns [None] if the argument is out of scope or the lookup
   fails. *)
Definition simplify_simple (tenv : Typing_env.t) (s : simple)
    : option (flambda_type * simple) :=
  if Typing_env.mem_simple (Some Name_mode.normal) tenv s
  then
    match
      Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) s
    with
    | Some (Some answer) => Some answer
    | Some None | None => None
    end
  else None.

Fixpoint simplify_simples (tenv : Typing_env.t) (args : list simple)
    : option (list (flambda_type * simple)) :=
  match args with
  | [] => Some []
  | arg :: args =>
    let* answer := simplify_simple tenv arg in
    let* answers := simplify_simples tenv args in
    Some (answer :: answers)
  end.

(* [well_formed_input] of FlambdaProversSpec.v as a test: the type asked
   about and the types of the environment are well formed. *)
Definition well_formed_input_b (tenv : Typing_env.t) (ty : flambda_type)
    : bool :=
  types_well_formed_b tenv && type_well_formed ty.

(* ======================================================================== *)
(* The arguments, and the two conclusions                                   *)
(* ======================================================================== *)

(* The arguments of a primitive may be replaced by their canonical
   elements. *)
Definition let_prim_canonical_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind) (p : prim)
    (args args' : list simple) (body : expr),
    Forall2 (canonical_in_terms tenv) args args' ->
    expr_equivalent_under tenv (Let x declared (Prim p args) body)
      (Let x declared (Prim p args') body).

(* [Simplify_primitive.arg_kind_mismatch]: where the types of the
   arguments are not of the kinds that the primitive takes, or the
   arguments are not as many as it takes ([prim_args_well_kinded]), the
   term is [Invalid]. *)
(* CR-someday mshinwell: The lookup that Simplify can make for an eligible
   primitive among those computed, after the test of kinds and before the
   provers, is left out of these statements. *)
Definition let_prim_kind_mismatch_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind) (p : prim)
    (args : list simple) (tys : list flambda_type) (body : expr),
    (* CR-someday mshinwell: [Heap] primitives are left out by this
       premise: [prim_args_well_kinded] answers false for each of them,
       whatever the kinds of its arguments, while the machine runs them. *)
    (∀ q : heap_primitive, p <> Heap q) ->
    Forall2 (argument_type tenv) args tys ->
    prim_args_well_kinded p (map FlambdaTypeGrammar.kind tys) = false ->
    expr_equivalent_under tenv (Let x declared (Prim p args) body) Invalid.

(* A defining expression may be replaced by a constant if, in the states
   that satisfy the environment, on any heap and read record, wherever its
   run ([exec_named]) has a value, the value is the constant and the heap
   and the record are unchanged. A store answers the unit value but
   writes, and the [Let] of a constant records nothing. *)
Definition let_constant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (c : const) (body : expr),
    (∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
       (vars : env) (v : value),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars defining_expr = Some (v, hp', rd') ->
      v = Value_const c ∧ hp' = hp ∧ rd' = rd) ->
    expr_refines_under tenv (Let x declared defining_expr body)
      (Let x declared (Simple (Const c)) body).

(* A [Let] whose defining expression has no value in the states that
   satisfy the environment, on any heap and read record, is equivalent to
   [Invalid] there. *)
Definition let_invalid_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (defining_expr : named) (body : expr),
    (∀ (statics : static_env) (hp : heap) (rd : read_record) (vars : env),
      env_satisfies_strictly tenv statics vars ->
      exec_named statics hp rd vars defining_expr = None) ->
    expr_equivalent_under tenv (Let x declared defining_expr body) Invalid.

(* ======================================================================== *)
(* [Is_int] and [Get_tag], through [Provers.prove_is_int]                   *)
(* ======================================================================== *)

(* [Simplify_unary_primitive.simplify_is_int], without [variant_only]:
   where the prover proves a boolean, the primitive may be replaced by it.
   Simplify keeps the primitive and gives its variable the type of the
   constant, so that the uses of the variable become the constant. *)
Definition let_is_int_proved_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (b : bool) (body : expr),
    argument_type tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved b) ->
    expr_refines_under tenv
      (Let x declared (Prim (Unary (Is_int false)) [arg]) body)
      (Let x declared (Simple (Const (Naked_immediate (if b then 1 else 0))))
         body).

(* [Simplify_unary_primitive.simplify_get_tag]: where the prover proves
   that the argument is a tagged immediate, the term is [Invalid]. *)
Definition let_get_tag_of_immediate_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (body : expr),
    argument_type tenv arg ty ->
    Provers.prove_is_int tenv ty = Some (Proof_of_property.Proved true) ->
    expr_equivalent_under tenv
      (Let x declared (Prim (Unary Get_tag) [arg]) body) Invalid.

(* ======================================================================== *)
(* The relational primitives                                                *)
(* ======================================================================== *)

(* The value of [Is_int] with [variant_only] on the value of a name has
   the type that says that it is [Is_int] of the name
   ([Simplify_unary_primitive.simplify_relational_primitive] with
   [add_is_int_relation]). Without [variant_only] it does not: the
   primitive answers 0 on a closure, which the relation relates to
   nothing. *)
(* CR-someday mshinwell: [is_int_relation_type_statement],
   [is_null_relation_type_statement] and [get_tag_relation_type_statement]
   type the value only: no statement of this folder refines the body under
   the environment with the relation added. *)
Definition is_int_relation_type_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (scrutinee : name)
    (w r : value),
    value_of_name valuation scrutinee = Some w ->
    eval_prim statics (Unary (Is_int true)) [w] = Some r ->
    type_satisfied statics valuation r (is_int_for_scrutinee scrutinee).

(* The same holds of [Is_null] ([add_is_null_relation]). *)
Definition is_null_relation_type_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (scrutinee : name)
    (w r : value),
    value_of_name valuation scrutinee = Some w ->
    eval_prim statics (Unary Is_null) [w] = Some r ->
    type_satisfied statics valuation r (is_null_for_scrutinee scrutinee).

(* It holds of [Get_tag] ([add_get_tag_relation]) where the tag of the
   block is between 0 and 255 ([is_tag]): the relation relates a block to
   its tag only then. *)
Definition get_tag_relation_type_statement : Prop :=
  ∀ (statics : static_env) (valuation : env) (block : name) (w r : value),
    value_of_name valuation block = Some w ->
    eval_prim statics (Unary Get_tag) [w] = Some r ->
    (* CR-someday mshinwell: [is_tag]: this premise leaves out a block
       whose tag is outside 0 to 255, which the machine does not test; a
       run in range has none (FlambdaTypingEnvRangeSpec.v). *)
    (∀ (tag : Z) (fields : list value),
      block_of statics w = Some (tag, fields) -> is_tag tag) ->
    type_satisfied statics valuation r (get_tag_for_block block).

(* Simplify then reifies the type of the variable
   ([Reification.try_to_reify]), which, through
   [Provers.meet_naked_immediates], asks of the type of the argument what
   the three provers below ask. The statements below are of those provers
   asked directly about the type of the argument, in the environment
   before the [Let]. *)

(* [Is_int] with [variant_only]: where
   [Provers.meet_is_int_variant_only] answers a boolean the primitive
   is that boolean, and where it answers that no value of the type is a
   tagged immediate or a block the term is [Invalid]. *)
Definition let_is_int_variant_only_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (body : expr),
    argument_type tenv arg ty ->
    match Provers.meet_is_int_variant_only tenv ty with
    | Some (Meet_shortcut.Known_result b) =>
      expr_refines_under tenv
        (Let x declared (Prim (Unary (Is_int true)) [arg]) body)
        (Let x declared
           (Simple (Const (Naked_immediate (if b then 1 else 0)))) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv
        (Let x declared (Prim (Unary (Is_int true)) [arg]) body) Invalid
    (* CR-someday mshinwell: [Provers.meet_is_int_variant_only]: where it
       answers [Need_meet] or nothing, the statement concludes nothing. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* [Get_tag]: where [Provers.prove_get_tag] proves that every value of
   the type is a block of one tag, the primitive is that tag. *)
Definition let_get_tag_proved_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (tags : list Z) (tag : Z)
    (body : expr),
    argument_type tenv arg ty ->
    Provers.prove_get_tag tenv ty = Some (Proof_of_property.Proved tags) ->
    (∀ tag' : Z, tag' ∈ tags -> tag' = tag) ->
    expr_refines_under tenv
      (Let x declared (Prim (Unary Get_tag) [arg]) body)
      (Let x declared (Simple (Const (Naked_immediate tag))) body).

(* [Is_null]: where [Provers.meet_is_null] answers a boolean the
   primitive is that boolean, and where it answers that no value of the
   type is of kind value the term is [Invalid]. *)
Definition let_is_null_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (arg : simple) (ty : flambda_type) (body : expr),
    argument_type tenv arg ty ->
    match Provers.meet_is_null tenv ty with
    | Some (Meet_shortcut.Known_result b) =>
      expr_refines_under tenv
        (Let x declared (Prim (Unary Is_null) [arg]) body)
        (Let x declared
           (Simple (Const (Naked_immediate (if b then 1 else 0)))) body)
    | Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv
        (Let x declared (Prim (Unary Is_null) [arg]) body) Invalid
    (* CR-someday mshinwell: [Provers.meet_is_null]: where it answers
       [Need_meet] or nothing, the statement concludes nothing. *)
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* ======================================================================== *)
(* A comparison of tagged immediates                                        *)
(* ======================================================================== *)

(* [Int_comp] on tagged immediates ([Binary_arith_like] at
   [Int_ops_for_binary_comp]): where [Provers.meet_equals_tagged_immediates]
   answers lists of numbers for both arguments and the comparison gives one
   number for every pair, the primitive is that number; where it answers
   [Invalid] for either, the term is [Invalid]. Simplify gives up beyond
   ten numbers on a side. *)
(* CR-someday mshinwell: [let_int_comp_tagged_statement] leaves out the
   rewrite that [recover_comparison_primitive] (Simplify_binary_primitive.v)
   can find where a recorded comparison result is tested against tagged
   zero. *)
Definition let_int_comp_tagged_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (behaviour : int_comparison_behaviour) (arg1 arg2 : simple)
    (ty1 ty2 : flambda_type) (body : expr),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let comparison :=
      Prim (Binary (Int_comp Standard_tagged_immediate behaviour))
        [arg1; arg2]
    in
    match
      Provers.meet_equals_tagged_immediates tenv ty1,
      Provers.meet_equals_tagged_immediates tenv ty2
    with
    | Some (Meet_shortcut.Known_result imms1),
      Some (Meet_shortcut.Known_result imms2) =>
      ∀ result : Z,
        (∀ i1 i2 : Z,
          i1 ∈ imms1 ->
          i2 ∈ imms2 ->
          eval_int_comp (int_width Standard_tagged_immediate) behaviour i1 i2
          = result) ->
        expr_refines_under tenv (Let x declared comparison body)
          (Let x declared (Simple (Const (Naked_immediate result))) body)
    | Some Meet_shortcut.Invalid, _ | _, Some Meet_shortcut.Invalid =>
      expr_equivalent_under tenv (Let x declared comparison body) Invalid
    (* CR-someday mshinwell: [Provers.meet_equals_tagged_immediates]:
       where neither answer is [Invalid] and at least one is [Need_meet] or
       nothing, the statement concludes nothing. *)
    | _, _ => True
    end.

(* ======================================================================== *)
(* Physical equality                                                        *)
(* ======================================================================== *)

(* [Simplify_binary_primitive.simplify_phys_equal]: where
   [Provers.prove_physical_equality] proves a boolean of the types of
   the two arguments, the primitive is that boolean for [Phys_eq] and
   the other one for [Phys_neq]. The statement assumes that the types are
   well formed, as the statement of the prover does. It is a refinement:
   the primitive of the model has no value on two allocated values. *)
Definition let_phys_equal_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (op : equality_comparison) (arg1 arg2 : simple) (ty1 ty2 : flambda_type)
    (b : bool) (body : expr),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    Provers.prove_physical_equality tenv ty1 ty2
    = Some (Proof_of_property.Proved b) ->
    let result := match op with Phys_eq => b | Phys_neq => negb b end in
    expr_refines_under tenv
      (Let x declared (Prim (Binary (Phys_equal op)) [arg1; arg2]) body)
      (Let x declared
         (Simple (Const (Naked_immediate (if result then 1 else 0)))) body).

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The variables are those of FlambdaTypingEnvExamplesSpec.v. Each term
   is closed but for its continuations, so Simplify starts on it with
   the environment that knows nothing. *)

(* [let x = 5 in let i = Is_int x in switch i with 0 -> k0 | 1 -> k1].
   The prover proves that the type of [x], the alias type of the
   constant, is that of a tagged immediate, so [i] is 1 and the [Switch]
   becomes its arm for 1. *)
Definition example_is_int_statement : Prop :=
  ∀ k0 k1 : continuation,
    expr_refines
      (Let example_x Value (Simple (Const (Tagged_immediate 5)))
         (Let example_i (Naked_number Kind_naked_immediate)
            (Prim (Unary (Is_int false)) [Var example_x])
            (Switch (Var example_i)
               [(0, Apply_cont_expr k0 [] None);
                (1, Apply_cont_expr k1 [] None)])))
      (Let example_x Value (Simple (Const (Tagged_immediate 5)))
         (Let example_i (Naked_number Kind_naked_immediate)
            (Simple (Const (Naked_immediate 1)))
            (Apply_cont (Apply_cont_expr k1 [] None)))).

(* [let x = 5 in let i = (x < 7) in switch i with 0 -> k0 | 1 -> k1],
   the comparison being of tagged immediates, signed. *)
Definition example_int_comp_statement : Prop :=
  ∀ k0 k1 : continuation,
    expr_refines
      (Let example_x Value (Simple (Const (Tagged_immediate 5)))
         (Let example_i (Naked_number Kind_naked_immediate)
            (Prim
               (Binary
                  (Int_comp Standard_tagged_immediate
                     (Yielding_bool (Int_lt Signed))))
               [Var example_x; Const (Tagged_immediate 7)])
            (Switch (Var example_i)
               [(0, Apply_cont_expr k0 [] None);
                (1, Apply_cont_expr k1 [] None)])))
      (Let example_x Value (Simple (Const (Tagged_immediate 5)))
         (Let example_i (Naked_number Kind_naked_immediate)
            (Simple (Const (Naked_immediate 1)))
            (Apply_cont (Apply_cont_expr k1 [] None)))).
