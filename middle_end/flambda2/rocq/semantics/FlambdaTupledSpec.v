(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* Calls of tupled functions and their inlining in the model.

   This file is to be reviewed: the statements, against
   FlambdaSemanticsCallSpec.tuple_fields, [detuple], [arguments_for_code]
   and [shape_of_closure_call], which they restate, and against what
   the compiler does with a tupled function
   (simplify/simplify_apply_expr.ml,
   [simplify_direct_tuple_application]; at run time [caml_tuplifyN],
   backend/cmm_helpers.ml, [tuplify_function]).

   The compiler compiles [fun (x, y) -> e] to code with a parameter for
   each component, marked as tupled ([Code_metadata.is_tupled]). A caller
   that does not know the code gives the closure the tuple, and the entry
   point of the closure takes it apart; where Simplify knows the code, it
   makes the projections itself and calls the code with the components.
   In the model every call gives tupled code the tuple, and the machine
   takes it apart with the projections that Simplify makes.

   The statements say which values are tuples; what a call of tupled code
   with a tuple, or with a tuple and more arguments, comes to; where such a
   call is undefined; and that it is never a partial application. The
   statements of the full call and of the over-application assume that the
   parameters of the code are single values, one for each of its variables,
   as those of the compiler's tupled code are. Examples follow. For a direct
   call that passes [tupled_inlinable], the code inlined, with its
   parameters bound to the fields of the tuple, refines the call, and under
   further premises the two are equivalent. FlambdaNormaliseSpec.inline_apply
   can inline such calls.

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement,
   equivalence, well-formed unit, run on its own and the term after. The
   proofs are in FlambdaTupledProofs.v, which needs no review. *)

(* One part of this file is written after a part of a file of the compiler;
   the file as a whole transcribes none. [let_tuple_fields] writes out, in
   one [Let] for each parameter, the immutable load of a field of a tuple
   at [tuple_access]: the load that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml, which the comment at
   [let_tuple_fields] names. It is the load that [tuple_fields_from] evaluates.
   That definition is now in FlambdaSemanticsCallSpec.v, moved unchanged from
   FlambdaSemanticsSpec.v; FlambdaSemanticsCallSpec.v retains its attribution
   account.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the file of the compiler of which this file transcribes a part. *)


From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaWellFormedSpec FlambdaWellKindedSpec.
Import ListNotations.

(* ======================================================================== *)
(* Tuples                                                                   *)
(* ======================================================================== *)

(* For a size that is not zero, [tuple_fields] gives the fields of a value
   exactly where the value is a block of tag 0 with that many fields, each
   of kind [Value], or a symbol bound to one (FlambdaValueSpec.block_of). *)
Definition tuple_is_block_statement : Prop :=
  ∀ (statics : static_env) (size : nat) (tuple : value)
    (fields : list value),
    size <> 0 ->
    tuple_fields statics size tuple = Some fields
    <-> block_of statics tuple = Some (0%Z, fields)
        ∧ length fields = size
        ∧ Forall (fun v => kind_of_value v = Value) fields.

(* ======================================================================== *)
(* Calls of tupled code                                                     *)
(* ======================================================================== *)

(* The parameters of the code are single values, one for each of its
   variables. *)
Definition params_are_values (c : code) : Prop :=
  code_params_arity c = arity_of_kinds (repeat Value (length (code_params c))).

(* A call of unknown arity or a direct call that gives a closure of tupled
   code one argument at the arity of one [Value], a tuple with a field for
   each parameter, steps as the full call of the code with the fields, at
   the arity of its parameters ([call_code]). *)
Definition apply_tupled_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee tuple : value) (fields extra : list value) (called : code_id)
    (slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some [tuple] ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    closure_of statics callee = Some (called, slots) ->
    ap_call_kind ap = Indirect_unknown_arity
    ∨ ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = true ->
    params_are_values c ->
    code_params c <> [] ->
    ap_args_arity ap = [Singleton Value] ->
    tuple_fields statics (length (code_params c)) tuple = Some fields ->
    step (State (Apply ap) vars conts statics hp rd)
    = call_code callee c fields (code_params_arity c) (ap_return_arity ap)
        (resolve (ap_continuation ap) conts)
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd.

(* A call that gives it the tuple and more arguments, of the kinds of the
   arity of the call, at arities that pass [partial_or_over_application]
   with the tuple taken apart, steps as that full call at the result arity
   of the code, returning to what is left of the application, which applies
   the result to the other arguments. *)
Definition apply_tupled_over_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee tuple : value) (fields rest extra : list value)
    (rest_arity : arity) (called : code_id)
    (slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some (tuple :: rest) ->
    eval_simples vars (exn_extra_simples ap) = Some extra ->
    closure_of statics callee = Some (called, slots) ->
    ap_call_kind ap = Indirect_unknown_arity
    ∨ ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = true ->
    params_are_values c ->
    code_params c <> [] ->
    ap_args_arity ap = Singleton Value :: rest_arity ->
    rest_arity <> [] ->
    map kind_of_value rest = unarize rest_arity ->
    partial_or_over_application (code_params_arity c ++ rest_arity)
      (ap_return_arity ap) (code_params_arity c) (code_result_arity c)
    = true ->
    tuple_fields statics (length (code_params c)) tuple = Some fields ->
    step (State (Apply ap) vars conts statics hp rd)
    = call_code callee c fields (code_params_arity c) (code_result_arity c)
        (Over_application rest rest_arity (ap_return_arity ap)
           (resolve (ap_continuation ap) conts)
           (with_extra_args (resolve (ap_exn_continuation ap) conts) extra))
        (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
        statics hp rd.

(* A call of a closure of tupled code is undefined where it has no argument,
   where its arity is empty or starts with a component that does not unarize
   to one [Value], or where [tuple_fields], at the unarized size of the
   parameter arity of the code, gives nothing for its first argument. *)
Definition apply_tupled_undefined_statement : Prop :=
  ∀ (ap : apply_expr) (vars : env) (conts : cont_env) (statics : static_env)
    (hp : heap) (rd : read_record)
    (callee : value) (vs : list value) (called : code_id)
    (slots : list (value_slot * value)) (c : code),
    eval_callee vars ap = Some callee ->
    eval_simples vars (ap_args ap) = Some vs ->
    closure_of statics callee = Some (called, slots) ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = true ->
    vs = []
    ∨ (∀ (first : arity_component) (rest_arity : arity),
        ap_args_arity ap = first :: rest_arity ->
        unarize_component first <> [Value])
    ∨ (∃ (tuple : value) (rest : list value),
        vs = tuple :: rest
        ∧ tuple_fields statics (cardinal_unarized (code_params_arity c))
            tuple
          = None) ->
    step (State (Apply ap) vars conts statics hp rd) = Undefined.

(* No call of a closure of tupled code is a partial application. *)
Definition tupled_never_partial_statement : Prop :=
  ∀ (statics : static_env) (closure : value) (kind : call_kind)
    (vs : list value) (args_arity return_arity : arity) (called : code_id)
    (slots : list (value_slot * value)) (c : code) (partial : value),
    closure_of statics closure = Some (called, slots) ->
    lookup called (static_code statics) = Some c ->
    code_is_tupled c = true ->
    shape_of_closure_call statics closure kind vs args_arity return_arity
    <> Some (Partial_call partial).

(* ======================================================================== *)
(* Three examples                                                           *)
(* ======================================================================== *)

(* [first (x, y)] is [x], tupled code of two parameters, and
   [identity x] is [x]; both are bound statically, with the pair
   [(1, 2)] and the pair [(identity, 0)]. *)
Section Examples.

Let x : variable := 1%positive.
Let y : variable := 2%positive.
Let my_closure : variable := 3%positive.
Let pair : variable := 4%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 1%positive.
Let error : continuation := 2%positive.

Definition a_value : arity := [Singleton Value].

Definition tupled_first_code : code :=
  Code [x; y] my_closure ret exn
    (make_tupled_code_metadata [Singleton Value; Singleton Value] a_value)
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

Definition untupled_identity_code : code :=
  Code [x] my_closure ret exn (make_code_metadata a_value a_value)
    (Apply_cont (Apply_cont_expr ret [Var x] None)).

Definition tupled_first_code_id : code_id := 1%positive.
Definition untupled_identity_code_id : code_id := 2%positive.
Definition tupled_first_symbol : symbol := 1%positive.
Definition untupled_identity_symbol : symbol := 2%positive.
Definition pair_symbol : symbol := 3%positive.
Definition pair_of_identity_symbol : symbol := 4%positive.

Definition tupled_bindings : list static_binding :=
  [Bind_code tupled_first_code_id tupled_first_code;
   Bind_code untupled_identity_code_id untupled_identity_code;
   Bind_symbol tupled_first_symbol
     (Static_const_set_of_closures tupled_first_code_id []);
   Bind_symbol untupled_identity_symbol
     (Static_const_set_of_closures untupled_identity_code_id []);
   Bind_symbol pair_symbol
     (Static_const_block 0
        [Const (Tagged_immediate 1); Const (Tagged_immediate 2)]);
   Bind_symbol pair_of_identity_symbol
     (Static_const_block 0
        [Symbol untupled_identity_symbol; Const (Tagged_immediate 0)])].

(* [first pair], where the pair is a symbol. *)
Definition tupled_static_example : expr :=
  Let_static tupled_bindings
    (Apply
       (Apply_expr (Some (Symbol tupled_first_symbol)) Indirect_unknown_arity
          [Symbol pair_symbol] done error [] a_value a_value)).

(* [first (1, 2)], where a primitive makes the pair, and the call names
   the code. *)
Definition tupled_made_example : expr :=
  Let_static tupled_bindings
    (Let pair Value
       (Prim (Variadic (Make_block (Block_kind_values 0)))
          [Const (Tagged_immediate 1); Const (Tagged_immediate 2)])
       (Apply
          (Apply_expr (Some (Symbol tupled_first_symbol))
             (Direct tupled_first_code_id) [Var pair] done error [] a_value
             a_value))).

(* [first (identity, 0) 1]: [first] is given the pair, and its result,
   [identity], the argument that remains. *)
Definition tupled_over_example : expr :=
  Let_static tupled_bindings
    (Apply
       (Apply_expr (Some (Symbol tupled_first_symbol)) Indirect_unknown_arity
          [Symbol pair_of_identity_symbol; Const (Tagged_immediate 1)] done
          error [] [Singleton Value; Singleton Value] a_value)).

(* Run on their own, the three return 1. *)
Definition examples_run_statement : Prop :=
  ∀ e : expr,
    e ∈ [tupled_static_example; tupled_made_example; tupled_over_example] ->
    behaves (State e [] [] empty_static_env empty_heap no_reads)
      (Exits done [Value_const (Tagged_immediate 1)] empty_heap).

(* They are well-formed units, and pass the check of kinds. *)
Definition examples_well_formed_statement : Prop :=
  ∀ e : expr,
    e ∈ [tupled_static_example; tupled_made_example; tupled_over_example] ->
    well_formed_unit (Unit_interface done error) e = true
    ∧ well_kinded_unit [] done error e = true.

(* [first] given the block of tag [tag] and the fields [fields], which a
   primitive makes. *)
Definition tupled_wrong_tuple (tag : Z) (fields : list simple) : expr :=
  Let_static tupled_bindings
    (Let pair Value
       (Prim (Variadic (Make_block (Block_kind_values tag))) fields)
       (Apply
          (Apply_expr (Some (Symbol tupled_first_symbol)) Indirect_unknown_arity
             [Var pair] done error [] a_value a_value))).

(* Given a triple, or a block of tag 1 with two fields, the call is
   undefined, and the unit, run on its own, goes wrong. *)
Definition wrong_tuple_undefined_statement : Prop :=
  ∀ e : expr,
    e
    ∈ [tupled_wrong_tuple 0
         [Const (Tagged_immediate 1); Const (Tagged_immediate 2);
          Const (Tagged_immediate 3)];
       tupled_wrong_tuple 1
         [Const (Tagged_immediate 1); Const (Tagged_immediate 2)]] ->
    behaves (State e [] [] empty_static_env empty_heap no_reads) Goes_wrong.

End Examples.


(* ======================================================================== *)
(* Inlining a call of tupled code                                           *)
(* ======================================================================== *)

(* [body] under one [Let] for each parameter, which binds it to its field
   of the tuple by an immutable load: the projections that Simplify makes of
   a call that gives tupled code a tuple ([Simplify_common.project_tuple]). *)
Fixpoint let_tuple_fields (params : list variable) (size field : nat)
    (tuple : simple) (body : expr) : expr :=
  match params with
  | [] => body
  | param :: params =>
    Let param Value
      (Prim
         (Unary (Block_load (tuple_access size) Immutable (Z.of_nat field)))
         [tuple])
      (let_tuple_fields params size (S field) tuple body)
  end.

(* The tupled code [c] inlined at the call [ap] that gives it [tuple]: the
   body of [c] renamed by [r], under bindings of the parameters to the fields
   of [tuple] and, where [ap] has a callee, a [Let] of [my_closure] to it. *)
Definition inlined_tupled_body (c : code) (r : renaming) (ap : apply_expr)
    (tuple : simple) : expr :=
  let body :=
    let_tuple_fields (code_params c) (length (code_params c)) 0 tuple
      (rename_expr r (code_body c))
  in
  match ap_callee ap with
  | Some callee => Let (code_my_closure c) Value (Simple callee) body
  | None => body
  end.

(* The same for a call as it stands, whose one argument is the tuple. A
   call of another number of arguments is left as it is. *)
Definition inlined_tupled_call (c : code) (r : renaming) (ap : apply_expr)
    : expr :=
  match ap_args ap with
  | [tuple] => inlined_tupled_body c r ap tuple
  | _ => Apply ap
  end.

(* The conditions for inlining such a call: those of
   FlambdaInlineSpec.inlinable, except that the call gives one argument, the
   tuple, at the arity of one [Value], and that the code is tupled, with at
   least one parameter, each a single value. *)
Definition tupled_inlinable (ap : apply_expr) (c : code) (r : renaming)
    (tuple : simple) : Prop :=
  (* the code is closed: its body has no free variable but those that
     a call of it binds *)
  (∀ x : variable,
    var_free_in_expr x (code_body c) -> x ∈ code_bound_variables c)
  ∧ (∀ k : continuation,
      cont_free_in_expr k (code_body c) ->
      k = code_return_continuation c ∨ k = code_exn_continuation c)
  (* the renaming *)
  ∧ (∀ x : variable, rename_variable r x = x)
  ∧ rename_continuation r (code_return_continuation c) = ap_continuation ap
  ∧ rename_continuation r (code_exn_continuation c) = ap_exn_continuation ap
  (* the exception continuation of the call takes the exception alone *)
  ∧ ap_exn_extra_args ap = []
  (* CR-someday mshinwell: The call gives the tuple and nothing else:
     inlining leaves out a call that gives tupled code a tuple and more
     arguments. *)
  ∧ ap_args ap = [tuple]
  ∧ ap_args_arity ap = [Singleton Value]
  (* the bindings do not capture the tuple *)
  ∧ ~ var_free_in_simple (code_my_closure c) tuple
  ∧ (∀ param : variable,
      param ∈ code_params c -> ~ var_free_in_simple param tuple)
  (* the code *)
  ∧ code_is_tupled c = true
  ∧ params_are_values c
  ∧ code_params c <> []
  ∧ binds_statics (code_body c) = false.

(* A direct call of tupled code [c] that passes [tupled_inlinable] is
   refined by [c] inlined: [refines] has the call as source and
   [inlined_tupled_body] as target. The theorem asks nothing of the value of
   the tuple: where it does not have a field for each parameter, the call
   is undefined. *)
Definition inline_tupled_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (tuple : simple) (vars : env) (conts : cont_env) (statics : static_env)
      (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    tupled_inlinable ap c r tuple ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_tupled_body c r ap tuple) vars conts statics hp rd).

(* Under further premises the two are equivalent, as a rewrite of the term
   after needs. The call tests the fields of the tuple against what the code
   states of its parameters, and what the code returns against its return
   arity (FlambdaSemanticsCallSpec.call_code; decision D81); the inlined body
   tests
   only the kinds of the fields. *)
Definition inline_tupled_equivalent_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c : code) (r : renaming)
    (tuple : simple) (callee : value) (slots : list (value_slot * value))
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
      (rd : read_record),
    ap_call_kind ap = Direct called ->
    eval_callee vars ap = Some callee ->
    closure_of statics callee = Some (called, slots) ->
    lookup called (static_code statics) = Some c ->
    tupled_inlinable ap c r tuple ->
    ap_return_arity ap = code_result_arity c ->
    (* CR-someday mshinwell: This premise leaves out a tuple whose value is
       a location. There the call is undefined, since
       [tuple_fields] reads no cell, while the projections of
       the inlined body read the cell that the heap binds the location to
       and may come to the body of the code. *)
    (* CR-someday mshinwell: The inlined projections reach the code body
       when the location holds an [Immutable_unique] block of tag 0 with
       one field of kind [Value] per parameter. *)
    (∀ l : location, eval_simple vars tuple <> Some (Value_location l)) ->
    subkinds_say_nothing (code_params_subkinds c) = true ->
    code_returns_at_kinds c = true ->
    equivalent (State (Apply ap) vars conts statics hp rd)
      (State (inlined_tupled_body c r ap tuple) vars conts statics hp rd).
