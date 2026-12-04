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

(* The theorems here are about the Rocq text of Simplify where it answers
   Invalid for an integer operation on tagged immediates whose right argument
   has known numbers and whose left argument is not known. On that branch
   [Binary_arith_like.simplify] (Simplify_binary_primitive.v) takes the step
   [simplify_only_one_side_known] with the table [op_lhs_unknown]. The step
   gathers the possible results; if their set tests empty, the check calls
   [simplify_result_invalid]. README.md explains the terms reading, contract,
   model and Rocq text of Simplify.

   - [invalid_only_where_no_result_statement]: if the step returns an Invalid
     result, then for every number [c] of the list [known] and every [j] in
     the range of the model's tagged immediates, the model's [eval_int_arith]
     has no result on [j] and [value c], for the reading [value] of numbers.
     [eval_int_arith] has no result only for [Div] and [Mod] on a zero
     divisor, by decision D14 (semantics/FlambdaPrimitiveSpec.v).
   - [simplify_invalid_is_sound_statement]: the same conclusion for
     [simplify], under five more premises on its calls.
   - [fold_names_its_elements_statement] and
     [ported_create_is_not_invalid_statement]: facts about the contracts
     [fold_visits] and [create_is_not_invalid] of this file.

   The two statements about Invalid results assume the four contracts of
   FlambdaPortIntArithTableSpec.v, the contracts [create_is_not_invalid] and
   [fold_visits], and that the predicate [compatible] holds of every number
   of [known]. *)

From Stdlib Require Import ZArith Bool List Permutation.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive
  Simplify.Simplify_primitive_result.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Export FlambdaPortIntArithTableSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* Short names for modules of decl/, as in the port's Simplify_import.
   [P], [Tagged] and [Num] are those of FlambdaPortIntArithTableSpec.v. *)
Module DA := Simplify.decl.Downwards_acc.
Module DE := Simplify.decl.Downwards_env.
Module K := Simplify.decl.Flambda_kind.
Module T := Simplify.decl.Flambda2_types.
Module Named := Simplify.decl.Flambda.Named.
Module SPR := Simplify.decl.Simplify_primitive_result.

(* The port's module of the tagged immediates, which the functor
   [Binary_arith_like] makes from [Tagged]. It has [simplify], the four
   definitions of the step that [simplify] calls, and [Possible_result], the
   module of its possible results. *)
Module Tagged_arith :=
  Simplify.Simplify_binary_primitive.Binary_int_arith_tagged_immediate.
Module Possible_result := Tagged_arith.Possible_result.

(* ======================================================================== *)
(* A computation that, if it returns, returns a value with a property       *)
(* ======================================================================== *)

(* For every fuel and every state: if [m] returns, [Q] holds of its value. *)
Definition if_returns {A : Type} (m : M A) (Q : A -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state), wp m (fun a _ => Q a) any_exn n s.

(* ======================================================================== *)
(* An Invalid result                                                        *)
(* ======================================================================== *)

(* A result is Invalid if it is [Simplified] of a record whose field
   [simplified_named] is [Or_invalid.Invalid], as the compiler's
   [Simplify_primitive_result.is_invalid] tests. *)
Definition is_invalid_result (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    SPR.simplified_named simplified = Simplify.decl.Or_invalid.Invalid
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* The declared [SPR.create], if it returns, does not return an Invalid
   result. *)
Definition create_is_not_invalid : Prop :=
  forall (named : Named.t) (try_reify : bool) (dacc : DA.t),
    if_returns (SPR.create named try_reify dacc)
      (fun r => ~ is_invalid_result r).

(* The port's text of the same function (Simplify_primitive_result.v, over
   the record of that file), if it returns, returns [Simplified] of a record
   whose [simplified_named] is [Ok]. *)
Definition ported_create_is_not_invalid_statement : Prop :=
  forall (named : Named.t) (try_reify : bool) (dacc : DA.t),
    if_returns
      (Simplify.Simplify_primitive_result.create named try_reify dacc)
      (fun r =>
         match r with
         | Simplify.decl.Simplified_named.Simplified simplified =>
           exists simplified_named : Simplify.decl.Simplified_named.t,
             Simplify.Simplify_primitive_result.simplified_named
               simplified
             = Simplify.decl.Or_invalid.Ok simplified_named
         | Simplify.decl.Simplified_named.Rewritten _ => False
         end).

(* ======================================================================== *)
(* A rule of invariant for what a fold returns                              *)
(* ======================================================================== *)

(* [fold_visits fold nums known]: if [inv] holds of the empty list and the
   first accumulator, and each step on an element [c] of [known] that returns
   takes [inv seen] to [inv (c :: seen)], then the accumulator that the fold
   returns, if it returns, has [inv] for a permutation of [known]. *)
Section Any_fold.

  Variable elt set : Type.
  Variable fold : forall A : Type, (elt -> A -> M A) -> set -> A -> M A.

  Definition fold_visits (nums : set) (known : list elt) : Prop :=
    forall (A : Type) (f : elt -> A -> M A) (init : A)
      (inv : list elt -> A -> Prop),
      inv [] init ->
      (forall (c : elt) (seen : list elt) (a : A),
         In c known -> inv seen a -> if_returns (f c a) (inv (c :: seen))) ->
      if_returns (fold A f nums init)
        (fun a => exists seen : list elt, Permutation seen known /\ inv seen a).

End Any_fold.

(* With the step that prepends each element to a list, starting from the
   empty list, a fold that has [fold_visits] for [known] returns, if it
   returns, [known] in some order. *)
Definition fold_names_its_elements_statement : Prop :=
  forall (elt set : Type)
    (fold : forall A : Type, (elt -> A -> M A) -> set -> A -> M A)
    (nums : set) (known : list elt),
    fold_visits elt set fold nums known ->
    if_returns (fold (list elt) (fun c visited => ret (c :: visited)) nums [])
      (fun visited => Permutation visited known).

(* ======================================================================== *)
(* The step: Invalid only where the model's operation has no result         *)
(* ======================================================================== *)

(* The port's [simplify_only_one_side_known] at the tagged immediates, with
   the arguments that [simplify] gives it where the right argument has the
   known numbers [nums]. In the compiler it is local to [simplify], as are
   [result_unknown], [check_possible_results] and [result_invalid]. *)
Definition invalid_only_where_no_result_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    create_is_not_invalid ->
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      forall (denv : DE.t) (dacc : DA.t) (original_term : Named.t)
        (dbg : Debuginfo.t) (op : P.binary_int_arith_op)
        (result_var : Bound_var.t) (kind : K.t) (other_side : Simple.t),
        if_returns
          (Tagged_arith.simplify_only_one_side_known (num := Num.t)
             (nums_t := Num.Set_.t) denv
             (fun u : unit =>
                Tagged_arith.simplify_result_unknown op dacc original_term
                  result_var denv u)
             (fun possible_results : Possible_result.Set_.t =>
                Tagged_arith.simplify_check_possible_results op dacc
                  original_term dbg result_var denv kind
                  (fun u : unit =>
                     Tagged_arith.simplify_result_invalid dacc result_var
                       kind u)
                  possible_results)
             (fun i => Tagged.op_lhs_unknown machine_width op i)
             nums
             (@Num.Set_.fold (option Possible_result.Set_.t))
             other_side)
          (fun r =>
             is_invalid_result r ->
             forall c : Num.t,
               In c known ->
               forall j : Z,
                 in_range tagged_width j = true ->
                 eval_int_arith tagged_width (int_arith_op_of_port op) j
                   (value c)
                 = None).

(* ======================================================================== *)
(* The port's [simplify], where it takes the step                           *)
(* ======================================================================== *)

(* [simplify] of [Binary_int_arith_tagged_immediate]. The premises on its
   five calls fix what each returns, if it returns, at every fuel and from
   every state, for the arguments shown. *)
Definition simplify_invalid_is_sound_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    create_is_not_invalid ->
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (tenv : T.Typing_env.t),
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = tenv) ->
        (* CR-someday mshinwell: The premises on the two provers leave out
           their other answers, among them an Invalid answer, and two known
           sets of numbers of which no pair has a result. *)
        if_returns (Tagged.prover_lhs tenv arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs tenv arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns
          (Simplify.Simplify_binary_primitive
             .Binary_int_arith_tagged_immediate.simplify op dacc
             original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
          (fun r =>
             is_invalid_result r ->
             forall c : Num.t,
               In c known ->
               forall j : Z,
                 in_range tagged_width j = true ->
                 eval_int_arith tagged_width (int_arith_op_of_port op) j
                   (value c)
                 = None).
