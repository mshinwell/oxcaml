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

(* The contracts of the merge of the arms of a [Switch]: claims about the
   compiler that the theorems of SimplifySwitchMergeSpec.v take besides
   the groups of SimplifySwitchContractsSpec.v and
   SimplifySwitchUpContractsSpec.v. README.md explains the terms reading,
   contract and Rocq text of Simplify, and [if_returns].

   The file defines one reading, [alias_readings], which gives a set of
   aliases as the list of the simples that it holds, and two groups of
   contracts: [merges], on [Simple.pattern_match'] and the sets of
   aliases, and [merges_up], on the calls made when the arms of a
   [Switch] are rebuilt as one [Apply_cont] of the merged arguments.
   Each field says what a declared function answers if it returns. The
   fields are assumed, not proved; each cites the lines of the compiler
   on which it rests, and the file copies none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Apply_cont_expr Coercion Continuation
  Debuginfo Flambda Flambda2_types List Reg_width_const Simple Symbol
  Trap_action Variable_.
From SimplifyAgainstModel Require Export SimplifySwitchUpContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* The intended reading lists the set's constant, if any, as [Simple.const],
   and each name with its coercion as [Simple.with_coercion (Simple.name n) c]
   (types/env/aliases.ml 201 to 204). *)
Record alias_readings : Type := {
  alias_elems :
    Simplify.decl.Flambda2_types.Typing_env.Alias_set.t ->
    list Simplify.decl.Simple.t
}.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record merges (R : readings) (AR : alias_readings) : Prop := {
  (* If [s] has the reading [Var x], a property [P] of every return of
     [var] holds of every return of [Simple.pattern_match'] on [s]
     (term_basics/simple.ml 73 to 75). *)
  (* CR mshinwell: The claim is asked at every state. For a reading [R] that
     gives [Var] to a simple with a coercion other than the identity, the
     entry of the table of simples for that simple selects the branch, and
     it can select another one (identifiers/int_ids.ml 745 to 761). *)
  simple_pattern_match'_var :
    forall (A : Type) (s : Simplify.decl.Simple.t)
      (x : FlambdaIdentifiers.variable)
      (var : Simplify.decl.Variable_.t ->
             Simplify.decl.Coercion.t -> M A)
      (symbol : Simplify.decl.Symbol.t ->
                Simplify.decl.Coercion.t -> M A)
      (const : Simplify.decl.Reg_width_const.t -> M A)
      (P : A -> Prop),
      simple_reads R s (FlambdaIdentifiers.Var x) ->
      (forall v c, if_returns (var v c) P) ->
      if_returns (Simplify.decl.Simple.pattern_match' s var symbol const)
        P;
  (* If [s] has the reading [Var x], every simple in the reading of
     [Alias_set.singleton s] is [s] (types/env/aliases.ml 228 to 232,
     identifiers/int_ids.ml 745 to 752). *)
  (* CR mshinwell: For a reading [R] that gives [Var] to a simple with a
     coercion other than the identity, the set made depends on the entry of
     the table of simples for that simple in the state (identifiers/int_ids.ml
     753 to 761), and its reading need not list only [s]. *)
  alias_set_singleton :
    forall (s : Simplify.decl.Simple.t)
      (x : FlambdaIdentifiers.variable),
      simple_reads R s (FlambdaIdentifiers.Var x) ->
      if_returns
        (Simplify.decl.Flambda2_types.Typing_env.Alias_set.singleton s)
        (fun a => forall y, In y (alias_elems AR a) -> y = s);
  (* Every simple in the reading of [Alias_set.inter a b] is in the
     readings of [a] and of [b] (types/env/aliases.ml 261 to 270, and 34
     to 42: a name is kept only with the same coercion in both). *)
  alias_set_inter :
    forall a b : Simplify.decl.Flambda2_types.Typing_env.Alias_set.t,
      if_returns
        (Simplify.decl.Flambda2_types.Typing_env.Alias_set.inter a b)
        (fun c => forall y, In y (alias_elems AR c) ->
                    In y (alias_elems AR a) /\ In y (alias_elems AR b));
  (* Every simple in the reading of [Alias_set.filter a f] is in the
     reading of [a] (types/env/aliases.ml 272 to 285). *)
  alias_set_filter :
    forall (a : Simplify.decl.Flambda2_types.Typing_env.Alias_set.t)
      (f : Simplify.decl.Simple.t -> M bool),
      if_returns
        (Simplify.decl.Flambda2_types.Typing_env.Alias_set.filter a f)
        (fun c => forall y, In y (alias_elems AR c) -> In y (alias_elems AR a));
  (* If every simple in the reading of [a] has a variable as its reading,
     a simple that [Alias_set.find_best a] answers is in the reading of [a]
     (types/env/aliases.ml 287 to 300, identifiers/int_ids.ml 814 to 816). *)
  (* CR mshinwell: The claim is asked at every state. If the name that
     [find_best] selects has a coercion other than the identity, the simple
     answered comes from the state's table of simples (identifiers/int_ids.ml
     817 to 820), and a reading [AR] of the set need not list it. *)
  alias_set_find_best :
    forall a : Simplify.decl.Flambda2_types.Typing_env.Alias_set.t,
      (forall y, In y (alias_elems AR a) ->
         exists x : FlambdaIdentifiers.variable,
           simple_reads R y (FlambdaIdentifiers.Var x)) ->
      if_returns
        (Simplify.decl.Flambda2_types.Typing_env.Alias_set.find_best a)
        (fun o => match o with
                  | Some y => In y (alias_elems AR a)
                  | None => True
                  end)
}.

(* The calls made when the arms of a [Switch] are rebuilt as one
   [Apply_cont] of the merged arguments. *)
Record merges_up (R : readings) (X : expr_readings) (U : up_readings)
    : Prop := {
  (* [Apply_cont.create t k args dbg] makes an [Apply_cont] whose parts,
     by [ac_parts], are [k], [args] and [t] (terms/apply_cont_expr.ml,
     create). *)
  ac_create :
    forall (t : option Simplify.decl.Trap_action.t)
      (k : Simplify.decl.Continuation.t)
      (args : list Simplify.decl.Simple.t)
      (dbg : Simplify.decl.Debuginfo.t),
      if_returns (Simplify.decl.Flambda.Apply_cont.create t k args dbg)
        (fun ac => ac_parts X ac = (k, args, t));
  (* [List.compare_length_with l n] answers [0] if the length of [l] is
     [n] (stdlib/list.ml, compare_length_with). *)
  list_compare_length_eq :
    forall (A : Type) (l : list A) (n : Z),
      Z.of_nat (length l) = n ->
      if_returns (Simplify.decl.List.compare_length_with l n)
        (fun c => c = 0%Z);
  (* If [List.for_all p l] answers [false], some run of [p] on an element
     of [l] answers [false] ([answer_of]; stdlib/list.ml, for_all). *)
  list_for_all_false :
    forall (A : Type) (p : A -> M bool) (l : list A),
      if_returns (Simplify.decl.List.for_all p l)
        (fun b => b = false -> exists x, In x l /\ answer_of (p x) false);
  (* If [ac] has the reading [ac_m], then under [U] the names that
     [free_names] of [Flambda.Import] answers for [ac] are, as a set, the
     free variables of [ac_m]: [ac_free_names] for the function that
     [Expr_builder] calls (terms/flambda.ml 1712, terms/apply_cont_expr.ml). *)
  (* CR mshinwell: [ac_import_free_names] is false at the state, and for the
     application and the readings of structure, simples and names, that the CR
     at [ac_free_names] (SimplifyExprUpContractsSpec.v) describes: the
     [free_names] of [Flambda.Import] also returns no occurrence for the
     argument, but its reading is a free variable. Such a state exists as a
     value; no call of the compiler is known to make it, and the field is asked
     at every state. *)
  ac_import_free_names :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (ac_m : FlambdaApplyContExpr.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (Simplify.decl.Flambda.Import_.Apply_cont.free_names ac)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_apply_cont ac_m));
  (* [List.rev l] answers [rev l] (stdlib/list.ml, rev). *)
  list_rev :
    forall (A : Type) (l : list A),
      if_returns (Simplify.decl.List.rev l) (fun l' => l' = rev l)
}.
