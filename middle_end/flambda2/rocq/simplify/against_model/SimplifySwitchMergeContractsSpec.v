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

(* THE CONTRACTS OF THE MERGE OF THE ARMS OF A [Switch]: the claims
   about the compiler that the theorems about the merge of the arguments
   of the arms (SimplifySwitchMergeSpec.v) take beyond the groups of
   SimplifySwitchContractsSpec.v and SimplifySwitchUpContractsSpec.v,
   which they do not change. ONE READING, of a set of aliases as the
   simples that it holds, and TWO GROUPS, [merges] and [merges_up], of
   claims in the form of those files: where a declared function
   returns, what it returns has a property.

   A TEST OUTSIDE THIS TREE ran 9 of the 10 fields on the compiler, on
   inputs built by hand, under one OCaml state (test 58): none was
   false. [ac_import_free_names] was not run then; as mended, it was
   run (test 91, its line of evidence). A test is not a proof; the line
   "Tested" of a field gives its count.

   A GROUP MENDED. [merges_up], as it stood from the commit "Flambda 2
   Rocq: Simplify: the merge of the arms of a Switch", took the
   readings [R] and [U] INSIDE its field [ac_import_free_names]: it
   asked the reading of the free names of an [Apply_cont] by EVERY
   reading of names, which holds of nothing (where the model's free
   variables are none, a reading that names one variable fails it).
   The theorems that took the group, [rebuild_switch_merged],
   [rebuild_switch_stay] and [rebuild_switch_kept], were true for want
   of an instance. The group now takes [R], [X] and [U], and the field
   is of those readings; the three statements take [merges_up R X U],
   which assumes less. Its other fields are as before, and remain
   assumed.

   TWO FIELDS MENDED. [alias_set_singleton] and [alias_set_find_best]
   of [merges], as they stood from the commit "Flambda 2 Rocq:
   Simplify: the merge of the arms of a Switch", were of every simple
   and every set, at every state. On a simple with a coercion that is
   not the identity the compiler reads the table of simples
   ([singleton]) or makes a simple in it ([find_best]), and what it
   answers then hangs on what the table of the state holds: of a
   reading of identifiers alone, they are claims that the state may
   falsify. They are now of a simple that the reading reads as a
   variable, and of a set each of whose simples it so reads; that is
   all that [distinct_vars_merge_fails] takes of them. The guard is of
   the reading, not a law that the simple has no coercion. That no
   table is read holds for the reading intended: it reads as a
   variable no simple with a coercion other than the identity, and it
   reads the simples of a set faithfully and completely; there the
   compiler decides by the flag bits of the identifier alone. The
   group assumes less.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree.

   The lines of the compiler that it names as read are named, and none
   is taken.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Apply_cont_expr Coercion Continuation
  Debuginfo Flambda Flambda2_types List Reg_width_const Simple Symbol
  Trap_action Variable_.
From SimplifyPortAgainstModel Require Export SimplifySwitchUpContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* A set of aliases of the compiler, as the list of the simples that it
   holds. MEANT: its constant, as [Simple.const] of it, and each of its
   names with the coercion that the set gives it, as
   [Simple.with_coercion (Simple.name n) c] (types/env/aliases.ml 201
   to 204, the record of the set). A reading that leaves out a simple
   that the set holds can make the claims of [find_best] false. *)
Record alias_readings : Type := {
  alias_elems :
    SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.t ->
    list SimplifyPort.decl.Simple.t
}.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record merges (R : readings) (AR : alias_readings) : Prop := {
  (* [Simple.pattern_match'] of a simple that reads as a variable of
     the model calls the function given for a variable: what it returns
     is what that function returns, for some variable and coercion. *)
  (* ASSUMED. Read: term_basics/simple.ml 73 to 75 (a name that is a
     variable goes to [var]); identifiers/int_ids.ml 745 to 761 (the
     flag bits of the identifier decide, and only for a simple with a
     coercion is the table of simples read). The reading of a simple
     that is meant reads only a variable as [Var], and no simple with
     a coercion that is not the identity. MAY FAIL IF the reading reads
     such a simple as [Var]: the answer then hangs on what the table of
     the state holds.
     Tested outside this tree: 9 simples, 3 read as a variable, 3 hold,
     none against it (the converter of the tests reads no variable
     with a coercion that is not the identity). *)
  simple_pattern_match'_var :
    forall (A : Type) (s : SimplifyPort.decl.Simple.t)
      (x : FlambdaModel.variable)
      (var : SimplifyPort.decl.Variable_.t ->
             SimplifyPort.decl.Coercion.t -> M A)
      (symbol : SimplifyPort.decl.Symbol.t ->
                SimplifyPort.decl.Coercion.t -> M A)
      (const : SimplifyPort.decl.Reg_width_const.t -> M A)
      (P : A -> Prop),
      simple_reads R s (FlambdaModel.Var x) ->
      (forall v c, if_returns (var v c) P) ->
      if_returns (SimplifyPort.decl.Simple.pattern_match' s var symbol const)
        P;
  (* [Alias_set.singleton] of a simple that reads as a variable holds
     only that simple. *)
  (* ASSUMED. Read: types/env/aliases.ml 228 to 232, with
     identifiers/int_ids.ml 745 to 752 (of a simple with no coercion,
     the flag bits alone). MAY FAIL IF the reading reads as [Var] a
     simple with a coercion (as for [simple_pattern_match'_var]). As
     first landed the field was of every simple: on one with a
     coercion the set is made from what the table of simples gives it
     (int_ids.ml 753 to 761), at every state.
     Tested outside this tree: 6 simples (with and without a
     coercion), none against it, by Simple.equal and by (=). *)
  alias_set_singleton :
    forall (s : SimplifyPort.decl.Simple.t)
      (x : FlambdaModel.variable),
      simple_reads R s (FlambdaModel.Var x) ->
      if_returns
        (SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.singleton s)
        (fun a => forall y, In y (alias_elems AR a) -> y = s);
  (* [Alias_set.inter] holds only what both sets hold. *)
  (* ASSUMED. Read: types/env/aliases.ml 261 to 270, with 34 to 42 (a
     name is kept only with one coercion in both).
     Tested outside this tree: 361 pairs of 19 sets, none against it
     (a name with two coercions: the empty set). *)
  alias_set_inter :
    forall a b : SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.t,
      if_returns
        (SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.inter a b)
        (fun c => forall y, In y (alias_elems AR c) ->
                    In y (alias_elems AR a) /\ In y (alias_elems AR b));
  (* [Alias_set.filter] holds only what the set holds. *)
  (* ASSUMED. Read: types/env/aliases.ml 272 to 285.
     Tested outside this tree: 114 inputs, none against it. *)
  alias_set_filter :
    forall (a : SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.t)
      (f : SimplifyPort.decl.Simple.t -> M bool),
      if_returns
        (SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.filter a f)
        (fun c => forall y, In y (alias_elems AR c) -> In y (alias_elems AR a));
  (* [Alias_set.find_best] of a set each of whose simples reads as a
     variable answers only a simple that the set holds. *)
  (* ASSUMED. Read: types/env/aliases.ml 287 to 300, with
     identifiers/int_ids.ml 814 to 816 (with the identity coercion,
     [Simple.with_coercion] answers the simple given). MAY FAIL IF the
     reading reads as [Var] a simple with a coercion. As first landed
     the field was of every set: where a name has a coercion that is
     not the identity, [Simple.with_coercion] makes a simple in the
     table of simples (int_ids.ml 817 to 820), whose identifier hangs
     on what the table of the state holds, at every state.
     Tested outside this tree: 19 sets, none against it. *)
  alias_set_find_best :
    forall a : SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.t,
      (forall y, In y (alias_elems AR a) ->
         exists x : FlambdaModel.variable,
           simple_reads R y (FlambdaModel.Var x)) ->
      if_returns
        (SimplifyPort.decl.Flambda2_types.Typing_env.Alias_set.find_best a)
        (fun o => match o with
                  | Some y => In y (alias_elems AR a)
                  | None => True
                  end)
}.

(* THE GROUP OF THE MERGED [Switch]: what the rebuilding of one
   [Apply_cont] of the arguments merged calls. *)
Record merges_up (R : readings) (X : expr_readings) (U : up_readings)
    : Prop := {
  (* [Apply_cont.create] makes an [Apply_cont] of the parts given. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (create).
     Tested outside this tree: 100 inputs, none against it. *)
  ac_create :
    forall (t : option SimplifyPort.decl.Trap_action.t)
      (k : SimplifyPort.decl.Continuation.t)
      (args : list SimplifyPort.decl.Simple.t)
      (dbg : SimplifyPort.decl.Debuginfo.t),
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.create t k args dbg)
        (fun ac => ac_parts X ac = (k, args, t));
  (* [List.compare_length_with] answers [0] where the length is the
     number given. *)
  (* ASSUMED. Read: stdlib/list.ml (compare_length_with).
     Tested outside this tree: 7 lists, none against it. *)
  list_compare_length_eq :
    forall (A : Type) (l : list A) (n : Z),
      Z.of_nat (length l) = n ->
      if_returns (SimplifyPort.decl.List.compare_length_with l n)
        (fun c => c = 0%Z);
  (* [List.for_all] answers [false] only where the function has the
     answer [false] on some element. *)
  (* ASSUMED. Read: stdlib/list.ml (for_all).
     Tested outside this tree: 42 inputs, none against it. *)
  list_for_all_false :
    forall (A : Type) (p : A -> M bool) (l : list A),
      if_returns (SimplifyPort.decl.List.for_all p l)
        (fun b => b = false -> exists x, In x l /\ answer_of (p x) false);
  (* The free names of an [Apply_cont] that reads, by the function of
     [Flambda.Import] that [Expr_builder] calls: as [ac_free_names] of
     SimplifyExprUpContractsSpec.v. *)
  (* ASSUMED. Read: terms/flambda.ml 1712 (the module Import gives
     Apply_cont = Apply_cont_expr); terms/apply_cont_expr.ml
     (free_names).
     AS FIRST LANDED the field took every [R] and every [U], and was
     false (the head).
     Tested outside this tree, as mended (test 91), at the readings of
     the other tests: 168 [Apply_cont]s built by hand (with and without
     arguments, variables, symbols and constants among them, and none,
     a push or a pop as trap action), against the model's
     [free_variables_of_apply_cont] as Rocq extracted it: the field
     holds on all; with one variable more in the model's list it fails
     on all. The test numbers the continuations itself (the converter
     has no reading of a continuation; the model's function reads
     none). Not tried: an argument with a coercion, an [Apply_cont]
     made by Simplify on a term. *)
  ac_import_free_names :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (ac_m : FlambdaModel.apply_cont),
      apply_cont_reads R X ac ac_m ->
      if_returns (SimplifyPort.decl.Flambda.Import_.Apply_cont.free_names ac)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_apply_cont ac_m));
  (* [List.rev] answers the list reversed. *)
  (* ASSUMED. Read: stdlib/list.ml (rev).
     Tested outside this tree: 7 lists, none against it. *)
  list_rev :
    forall (A : Type) (l : list A),
      if_returns (SimplifyPort.decl.List.rev l) (fun l' => l' = rev l)
}.
