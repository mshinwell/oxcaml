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


(* THE CONTRACTS OF A [Switch]: the claims about the compiler that the
   theorems about [simplify_switch] and [rebuild_switch] of Simplify
   take beyond the groups of SimplifyContractsSpec.v,
   SimplifyExprContractsSpec.v, SimplifySimpleContractsSpec.v and
   SimplifyAccumulatorContractsSpec.v, which it does not change, under
   the readings of SimplifySwitchReadingsSpec.v. ONE NEW GROUP,
   [switches], of claims in the forms of those files: a declared
   function runs as its Rocq text ([runs_as_text]); a getter answers
   the part that the reading gives; a map from numbers is read as the
   list of its bindings. The claims about the meet are not here: they
   are in the shared file of the typing environment.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree, those
   of the Rocq text of Simplify under its folder, stdlib/ at the root.
   A TEST OUTSIDE THIS TREE ran 18 of the fields (the three getters are
   true by its reading of them), on its inputs, under one OCaml state,
   the extraction of the Rocq text trusted: none was false. A test is
   not a proof; the line "Tested" of a field gives its count.

   A FIELD MENDED. As first landed (from the commit "Flambda 2 Rocq:
   Simplify: the way down of a Switch: one theorem"), the field on
   DA.decrease_continuation_lifting_budget said that it runs as its
   text, which subtracts the cost from the budget in Z; the compiler's
   subtraction wraps, so it was false at a budget of 0 and the cost
   min_int (the compiler's budget 0, the text's 2^62; a test outside
   this tree, test 94). It now says only that the answer has the uses
   of the accumulator given, at every cost, and nothing of the budget's
   number; the group assumes less.

   The lines of the compiler that it names as read are named, and none
   is taken.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Sorting.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple SimplifyPort.Simplify_apply_cont_expr.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Apply_cont_expr Are_lifting_conts
  Continuation Downwards_acc Downwards_env Flambda Flambda2_types
  Name_mode Removed_operations Simple Simplified_expr Simplify_apply_cont_expr
  Simplify_common Simplify_simple Switch_arm Target_ocaml_int.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifySwitchReadingsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. What is defined                                                       *)
(* ======================================================================== *)

(* What [filter_map] of a map from numbers answers, as lists of
   bindings: in order, each binding is kept, with what the function
   answered, where [P] holds of [Some], or dropped, where [P] holds of
   [None]. *)
Inductive filtered_as {K A B : Type} (P : K -> A -> option B -> Prop)
    : list (K * A) -> list (K * B) -> Prop :=
  | filtered_nil : filtered_as P [] []
  | filtered_keep (i : K) (a : A) (b : B) (l : list (K * A))
      (l' : list (K * B)) :
      P i a (Some b) -> filtered_as P l l' ->
      filtered_as P ((i, a) :: l) ((i, b) :: l')
  | filtered_drop (i : K) (a : A) (l : list (K * A)) (l' : list (K * B)) :
      P i a None -> filtered_as P l l' -> filtered_as P ((i, a) :: l) l'.

(* The fold of a list of bindings in the monad: the function on each
   binding in turn, from the first. *)
Fixpoint fold_bindings {K A B : Type} (f : K -> A -> B -> M B)
    (l : list (K * A)) (acc : B) {struct l} : M B :=
  match l with
  | [] => ret acc
  | (i, a) :: l => bind (f i a acc) (fun acc' => fold_bindings f l acc')
  end.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record switches (R : readings) (X : expr_readings) (S : switch_readings)
    : Prop := {
  (* The declared [Simplify_simple.simplify_simple] runs as its text. *)
  (* ASSUMED. Text: Simplify_simple.v 74 to 83 (with 48 to 71); the
     original: simplify/simplify_simple.ml 22 to 45.
     Tested outside this tree: 297 inputs, none against it. *)
  text_simplify_simple :
    forall (dacc : DA.t) (s : SimplifyPort.decl.Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_simple.simplify_simple dacc s mode)
        (fun p => p)
        (SimplifyPort.Simplify_simple.simplify_simple dacc s mode);
  (* The declared [Simplify_apply_cont_expr.simplify_apply_cont] runs as
     its text, with every [down_to_up]. *)
  (* ASSUMED. Text: Simplify_apply_cont_expr.v 243 to 277; the
     original: simplify/simplify_apply_cont_expr.ml (simplify_apply_cont).
     Tested outside this tree: 3696 inputs, none against it. *)
  text_simplify_apply_cont :
    forall (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (down_to_up :
         SimplifyPort.decl.Simplify_common.down_to_up
           SimplifyPort.decl.Simplified_expr.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_apply_cont_expr.simplify_apply_cont dacc
           ac down_to_up)
        (fun p => p)
        (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
           down_to_up);
  (* [DA.with_denv] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 240 to 241; the original:
     simplify/env/downwards_acc.ml 124.
     Tested outside this tree: 121 inputs, none against it. *)
  text_da_with_denv :
    forall (dacc : DA.t) (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.with_denv (da_text X dacc) denv);
  (* [DA.with_are_lifting_conts] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 768 to 770; the original:
     simplify/env/downwards_acc.ml 288.
     Tested outside this tree: 44 inputs, none against it. *)
  text_da_with_are_lifting_conts :
    forall (dacc : DA.t) (a : SimplifyPort.decl.Are_lifting_conts.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.with_are_lifting_conts dacc a)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.with_are_lifting_conts
           (da_text X dacc) a);
  (* [DA.decrease_continuation_lifting_budget] answers an accumulator
     with the uses of the one given, at every cost. *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml 310 to 315, with 303
     to 304: the answer is the accumulator given or a copy of it with
     another budget; the uses are not read. MAY FAIL IF the reading
     [da_text] reads the uses of the copy otherwise than those of the
     accumulator given. Nothing is claimed of the budget's number: the
     compiler's subtraction wraps and the text's does not. As first
     stated the field said that the call runs as its text
     (env/Downwards_acc.v 854 to 860), which subtracts in Z: false where
     the compiler's subtraction wraps (a budget of 0 and the cost
     min_int).
     Tested outside this tree (test 94): 693 inputs (11 accumulators,
     budgets from min_int to max_int, nine costs among them min_int and
     max_int), none against it: the uses answered are physically those
     given. The same test confirms the field as first stated false: at
     99 of its inputs (at a budget of 0 and the cost min_int, among
     others) the compiler's budget is not the text's in exact
     integers. *)
  da_decrease_lifting_budget_uses :
    forall (dacc : DA.t) (cost : int),
      if_returns
        (SimplifyPort.decl.Downwards_acc.decrease_continuation_lifting_budget
           dacc cost)
        (fun d => cue_of X d = cue_of X dacc);
  (* [DA.add_continuation_to_specialize] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 902 to 905; the original:
     simplify/env/downwards_acc.ml 330 to 334.
     Tested outside this tree: 48 inputs, none against it. *)
  text_da_add_continuation_to_specialize :
    forall (dacc : DA.t) (k : SimplifyPort.decl.Continuation.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.add_continuation_to_specialize dacc
           k)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.add_continuation_to_specialize
           (da_text X dacc) k);
  (* [DE.mark_as_cold] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 2234 to 2238; the original:
     simplify/env/downwards_env.ml 880.
     Tested outside this tree: 11 inputs, none against it. *)
  text_de_mark_as_cold :
    forall denv : SimplifyPort.decl.Downwards_env.t,
      runs_as_text (SimplifyPort.decl.Downwards_env.mark_as_cold denv)
        (de_text X)
        (SimplifyPort.env.Downwards_env.mark_as_cold (de_text X denv));
  (* [Apply_cont.update_args] answers the [Apply_cont] with the
     arguments given and its other parts. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml 150.
     Tested outside this tree: 168 inputs, none against it. *)
  ac_update_args :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t),
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.update_args ac args)
        (fun ac' =>
           ac_parts X ac'
           = (fst (fst (ac_parts X ac)), args, snd (ac_parts X ac)));
  (* The getters of a [Switch] and of an arm answer the parts. *)
  (* ASSUMED. Read: terms/switch_expr.ml 113 and 115;
     terms/switch_arm.ml 39. *)
  sw_get_scrutinee :
    forall sw : SimplifyPort.decl.Flambda.Switch.t,
      if_returns (SimplifyPort.decl.Flambda.Switch.scrutinee sw)
        (fun s => s = fst (switch_parts S sw));
  sw_get_arms :
    forall sw : SimplifyPort.decl.Flambda.Switch.t,
      if_returns (SimplifyPort.decl.Flambda.Switch.arms sw)
        (fun arms => arms = snd (switch_parts S sw));
  arm_get_action :
    forall arm : SimplifyPort.decl.Switch_arm.t,
      if_returns (SimplifyPort.decl.Switch_arm.action arm)
        (fun ac => ac = arm_action S arm);
  (* The bindings of a map from numbers are in the strictly increasing
     order of what the numbers read as. *)
  (* ASSUMED. Read: stdlib/map.ml (the bindings and the fold in the
     order of [compare]); numbers/target_ocaml_int.ml 277 to 286 (the
     order is that of the integers).
     Tested outside this tree: 7 maps, none against it. *)
  ti_sorted :
    forall (A : Type) (m : SimplifyPort.decl.Target_ocaml_int.Map.t A),
      StronglySorted (fun b1 b2 => ti_value S (fst b1) < ti_value S (fst b2))
        (ti_bindings S A m);
  (* [empty] has no binding. *)
  (* ASSUMED. Read: stdlib/map.ml 125.
     Tested outside this tree: 1 input, none against it. *)
  ti_empty :
    forall A : Type,
      ti_bindings S A SimplifyPort.decl.Target_ocaml_int.Map.empty = [];
  (* [add] of a number greater than every number of the map puts its
     binding last. *)
  (* ASSUMED. Read: stdlib/map.ml (add).
     Tested outside this tree: 24 inputs, none against it. *)
  ti_add_last :
    forall (A : Type) (i : SimplifyPort.decl.Target_ocaml_int.t) (a : A)
      (m : SimplifyPort.decl.Target_ocaml_int.Map.t A),
      (forall b, In b (ti_bindings S A m) ->
         ti_value S (fst b) < ti_value S i) ->
      if_returns (SimplifyPort.decl.Target_ocaml_int.Map.add i a m)
        (fun m' => ti_bindings S A m' = ti_bindings S A m ++ [(i, a)]);
  (* [filter_map]: what holds of each call of the function holds of
     the bindings answered, as [filtered_as] says. *)
  (* ASSUMED. Read: stdlib/map.ml (filter_map: the function on each
     binding, kept where it answers [Some]).
     Tested outside this tree: 28 inputs, none against it. *)
  ti_filter_map :
    forall (A B : Type)
      (f : SimplifyPort.decl.Target_ocaml_int.t -> A -> M (option B))
      (m : SimplifyPort.decl.Target_ocaml_int.Map.t A)
      (P : SimplifyPort.decl.Target_ocaml_int.t -> A -> option B -> Prop),
      (forall i a, In (i, a) (ti_bindings S A m) -> if_returns (f i a) (P i a))
      ->
      if_returns (SimplifyPort.decl.Target_ocaml_int.Map.filter_map f m)
        (fun m' => filtered_as P (ti_bindings S A m) (ti_bindings S B m'));
  (* [get_singleton] answers the one binding of a map that has one,
     and nothing of any other. *)
  (* ASSUMED. Read: algorithms/container_types.ml 228 to 233.
     Tested outside this tree: 7 maps, none against it. *)
  ti_get_singleton :
    forall (A : Type) (m : SimplifyPort.decl.Target_ocaml_int.Map.t A),
      if_returns (SimplifyPort.decl.Target_ocaml_int.Map.get_singleton m)
        (fun answer =>
           match answer with
           | Some b => ti_bindings S A m = [b]
           | None => forall b, ti_bindings S A m <> [b]
           end);
  (* [fold] runs as the fold of the bindings. *)
  (* ASSUMED. Read: stdlib/map.ml (fold, in increasing order).
     Tested outside this tree: 7 maps, none against it. *)
  ti_fold :
    forall (A B : Type)
      (f : SimplifyPort.decl.Target_ocaml_int.t -> A -> B -> M B)
      (m : SimplifyPort.decl.Target_ocaml_int.Map.t A) (init : B)
      (n : nat) (st : ocaml_state),
      run (SimplifyPort.decl.Target_ocaml_int.Map.fold f m init) n st
      = run (fold_bindings f (ti_bindings S A m) init) n st;
  (* [cardinal] answers the number of bindings. *)
  (* ASSUMED. Read: stdlib/map.ml (cardinal).
     Tested outside this tree: 7 maps, none against it. *)
  ti_cardinal :
    forall (A : Type) (m : SimplifyPort.decl.Target_ocaml_int.Map.t A),
      if_returns (SimplifyPort.decl.Target_ocaml_int.Map.cardinal m)
        (fun c => c = Z.of_nat (length (ti_bindings S A m)));
  (* [SE.simplified_switch] makes the simplified expression of a
     [Switch] with these fields and nothing around it. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 171 to 180.
     Tested outside this tree: 66 inputs, none against it. *)
  se_simplified_switch :
    forall arms dbg scrutinee scrutinee_ty shareable te cse,
      if_returns
        (SimplifyPort.decl.Simplified_expr.simplified_switch arms dbg
           scrutinee scrutinee_ty shareable te cse)
        (fun se =>
           is_simplified_switch X se
             {| SimplifyPort.decl.Simplified_expr.arms := arms;
                SimplifyPort.decl.Simplified_expr.condition_dbg := dbg;
                SimplifyPort.decl.Simplified_expr.scrutinee := scrutinee;
                SimplifyPort.decl.Simplified_expr.scrutinee_ty :=
                  scrutinee_ty;
                SimplifyPort.decl.Simplified_expr.shareable_constants :=
                  shareable;
                SimplifyPort.decl.Simplified_expr.typing_env_before_switch :=
                  te;
                SimplifyPort.decl.Simplified_expr.cse_before_switch := cse |});
  (* [SE.notify_removed] changes the count of removed operations only. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 123 to 126.
     Tested outside this tree: 42 inputs, none against it. *)
  se_notify_removed :
    forall (r : SimplifyPort.decl.Removed_operations.t)
      (se : SimplifyPort.decl.Simplified_expr.t),
      if_returns (SimplifyPort.decl.Simplified_expr.notify_removed r se)
        (fun se' =>
           let '(lets, terminator, _, is_cold) := se_parts X se in
           exists removed : SimplifyPort.decl.Removed_operations.t,
             se_parts X se' = (lets, terminator, removed, is_cold));
  (* The type of one naked immediate reads as the model's. *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 467;
     types_difftest.expected 134: all agree).
     Tested outside this tree: 2216 numbers, none against it. *)
  type_this_naked_immediate :
    forall i : SimplifyPort.decl.Target_ocaml_int.t,
      if_returns (SimplifyPort.decl.Flambda2_types.this_naked_immediate i)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.this_naked_immediate (ti_value S i)))
}.
