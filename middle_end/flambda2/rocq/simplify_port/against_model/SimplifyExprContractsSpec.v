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


(* THE CONTRACTS OF AN EXPRESSION: the claims about the compiler that a
   theorem about a function of Simplify on expressions takes, under the
   readings of SimplifyReadingsSpec.v and SimplifyExprReadingsSpec.v.
   They continue SimplifyContractsSpec.v, IN FIVE NEW GROUPS, and change
   nothing of it: [texts], [cmaps], [apply_conts], [simplified],
   [library]. A theorem takes the groups that its proof
   uses, and its statement shows them.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what it
   says and one line of evidence that begins ASSUMED. The lines of the
   OCaml original are under middle_end/flambda2/ of the tree; the lines
   of the Rocq text of Simplify, under its folder.

   THE TEXTS. The accumulators and the environments are declared names
   where Simplify calls them, and they have a Rocq text (env/). A field
   of [texts] says that a declared function RUNS AS ITS TEXT through the
   readings [*_text]: what the text returns, read so, the declared
   function returns ([runs_as_text]). What the function does is then
   PROVED from the text. The evidence of such a field is that the text
   follows, definition by definition, the compiler's file that the
   declared name stands for. WHAT WAS CHECKED: the Rocq text of each
   function of [texts] was read beside its OCaml original, line for
   line, for this file (simplify/env/downwards_acc.ml 114, 120 and 135
   to 140; continuation_uses_env.ml 65 to 109; continuation_uses.ml 27
   and 39 to 59; one_continuation_use.ml 20 to 27; downwards_env.ml 284
   and 542; simplify_simple.ml 57 to 65): they do the same. NOT CHECKED:
   the functions that those texts call, which are declared names with
   contracts of their own; that the readings [*_text] are the
   compiler's values field for field (no test converts an accumulator).

   THE MAPS ([cmaps]). A declared map of continuations is read as a find
   function ([cmap_find]). The laws assumed: [find_opt] answers it;
   [update] at [k] holds at [k] what the function returns on what the
   map held there, and elsewhere what the map held; no two continuations
   read as one. They take for granted that two continuations that the
   compiler's map takes as one key are one value of the declared type
   (a continuation of the compiler is a number).

   WHAT WAS TESTED, of every field of this file and of
   SimplifyExprUpContractsSpec.v: none fails a run of the tests of the
   contracts. For a field that says a function runs as its text, the
   compiler's function and the OCaml extracted from its Rocq text were
   called on the same inputs and what they return compared word for
   word; they agree, also where neither returns (the same exception).
   LIMITS of that evidence: one OCaml state, the inputs tried, the
   extraction trusted; not every fuel and every state. Five fields
   ([cont_of_injective], [cmap_find_opt], [ac_get_continuation],
   [ac_get_args], [ac_import_continuation]) hold under the readings that
   the test uses (the compiler's own getters) and by reading the
   source, and a run says nothing of them; under an ARBITRARY reading
   [X] nothing is shown, and every one of them STAYS ASSUMED.

   LIMITS: those of SimplifyContractsSpec.v. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple SimplifyPort.contracts.Printexc.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Coercion Continuation Continuation_use_kind Continuation_uses
  Continuation_uses_env Debuginfo Downwards_acc Downwards_env Flambda
  Flambda2_types Flambda_arity Flambda_kind Flow List Misc Name_mode
  One_continuation_use Or_bottom Simple Simplified_expr Simplify_simple
  Target_system.
From SimplifyPortAgainstModel Require Export SimplifyContractsSpec
  SimplifyExprReadingsSpec.
Import ListNotations.

(* A declared computation runs as a text through a reading: with every
   fuel and from every state, the declared computation, followed by the
   reading of what it returns, ends as the text ends (the form of
   contracts/List.v of the Rocq text of Simplify, with a reading). *)
Definition runs_as_text {A C : Type} (m : M A) (read : A -> C) (text : M C)
    : Prop :=
  forall (n : nat) (s : ocaml_state),
    run (bind m (fun a => ret (read a))) n s = run text n s.

(* The result of [simplify_simples] of the declaration, as the record of
   the text. *)
Definition simples_result_text
    (r : SimplifyPort.decl.Simplify_simple.simplify_simples_result)
    : SimplifyPort.Simplify_simple.simplify_simples_result :=
  {| SimplifyPort.Simplify_simple.simples :=
       SimplifyPort.decl.Simplify_simple.simples r;
     SimplifyPort.Simplify_simple.simple_tys :=
       SimplifyPort.decl.Simplify_simple.simple_tys r |}.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

Record texts (X : expr_readings) : Prop := {
  (* [DA.denv] is the projection of its field. *)
  (* ASSUMED. Text: env/Downwards_acc.v 162 to 165 (the projection);
     the original: simplify/env/downwards_acc.ml 114.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_da_denv :
    forall dacc : SimplifyPort.decl.Downwards_acc.t,
      runs_as_text (SimplifyPort.decl.Downwards_acc.denv dacc) (fun d => d)
        (ret (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)));
  (* [DA.record_continuation_use] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 281 to 291; the original:
     simplify/env/downwards_acc.ml 135 to 140.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_da_record_continuation_use :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (k : SimplifyPort.decl.Continuation.t)
      (kind : SimplifyPort.decl.Continuation_use_kind.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (tys : list SimplifyPort.decl.Flambda2_types.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.record_continuation_use dacc k kind
           denv tys)
        (fun p => (da_text X (fst p), snd p))
        (SimplifyPort.env.Downwards_acc.record_continuation_use
           (da_text X dacc) k kind denv tys);
  (* [DA.map_flow_acc] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 204 to 208; the original:
     simplify/env/downwards_acc.ml 120.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_da_map_flow_acc :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.map_flow_acc (da_text X dacc) f);
  (* [DE.typing_env] is the projection of its field. *)
  (* ASSUMED. Text: env/Downwards_env.v 186 to 200 (the projection);
     the original: simplify/env/downwards_env.ml 284.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_de_typing_env :
    forall denv : SimplifyPort.decl.Downwards_env.t,
      runs_as_text (SimplifyPort.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv));
  (* [DE.with_typing_env] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 1166 to 1169; the original:
     simplify/env/downwards_env.ml 542.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_de_with_typing_env :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (te : SimplifyPort.decl.Flambda2_types.Typing_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_env.with_typing_env denv te)
        (de_text X)
        (SimplifyPort.env.Downwards_env.with_typing_env (de_text X denv) te);
  (* [CUE.record_continuation_use] runs as its text. *)
  (* ASSUMED. Text: env/Continuation_uses_env.v 184 to 191; the
     original: simplify/env/continuation_uses_env.ml 106 to 109.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_cue_record_continuation_use :
    forall (cue : SimplifyPort.decl.Continuation_uses_env.t)
      (k : SimplifyPort.decl.Continuation.t)
      (kind : SimplifyPort.decl.Continuation_use_kind.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (tys : list SimplifyPort.decl.Flambda2_types.t),
      runs_as_text
        (SimplifyPort.decl.Continuation_uses_env.record_continuation_use cue k
           kind denv tys)
        (fun p => (cue_text X (fst p), snd p))
        (SimplifyPort.env.Continuation_uses_env.record_continuation_use
           (cue_text X cue) k kind denv tys);
  (* [Continuation_uses.create] runs as its text. *)
  (* ASSUMED. Text: env/Continuation_uses.v 48 to 51; the original:
     simplify/env/continuation_uses.ml 27.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_cu_create :
    forall (k : SimplifyPort.decl.Continuation.t)
      (arity : SimplifyPort.decl.Flambda_arity.t_Unarized),
      runs_as_text (SimplifyPort.decl.Continuation_uses.create k arity)
        (cu_text X) (SimplifyPort.env.Continuation_uses.create k arity);
  (* [Continuation_uses.add_use] runs as its text. *)
  (* ASSUMED. Text: env/Continuation_uses.v 77 to 112; the original:
     simplify/env/continuation_uses.ml 39 to 59.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_cu_add_use :
    forall (cu : SimplifyPort.decl.Continuation_uses.t)
      (u : SimplifyPort.decl.One_continuation_use.t),
      runs_as_text (SimplifyPort.decl.Continuation_uses.add_use cu u)
        (cu_text X)
        (SimplifyPort.env.Continuation_uses.add_use (cu_text X cu) u);
  (* [One_continuation_use.create] runs as its text. *)
  (* ASSUMED. Text: env/One_continuation_use.v 46 to 50; the original:
     simplify/env/one_continuation_use.ml 27.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_ocu_create :
    forall (kind : SimplifyPort.decl.Continuation_use_kind.t)
      (denv : SimplifyPort.decl.Downwards_env.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (tys : list SimplifyPort.decl.Flambda2_types.t),
      runs_as_text
        (SimplifyPort.decl.One_continuation_use.create kind denv id tys)
        (ocu_text X)
        (SimplifyPort.env.One_continuation_use.create kind denv id tys);
  (* [Simplify_simple.simplify_simples] runs as its text. *)
  (* ASSUMED. Text: Simplify_simple.v 100 to 108; the original:
     simplify/simplify_simple.ml 57 to 65.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head). *)
  text_simplify_simples :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (simples : list SimplifyPort.decl.Simple.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_simple.simplify_simples dacc simples)
        simples_result_text
        (SimplifyPort.Simplify_simple.simplify_simples dacc simples)
}.

(* ======================================================================== *)
(* 2. The maps of continuations                                             *)
(* ======================================================================== *)

Record cmaps (X : expr_readings) : Prop := {
  (* No two continuations read as one. *)
  (* ASSUMED. Read: identifiers/int_ids.ml (a continuation is a number
     of the compiler); the model's continuations are numbers too. NONE:
     no test converts them. *)
  cont_of_injective :
    forall k k' : SimplifyPort.decl.Continuation.t,
      cont_of X k = cont_of X k' -> k = k';
  (* [find_opt] answers what the map holds. *)
  (* ASSUMED. The maps of continuations are those of
     algorithms/patricia_tree.ml (identifiers/continuation.ml 164 to
     166; patricia_tree.ml 2186 to 2189 and 2244 to 2245). Read:
     algorithms/patricia_tree.ml 1742 to 1745 (find_opt), with 1260 to
     1270 (find_tree).
     Tested outside this tree (test 92): 104 pairs of a map and a
     continuation built by hand (13 maps of 0 to 6 bindings, among them
     the empty map and the union of a map with itself; 8
     continuations), the answer read against the bindings of the map:
     104 hold, none against it; the control (the value at another
     continuation) fails on 404 of 404. NOT TRIED: two continuations
     that compare equal and differ; maps of more than six bindings;
     continuations of another compilation unit. *)
  cmap_find_opt :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t)
      (m : SimplifyPort.decl.Continuation.Map.t A),
      runs_as_text (SimplifyPort.decl.Continuation.Map.find_opt k m)
        (fun o => o) (ret (cmap_find X A m k));
  (* [update] at [k]: the map returned holds at [k] what the function
     returned on what the map held there. *)
  (* ASSUMED. The maps of continuations are those of
     algorithms/patricia_tree.ml (identifiers/continuation.ml 164 to
     166; patricia_tree.ml 2186 to 2189 and 2244 to 2245). Read:
     algorithms/patricia_tree.ml 769 to 776 (update), with 737 to 767
     (update_tree).
     Tested outside this tree (test 92): 520 cases (the 104 pairs of the
     field [cmap_find_opt], 5 functions that record their calls): at
     the continuation, the map returned holds what the function answered
     on what the map held, in 520, none against it, the function called
     exactly once, on what the map held, in 520; the control (against
     what the map held) fails on 351 of 351. NOT TRIED: two
     continuations that compare equal and differ; maps of more than six
     bindings; a function that raises. *)
  cmap_update_here :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t)
      (f : option A -> M (option A))
      (m : SimplifyPort.decl.Continuation.Map.t A) (P : option A -> Prop),
      if_returns (f (cmap_find X A m k)) P ->
      if_returns (SimplifyPort.decl.Continuation.Map.update k f m)
        (fun m' => P (cmap_find X A m' k));
  (* [update] at [k] keeps what the map holds elsewhere. *)
  (* ASSUMED. As the field before this one: algorithms/patricia_tree.ml
     769 to 776 (update), with 737 to 767 (update_tree).
     Tested outside this tree (test 92): on the same 520 cases, at each
     of the 7 other continuations the map returned holds what the map
     given held, in 520, none against it; the control (asked at the
     continuation itself too) fails on 351 of 351. NOT TRIED: as the
     field before this one. *)
  cmap_update_elsewhere :
    forall (A : Type) (k : SimplifyPort.decl.Continuation.t)
      (f : option A -> M (option A))
      (m : SimplifyPort.decl.Continuation.Map.t A),
      if_returns (SimplifyPort.decl.Continuation.Map.update k f m)
        (fun m' =>
           forall k' : SimplifyPort.decl.Continuation.t,
             k' <> k -> cmap_find X A m' k' = cmap_find X A m k')
}.

(* ======================================================================== *)
(* 3. The [Apply_cont]s                                                     *)
(* ======================================================================== *)

Record apply_conts (X : expr_readings) : Prop := {
  (* The getters of [Flambda.Apply_cont] answer the parts. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (the record and its
     projections). *)
  ac_get_continuation :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      runs_as_text (SimplifyPort.decl.Flambda.Apply_cont.continuation ac)
        (fun k => k) (ret (fst (fst (ac_parts X ac))));
  ac_get_args :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      runs_as_text (SimplifyPort.decl.Flambda.Apply_cont.args ac)
        (fun a => a) (ret (snd (fst (ac_parts X ac))));
  (* [with_debuginfo] keeps the parts. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (with_debuginfo). *)
  ac_with_debuginfo :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (dbg : SimplifyPort.decl.Debuginfo.t),
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.with_debuginfo ac dbg)
        (fun ac' => ac_parts X ac' = ac_parts X ac)
}.

(* ======================================================================== *)
(* 4. The simplified expressions                                            *)
(* ======================================================================== *)

Record simplified (X : expr_readings) : Prop := {
  (* [SE.simplified_apply_cont] makes the simplified expression of an
     [Apply_cont] and nothing around it. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml (simplified_apply_cont);
     its text: Simplified_expr.v. *)
  se_simplified_apply_cont :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (args : list SimplifyPort.decl.Simple.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
      if_returns
        (SimplifyPort.decl.Simplified_expr.simplified_apply_cont ac args id)
        (fun se => is_simplified_apply_cont X se ac args id)
}.

(* ======================================================================== *)
(* 5. Two functions of libraries                                            *)
(* ======================================================================== *)

Record library : Prop := {
  (* [Printexc.raise_with_backtrace] does not return. *)
  (* ASSUMED. The contract of contracts/Printexc.v of the Rocq text of
     Simplify; read: stdlib/printexc.ml (raise_with_backtrace). *)
  raise_again : SimplifyPort.contracts.Printexc.raise_with_backtrace_raises;
  (* [Misc.Stdlib.List.fold_left_map2]: it returns only on two lists of
     one length, and what holds of the start and is kept by each call,
     from the first elements on, holds of what is returned. [inv] is of
     the elements gone through (two prefixes), of the value reached and
     of the results so far. *)
  (* ASSUMED. Read: utils/misc.ml (fold_left_map2). *)
  fold_left_map2_inv :
    forall (Acc A B Res : Type) (f : Acc -> A -> B -> M (Acc * Res))
      (acc : Acc) (la : list A) (lb : list B)
      (inv : list A -> list B -> Acc -> list Res -> Prop),
      inv [] [] acc [] ->
      (forall (pa ra : list A) (pb rb : list B) (a : A) (b : B) (acc' : Acc)
         (rs : list Res),
         la = pa ++ a :: ra -> lb = pb ++ b :: rb ->
         Datatypes.length pa = Datatypes.length pb ->
         inv pa pb acc' rs ->
         if_returns (f acc' a b)
           (fun p => inv (pa ++ [a]) (pb ++ [b]) (fst p) (rs ++ [snd p]))) ->
      if_returns
        (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 f acc la lb)
        (fun p =>
           Datatypes.length la = Datatypes.length lb
           /\ inv la lb (fst p) (snd p))
}.
