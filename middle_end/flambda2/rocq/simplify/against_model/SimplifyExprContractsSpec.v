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


(* This file declares five groups of contracts for the theorems about the
   functions of Simplify on expressions, in addition to those of
   SimplifyContractsSpec.v: [texts], [cmaps], [apply_conts], [simplified]
   and [library]. The first four take the expression readings of
   SimplifyExprReadingsSpec.v; [library] takes no reading. The fields are
   unproved claims about the compiler, and a theorem assumes the groups that
   its proof uses. README.md explains the terms reading, contract, claim of
   text and Rocq text of Simplify.

   The Rocq text of Simplify calls declared functions on accumulators and
   environments. A field of [texts] says that such a function runs as its
   Rocq text ([runs_as_text]), through a reading such as [da_text] of a
   declared accumulator as the record of env/Downwards_acc.v; what the
   function does is then proved from the text. The texts follow, in
   simplify/: env/downwards_acc.ml 114, 120 and 135 to 140;
   env/continuation_uses_env.ml 65 to 109; env/continuation_uses.ml 27 and
   39 to 59; env/one_continuation_use.ml 20 to 27; env/downwards_env.ml 284
   and 542; simplify_simple.ml 57 to 65. OCaml paths are relative to
   middle_end/flambda2/, except stdlib/ and utils/ at the root of the tree;
   Rocq paths are relative to middle_end/flambda2/rocq/simplify/.

   A declared map of continuations has a reading as a find function,
   [cmap_find]. The fields of [cmaps] take for granted that two
   continuations that the compiler's map takes as one key are one value of
   the declared type: a continuation of the compiler is a number. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypeMeaningSpec FlambdaBindingTime.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_simple Simplify.contracts.Printexc.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env Simplify.env.Continuation_uses
  Simplify.env.One_continuation_use.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Coercion Continuation Continuation_use_kind Continuation_uses
  Continuation_uses_env Debuginfo Downwards_acc Downwards_env Flambda
  Flambda2_types Flambda_arity Flambda_kind Flow List Misc Name_mode
  One_continuation_use Or_bottom Simple Simplified_expr Simplify_simple
  Target_system.
From SimplifyAgainstModel Require Export SimplifyContractsSpec
  SimplifyExprReadingsSpec.
Import ListNotations.

(* At every fuel and from every state, the run of [m], with [read] applied
   to what it returns, ends as the run of [text] ends. This is the form of
   contracts/List.v of the Rocq text of Simplify, with a reading. *)
Definition runs_as_text {A C : Type} (m : M A) (read : A -> C) (text : M C)
    : Prop :=
  forall (n : nat) (s : ocaml_state),
    run (bind m (fun a => ret (read a))) n s = run text n s.

(* This gives the declared result of [simplify_simples] as the record of its
   text, with the same simples and types. *)
Definition simples_result_text
    (r : Simplify.decl.Simplify_simple.simplify_simples_result)
    : Simplify.Simplify_simple.simplify_simples_result :=
  {| Simplify.Simplify_simple.simples :=
       Simplify.decl.Simplify_simple.simples r;
     Simplify.Simplify_simple.simple_tys :=
       Simplify.decl.Simplify_simple.simple_tys r |}.

(* ======================================================================== *)
(* 1. The texts                                                             *)
(* ======================================================================== *)

Record texts (X : expr_readings) : Prop := {
  (* [DA.denv] runs as the projection of the text's record. Text:
     env/Downwards_acc.v 162 to 165; OCaml: simplify/env/downwards_acc.ml
     114. *)
  text_da_denv :
    forall dacc : Simplify.decl.Downwards_acc.t,
      runs_as_text (Simplify.decl.Downwards_acc.denv dacc) (fun d => d)
        (ret (Simplify.env.Downwards_acc.denv (da_text X dacc)));
  (* [DA.record_continuation_use] runs as its text. Text:
     env/Downwards_acc.v 281 to 291; OCaml: simplify/env/downwards_acc.ml
     135 to 140. *)
  text_da_record_continuation_use :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (k : Simplify.decl.Continuation.t)
      (kind : Simplify.decl.Continuation_use_kind.t)
      (denv : Simplify.decl.Downwards_env.t)
      (tys : list Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.Downwards_acc.record_continuation_use dacc k kind
           denv tys)
        (fun p => (da_text X (fst p), snd p))
        (Simplify.env.Downwards_acc.record_continuation_use
           (da_text X dacc) k kind denv tys);
  (* [DA.map_flow_acc] runs as its text. Text: env/Downwards_acc.v 204 to
     208; OCaml: simplify/env/downwards_acc.ml 120. *)
  text_da_map_flow_acc :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (f : Simplify.decl.Flow.Acc.t -> M Simplify.decl.Flow.Acc.t),
      runs_as_text (Simplify.decl.Downwards_acc.map_flow_acc dacc f)
        (da_text X)
        (Simplify.env.Downwards_acc.map_flow_acc (da_text X dacc) f);
  (* [DE.typing_env] runs as the projection of the text's record. Text:
     env/Downwards_env.v 186 to 200; OCaml: simplify/env/downwards_env.ml
     284. *)
  text_de_typing_env :
    forall denv : Simplify.decl.Downwards_env.t,
      runs_as_text (Simplify.decl.Downwards_env.typing_env denv)
        (fun te => te) (ret (denv_typing_env X denv));
  (* [DE.with_typing_env] runs as its text. Text: env/Downwards_env.v 1166
     to 1169; OCaml: simplify/env/downwards_env.ml 542. *)
  text_de_with_typing_env :
    forall (denv : Simplify.decl.Downwards_env.t)
      (te : Simplify.decl.Flambda2_types.Typing_env.t),
      runs_as_text (Simplify.decl.Downwards_env.with_typing_env denv te)
        (de_text X)
        (Simplify.env.Downwards_env.with_typing_env (de_text X denv) te);
  (* [CUE.record_continuation_use] runs as its text. Text:
     env/Continuation_uses_env.v 184 to 191; OCaml:
     simplify/env/continuation_uses_env.ml 106 to 109. *)
  text_cue_record_continuation_use :
    forall (cue : Simplify.decl.Continuation_uses_env.t)
      (k : Simplify.decl.Continuation.t)
      (kind : Simplify.decl.Continuation_use_kind.t)
      (denv : Simplify.decl.Downwards_env.t)
      (tys : list Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.Continuation_uses_env.record_continuation_use cue k
           kind denv tys)
        (fun p => (cue_text X (fst p), snd p))
        (Simplify.env.Continuation_uses_env.record_continuation_use
           (cue_text X cue) k kind denv tys);
  (* [Continuation_uses.create] runs as its text. Text:
     env/Continuation_uses.v 48 to 51; OCaml:
     simplify/env/continuation_uses.ml 27. *)
  text_cu_create :
    forall (k : Simplify.decl.Continuation.t)
      (arity : Simplify.decl.Flambda_arity.t_Unarized),
      runs_as_text (Simplify.decl.Continuation_uses.create k arity)
        (cu_text X) (Simplify.env.Continuation_uses.create k arity);
  (* [Continuation_uses.add_use] runs as its text. Text:
     env/Continuation_uses.v 77 to 112; OCaml:
     simplify/env/continuation_uses.ml 39 to 59. *)
  text_cu_add_use :
    forall (cu : Simplify.decl.Continuation_uses.t)
      (u : Simplify.decl.One_continuation_use.t),
      runs_as_text (Simplify.decl.Continuation_uses.add_use cu u)
        (cu_text X)
        (Simplify.env.Continuation_uses.add_use (cu_text X cu) u);
  (* [One_continuation_use.create] runs as its text. Text:
     env/One_continuation_use.v 46 to 50; OCaml:
     simplify/env/one_continuation_use.ml 27. *)
  text_ocu_create :
    forall (kind : Simplify.decl.Continuation_use_kind.t)
      (denv : Simplify.decl.Downwards_env.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (tys : list Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.One_continuation_use.create kind denv id tys)
        (ocu_text X)
        (Simplify.env.One_continuation_use.create kind denv id tys);
  (* [Simplify_simple.simplify_simples] runs as its text. Text:
     Simplify_simple.v 100 to 108; OCaml: simplify/simplify_simple.ml 57 to
     65. *)
  text_simplify_simples :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (simples : list Simplify.decl.Simple.t),
      runs_as_text
        (Simplify.decl.Simplify_simple.simplify_simples dacc simples)
        simples_result_text
        (Simplify.Simplify_simple.simplify_simples dacc simples)
}.

(* ======================================================================== *)
(* 2. The maps of continuations                                             *)
(* ======================================================================== *)

Record cmaps (X : expr_readings) : Prop := {
  (* Two continuations with the same reading [cont_of] are equal.
     Evidence: identifiers/int_ids.ml, where a continuation of the compiler
     is a number; the model's continuations are numbers too. *)
  cont_of_injective :
    forall k k' : Simplify.decl.Continuation.t,
      cont_of X k = cont_of X k' -> k = k';
  (* [find_opt] answers what [cmap_find] gives for the map at [k].
     Evidence: identifiers/continuation.ml 164 to 166;
     algorithms/patricia_tree.ml 2186 to 2189, 2244 to 2245, 1742 to 1745
     and 1260 to 1270. *)
  cmap_find_opt :
    forall (A : Type) (k : Simplify.decl.Continuation.t)
      (m : Simplify.decl.Continuation.Map.t A),
      runs_as_text (Simplify.decl.Continuation.Map.find_opt k m)
        (fun o => o) (ret (cmap_find X A m k));
  (* If every value that [f] returns on what [m] holds at [k] satisfies
     [P], so does what the map returned by [update] holds at [k].
     Evidence: algorithms/patricia_tree.ml 769 to 776 and 737 to 767. *)
  cmap_update_here :
    forall (A : Type) (k : Simplify.decl.Continuation.t)
      (f : option A -> M (option A))
      (m : Simplify.decl.Continuation.Map.t A) (P : option A -> Prop),
      if_returns (f (cmap_find X A m k)) P ->
      if_returns (Simplify.decl.Continuation.Map.update k f m)
        (fun m' => P (cmap_find X A m' k));
  (* If [update] at [k] returns a map, the map holds at every other
     continuation what [m] holds there. Evidence: as for
     [cmap_update_here]. *)
  cmap_update_elsewhere :
    forall (A : Type) (k : Simplify.decl.Continuation.t)
      (f : option A -> M (option A))
      (m : Simplify.decl.Continuation.Map.t A),
      if_returns (Simplify.decl.Continuation.Map.update k f m)
        (fun m' =>
           forall k' : Simplify.decl.Continuation.t,
             k' <> k -> cmap_find X A m' k' = cmap_find X A m k')
}.

(* ======================================================================== *)
(* 3. The [Apply_cont]s                                                     *)
(* ======================================================================== *)

Record apply_conts (X : expr_readings) : Prop := {
  (* The getters of the continuation and of the arguments of
     [Flambda.Apply_cont] answer those parts of [ac_parts]. Evidence:
     terms/apply_cont_expr.ml, the record and its projections. *)
  ac_get_continuation :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      runs_as_text (Simplify.decl.Flambda.Apply_cont.continuation ac)
        (fun k => k) (ret (fst (fst (ac_parts X ac))));
  ac_get_args :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      runs_as_text (Simplify.decl.Flambda.Apply_cont.args ac)
        (fun a => a) (ret (snd (fst (ac_parts X ac))));
  (* [with_debuginfo] keeps the parts that [ac_parts] gives. Evidence:
     terms/apply_cont_expr.ml ([with_debuginfo]). *)
  ac_with_debuginfo :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (dbg : Simplify.decl.Debuginfo.t),
      if_returns (Simplify.decl.Flambda.Apply_cont.with_debuginfo ac dbg)
        (fun ac' => ac_parts X ac' = ac_parts X ac)
}.

(* ======================================================================== *)
(* 4. The simplified expressions                                            *)
(* ======================================================================== *)

Record simplified (X : expr_readings) : Prop := {
  (* [SE.simplified_apply_cont] makes the simplified expression of an
     [Apply_cont] and nothing around it ([is_simplified_apply_cont]).
     Evidence: simplify/simplified_expr.ml; its text: Simplified_expr.v. *)
  se_simplified_apply_cont :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (args : list Simplify.decl.Simple.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t),
      if_returns
        (Simplify.decl.Simplified_expr.simplified_apply_cont ac args id)
        (fun se => is_simplified_apply_cont X se ac args id)
}.

(* ======================================================================== *)
(* 5. Two functions of libraries                                            *)
(* ======================================================================== *)

Record library : Prop := {
  (* [Printexc.raise_with_backtrace] does not return: the contract of
     contracts/Printexc.v of the Rocq text of Simplify. Evidence:
     stdlib/printexc.ml ([raise_with_backtrace]). *)
  raise_again : Simplify.contracts.Printexc.raise_with_backtrace_raises;
  (* If [Misc.Stdlib.List.fold_left_map2] returns, the lists have equal
     length. If [inv] holds at the start and each call of [f] that returns
     keeps it, [inv] holds of the two lists, the final accumulator and the
     results. [inv] takes two prefixes, an accumulator and the results so
     far. Evidence: utils/misc.ml. *)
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
        (Simplify.decl.Misc.Stdlib.List.fold_left_map2 f acc la lb)
        (fun p =>
           Datatypes.length la = Datatypes.length lb
           /\ inv la lb (fst p) (snd p))
}.
