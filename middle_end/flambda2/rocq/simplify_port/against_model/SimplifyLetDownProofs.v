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


(* The proofs of the statements of SimplifyLetDownSpec.v. Nothing here
   needs review but that each theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of claims
   and the premises of the statement are premises of the theorem, as
   the statement has them. This file follows no file of the compiler:
   it steps through the Rocq text of Simplify by the names of that
   text, and writes out no function of it.

   The way. At the fuel that is out, and at one step of fuel,
   [simplify_expr] at a [Let] answers nothing. With two steps or more
   it calls [Expr.descr], which answers a [Let] (the reading), and the
   declared [simplify_let] on [simplify_expr] at a fuel that is below
   (its text). [Let.pattern_match] gives an opening that is shown
   (the reading), which reads as a variant of the term. The three
   functions of the accumulator that the text calls keep its typing
   environment and its record of the uses (their texts), so the
   accumulator reads as before and the uses are those of before. An
   Invalid answer of [simplify_named]: the simplified expression is
   the terminator Invalid (the group [let_results]), no use is new,
   the accumulator is the one given ([kept] is reflexive), and the
   model says that a [Let] whose defining expression has
   [named_no_value] (from no start under the environment, a value of
   the kind on a run in range) shows its exits with no use
   ([no_value_goes_wrong] of SimplifyNamedBindsAsProofs.v, which is
   the model's [let_wrong]; [wrong_exits_shown]). A result: the
   premise gives ONE environment that the accumulator that goes to
   the body reads as, and the hypothesis on the fuels below is used
   at the body under it; the function that the body is given makes
   the simplified [Let], whose parts the group [let_results] gives;
   the model says that the exits of the body are those of the [Let]
   ([let_exits_shown]), and a variant of the body gives a variant of
   the [Let]. The accumulator that goes to the body keeps the one
   given (the premise [kept_by_let_calls], at the accumulator of the
   result), and the one that the function is called on keeps that
   one: [kept] is transitive. THE EXITS ARE SAID WITH EVERY LIST OF
   OUTER PLACES KEPT ([exits_shown_all]): the model's rules are used
   at the property with the list kept ([within_all]). The environment
   after the [Let] follows it at that property (the premise
   [let_starts_all]; at the list of no place, which every environment
   knows, that is [let_starts], which the data take); it keeps the
   environment before (a premise, [typing_env_kept]), so it knows the
   names that that one knows and so the list ([outers_known_more]).
   THE NEW USES ARE THOSE OF THE BODY: the environment of each keeps
   the environment of the body, with what may occur in terms (the
   hypothesis); the environment of the body keeps the one before in
   the same two ways (the premise); so each keeps the one before
   ([uses_know_before]: the four parts of [typing_env_kept] compose
   one by one).

   The two statements have one proof: the lemma [let_down_step_at] is
   the step at the [Let]s that a property admits, where what the [Let]
   asks is needed of those only. The first statement is the lemma at
   every [Let]. The second is the lemma at the [Let]s of a binary
   primitive: there, what [simplify_named] returns is given by its
   text (the group [named_text]) and by the theorem of
   SimplifyNamedBinaryBindsFullyProofs.v, of the accumulator that
   [DA.get_and_clear_lifted_constants] returned, which reads as the
   one given. THAT THEOREM IS TAKEN AT THE RELATION [kept_with_uses]:
   [kept], and the record of the uses is the same. The three calls
   that the theorem asks to keep its relation keep the record of the
   uses (their texts: the section 2), so the relation has the
   premises of the theorem where [kept] has them. Its conclusion
   gives what is kept ([named_binds_fully_gives_as]), that the uses
   are kept, [kept], and one environment that the accumulator of the
   result reads as; the two calls that follow keep the reading, and
   the premise on the body is used at that environment. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
Require SimplifyPort.Simplify_named SimplifyPort.env.Downwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_var Closure_info
  Continuation Debuginfo Downwards_acc Flambda Flambda_primitive Flow
  Lifted_constant_state Name_mode Named_rewrite_id Or_invalid
  Removed_operations Simple Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Simplify_named Simplify_named_result
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaAlphaSpec FlambdaContextSpec
  FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidProofs
  FlambdaPortIntArithInvalidTermProofs SimplifyTactics
  SimplifyApplyContProofs SimplifyBindingProofs FlambdaModelExitsSpec
  FlambdaModelExitsProofs SimplifyNamedBindsAsProofs
  SimplifyBindsFullyProofs SimplifyNamedBinaryBindsFullySpec
  SimplifyNamedBinaryBindsFullyProofs SimplifyLetDownSpec.
Import ListNotations.

(* ======================================================================== *)
(* 2. Functions of the accumulator keep parts of it                         *)
(* ======================================================================== *)

(* The environment and the record of the uses of [dacc'], as the text
   has them, are those of [dacc]. *)
Definition two_parts_kept (X : expr_readings) (dacc dacc' : DA.t) : Prop :=
  DAt.denv (da_text X dacc') = DAt.denv (da_text X dacc)
  /\ DAt.continuation_uses_env (da_text X dacc')
     = DAt.continuation_uses_env (da_text X dacc).

Lemma cleared_keeps (X : expr_readings) :
  let_texts X ->
  forall dacc : DA.t,
    if_returns
      (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants dacc)
      (fun cleared => two_parts_kept X dacc (fst cleared)).
Proof.
  intros HL dacc.
  apply
    (via_text _ _ _ _
       (fun p : DAt.t * SimplifyPort.decl.Lifted_constant_state.t =>
          DAt.denv (fst p) = DAt.denv (da_text X dacc)
          /\ DAt.continuation_uses_env (fst p)
             = DAt.continuation_uses_env (da_text X dacc))
       (text_da_get_and_clear_lifted_constants X HL dacc));
    [ | intros cleared H; exact H].
  unfold DAt.get_and_clear_lifted_constants, DAt.clear_lifted_constants.
  cbv zeta. m_pure. m_ret. split; reflexivity.
Qed.

Lemma lifted_added_keeps (X : expr_readings) :
  let_texts X ->
  forall (dacc : DA.t)
    (constants : SimplifyPort.decl.Lifted_constant_state.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator
         None dacc constants)
      (fun dacc' => two_parts_kept X dacc dacc').
Proof.
  intros HL dacc constants.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.denv t = DAt.denv (da_text X dacc)
          /\ DAt.continuation_uses_env t
             = DAt.continuation_uses_env (da_text X dacc))
       (text_da_add_to_lifted_constant_accumulator X HL None dacc
          constants));
    [ | intros dacc' H; exact H].
  unfold DAt.add_to_lifted_constant_accumulator. cbv zeta.
  m_any lifted. m_pure. m_ret. split; reflexivity.
Qed.

Lemma flow_mapped_keeps (X : expr_readings) :
  texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Flow.Acc.t -> M SimplifyPort.decl.Flow.Acc.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc f)
      (fun dacc' => two_parts_kept X dacc dacc').
Proof.
  intros HT dacc f.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.denv t = DAt.denv (da_text X dacc)
          /\ DAt.continuation_uses_env t
             = DAt.continuation_uses_env (da_text X dacc))
       (text_da_map_flow_acc X HT dacc f));
    [ | intros dacc' H; exact H].
  unfold DAt.map_flow_acc. m_any flow. m_ret. split; reflexivity.
Qed.

(* An accumulator with the two parts of one that reads, reads the
   same. *)
Lemma kept_reads (R : readings) (X : expr_readings) :
  texts X ->
  forall (dacc dacc' : DA.t) (tenv : Typing_env.t),
    two_parts_kept X dacc dacc' ->
    accumulator_reads R dacc tenv -> accumulator_reads R dacc' tenv.
Proof.
  intros HT dacc dacc' tenv [Hdenv _] Hacc.
  unfold accumulator_reads. apply if_returns_from_state. intros s.
  apply (text_env_accumulator R X HT dacc' tenv).
  unfold accumulator_typing_env. rewrite Hdenv.
  exact (accumulator_text_env R X HT dacc tenv s Hacc).
Qed.

(* And its uses are those of the other, under a reading of the uses
   that reads the record of the uses and nothing else. *)
Lemma kept_uses (X : expr_readings)
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop) :
  (forall dacc dacc' : DA.t,
     cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
  forall dacc dacc' : DA.t,
    two_parts_kept X dacc dacc' -> uses_kept uses_of dacc dacc'.
Proof.
  intros Hcue dacc dacc' [_ Huses]. apply Hcue. unfold cue_of.
  rewrite Huses. reflexivity.
Qed.

(* THREE CALLS OF THE TEXT OF [simplify_named] KEEP THE RECORD OF THE
   USES: [DA.add_variable], [DA.map_denv] with every function, and
   [DA.merge_debuginfo_rewrite] (their texts). *)
Lemma add_variable_keeps_uses (X : expr_readings) :
  binding_texts X ->
  forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t),
    if_returns (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
      (fun dacc' => cue_of X dacc' = cue_of X dacc).
Proof.
  intros HBT dacc x ty.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.continuation_uses_env t
          = DAt.continuation_uses_env (da_text X dacc))
       (text_da_add_variable X HBT dacc x ty)).
  2: { intros dacc' Huses. unfold cue_of. rewrite Huses. reflexivity. }
  unfold DAt.add_variable. m_any denv'. unfold DAt.with_denv. m_ret.
  reflexivity.
Qed.

Lemma map_denv_keeps_uses (X : expr_readings) :
  primitive_texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Downwards_env.t ->
         M SimplifyPort.decl.Downwards_env.t),
    if_returns (SimplifyPort.decl.Downwards_acc.map_denv dacc f)
      (fun dacc' => cue_of X dacc' = cue_of X dacc).
Proof.
  intros HP dacc f.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.continuation_uses_env t
          = DAt.continuation_uses_env (da_text X dacc))
       (text_da_map_denv X HP dacc f)).
  2: { intros dacc' Huses. unfold cue_of. rewrite Huses. reflexivity. }
  unfold DAt.map_denv. m_any denv'. m_ret. reflexivity.
Qed.

Lemma merge_debuginfo_keeps_uses (X : expr_readings) :
  primitive_texts X ->
  forall (dacc : DA.t) (bound_to : Simple.t) (dbg : Debuginfo.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.merge_debuginfo_rewrite dacc bound_to
         dbg)
      (fun dacc' => cue_of X dacc' = cue_of X dacc).
Proof.
  intros HP dacc bound_to dbg.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          DAt.continuation_uses_env t
          = DAt.continuation_uses_env (da_text X dacc))
       (text_da_merge_debuginfo_rewrite X HP dacc bound_to dbg)).
  2: { intros dacc' Huses. unfold cue_of. rewrite Huses. reflexivity. }
  unfold DAt.merge_debuginfo_rewrite. m_any dbg'. m_any rewrites. m_ret.
  reflexivity.
Qed.

(* [kept], AND THE RECORD OF THE USES IS THE SAME: the relation at
   which the theorem about [simplify_named] is taken. It has the
   premises of that theorem where [kept] has them. *)
Definition kept_with_uses (X : expr_readings) (kept : DA.t -> DA.t -> Prop)
    (dacc dacc' : DA.t) : Prop :=
  cue_of X dacc' = cue_of X dacc /\ kept dacc dacc'.

Lemma kept_with_uses_trans (X : expr_readings)
    (kept : DA.t -> DA.t -> Prop) :
  kept_trans kept ->
  forall d1 d2 d3 : DA.t,
    kept_with_uses X kept d1 d2 -> kept_with_uses X kept d2 d3 ->
    kept_with_uses X kept d1 d3.
Proof.
  intros Htrans d1 d2 d3 [E1 K1] [E2 K2].
  split; [rewrite E2; exact E1 | exact (Htrans d1 d2 d3 K1 K2)].
Qed.

Lemma kept_with_uses_add (X : expr_readings) (kept : DA.t -> DA.t -> Prop) :
  binding_texts X -> kept_by_add_variable kept ->
  kept_by_add_variable (kept_with_uses X kept).
Proof.
  intros HBT Hadd dacc x ty.
  exact
    (if_returns_both _ _ _ (add_variable_keeps_uses X HBT dacc x ty)
       (Hadd dacc x ty)).
Qed.

Lemma kept_with_uses_map (X : expr_readings) (kept : DA.t -> DA.t -> Prop) :
  primitive_texts X -> kept_by_map_denv X kept ->
  kept_by_map_denv X (kept_with_uses X kept).
Proof.
  intros HP Hmap dacc f Hf.
  exact
    (if_returns_both _ _ _ (map_denv_keeps_uses X HP dacc f)
       (Hmap dacc f Hf)).
Qed.

Lemma kept_with_uses_merge (X : expr_readings)
    (kept : DA.t -> DA.t -> Prop) :
  primitive_texts X -> kept_by_merge_debuginfo kept ->
  kept_by_merge_debuginfo (kept_with_uses X kept).
Proof.
  intros HP Hmerge dacc bound_to dbg.
  exact
    (if_returns_both _ _ _ (merge_debuginfo_keeps_uses X HP dacc bound_to dbg)
       (Hmerge dacc bound_to dbg)).
Qed.

(* ======================================================================== *)
(* 3. A [Let] whose defining expression has no value                        *)
(* ======================================================================== *)

(* A property with a list of outer places kept has no more starts
   than the property: so what has no value from a start of the one
   has none from a start of the other. *)
Lemma no_value_at_a_list (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (kind : flambda_kind) (d : named) :
  named_no_value good tenv kind d ->
  named_no_value (within_all good outers) tenv kind d.
Proof.
  intros Hnone statics hp hp' rc rc' vars valuation v Hstart.
  apply (Hnone statics hp hp' rc rc' vars valuation v).
  apply
    (starts_weaker (within_all good outers) good tenv statics vars valuation);
    [ | exact Hstart].
  intros Hwithin.
  exact
    (proj1 (proj1 (within_all_parts good outers tenv statics valuation)
              Hwithin)).
Qed.

Lemma no_value_exits (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (b : expr) (k : continuation) (metadata : handler_metadata) :
  named_no_value good tenv kind d ->
  exits_shown_all good tenv (Let x kind d b) k metadata [].
Proof.
  intros Hnone outers Hknown. apply wrong_exits_shown.
  apply no_value_goes_wrong.
  exact (no_value_at_a_list good outers tenv kind d Hnone).
Qed.

(* What an environment keeps of one that keeps another, it keeps of
   that other. *)
Lemma kept_of_kept (tenv1 tenv2 tenv3 : Typing_env.t) :
  typing_env_kept tenv1 tenv2 -> typing_env_kept tenv2 tenv3 ->
  typing_env_kept tenv1 tenv3.
Proof.
  intros (_ & Hty1 & Hkind1 & Hmem1) (Hfits3 & Hty2 & Hkind2 & Hmem2).
  split; [exact Hfits3 | ].
  split; [intros ty H; exact (Hty2 ty (Hty1 ty H)) | ].
  split; [intros s k H; exact (Hkind2 s k (Hkind1 s k H)) | ].
  intros n H. exact (Hmem2 n (Hmem1 n H)).
Qed.

(* The uses whose environments keep an environment keep one that it
   keeps, with what may occur in terms. *)
Lemma uses_know_before (tenv tenv' : Typing_env.t)
    (uses : list (Typing_env.t * list simple)) :
  typing_env_kept tenv tenv' -> terms_kept tenv tenv' ->
  uses_know tenv' uses -> uses_know tenv uses.
Proof.
  intros Hkept Hterms. unfold uses_know. apply Forall_impl.
  intros use [Hk Ht].
  split; [exact (kept_of_kept tenv tenv' (fst use) Hkept Hk) | ].
  intros s Hs. exact (Ht s (Hterms s Hs)).
Qed.

(* ======================================================================== *)
(* 4. The theorem                                                           *)
(* ======================================================================== *)

(* The step at the [Let]s that [which] admits: what the [Let] asks is
   needed of them only, and where the accumulator reads. *)
Lemma let_down_step_at :
  forall (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered which : expr -> Prop)
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : SimplifyPort.decl.Flambda.Let.t ->
             SimplifyPort.decl.Bound_pattern.t ->
             SimplifyPort.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (SimplifyPort.decl.Continuation.t -> handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (data : expr -> inner_data),
    texts X -> let_texts X -> let_results X ->
    let_reading var_of reads shown ->
    (forall dacc dacc' : DA.t,
       cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
    kept_refl kept -> kept_trans kept -> kept_by_let_calls kept ->
    (forall (dacc : DA.t) (tenv : Typing_env.t)
       (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
       (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
       (kind : flambda_kind) (d : named) (b : expr),
       which (Let x kind d b) ->
       accumulator_reads R dacc tenv ->
       asks dacc tenv metadata_of term (Let x kind d b) ->
       let_asks R var_of rd good covered uses_of kept reads shown asks dacc
         tenv metadata_of term x kind d b) ->
    (forall (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
       (d : named) (b : expr) (se : SE.t),
       let_described R X var_of rd good (data b) tenv x kind d b se ->
       data (Let x kind d b) tenv se) ->
    forall f : fuel,
      (forall f' : fuel,
         below f' f ->
         down R X good covered uses_of kept reads asks data
           (SimplifyPort.Simplify_expr.simplify_expr f')) ->
      down R X good (fun e_m => covered e_m /\ is_let e_m /\ which e_m)
        uses_of kept reads asks data
        (SimplifyPort.Simplify_expr.simplify_expr f).
Proof.
  intros R X var_of rd good covered which uses_of kept reads shown asks data
    HT HL HR Hreading Hcue Hrefl Htrans Hcalls Hasks Hdata f IH.
  intros Q dacc expr e_m tenv old metadata_of down_to_up
    [Hcov [[x [kind [d [b ->]]]] Hwhich]] Hreads Hacc Hfits Huses Hask Hk.
  pose proof (Hasks dacc tenv metadata_of expr x kind d b Hwhich Hacc Hask)
    as Hlet.
  unfold let_asks in Hlet.
  destruct f as [ | f1]; [intros n s; exact I | ].
  cbn [SimplifyPort.Simplify_expr.simplify_expr].
  (* [Expr.descr] answers a [Let]. *)
  m_with
    (if_returns_both _ _ _
       (let_descr var_of reads shown Hreading expr x kind d b Hreads) Hlet)
    as descr Hdescr.
  destruct Hdescr as [[le [-> Hshown]] Hopen]. cbv beta iota.
  destruct f1 as [ | f2]; [intros n s; exact I | ].
  cbn [SimplifyPort.Simplify_expr.simplify_let].
  unfold papp1. m_pure. m_pure.
  (* The declared [simplify_let], by its text; the opening. *)
  apply
    (via_text _ _ _ _ Q (text_simplify_let X HL _ _ dacc le down_to_up));
    [ | intros a H; exact H].
  unfold SL.simplify_let.
  apply (let_opens var_of reads shown Hreading). intros pattern body Hsh.
  destruct (Hshown pattern body Hsh)
    as (xb & x' & b' & -> & Hxb & Hb' & Halpha).
  destruct
    (Hopen le _ body xb x' b' eq_refl Hsh eq_refl Hxb Hb' Halpha)
    as (Hcovb & Hrun).
  unfold SL.simplify_let0. cbv zeta.
  (* The lifted constants are set aside. *)
  m_with
    (if_returns_both _ _ _
       (if_returns_both _ _ _ (cleared_keeps X HL dacc) (Hcalls dacc)) Hrun)
    as cleared Hcleared.
  destruct cleared as [dacc0 prior].
  destruct Hcleared as [[Hkept0 Hcalls0] Hrun0].
  cbn [fst snd] in Hkept0, Hcalls0, Hrun0. cbv beta iota.
  m_with Hrun0 as named Hnamed. cbv beta in Hnamed.
  (* [simplify_named]: the premise. *)
  eapply if_returns_bind; [apply Hnamed | intros answer Hanswer].
  cbv beta in Hanswer.
  destruct Hanswer as [Hbinds Hafter].
  destruct answer as [[outcome removed] | rewrite];
    [ | exfalso; exact Hbinds].
  destruct outcome as [named_result | ]; cbv beta iota.
  - (* A result. *)
    cbn [named_binds_as] in Hbinds.
    unfold after_named in Hafter. cbn [fst snd] in Hafter.
    m_with Hafter as dacc1 Hdacc1.
    destruct Hdacc1 as (Hkept1 & Hk1 & Hadded).
    m_assoc. m_any denv1. m_any closure_info. m_any lifted.
    m_with
      (if_returns_both _ _ _
         (if_returns_both _ _ _ (lifted_added_keeps X HL dacc1 prior) Hadded)
         (Hcalls0 dacc1 Hk1))
      as dacc2 Hdacc2.
    destruct Hdacc2 as [[Hkept2 Hflow] Hcalls2]. cbv beta in Hflow, Hcalls2.
    m_any rewrite_id.
    eapply if_returns_bind;
      [apply if_returns_both;
       [apply if_returns_both;
        [apply (flow_mapped_keeps X HT dacc2) | apply Hflow]
       | apply Hcalls2]
      | intros dacc3 Hdacc3].
    destruct Hdacc3 as [[Hkept3 Hbody] Hk3]. cbv beta in Hbody, Hk3.
    m_assoc. m_any denv3. m_any at_unit_toplevel.
    destruct Hbody as (tenv' & Hacc3 & Henv' & Hterms' & Hall & Hasks').
    pose proof (proj1 Henv') as Hfits'.
    pose proof (proj2 (proj2 (proj2 Henv'))) as Hknows.
    (* The body, at a fuel below. *)
    apply
      (IH f2 (Below_more _ _ (Below_one _)) Q dacc3 body b' tenv' old
         metadata_of _ Hcovb Hb' Hacc3 Hfits').
    + intros k.
      apply (kept_uses X uses_of Hcue dacc2 dacc3 Hkept3).
      apply (kept_uses X uses_of Hcue dacc1 dacc2 Hkept2).
      apply Hkept1.
      apply (kept_uses X uses_of Hcue dacc dacc0 Hkept0).
      exact (Huses k).
    + exact Hasks'.
    + (* The function that the body is given makes the [Let]. *)
      intros dacc' se e_m' Hvariant Hexits Hkept' Hinner.
      m_with Hbinds as bindings Hbindings. cbv beta in Hbindings.
      destruct Hbindings as (sn & d' & -> & Hrd & Hruns).
      eapply if_returns_bind;
        [apply (simplified_let_parts X HR) | intros se' Hse'].
      cbv beta in Hse'.
      destruct (se_parts X se) as [[[rest terminator] removed_body] is_cold]
        eqn:Hparts.
      apply (Hk dacc' se' (Let x' kind d e_m')).
      * apply (FlambdaAlphaSpec.Alpha_trans _ _ _ Halpha).
        exact
          (FlambdaAlphaSpec.Alpha_context
             (FlambdaContextSpec.Let_body x' kind d FlambdaContextSpec.Hole)
             b' e_m' Hvariant).
      * intros k. destruct (Hexits k) as (new & Hnew & Hshownk & Hknowk).
        exists new. split; [exact Hnew | split].
        -- intros outers Hknown.
           apply
             (let_exits_shown (within_all good outers) tenv tenv' x' kind d
                e_m' _ _ new (Hall outers Hknown)).
           apply Hshownk.
           apply (outers_known_more tenv tenv' outers); [ | exact Hknown].
           intros y. exact (Hknows (Name_var y)).
        -- exact (uses_know_before tenv tenv' new Henv' Hterms' Hknowk).
      * exact (Htrans dacc dacc3 dacc' Hk3 Hkept').
      * apply Hdata. right.
        eexists.
        exists rest, terminator, removed_body, is_cold, se, xb, sn,
          (Some named), d', tenv'.
        split; [exact Hse' | ].
        split; [exact Hparts | ].
        split; [reflexivity | ].
        exact
          (conj Hxb
             (conj Hrd
                (conj Hruns
                   (conj (Hall [] (outers_known_nil tenv)) Hinner)))).
  - (* An Invalid answer: the terminator Invalid, on the accumulator
       given. *)
    cbn [named_binds_as] in Hbinds.
    eapply if_returns_bind;
      [apply (se_simplified_invalid X HR) | intros se1 Hse1].
    m_with (se_notify_removed X HR removed se1) as se2 Hse2.
    cbv beta in Hse1, Hse2.
    destruct Hse1 as (inv & removed1 & is_cold & Hparts1).
    rewrite Hparts1 in Hse2. destruct Hse2 as [removed2 Hparts2].
    apply (Hk dacc se2 (Let x' kind d b') Halpha).
    + intros k. exists []. split; [exact (Huses k) | split].
      * apply no_value_exits. exact Hbinds.
      * exact (Forall_nil _).
    + exact (Hrefl dacc).
    + apply Hdata. left. split; [ | exact Hbinds].
      exists inv, removed2, is_cold. exact Hparts2.
Qed.

Theorem let_down_step : let_down_step_statement.
Proof.
  intros R X var_of rd good covered uses_of kept reads shown asks data HT HL
    HR Hreading Hcue Hrefl Htrans Hcalls Hasks Hdata f IH.
  intros Q dacc expr e_m tenv old metadata_of down_to_up [Hcov Hlet].
  apply
    (let_down_step_at R X var_of rd good covered (fun _ => True) uses_of kept
       reads shown asks data HT HL HR Hreading Hcue Hrefl Htrans Hcalls
       (fun dacc0 tenv0 metadata_of0 term x kind d b _ _ =>
          Hasks dacc0 tenv0 metadata_of0 term x kind d b)
       Hdata f IH Q dacc expr e_m tenv old metadata_of down_to_up).
  exact (conj Hcov (conj Hlet I)).
Qed.

(* ======================================================================== *)
(* 5. The [Let] of a binary primitive                                       *)
(* ======================================================================== *)

Theorem let_binary_down_step : let_binary_down_step_statement.
Proof.
  intros R Q X U name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum HT Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hlib Hnt
    Hnr Hnames HL HR Hntx good covered uses_of kept reads shown asks data
    Hreading Hcue Hrefl Htrans Hcalls Hadd Hmap Hmerge Hasks Hdata f IH.
  intros Q0 dacc expr e_m tenv old metadata_of down_to_up [Hcov Hbinary].
  apply
    (let_down_step_at R X var_of (result_term_reads R) good covered
       is_let_binary uses_of kept reads shown asks data HT HL HR Hreading
       Hcue Hrefl Htrans Hcalls);
    [ | exact Hdata | exact IH | ].
  - (* What the [Let] asks, from what the [Let] of a binary primitive
       asks and the theorem of [simplify_named]. *)
    clear Q0 dacc expr e_m tenv old metadata_of down_to_up Hcov Hbinary.
    intros dacc tenv metadata_of term x kind d b
      (x0 & prim_m & o1_m & o2_m & b0 & Heq) Hacc Hask.
    injection Heq as _ Hkind Hterm _. subst kind d.
    pose proof (Hasks dacc tenv metadata_of term x prim_m o1_m o2_m b Hask)
      as Hlet.
    unfold let_binary_asks in Hlet. cbv zeta in Hlet. unfold let_asks.
    m_weaken Hlet as descr Hdescr. cbv beta in Hdescr.
    intros le pattern body xb x' b' Hle Hshown Hpattern Hxb Hb' Halpha.
    destruct (Hdescr le pattern body xb x' b' Hle Hshown Hpattern Hxb Hb'
                Halpha)
      as [Hcovb Hrun].
    split; [exact Hcovb | ].
    m_weaken (if_returns_both _ _ _ (cleared_keeps X HL dacc) Hrun)
      as cleared Hcleared.
    destruct Hcleared as [Hkept Hdefining]. cbv beta in Hdefining.
    m_weaken Hdefining as named Hnamed. cbv beta in Hnamed.
    destruct Hnamed as [Hprim Hafter].
    destruct Hprim
      as (prim & o1 & o2 & dbg & -> & Hreads & Ho1 & Ho2 & Hmem1 & Hmem2
          & Htwf & Hbinds & Hprem).
    intros simplify_function_body.
    m_weaken
      (if_returns_both _ _ _
         (via_text _ _ _ _ _
            (text_simplify_named Hntx (fst cleared) pattern _
               simplify_function_body)
            (named_binary_binds_fully R Q X U name_of var_of kind_of
               subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum HT Hb Hd He
               Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hlib Hnt Hnr Hnames
               (kept_with_uses X kept) good good (fst cleared) pattern prim
               o1 o2 dbg simplify_function_body xb tenv o1_m o2_m x'
               (kept_with_uses_trans X kept Htrans)
               (kept_with_uses_add X kept Hb Hadd)
               (kept_with_uses_map X kept Hpt Hmap)
               (kept_with_uses_merge X kept Hpt Hmerge)
               (kept_reads R X HT dacc (fst cleared) tenv Hkept Hacc) Ho1
               Ho2 Hmem1 Hmem2 Htwf Hbinds Hxb Hprem)
            (fun answer H => H))
         (Hafter simplify_function_body))
      as answer Hanswer.
    destruct Hanswer as [Hanswer Hresult]. cbv beta in Hanswer.
    unfold named_binary_fully_answer in Hanswer. rewrite Hreads in Hanswer.
    split.
    + (* What is kept. *)
      exact
        (named_binds_fully_gives_as (result_term_reads R) U
           (kept_with_uses X kept) R good good x'
           (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
           tenv (binary_term prim_m o1_m o2_m) pattern
           (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           (fst cleared) answer Hanswer).
    + (* The accumulator of a result, and the one that goes to the
         body. *)
      destruct answer as [[outcome removed] | rewrite]; [ | exact I].
      destruct outcome as [named_result | ]; [ | exact I].
      cbn [named_binds_fully] in Hanswer. destruct Hanswer as [_ Hdacc].
      unfold after_named. unfold body_asks_after in Hresult.
      m_weaken (if_returns_both _ _ _ Hdacc Hresult) as dacc1 Hdacc1.
      destruct Hdacc1
        as [[[Hcue1 Hk1] (tenv1 & Hacc1 & Henv1 & Hterms1 & Hall1)] Hres1].
      split; [apply Hcue; symmetry; exact Hcue1 | ].
      split; [exact Hk1 | ].
      m_weaken
        (if_returns_both _ _ _
           (lifted_added_keeps X HL dacc1 (snd cleared)) Hres1)
        as dacc2 Hdacc2.
      destruct Hdacc2 as [Hkept2 Hres2]. cbv beta in Hres2.
      intros flow.
      m_weaken
        (if_returns_both _ _ _ (flow_mapped_keeps X HT dacc2 flow)
           (Hres2 flow))
        as dacc3 Hdacc3.
      destruct Hdacc3 as [Hkept3 Hres3].
      assert (Hacc3 : accumulator_reads R dacc3 tenv1).
      { apply (kept_reads R X HT dacc2 dacc3 tenv1 Hkept3).
        exact (kept_reads R X HT dacc1 dacc2 tenv1 Hkept2 Hacc1). }
      exists tenv1.
      exact
        (conj Hacc3
           (conj Henv1
              (conj Hterms1
                 (conj Hall1 (Hres3 tenv1 Hacc3 Henv1 Hterms1 Hall1))))).
  - split; [exact Hcov | split; [ | exact Hbinary]].
    destruct Hbinary as (x & prim_m & o1_m & o2_m & b & ->).
    exists x,
      (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m),
      (binary_term prim_m o1_m o2_m), b.
    reflexivity.
Qed.
