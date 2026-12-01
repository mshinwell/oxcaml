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

(* THE PROOF OF THE STATEMENT OF SimplifyLetContDownSpec.v
   ([let_cont_down]): the way down of a [Let_cont] that is not
   recursive, the case of the induction over a term.

   THE ORDER. 1. Of the states: [Expr.descr] keeps the states of
   record; what a call asked after a state gives where it returned.
   2. Of the model: the application starts the handler with a list of
   outer places kept ([application_starts_all]); the exits of the
   [Let_cont] by another continuation, from the model's rule for a
   handler that is put at its one use ([let_cont_one_use_exits], from
   [let_cont_through_exits_shown]). 3. The case: one fuel spent;
   [Expr.descr]; the declared [simplify_let_cont] as its text; the
   first part of the walk ([to_body_same_run]); the hypothesis of the
   induction at the body; the second part ([to_handler_same_run]);
   the hypothesis at the handler; the third part
   ([to_end_same_run]); then [down_post] of what the [down_to_up] is
   called on, from the clause of [asks] and the two lemmas of the
   model.

   Section 2 is the text of the section 2 of the proof of the step in
   the form of 29 November (unit-u/let-cont-step-stop-1,
   SimplifyLetContStepStatesProofs.v, which is not in this tree), by
   its bytes.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaMapProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaApplyProofs FlambdaPrimitiveSpec FlambdaClosuresSpec
  FlambdaSubkindSpec FlambdaRangeSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaContextSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaMeetEnvProofs FlambdaJoinSpec FlambdaJoinProofs.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_cont_expr.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelJoinExitsSpec SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinHandlerNoJoinProofs SimplifyApplyContProofs.
From SimplifyPortAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyPortAgainstModel Require Import SimplifyLetContToBodyTraceSpec
  SimplifyLetContToBodyTraceProofs SimplifyLetContToHandlerTraceSpec
  SimplifyLetContToHandlerTraceProofs SimplifyLetContToEndTraceSpec
  SimplifyLetContToEndTraceProofs SimplifyLetContClausesSpec
  SimplifyLetContDownSpec.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

Local Abbreviation DAt := SimplifyPort.decl.Downwards_acc.t.
Local Abbreviation SEt := SimplifyPort.decl.Simplified_expr.t.
Local Abbreviation Kc := SimplifyPort.decl.Continuation.t.

(* ======================================================================== *)
(* 1. Of the states                                                         *)
(* ======================================================================== *)

(* [Expr.descr] keeps the states of record. *)
Lemma k_descr_let_cont (starts : run_start -> Prop) (term : Fd.Expr.t) :
  call_keeps (record_states starts) term (Fd.Expr.descr term).
Proof.
  keeps_by (mk_call _ _ (fun p => Fd.Expr.descr p)) term
    using (in_list calls_Flambda).
Qed.

(* What a call asked after a state gives, where it returned from a
   state with [ok] that comes after and holds the input. *)
Lemma later_ok_returned (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) (a : A) (s1 : ocaml_state) :
  later_ok St s0 x m Q -> ok St s -> stays St s0 s -> held St s x ->
  run m n s = Returned a s1 -> Q s a s1.
Proof.
  intros H Hok Hst Hx R. specialize (H n s Hok Hst Hx).
  unfold wp, SimplifyPort.Kit_laws.ends in H. rewrite R in H. exact H.
Qed.

(* What a state of record holds, a state that comes after it holds. *)
Lemma held_after (starts : run_start -> Prop) {A : Type} {C : dcoded A}
    (s s' : ocaml_state) (v : A) :
  ok (record_states starts) s -> held (record_states starts) s v ->
  stays (record_states starts) s s' -> held (record_states starts) s' v.
Proof.
  intros Hok H Hst.
  exact
    (held_later (record_states starts) s s' v H
       (reached_grows_of_stays list_of_record (simplify_start starts)
          (simplify_seed starts) s s' Hok Hst)).
Qed.

(* ======================================================================== *)
(* 2. Of the model                                                          *)
(* ======================================================================== *)

(* The property with a list kept gives the property. *)
Lemma within_all_gives (good : Typing_env.t -> static_env -> env -> Prop)
    (outers : list (Typing_env.t * env)) (tenv : Typing_env.t)
    (statics : static_env) (valuation : env) :
  within_all good outers tenv statics valuation ->
  good tenv statics valuation.
Proof.
  intro H.
  exact (proj1 (proj1 (within_all_parts good outers tenv statics valuation) H)).
Qed.

(* THE APPLICATION STARTS THE HANDLER, WITH A LIST OF OUTER PLACES
   KEPT ON BOTH SIDES: an environment made of a use, of which the
   parameters are not known to the environment of the use, where
   [use_good] gives [good] and the environment of the use knows the
   variables of the places. (The valuation of the handler agrees with
   that of the use on what the environment of the use knows: so it is
   one that was extended from it, and the places are kept.) *)
Lemma application_starts_all
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use target : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (args : list simple)
    (outers : list (Typing_env.t * env)) :
  (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
     use_good tenv statics valuation -> good tenv statics valuation) ->
  NoDup params ->
  Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false) params ->
  outers_known tenv_use outers ->
  hm_params_kinds metadata = map fst kinds ->
  hm_params_subkinds metadata = map snd kinds ->
  use_made good tenv_use params kinds args target ->
  application_starts (within_all good outers) (within_all good outers) params
    metadata tenv_use args target.
Proof.
  intros Hgood Hnodup Hfresh Hok Hmk Hmsk (Hkept & Hnames & Hterms & Hshown).
  intros statics vars valuation vs handler_vars Hstarts Heval Hkinds Hsub
    Hrange Hbind_vars.
  pose proof Hstarts as (Hbound & Hsat & Hagrees & Hg).
  assert (Hstarts0 : starts good tenv_use statics vars valuation).
  { split; [exact Hbound | split; [exact Hsat | split; [exact Hagrees | ]]].
    exact (within_all_gives good outers tenv_use statics valuation Hg). }
  destruct (bind_params_some params vs valuation) as [valuation' Hbind].
  { symmetry.
    exact (bind_params_length params vs vars handler_vars Hbind_vars). }
  destruct
    (Hshown metadata Hmk Hmsk statics vars valuation vs valuation' Hstarts0
       Heval Hkinds Hsub Hrange Hbind)
    as (valuation_use & Hagree & Hsat_u & Hgood_u).
  cbn [fst snd] in Hagree.
  assert
    (Hterm :
       forall x : variable,
         in_scope_in_terms target x ->
         In x params \/ in_scope_in_terms tenv_use x).
  { intros x Hx.
    change
      (Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) target
         (Var x)
       = true)
      in Hx.
    apply (proj1 (Hterms (Var x))) in Hx.
    destruct Hx as [(y & Hy & Heq) | Hx]; [left | right; exact Hx].
    injection Heq as ->. exact Hy. }
  exists valuation_use. split; [ | split; [exact Hsat_u | split]].
  - intros x Hx. destruct (in_dec Pos.eq_dec x params) as [Hin | Hout].
    + destruct
        (Forall2_in_left _ params vs x
           (bind_params_in params vs vars handler_vars Hnodup Hbind_vars) Hin)
        as (v & _ & Hv).
      exists v. exact Hv.
    + destruct (Hterm x Hx) as [Hin | Hx']; [contradiction (Hout Hin) | ].
      destruct (Hbound x Hx') as [v Hv]. exists v.
      rewrite (bind_params_out params vs vars handler_vars x Hout Hbind_vars).
      exact Hv.
  - intros x Hx.
    assert (Hk : knows tenv_use x \/ among x params = true).
    { destruct (Hterm x Hx) as [Hin | Hx'].
      - right. exact (proj2 (among_In x params) Hin).
      - left. exact (in_scope_in_terms_knows tenv_use x Hx'). }
    rewrite (Hagree x Hk).
    apply
      (bind_params_same params vs valuation vars valuation' handler_vars x
         Hbind Hbind_vars).
    destruct (Hterm x Hx) as [Hin | Hx'];
      [left; exact Hin | right; exact (Hagrees x Hx')].
  - apply
      (within_all_extended good good outers tenv_use target statics valuation
         valuation_use Hok);
      [ | exact Hg | exact (Hgood target statics valuation_use Hgood_u)].
    intros x Hx. rewrite (Hagree x (or_introl Hx)).
    apply (bind_params_out params vs valuation valuation' x); [ | exact Hbind].
    intro Hin. rewrite Forall_forall in Hfresh.
    rewrite (Hfresh x Hin) in Hx. discriminate Hx.
Qed.

(* THE EXITS OF THE [Let_cont] BY ANOTHER CONTINUATION, with a list
   of outer places kept: the model's rule for a handler that is put
   at its one use, at the property with the list kept. The body's
   exits by [k] are asked with the place of the [Let_cont] put in
   front of the list; the body's and the handler's by [k0] with the
   list. *)
Lemma let_cont_one_use_exits
    (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv_use target : Typing_env.t) (k k0 : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata metadata0 : handler_metadata) (handler body : expr)
    (args : list simple)
    (uses_body uses_handler : list (Typing_env.t * list simple))
    (outers : list (Typing_env.t * env)) :
  (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
     use_good tenv statics valuation -> good tenv statics valuation) ->
  NoDup params ->
  Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false) params ->
  typing_env_well_formed tenv = true ->
  outers_known tenv outers ->
  (forall x : variable,
     Typing_env.mem None tenv (Name_var x) = true ->
     Typing_env.mem None tenv_use (Name_var x) = true) ->
  hm_params_kinds metadata = map fst kinds ->
  hm_params_subkinds metadata = map snd kinds ->
  code_closed body = true ->
  (forall x : variable,
     var_free_in_handler x (Handler params metadata handler) ->
     in_scope_in_terms tenv x /\ in_scope_in_terms tenv_use x) ->
  exits_shown_all good tenv body k metadata [(tenv_use, args)] ->
  use_made good tenv_use params kinds args target ->
  exits_shown_all good tenv body k0 metadata0 uses_body ->
  exits_shown_all good target handler k0 metadata0 uses_handler ->
  exits_shown (within_all good outers) tenv
    (Let_cont_non_recursive k (Handler params metadata handler) body) k0
    metadata0 (uses_body ++ uses_handler).
Proof.
  intros Hgood Hnodup Hfresh Hwf Hok Hkm Hmk Hmsk Hclosed Hscope Hk Hmade Hb
    Hh.
  assert
    (Hkm_t :
       forall x : variable,
         Typing_env.mem None tenv (Name_var x) = true ->
         Typing_env.mem None target (Name_var x) = true).
  { intros x Hx. destruct Hmade as (_ & Hnames & _).
    apply (proj2 (Hnames (Name_var x))). right. exact (Hkm x Hx). }
  apply
    (let_cont_through_exits_shown (within_all good outers) tenv tenv_use target
       k k0 params metadata metadata0 handler body args uses_body uses_handler
       Hclosed Hscope).
  - exact
      (exits_shown_all_within good tenv body k metadata [(tenv_use, args)]
         outers Hwf Hok Hk).
  - exact
      (application_starts_all good tenv_use target params kinds metadata args
         outers Hgood Hnodup Hfresh
         (outers_known_more tenv tenv_use outers Hkm Hok) Hmk Hmsk Hmade).
  - exact (Hb outers Hok).
  - exact (Hh outers (outers_known_more tenv target outers Hkm_t Hok)).
Qed.

(* ======================================================================== *)
(* 3. The case                                                              *)
(* ======================================================================== *)

Theorem let_cont_down : let_cont_down_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St Hcf Hug Htext Hflow Hfold Hrc Hac.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  intros f IH w dacc expr dtu n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hislc] & Hreads & Hacc & Hfits & Huses & Hasks).
  destruct Hislc as (k_m & h_m & body_m & Eterm).
  rewrite Eterm in Hreads, Hasks.
  pose proof (Hrc s expr _
                (ex_intro _ k_m (ex_intro _ h_m (ex_intro _ body_m eq_refl)))
                Hreads)
    as Rc.
  destruct (Hac s dacc (dw_tenv w) (dw_metadata_of w) expr k_m h_m body_m
              Hasks)
    as [Hnouse Ac].
  held_split L.
  (* One fuel spent. *)
  destruct f as [ | f1].
  { cbn [SimplifyPort.Simplify_expr.simplify_expr] in H.
    exact (False_ind _ (run_out_inv _ _ _ _ H)). }
  cbn [SimplifyPort.Simplify_expr.simplify_expr] in H.
  (* [Expr.descr] answers a [Let_cont] that is not recursive. *)
  rstep L (k_descr_let_cont starts expr) in H as d s1 R1.
  destruct (later_ok_returned St s expr _ _ n s d s1 Rc Hok
              (stays_refl St L s) ltac:(assumption) R1)
    as (handler & occ & traps & cbl & Ed).
  subst d. rnorm H.
  assert (Hlc : held St s1 (lc_term handler occ traps cbl)).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Fd.expr_descr)
             (dcode_of Fd.Let_cont.t)
             (fun r => match r with Fd.Let_cont x1 => Some x1 | _ => None end)
             (Fd.Let_cont (lc_term handler occ traps cbl))
             (lc_term handler occ traps cbl) s1
             ltac:(in_values values_Flambda) ltac:(assumption)
             ltac:(assumption) eq_refl). }
  unfold papp1 in H. rret H.
  (* The declared [simplify_let_cont] as its text. *)
  pose proof (Htext f1 dacc handler occ traps cbl dtu n s1 out s'
                ltac:(assumption) ltac:(held_solve L) H)
    as Ht.
  clear H.
  (* THE FIRST PART OF THE WALK. *)
  pose (c := {| en_s := s; en_dacc := dacc; en_dtu := dtu |}).
  pose proof (later_ok_returned St s expr _ _ n s _ s1 Ac Hok
                (stays_refl St L s) ltac:(assumption) R1 handler occ traps
                cbl dtu n eq_refl)
    as Hq.
  cbv zeta in Hq. destruct Hq as [Hrec Htr].
  destruct (to_body_same_run starts c f1 handler occ traps cbl n s1 out s'
              Hrec ltac:(assumption) ltac:(assumption) ltac:(held_solve L)
              Ht)
    as (tr & En & Es1 & Elc & Hth & Hte & Hb).
  destruct (Htr tr En Es1 Elc Hth Hte) as (Hcr1 & Hcr2 & o & Hbo & Hab).
  destruct Hbo
    as (Bvar & Bk & Bnd & Bmk & Bmsk & Bcovb & Bcovh & Breads & Bclosed
        & Bscope & Bwf & Benv & Buses & Basks & Bmd & Bmdo).
  pose proof Hte as (Tok & Tst & Theld1 & Theld2).
  cbn [en_s c] in Tst.
  held_split L.
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (proj1 IH f1 (Below_one f1)) as IHd.
  assert
    (Hheld_b : held St (bt_t26 tr) (bt_dacc_body tr, th_body (bt_head tr)))
    by held_solve L.
  assert (Hheld_k : held St (bt_t26 tr) (th_cont (bt_head tr)))
    by held_solve L.
  unfold body_computation, trace_call in Hb.
  cbn [btc_dacc btc_body btc_cb] in Hb.
  destruct (IHd (body_world (dw_tenv w) o) (bt_dacc_body tr)
              (th_body (bt_head tr)) (trace_callback c f1 tr) n (bt_t26 tr)
              out s' Tok
              (conj Hheld_b
                 (conj Bcovb (conj Breads (conj Benv (conj Hfits
                    (conj Buses Basks))))))
              Hb)
    as (s0 & dacc0 & se0 & Hok0 & Hst0 & Hpost0 & Hcb0).
  pose proof Hpost0 as (Hheld0 & body'' & Hvb & Hexits_b & Hkept_b & Hdata_b).
  cbn [body_world dw_term dw_tenv dw_old dw_metadata_of] in Hexits_b,
    Hdata_b.
  (* THE SECOND PART OF THE WALK. *)
  unfold after_body_asks in Hab. cbv zeta in Hab. rewrite En in Hab.
  destruct (Hab s0 dacc0 se0 Hok0 Hst0 Hpost0) as (C1 & C2 & C3 & C4 & Hh).
  destruct (to_handler_same_run starts c f1 tr n dacc0 se0 s0 out s' Hth Hte
              Hcr1 Hcr2 Hflow Hfold C1 C2 C3 C4 Hok0 Hst0 Hheld0 Hcb0)
    as (ht & Hhf & Hht & Hhe & Hexn & Hhc).
  destruct (Hh ht Hhf Hht Hhe)
    as (tenv_use & args & target & metadata_h & Hdecl & Hfresh & Hmade
        & Hreadsh & Henvh & Hfitsh & Husesh & Hasksh & Hmdh & Hah).
  destruct Hhf as (_ & _ & _ & Fs0).
  destruct Hhe as (Hokh & Hsth & Hheldh & _ & _).
  rewrite Fs0 in Hsth.
  (* THE HYPOTHESIS OF THE INDUCTION AT THE HANDLER. *)
  unfold handler_computation, trace_handler_call in Hhc.
  cbn [htc_dacc htc_handler htc_cb htc_s] in Hhc.
  destruct (IHd (handler_world target o metadata_h) (ht_dacc_h ht)
              (th_hexpr (bt_head tr)) (trace_handler_callback c f1 tr ht) n
              (ht_u34 ht) out s' Hokh
              (conj Hheldh
                 (conj Bcovh (conj Hreadsh (conj Henvh (conj Hfitsh
                    (conj Husesh Hasksh))))))
              Hhc)
    as (s3 & dacc3 & se3 & Hok3 & Hst3 & Hpost3 & Hcb3).
  pose proof Hpost3
    as (Hheld3 & handler'' & Hvh & Hexits_h & Hkept_h & Hdata_h).
  cbn [handler_world dw_term dw_tenv dw_old dw_metadata_of] in Hexits_h,
    Hdata_h.
  (* THE THIRD PART OF THE WALK. *)
  unfold after_handler_asks in Hah. cbv zeta in Hah. rewrite En in Hah.
  destruct (Hah s3 dacc3 se3 Hok3 Hst3 Hpost3) as (D1 & D2 & He).
  destruct (to_end_same_run c f1 tr ht n dacc3 se3 s3 out s' D1 D2 Hcb3)
    as (et & Hef & Het & Hec).
  pose proof (He et Hef Het) as Hend.
  unfold end_asks in Hend. cbv zeta in Hend.
  destruct Hend as (Eok & Est & Eheld & Euses & Ekept & Edata).
  (* The states, in their order. *)
  assert (Hs_b : stays St s (bt_t26 tr)) by exact Tst.
  assert (Hs_0 : stays St s s0)
    by exact (stays_trans St L _ _ _ Hs_b Hst0).
  assert (Hs_h : stays St s (ht_u34 ht))
    by exact (stays_trans St L _ _ _ Hs_0 Hsth).
  assert (Hs_3 : stays St s s3)
    by exact (stays_trans St L _ _ _ Hs_h Hst3).
  assert (Hs_e : stays St s (hd_s (trace_end_handed et)))
    by exact (stays_trans St L _ _ _ Hs_3 Est).
  (* THE CALL OF THE [down_to_up] GIVEN. *)
  exists (hd_s (trace_end_handed et)), (hd_dacc (trace_end_handed et)),
    (hd_se (trace_end_handed et)).
  split; [exact Eok | split; [exact Hs_e | split; [ | exact Hec]]].
  (* What the body told of the continuation made: the one use. *)
  destruct (Hexits_b (th_cont (bt_head tr)) Hheld_k)
    as (new_k & Hu_k & He_k & Hkn_k).
  pose proof (Hdecl _ Hu_k) as Eus.
  rewrite app_nil_r in Eus. subst new_k.
  rewrite (Hcf (bt_t26 tr) s0 (th_cont (bt_head tr)) Hst0 Hheld_k), Bk, Bmd
    in He_k.
  (* What the use and the environment made of it give. *)
  pose proof Hkn_k as Hkn_k'.
  unfold uses_know in Hkn_k'.
  apply Forall_inv in Hkn_k'. cbn [fst] in Hkn_k'.
  destruct Hkn_k' as [Hkept_u Hscope_keep].
  pose proof Hkept_u as (_ & _ & _ & Hkm_use).
  pose proof Hmade as (Hkept_t & Hnames_t & Hterms_t & _).
  assert (Hkept_tt : typing_env_kept (dw_tenv w) target)
    by exact (typing_env_kept_trans (dw_tenv w) tenv_use target Hkept_u
                Hkept_t).
  assert
    (Hscope_tt :
       forall s0' : simple,
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           (dw_tenv w) s0'
         = true ->
         Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
           target s0'
         = true).
  { intros s0' Hs0'. apply (proj2 (Hterms_t s0')). right.
    exact (Hscope_keep s0' Hs0'). }
  split; [exact Eheld | ].
  exists (lo_term o handler'' body'').
  split; [ | split; [ | split]].
  - (* The variant. *)
    rewrite Eterm.
    apply (Alpha_trans _ _ _ Bvar). unfold lo_term.
    apply
      (Alpha_trans _
         (Let_cont_non_recursive (lo_k o)
            (Handler (lo_params o) (lo_metadata o) (lo_handler o)) body'')).
    + exact
        (Alpha_context
           (Let_cont_non_recursive_body (lo_k o)
              (Handler (lo_params o) (lo_metadata o) (lo_handler o)) Hole)
           (lo_body o) body'' Hvb).
    + exact
        (Alpha_context
           (Let_cont_non_recursive_handler (lo_k o) (lo_params o)
              (lo_metadata o) Hole body'')
           (lo_handler o) handler'' Hvh).
  - (* The uses and the exits, at a continuation held at the outer
       call. *)
    intros k Hk.
    assert (Hk_b : held St (bt_t26 tr) k)
      by exact (held_after starts s (bt_t26 tr) k Hok Hk Hs_b).
    assert (Hk_h : held St (ht_u34 ht) k)
      by exact (held_after starts s (ht_u34 ht) k Hok Hk Hs_h).
    destruct (Hexits_b k Hk_b) as (new_b & Hub & Heb & Hkb).
    destruct (Hexits_h k Hk_h) as (new_h & Huh & Heh & Hkh).
    rewrite (Hcf s s0 k Hs_0 Hk), (Bmdo k Hk) in Heb.
    rewrite (Hcf s s3 k Hs_3 Hk), (Hmdh k Hk) in Heh.
    exists (new_b ++ new_h). split; [ | split].
    + pose proof (Euses k _ _ Hk Hub Huh) as Hu.
      rewrite (app_nil_r new_b), (app_nil_r new_h) in Hu.
      rewrite (Hnouse k _ Hk (Huses k)), app_nil_r. exact Hu.
    + rewrite (Hcf s _ k Hs_e Hk).
      intros outers Hok_o.
      exact
        (let_cont_one_use_exits good (dw_tenv w) tenv_use target (lo_k o)
           (cont_of (Xs s) k) (lo_params o) (lo_kinds o) (lo_metadata o)
           (dw_metadata_of w k) handler'' body'' args new_b new_h outers Hug
           Bnd Hfresh Bwf Hok_o (fun x => Hkm_use (Name_var x)) Bmk Bmsk
           (Bclosed body'' Hvb)
           (fun x Hx =>
              conj (Bscope handler'' x Hvh Hx)
                (Hscope_keep (Var x) (Bscope handler'' x Hvh Hx)))
           He_k Hmade Heb Heh).
    + unfold uses_know in Hkb, Hkh |- *.
      apply Forall_app. split; [exact Hkb | ].
      revert Hkh. apply Forall_impl. intros u0 [Hu1 Hu2].
      split;
        [exact (typing_env_kept_trans (dw_tenv w) target (fst u0) Hkept_tt
                  Hu1)
        | intros s0' Hs0'; exact (Hu2 s0' (Hscope_tt s0' Hs0'))].
  - (* What is kept. *)
    exact Ekept.
  - (* The data. *)
    exact (Edata body'' handler'' Hvb Hvh Hdata_b Hdata_h).
Qed.
