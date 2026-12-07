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

(* CR mshinwell: the definition [rec_loop_calls] says calls of the body
   of [simplify_recursive_handlers] of Simplify_let_cont_expr.v (which
   begins at its line 2167; a turn goes through
   [simplify_single_recursive_handler], line 2089, and the end through
   [after_downwards_traversal_of_body_and_handlers], line 1809) in the
   order of that text, by the stations of
   SimplifyLetContRecursiveCallsSpec.v: it is the last part of the
   statement of that file, at the values of a record.
   Simplify_let_cont_expr.v follows
   middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
   1e6776fc47b1065bac6f7441cda8d138509731a2; there the three functions
   begin at lines 1522, 1464 and 1249), a file under the compiler's
   licence (LGPL-2.1 with the special exception on linking, the file
   LICENSE at the root of this repository). The head above is the MIT
   head of this folder. Which notice should this file carry: the donor's
   head, this one, or both with separately scoped notices? *)

(* THE PROOF OF THE STATEMENT OF SimplifyLetContRecursiveDownSpec.v
   ([let_cont_rec_down]): the way down of a recursive [Let_cont], the
   case of the induction over a term.

   THE ORDER. 1. Of the lists: the first turn of a continuation; a
   handler of the group after the turns; a handler of a group of
   distinct continuations; the variant of a group, handler by
   handler. 2. THE LOOP ([rec_loop_down]), BY RECURSION ON THE
   LOOP'S FUEL: from a call of the loop that returned [out] at [s'],
   with what the clause asks there ([rec_loop_asks]) and what is known
   of the turns made so far ([turn_known]), [out] and [s'] are what a
   run of the [down_to_up] given returns, at the same fuel of the run,
   with what the clause asks at the end ([rec_end_asks]) and the same of
   every turn; the lemma does not say that the loop called the
   [down_to_up], nor how often. At a turn: the calls of the text
   ([rec_loop_calls]: what the theorem of
   SimplifyLetContRecursiveCallsSpec.v says of the loop), the
   hypothesis of the induction at the handler, and the next call one
   unit of fuel lower. 3. The uses after the turns, for a
   continuation held at the outer call. 4. The case: one fuel spent;
   [Expr.descr]; the declared [simplify_let_cont] as its text; the
   calls to the body ([simplify_let_cont_recursive_calls]); the
   hypothesis of the induction at the body; the loop; then
   [down_post] of what the [down_to_up] is called on: the variant by
   section 1, the exits by the model's rule
   ([let_cont_rec_exits_shown], at the property with a list of outer
   places kept).

   The proofs name functions of the Rocq text of Simplify and write
   out none of them. ONE DEFINITION ([rec_loop_calls]) says calls of
   that text in their order, by the stations: the CR above is for
   it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaInlineProofs FlambdaPrimitiveSpec FlambdaClosuresSpec
  FlambdaSubkindSpec FlambdaRangeSpec FlambdaAlphaSpec FlambdaNominalSpec
  FlambdaBindersSpec FlambdaContextSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaTypingEnvRefinementProofs FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaMeetEnvProofs FlambdaJoinSpec FlambdaJoinProofs.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_cont_expr.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Num_occurrences Or_unknown Simplified_expr Simplify_common
  Simplify_let_cont_expr.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelJoinExitsSpec SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUseEnvProofs
  SimplifyJoinHandlerNoJoinProofs SimplifyApplyContProofs.
From SimplifyAgainstModel Require Import SimplifyExprStateLawsSpec
  SimplifyJoinUseEnvSpec SimplifyExprInductionSpec.
From SimplifyAgainstModel Require Import SimplifyLetContToBodyTraceProofs
  SimplifyLetContToHandlerTraceProofs.
From SimplifyAgainstModel Require Import SimplifyLetContDownSpec
  SimplifyLetContDownProofs SimplifyLetContRecursiveCallsSpec
  SimplifyLetContRecursiveCallsProofs SimplifyLetContRecursiveClausesSpec
  SimplifyLetContRecursiveDownSpec.
From SimplifyAgainstModel Require Import SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs.
Import ListNotations.

Local Abbreviation DAt := Simplify.decl.Downwards_acc.t.
Local Abbreviation SEt := Simplify.decl.Simplified_expr.t.
Local Abbreviation Kc := Simplify.decl.Continuation.t.
Local Abbreviation FlE := Simplify.decl.Flambda.Expr.t.
Local Abbreviation BPs := Simplify.decl.Bound_parameters.t.
Local Abbreviation LCSt := Simplify.decl.Lifted_constant_state.t.
Local Abbreviation CUEt := Simplify.decl.Continuation_uses_env.t.
Local Abbreviation HADT := LCx.handler_after_downwards_traversal.
Local Abbreviation UDt :=
  Simplify.decl.Unbox_continuation_params.Decisions.t.
Local Abbreviation dtu_type :=
  (Simplify.decl.Simplify_common.down_to_up SEt).
Local Abbreviation group_type :=
  (list (continuation * continuation_handler)).
Local Abbreviation uses_of_type :=
  (ocaml_state -> DAt -> Kc -> uses_type -> Prop).
Local Abbreviation kept_type :=
  (ocaml_state -> DAt -> ocaml_state -> DAt -> Prop).
Local Abbreviation reads_type :=
  (ocaml_state -> FlE -> FlambdaTermLanguage.expr -> Prop).
Local Abbreviation asks_type :=
  (ocaml_state -> DAt -> Typing_env.t -> (Kc -> handler_metadata) -> FlE ->
   FlambdaTermLanguage.expr -> Prop).

(* ======================================================================== *)
(* 1. Of the lists                                                          *)
(* ======================================================================== *)

(* The first turn of a continuation is a turn of the list, and is of
   that continuation. *)
Lemma turn_of_some (k : continuation) (hist : list rec_turn) (t : rec_turn) :
  turn_of k hist = Some t -> In t hist /\ rt_k t = k.
Proof.
  induction hist as [ | t0 l IH]; cbn [turn_of]; [discriminate | ].
  destruct (Pos.eqb (rt_k t0) k) eqn:E.
  - intro H. injection H as <-.
    split; [left; reflexivity | exact (proj1 (Pos.eqb_eq _ _) E)].
  - intro H. destruct (IH H) as [Hin Hk].
    split; [right; exact Hin | exact Hk].
Qed.

(* A handler of the group after the turns is a handler of the group,
   with the same parameters and metadata; its term is the variant of
   the first turn of its continuation, or the term that it had. *)
Lemma lookup_handlers_after (hist : list rec_turn) (k : continuation)
    (hs : group_type) (params : list variable) (metadata : handler_metadata)
    (h : FlambdaTermLanguage.expr) :
  FlambdaContainerTypesSpec.lookup k (handlers_after hist hs)
  = Some (Handler params metadata h) ->
  exists h0 : FlambdaTermLanguage.expr,
    FlambdaContainerTypesSpec.lookup k hs = Some (Handler params metadata h0)
    /\ h
       = match turn_of k hist with
         | Some t => rt_variant t
         | None => h0
         end.
Proof.
  unfold handlers_after.
  induction hs as [ | [k0 [p0 m0 h0]] l IH]; [discriminate | ].
  cbn [map FlambdaContainerTypesSpec.lookup handler_after].
  destruct (Pos.eqb k k0) eqn:E; [ | exact IH].
  intro H. injection H as E1 E2 E3. subst p0 m0 h.
  exists h0. split; [reflexivity | ].
  rewrite (proj1 (Pos.eqb_eq _ _) E). reflexivity.
Qed.

(* Where the continuations of a group are distinct, the map gives a
   continuation the handler that is with it in the list. *)
Lemma lookup_of_in {A : Type} (k : positive) (a : A)
    (l : list (positive * A)) :
  NoDup (map fst l) -> In (k, a) l -> FlambdaContainerTypesSpec.lookup k l = Some a.
Proof.
  induction l as [ | [k0 a0] l IH]; [intros _ [] | ].
  cbn [map fst FlambdaContainerTypesSpec.lookup In]. intros Hnd [E | Hin].
  - injection E as E1 E2. subst k0 a0. rewrite Pos.eqb_refl. reflexivity.
  - destruct (proj1 (NoDup_cons_iff k0 (map fst l)) Hnd) as [Hnot Hnd'].
    destruct (Pos.eqb k k0) eqn:E.
    + exfalso. apply Hnot. rewrite <- (proj1 (Pos.eqb_eq _ _) E).
      exact (in_map fst l (k, a) Hin).
    + exact (IH Hnd' Hin).
Qed.

(* THE VARIANT OF A GROUP, HANDLER BY HANDLER: where a function keeps
   the continuation, the parameters and the metadata of each handler
   and gives a variant of its term, the group after the function,
   around the same body, is a variant. *)
Lemma group_variant
    (f :
       continuation * continuation_handler ->
       continuation * continuation_handler)
    (body : FlambdaTermLanguage.expr) (hs : group_type) :
  (forall (k : continuation) (params : list variable)
     (metadata : handler_metadata) (h : FlambdaTermLanguage.expr),
     In (k, Handler params metadata h) hs ->
     exists h' : FlambdaTermLanguage.expr,
       f (k, Handler params metadata h) = (k, Handler params metadata h')
       /\ variant h h') ->
  forall before : group_type,
    variant (Let_cont_recursive (before ++ hs) body)
      (Let_cont_recursive (before ++ map f hs) body).
Proof.
  induction hs as [ | [k [params metadata h]] l IH]; intros Hf before.
  - exact (Alpha_refl _).
  - destruct (Hf k params metadata h (or_introl eq_refl)) as (h' & Ef & Hv).
    cbn [map]. rewrite Ef.
    apply
      (Alpha_trans _
         (Let_cont_recursive (before ++ (k, Handler params metadata h') :: l)
            body)).
    + exact
        (Alpha_context
           (Let_cont_recursive_handler before k params metadata Hole l body)
           h h' Hv).
    + pose proof
        (IH (fun k0 p0 m0 h0 Hin => Hf k0 p0 m0 h0 (or_intror Hin))
           (before ++ [(k, Handler params metadata h')]))
        as H.
      rewrite <- !app_assoc in H. exact H.
Qed.

(* What holds of each list of a [Forall2] holds of the lists put
   together. *)
Lemma Forall2_right_concat {A B : Type} (P : B -> Prop)
    (R : A -> list B -> Prop) (l : list A) (ls : list (list B)) :
  (forall (a : A) (bs : list B), R a bs -> Forall P bs) ->
  Forall2 R l ls -> Forall P (concat ls).
Proof.
  intros HR H. induction H as [ | a bs l ls Hab _ IH]; cbn [concat].
  - exact (Forall_nil P).
  - apply Forall_app. split; [exact (HR a bs Hab) | exact IH].
Qed.

(* ======================================================================== *)
(* 2. The loop                                                              *)
(* ======================================================================== *)

(* WHAT THE THEOREM OF THE CALLS SAYS OF THE LOOP
   ([simplify_let_cont_recursive_calls_statement], its last part),
   at the values of a [rec_context]: a call of the loop that
   returned, under the two conditions, was at a fuel [More g'], and
   either took a continuation, called the simplifier on its handler
   and, wherever the callback of that call returned, called the loop
   at [g']; or called the [down_to_up] given. *)
Definition rec_loop_calls (f1 : fuel) (cx : rec_context) (dtu : dtu_type)
    (LOOP : loop_type) : Prop :=
  forall (fl : fuel) (c : LCSt) (cue : CUEt) (reach done : KSx.t)
    (hs : KMx.t HADT) (dacc_l : DAt) (p : nat) (x0 : ocaml_state)
    (r2 : SEt * DAt) (t2 : ocaml_state),
    no_lifted_continuation_at (rc_alc_prev cx) reach dacc_l p x0 ->
    no_specialization_at (rc_alc_prev cx) reach hs dacc_l p x0 ->
    run (LOOP fl c cue reach done hs dacc_l) p x0 = Returned r2 t2 ->
    exists g' : fuel,
      fl = More g'
      /\ ((exists (cont : Kc) (reach1 : KSx.t) (hp : BPs) (hh : FlE)
             (hc : bool) (x1 : ocaml_state) (cold : bool) (decisions : UDt)
             (dacc_h : DAt) (x2 : ocaml_state) (cbh : dtu_type),
             rec_pick_station (rc_chs cx) reach p x0 cont reach1 hp hh hc x1
             /\ rec_enter_station (rc_common cx) c dacc_l (rc_ip cx) cont hp
                  hc p x1 cold decisions dacc_h x2
             /\ run
                  (Simplify.Simplify_expr.simplify_expr f1 dacc_h hh cbh)
                  p x2
                = Returned r2 t2
             /\ forall (dacc_ah : DAt) (se_h : SEt) (q : nat)
                  (y0 : ocaml_state) (r3 : SEt * DAt) (t3 : ocaml_state),
                  run (cbh dacc_ah se_h) q y0 = Returned r3 t3 ->
                  exists (dacc_x : DAt) (cue1 : CUEt) (used1 : KSx.t)
                    (y1 : ocaml_state) (c1 : LCSt) (reach2 done1 : KSx.t)
                    (hs1 : KMx.t HADT) (dacc_l1 : DAt) (y : ocaml_state),
                    rec_exit_station cont cue (rc_all_conts cx) dacc_ah q y0
                      dacc_x cue1 used1 y1
                    /\ rec_next_station c done hs cont reach1 hp hh hc cold
                         decisions se_h used1 dacc_x q y1 c1 reach2 done1 hs1
                         dacc_l1 y
                    /\ run (LOOP g' c1 cue1 reach2 done1 hs1 dacc_l1) q y
                       = Returned r3 t3)
          \/ exists (dacc_e0 : DAt) (x1 x2 : ocaml_state) (dacc_e : DAt)
               (se_e : SEt) (x : ocaml_state),
               rec_end_prefix_station (rc_alc_prev cx) reach dacc_l p x0
                 dacc_e0 x1
               /\ not_specialized hs dacc_e0 p x1 x2
               /\ rec_end_station (rc_dj cx) (rc_plc cx) (rc_ip cx)
                    (rc_chs cx) (rc_cue_b cx) (rc_dacc_c cx) (rc_se_b cx)
                    (rc_consts_b cx) (rc_iepa cx) c cue hs dacc_e0 p x2
                    dacc_e se_e x
               /\ run (dtu dacc_e se_e) p x = Returned r2 t2).

(* WHAT IS KNOWN OF A TURN MADE: what its handler handed
   ([rec_turn_post]); its two states come after the outer call; its
   metadata are those of the outer call, at a continuation held
   there; its environment keeps the environment of the [Let_cont],
   and every simple that may occur in terms under that one may occur
   in terms under it; and its continuation is one of the group, with
   its term. *)
Definition turn_known (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (o : rec_opening) (t : rec_turn)
    : Prop :=
  rec_turn_post St Rs Xs Ss Wks good uses_of kept t
  /\ stays St s (rt_x2 t)
  /\ stays St s (rt_y0 t)
  /\ (forall k : Kc, held St s k -> rt_metadata_of t k = metadata_of k)
  /\ typing_env_kept tenv (rt_target t)
  /\ (forall sm : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
          sm
        = true ->
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          (rt_target t) sm
        = true)
  /\ exists (params : list variable) (metadata : handler_metadata),
       FlambdaContainerTypesSpec.lookup (rt_k t) (ro_handlers o)
       = Some (Handler params metadata (rt_term t)).

(* THE LOOP, BY RECURSION ON ITS FUEL. *)
Lemma rec_loop_down (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of : uses_of_type) (kept : kept_type) (reads : reads_type)
    (asks : asks_type) (f1 : fuel) (s : ocaml_state) (dacc : DAt)
    (tenv : Typing_env.t) (metadata_of : Kc -> handler_metadata) (n : nat)
    (o : rec_opening) (s0 : ocaml_state) (dacc0 : DAt) (se0 : SEt)
    (body'' : FlambdaTermLanguage.expr) (cx : rec_context) (dtu : dtu_type)
    (LOOP : loop_type) (out : SEt * DAt) (s' : ocaml_state) :
  let St := record_states starts in
  down_at St Rs Xs Ss Wks good covered uses_of kept reads asks
    (Simplify.Simplify_expr.simplify_expr f1) ->
  rec_loop_calls f1 cx dtu LOOP ->
  forall (fl : fuel) (hist : list rec_turn) (c : LCSt) (cue : CUEt)
    (reach done : KSx.t) (hs : KMx.t HADT) (dacc_l : DAt) (xl : ocaml_state),
    ok St xl ->
    stays St s xl ->
    Forall (turn_known St Rs Xs Ss Wks good uses_of kept s tenv metadata_of o)
      hist ->
    rec_loop_asks St Rs Xs Ss Wks good covered uses_of kept reads asks s dacc
      tenv metadata_of n o s0 dacc0 se0 body'' cx fl hist c cue reach done hs
      dacc_l xl ->
    run (LOOP fl c cue reach done hs dacc_l) n xl = Returned out s' ->
    exists (hist' : list rec_turn) (xl' x : ocaml_state) (dacc_e : DAt)
      (se_e : SEt),
      stays St s xl'
      /\ Forall
           (turn_known St Rs Xs Ss Wks good uses_of kept s tenv metadata_of o)
           hist'
      /\ rec_end_asks St Rs Xs Ss Wks good uses_of kept s dacc tenv o s0
           dacc0 se0 body'' hist' xl' x dacc_e se_e
      /\ run (dtu dacc_e se_e) n x = Returned out s'.
Proof.
  intros St IHd Hcalls.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  fix IH 1.
  intros fl hist c cue reach done hs dacc_l xl Hok Hst Hhist Hasks Hrun.
  destruct fl as [ | g'].
  - (* Out of the loop's fuel: such a call does not return. *)
    cbn [rec_loop_asks] in Hasks. destruct Hasks as [N1 N2].
    destruct (Hcalls Out c cue reach done hs dacc_l n xl out s' N1 N2 Hrun)
      as (g'' & E & _).
    discriminate E.
  - cbn [rec_loop_asks] in Hasks. destruct Hasks as (N1 & N2 & Hturn & Hend).
    destruct (Hcalls (More g') c cue reach done hs dacc_l n xl out s' N1 N2
                Hrun)
      as (g'' & E & [Ht | He]).
    + (* THE LOOP TOOK A CONTINUATION. *)
      injection E as <-.
      destruct Ht
        as (cont & reach1 & hp & hh & hc & x1 & cold & decisions & dacc_h & x2
            & cbh & Hpick & Henter & Hrunh & Hcbh).
      destruct (Hturn cont reach1 hp hh hc x1 cold decisions dacc_h x2 Hpick
                  Henter)
        as (params & metadata & h_m & target & md_h & T1 & T2 & T3 & T4 & T5
            & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
      pose proof T8 as (Tfits & _).
      (* The hypothesis of the induction at the handler. *)
      destruct (IHd
                  {| dw_term := h_m; dw_tenv := target;
                     dw_old := fun _ => []; dw_metadata_of := md_h |}
                  dacc_h hh cbh n x2 out s' T2
                  (conj T4
                     (conj T5 (conj T6 (conj T7 (conj Tfits (conj T9 T10))))))
                  Hrunh)
        as (y0 & dacc_ah & se_h & Hoky & Hsty & Hposty & Hcby).
      destruct Hposty as (Hheldy & h'' & Hv & Hex & Hk & Hd).
      cbn [dw_term dw_tenv dw_old dw_metadata_of] in Hv, Hex, Hd.
      (* The callback of that call: the next call of the loop. *)
      destruct (Hcbh dacc_ah se_h n y0 out s' Hcby)
        as (dacc_x & cue1 & used1 & y1 & c1 & reach2 & done1 & hs1 & dacc_l1
            & y & Hexs & Hnxs & Hrun').
      pose
        (t :=
           {| rt_cont := cont; rt_k := cont_of (Xs x2) cont; rt_expr := hh;
              rt_term := h_m; rt_target := target; rt_metadata_of := md_h;
              rt_x2 := x2; rt_dacc_h := dacc_h; rt_y0 := y0;
              rt_dacc_ah := dacc_ah; rt_se_h := se_h; rt_variant := h'' |}).
      assert (Hpost : rec_turn_post St Rs Xs Ss Wks good uses_of kept t)
        by exact (conj Hheldy (conj Hv (conj Hex (conj Hk Hd)))).
      destruct (T13 y0 dacc_ah se_h h'' Hoky Hsty Hpost dacc_x cue1 used1 y1
                  c1 reach2 done1 hs1 dacc_l1 y Hexs Hnxs)
        as (Hoky' & Hsty' & Hnext).
      assert (Hs2 : stays St s x2)
        by exact (stays_trans St L _ _ _ Hst T3).
      assert (Hsy0 : stays St s y0)
        by exact (stays_trans St L _ _ _ Hs2 Hsty).
      apply
        (IH g' (hist ++ [t]) c1 cue1 reach2 done1 hs1 dacc_l1 y Hoky'
           (stays_trans St L _ _ _ Hsy0 Hsty'));
        [ | exact Hnext | exact Hrun'].
      apply Forall_app. split; [exact Hhist | ].
      apply Forall_cons; [ | exact (Forall_nil _)].
      exact
        (conj Hpost
           (conj Hs2
              (conj Hsy0
                 (conj T11
                    (conj T8
                       (conj T12
                          (ex_intro _ params (ex_intro _ metadata T1)))))))).
    + (* NO CONTINUATION IS LEFT. *)
      destruct He
        as (dacc_e0 & x1 & x2 & dacc_e & se_e & x & Hep & Hns & Hes & Hrund).
      exists hist, xl, x, dacc_e, se_e.
      split; [exact Hst | split; [exact Hhist | split; [ | exact Hrund]]].
      exact (Hend dacc_e0 x1 x2 dacc_e se_e x Hep Hns Hes).
Qed.

(* ======================================================================== *)
(* 3. The uses after the turns                                              *)
(* ======================================================================== *)

(* For a continuation held at the outer call: each turn has uses of
   it, which cover the exits of the variant of the turn by it under
   the environment of the turn, and whose environments keep the
   environment of the [Let_cont]. *)
Lemma turns_uses (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Ss : ocaml_state -> switch_readings) (Wks : ocaml_state -> in_work)
    (good : good_type) (uses_of : uses_of_type) (kept : kept_type)
    (s : ocaml_state) (tenv : Typing_env.t)
    (metadata_of : Kc -> handler_metadata) (o : rec_opening)
    (hist : list rec_turn) (k : Kc) :
  let St := record_states starts in
  ok St s ->
  reading_follows St (fun s1 => cont_of (Xs s1)) ->
  held St s k ->
  Forall (turn_known St Rs Xs Ss Wks good uses_of kept s tenv metadata_of o)
    hist ->
  exists news : list uses_type,
    Forall2
      (fun t new =>
         uses_of (rt_y0 t) (rt_dacc_ah t) k new
         /\ exits_shown_all good (rt_target t) (rt_variant t)
              (cont_of (Xs s) k) (metadata_of k) new
         /\ uses_know tenv new)
      hist news.
Proof.
  intros St Hoks Hcf Hk Hhist.
  induction Hhist as [ | t l Ht _ IH].
  - exists []. exact (Forall2_nil _).
  - destruct IH as [news IH].
    destruct Ht as (Hpost & Hs2 & Hsy & Hmd & Hkept & Hscope & _).
    destruct Hpost as (_ & _ & Hex & _).
    destruct (Hex k (held_after starts s (rt_x2 t) k Hoks Hk Hs2))
      as (new & Hu & He & Hkn).
    unfold rec_turn_world in Hu, He, Hkn.
    cbn [dw_old dw_tenv dw_metadata_of] in Hu, He, Hkn.
    rewrite app_nil_r in Hu.
    rewrite (Hcf s (rt_y0 t) k Hsy Hk), (Hmd k Hk) in He.
    exists (new :: news). apply Forall2_cons; [ | exact IH].
    split; [exact Hu | split; [exact He | ]].
    unfold uses_know in Hkn |- *. revert Hkn. apply Forall_impl.
    intros u0 [Hu1 Hu2].
    split;
      [exact (typing_env_kept_trans tenv (rt_target t) (fst u0) Hkept Hu1)
      | intros sm Hsm; exact (Hu2 sm (Hscope sm Hsm))].
Qed.

(* ======================================================================== *)
(* 4. The case                                                              *)
(* ======================================================================== *)

Theorem let_cont_rec_down : let_cont_rec_down_statement.
Proof.
  intros starts Rs Xs Ss Wks Us Ws Is good covered uses_of kept reads asks
    answers_of answers_ok asks_up acc_ok St Hcf Htext Hcreate Hrc Hac.
  pose proof (reached_stays_laws list_of_record (simplify_start starts)
                (simplify_seed starts)) as L.
  intros f IH w dacc expr dtu n s out s' Hok Hpre H.
  destruct Hpre
    as (Hheld & [Hcov Hisr] & Hreads & Hacc & Hfits & Huses & Hasks).
  destruct Hisr as (handlers_m & body_m & Eterm).
  rewrite Eterm in Hreads, Hasks.
  pose proof (Hrc s expr _
                (ex_intro _ handlers_m (ex_intro _ body_m eq_refl)) Hreads)
    as Rc.
  destruct (Hac s dacc (dw_tenv w) (dw_metadata_of w) expr handlers_m body_m
              Hasks)
    as [Hnouse Ac].
  held_split L.
  (* One fuel spent. *)
  destruct f as [ | f1].
  { cbn [Simplify.Simplify_expr.simplify_expr] in H.
    exact (False_ind _ (run_out_inv _ _ _ _ H)). }
  cbn [Simplify.Simplify_expr.simplify_expr] in H.
  (* [Expr.descr] answers a recursive [Let_cont]. *)
  rstep L (k_descr_let_cont starts expr) in H as d s1 R1.
  destruct (later_ok_returned St s expr _ _ n s d s1 Rc Hok
              (stays_refl St L s) ltac:(assumption) R1)
    as (handlers & Ed).
  subst d. rnorm H.
  assert (Hlc : held St s1 (Fd.Recursive handlers)).
  { exact (held_of_inverse list_of_record (simplify_start starts)
             (simplify_seed starts) (dcode_of Fd.expr_descr)
             (dcode_of Fd.Let_cont.t)
             (fun r => match r with Fd.Let_cont x1 => Some x1 | _ => None end)
             (Fd.Let_cont (Fd.Recursive handlers)) (Fd.Recursive handlers) s1
             ltac:(in_values values_Flambda) ltac:(assumption)
             ltac:(assumption) eq_refl). }
  unfold papp1 in H. rret H.
  (* The declared [simplify_let_cont] as its text. *)
  pose proof (Htext f1 dacc handlers dtu n s1 out s' ltac:(assumption)
                ltac:(held_solve L) H)
    as Ht.
  clear H.
  (* THE CALLS TO THE BODY. *)
  pose proof (later_ok_returned St s expr _ _ n s _ s1 Ac Hok
                (stays_refl St L s) ltac:(assumption) R1 handlers n eq_refl)
    as Hq.
  destruct Hq as [Hrec Hstn].
  destruct (simplify_let_cont_recursive_calls f1 dacc handlers dtu n s1 out
              s' Hcreate Hrec Ht)
    as (ip & body & chs & dacc1 & plc & cbl & dj & denv_b & rh & v & dacc_b
        & vb & cb1 & Hp & Hb & Hrunb & Hcb1).
  destruct (Hstn ip body chs dacc1 plc cbl dj denv_b rh v dacc_b vb Hp Hb)
    as (o & Hbo & Hab).
  destruct Hbo
    as (Bvar & Bnd & Bok & Bst & Bheld & Bcov & Breads & Bwf & Benv & Buses
        & Basks & Bmdo).
  (* THE HYPOTHESIS OF THE INDUCTION AT THE BODY. *)
  pose proof (proj1 IH f1 (Below_one f1)) as IHd.
  destruct (IHd (rec_body_world (dw_tenv w) o) dacc_b body cb1 n vb out s'
              Bok
              (conj Bheld
                 (conj Bcov (conj Breads (conj Benv (conj Hfits
                    (conj Buses Basks))))))
              Hrunb)
    as (s0 & dacc0 & se0 & Hok0 & Hst0 & Hpost0 & Hcb0).
  (* What the body handed, the variant named. *)
  pose proof Hpost0 as (Hheld0 & body'' & Hvb & Hexits_b & Hkept_b & Hdata_b).
  (* THE CALLBACK OF THE BODY: the first call of the loop. *)
  destruct (Hab s0 dacc0 se0 body'' Hok0 Hst0
              (conj Hheld0
                 (conj Hvb (conj Hexits_b (conj Hkept_b Hdata_b)))))
    as [Hnl Hl].
  destruct (Hcb1 dacc0 se0 n s0 out s' Hnl Hcb0)
    as (g & dacc_c & consts_b & cue_b & alc_prev & all_conts & used & iepa
        & common & dacc_h0 & w0 & LOOP & Hhs & Hrunl & Hcalls).
  destruct (Hl g dacc_c consts_b cue_b alc_prev all_conts used iepa common
              dacc_h0 w0 Hhs)
    as (Hokw & Hstw & Hloop).
  assert (Hs_b : stays St s vb) by exact Bst.
  assert (Hs_0 : stays St s s0)
    by exact (stays_trans St L _ _ _ Hs_b Hst0).
  assert (Hs_w : stays St s w0)
    by exact (stays_trans St L _ _ _ Hs_0 Hstw).
  (* THE LOOP. *)
  pose
    (cx :=
       {| rc_ip := ip; rc_chs := chs; rc_dj := dj; rc_plc := plc;
          rc_cue_b := cue_b; rc_dacc_c := dacc_c; rc_se_b := se0;
          rc_consts_b := consts_b; rc_alc_prev := alc_prev;
          rc_all_conts := all_conts; rc_iepa := iepa; rc_common := common |}).
  destruct (rec_loop_down starts Rs Xs Ss Wks good covered uses_of kept reads
              asks f1 s dacc (dw_tenv w) (dw_metadata_of w) n o s0 dacc0 se0
              body'' cx dtu LOOP out s' IHd Hcalls g [] consts_b cue_b used
              KSx.empty KMx.empty dacc_h0 w0 Hokw Hs_w (Forall_nil _) Hloop
              Hrunl)
    as (hist & xl & x & dacc_e & se_e & Hs_l & Hhist & Hend & Hrund).
  destruct Hend as (Eok & Est & Eheld & Euses & Ekept & Edata).
  assert (Hs_e : stays St s x)
    by exact (stays_trans St L _ _ _ Hs_l Est).
  (* What the body and the turns handed. *)
  cbn [rec_body_world dw_term dw_tenv dw_old dw_metadata_of] in Hvb,
    Hexits_b, Hdata_b.
  assert
    (Hposts : Forall (rec_turn_post St Rs Xs Ss Wks good uses_of kept) hist).
  { revert Hhist. apply Forall_impl. intros t Hkn. exact (proj1 Hkn). }
  destruct (Edata Hposts) as (Ddata & Dclosed & Dentries).
  (* THE CALL OF THE [down_to_up] GIVEN. *)
  exists x, dacc_e, se_e.
  split; [exact Eok | split; [exact Hs_e | split; [ | exact Hrund]]].
  split; [exact Eheld | ].
  exists (Let_cont_recursive (handlers_after hist (ro_handlers o)) body'').
  split; [ | split; [ | split]].
  - (* The variant. *)
    rewrite Eterm.
    apply (Alpha_trans _ _ _ Bvar).
    apply (Alpha_trans _ (Let_cont_recursive (ro_handlers o) body'')).
    + exact
        (Alpha_context (Let_cont_recursive_body (ro_handlers o) Hole)
           (ro_body o) body'' Hvb).
    + refine
        (group_variant (handler_after hist) body'' (ro_handlers o) _ []).
      intros k params metadata h Hin. cbn [handler_after].
      exists
        match turn_of k hist with
        | Some t => rt_variant t
        | None => h
        end.
      split; [reflexivity | ].
      destruct (turn_of k hist) as [t | ] eqn:Et; [ | exact (Alpha_refl _)].
      destruct (turn_of_some k hist t Et) as [Hint Hkt].
      pose proof (proj1 (Forall_forall _ _) Hhist t Hint)
        as (Hpt & _ & _ & _ & _ & _ & (p' & m' & Hlk)).
      rewrite Hkt in Hlk.
      rewrite
        (lookup_of_in k (Handler params metadata h) (ro_handlers o) Bnd Hin)
        in Hlk.
      injection Hlk as E1 E2 Eh.
      destruct Hpt as (_ & Hvt & _).
      rewrite Eh. exact Hvt.
  - (* The uses and the exits, at a continuation held at the outer
       call. *)
    intros k Hk.
    assert (Hk_b : held St vb k)
      by exact (held_after starts s vb k Hok Hk Hs_b).
    destruct (Hexits_b k Hk_b) as (new_b & Hub & Heb & Hkb).
    rewrite app_nil_r in Hub.
    rewrite (Hcf s s0 k Hs_0 Hk), (Bmdo k Hk) in Heb.
    destruct (turns_uses starts Rs Xs Ss Wks good uses_of kept s (dw_tenv w)
                (dw_metadata_of w) o hist k Hok Hcf Hk Hhist)
      as [news Hnews].
    exists (new_b ++ concat news). split; [ | split].
    + rewrite (Hnouse k _ Hk (Huses k)), app_nil_r.
      apply (Euses k new_b news Hk Hub).
      revert Hnews. apply Forall2_impl. intros t new Hn. exact (proj1 Hn).
    + rewrite (Hcf s x k Hs_e Hk).
      intros outers Hok_o.
      apply
        (let_cont_rec_exits_shown (within_all good outers) (dw_tenv w)
           (target_after hist) (cont_of (Xs s) k) (dw_metadata_of w k)
           (handlers_after hist (ro_handlers o)) body''
           (new_b ++ concat news) Dclosed (Dentries outers Hok_o)).
      * (* The exits of the body. *)
        apply (exits_shown_included _ _ _ _ _ new_b);
          [ | exact (Heb outers Hok_o)].
        intros use Hin. apply in_or_app. left. exact Hin.
      * (* The exits of a handler that has an environment: of the
           variant of its turn, with the place of the [Let_cont] put
           in front of the list. *)
        intros k1 params metadata handler target_env Hlk Htg def_vars.
        unfold target_after in Htg.
        destruct (lookup_handlers_after hist k1 (ro_handlers o) params
                    metadata handler Hlk)
          as (h0 & _ & Eh).
        destruct (turn_of k1 hist) as [t | ] eqn:Et; [ | discriminate Htg].
        injection Htg as <-. subst handler.
        destruct (turn_of_some k1 hist t Et) as [Hint _].
        destruct (Forall2_in_left _ hist news t Hnews Hint)
          as (new & Hnew_in & _ & Hnew_e & _).
        pose proof (proj1 (Forall_forall _ _) Hhist t Hint)
          as (_ & _ & _ & _ & Hkept_t & _).
        pose proof Hkept_t as (_ & _ & _ & Hkm).
        rewrite <- (within_all_cons good (dw_tenv w) def_vars outers).
        apply (exits_shown_included _ _ _ _ _ new).
        -- intros use Hin. apply in_or_app. right.
           apply in_concat. exists new. split; [exact Hnew_in | exact Hin].
        -- apply Hnew_e.
           apply (outers_known_cons (rt_target t) (dw_tenv w) def_vars outers
                    Bwf (fun x0 => Hkm (Name_var x0))).
           exact
             (outers_known_more (dw_tenv w) (rt_target t) outers
                (fun x0 => Hkm (Name_var x0)) Hok_o).
    + (* The environments of the uses keep the environment. *)
      unfold uses_know. apply Forall_app. split; [exact Hkb | ].
      refine (Forall2_right_concat _ _ hist news _ Hnews).
      intros t new Hn. exact (proj2 (proj2 Hn)).
  - (* What is kept. *)
    exact Ekept.
  - (* The data. *)
    exact Ddata.
Qed.
