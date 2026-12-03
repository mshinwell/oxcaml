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


(* THE FIRST STATEMENT OF THE
   UNIT OF THE EQUATIONS ON THE PARAMETERS OF A CONTINUATION
   ([equations_on_params_states_statement],
   SimplifyJoinEquationsStatementsSpec.v), PROVED: the walk of the
   loop of [add_equations_on_params] over any record of states whose
   calls keep ([add_equations_on_params_ok]), then at the states of
   record, where the twelve calls of the walk are in the list
   ([record_loop_keeps]).

   WHAT THE WALK USES.
   - Of the groups: the one witness of an equation
     ([equation_sound], of [equation_sound_claims],
     SimplifyTermsCallsPortSpec.v),
     the one witness of a meet and what a meet that answers [Bottom]
     says ([meet_witness_ok], [meet_bottom_ok]), the one witness of
     the unknown type of a subkind, and the five claims of the
     parameters: EVERY FIELD OF THE FOUR GROUPS THAT THE STATEMENTS
     TAKE.
   - Of the nest: at each call, the premises of that call. What a
     meet and an equation keep, and that each keeps the simples at
     the normal name mode, is asked of every reading; the walk
     applies each to the witness of the claim.
   - Of the laws: that [stays] is reflexive and transitive
     ([stays_laws]); that the reading of a type held and the
     readings of an environment held follow the states
     ([type_env_follow], to carry a reading to a later state:
     [type_reads_carried], [env_reads_carried]); that the two views
     follow.
   - WHERE "THIS STATE FOLLOWS THE ANCHOR" COMES FROM. The first call
     of the nest (the name of the first parameter) is made at the
     state after the list of the parameters is taken; that state
     follows the state of the call of the text BY THE KEEPING OF THAT
     ONE CALL of the list ([k_to_list]). Every other call of the
     nest is made at the very state that its anchor is: the state
     after the call before it, and, for the first call of the rest
     of the loop, the state after the equation. That is by the
     reflexivity of [stays] and by nothing else. The taking apart of
     an answer [Ok] of a meet makes no step: it is a value of the
     list, used at the state of the answer to hold its two parts
     ([held_ok_parts]). No transitivity is used for an anchor.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Flambda2_types Flambda_features Flambda_kind Name Or_bottom Target_system
  Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyJoinEquationsProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsPortSpec
  SimplifyJoinParametersPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyJoinEquationsStatementsSpec SimplifyTermsCallsSpec
  SimplifyTermsCallsPortSpec SimplifyTermsCallsPortProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. Rules of the form of the states                                       *)
(* ======================================================================== *)

(* The kit's group of the laws gives the one law that the statements
   take. *)
Theorem laws_give_type_env_follow : laws_give_type_env_follow_statement.
Proof.
  intros St Rs tc cr N tn nr alias_of Laws.
  exact
    (readings_follow_type_env St Rs (follows St Rs tc cr tn nr alias_of Laws)).
Qed.

(* THE TWO PARTS OF THE LAW, AS THE WALKS USE THEM: what a type held,
   and what an environment held, reads as at a state, it reads as at
   a later state. *)
Lemma type_reads_carried (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (t : T.t)
    (m : flambda_type) :
  type_reads (Rs s) t m -> stays St s s' -> held St s t ->
  type_reads (Rs s') t m.
Proof.
  intros H Hst Hv. unfold type_reads.
  rewrite (te_type_follows St Rs F s s' t Hst Hv). exact H.
Qed.

Lemma env_reads_carried (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (te : T.Typing_env.t)
    (tenv : Typing_env.t) :
  env_reads (Rs s) te tenv -> stays St s s' -> held St s te ->
  env_reads (Rs s') te tenv.
Proof.
  intros H Hst Hv.
  exact (proj2 (te_env_follows St Rs F s s' te tenv Hst Hv) H).
Qed.

(* A reading of a type or of an environment at an earlier state,
   carried to the state of the goal (the kit's [carry], for the law
   of two parts). *)
Ltac carry_te F L H :=
  first
    [ apply (type_reads_carried _ _ F _ _ _ _ H)
    | apply (env_reads_carried _ _ F _ _ _ _ H) ];
  [ stays_chain L | held_solve L ].

(* Two claims of one call, asked after one state. *)
Lemma later_both (St : states) (s0 : ocaml_state) (cy : dcode) {A : Type}
    (y : dEl cy) (m : M A)
    (Q1 Q2 : ocaml_state -> A -> ocaml_state -> Prop) :
  later_ok St s0 y m Q1 -> later_ok St s0 y m Q2 ->
  later_ok St s0 y m (fun s a s' => Q1 s a s' /\ Q2 s a s').
Proof.
  intros H1 H2 n s Hok Hst Hy.
  exact (wp_and m _ _ n s (H1 n s Hok Hst Hy) (H2 n s Hok Hst Hy)).
Qed.

(* A computation whose first part never returns never returns; nor one
   whose second part never returns. *)
Lemma bind_first_never {A B : Type} (m : M A) (k : A -> M B) (n : nat)
    (s : ocaml_state) :
  (forall (a : A) (s' : ocaml_state), run m n s <> Returned a s') ->
  forall (b : B) (s' : ocaml_state), run (bind m k) n s <> Returned b s'.
Proof.
  intros H b s'. rewrite run_bind.
  destruct (run m n s) as [a s1 | e s1 | ] eqn:E;
    [exfalso; exact (H a s1 eq_refl) | discriminate | discriminate].
Qed.

Lemma bind_second_never {A B : Type} (m : M A) (k : A -> M B) (n : nat)
    (s : ocaml_state) :
  (forall (a : A) (s1 : ocaml_state) (b : B) (s' : ocaml_state),
     run (k a) n s1 <> Returned b s') ->
  forall (b : B) (s' : ocaml_state), run (bind m k) n s <> Returned b s'.
Proof.
  intros H b s'. rewrite run_bind.
  destruct (run m n s) as [a s1 | e s1 | ];
    [apply H | discriminate | discriminate].
Qed.

(* What a state holds of a list, it holds of its head and of its
   tail. *)
Lemma held_params_cons (St : states) (s : ocaml_state)
    (p : SimplifyPort.decl.Bound_parameter.t)
    (l : list SimplifyPort.decl.Bound_parameter.t) :
  held St s (p :: l) -> held St s p /\ held St s l.
Proof.
  pose (c := dcode_of SimplifyPort.decl.Bound_parameter.t).
  exact (proj1 (held_cons_at St c s p l)).
Qed.

Lemma held_types_cons (St : states) (s : ocaml_state) (ty : T.t)
    (l : list T.t) :
  held St s (ty :: l) -> held St s ty /\ held St s l.
Proof.
  pose (c := dcode_of T.t).
  exact (proj1 (held_cons_at St c s ty l)).
Qed.

(* The types of a list held read the same at a later state. *)
Lemma types_read_later (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (tys : list T.t)
    (ts : list flambda_type) :
  stays St s s' -> held St s tys ->
  Forall2 (type_reads (Rs s)) tys ts -> Forall2 (type_reads (Rs s')) tys ts.
Proof.
  intros Hst Hh H. induction H as [ | ty t tys ts Ht _ IH]; [constructor | ].
  apply held_types_cons in Hh. destruct Hh as [Hty Htys].
  constructor;
    [exact (type_reads_carried St Rs F s s' ty t Ht Hst Hty)
    | exact (IH Htys)].
Qed.

(* ======================================================================== *)
(* 2. An equation and a meet, from the claims and the premises              *)
(* ======================================================================== *)

Section Steps.

Variable St : states.
Variable Rs : ocaml_state -> readings.
Variable Dn : Type.
Variable tnm : table_view SimplifyPort.decl.Name.t Dn.
Variable nmr : Dn -> name -> Prop.
Variable HM : meet_claims St Rs.
Variable HQ : equation_claims St Rs tnm nmr.
Variable HQs : equation_sound_claims St Rs tnm nmr.

(* An equation on a variable that holds a value of the type, asked
   after [s0]: the inputs read at the state of the call (the name
   through the view of its table); THE WITNESS OF THE CLAIM is the
   environment read at the state after, and what the equation keeps
   (a premise of every reading) is applied to it. *)
Lemma equation_shown_later (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (tenv : Typing_env.t)
    (x : variable) (t : flambda_type) (s0 : ocaml_state) :
  typing_env_fits tenv ->
  type_fits tenv t ->
  equation_keeps_calls St Rs te nm ty s0 ->
  later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       env_reads (Rs s) te tenv ->
       reads_at tnm nmr s nm (Name_var x) ->
       type_reads (Rs s) ty t ->
       exists tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv'
         /\ shown tenv
              (fun statics valuation =>
                 exists v : value,
                   FlambdaMapSpec.lookup x valuation = Some v
                   /\ type_satisfied statics valuation v t
                   /\ type_tags_of_blocks valuation t)
              tenv' (fun _ _ => True)).
Proof.
  intros Hfits Htfits Hkeeps n s Hoks Hst Hx.
  pose proof
    (equation_ok St Rs tnm nmr HQ te nm ty tenv (Name_var x) t n s Hoks Hx)
    as Hok1.
  pose proof (wp_and _ _ _ n s Hok1 (Hkeeps n s Hoks Hst Hx)) as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  clear H Hok1. intros te' s' [Hok' Hkeeps'] Hte Hnm Hty.
  destruct (Hok' (conj Hte (conj Hnm (conj Hty (conj Hfits Htfits)))))
    as (tenv' & Hte' & Hvals & Hterms).
  exists tenv'. split; [exact Hte' | ].
  split; [exact (Hkeeps' tenv tenv' Hte Hte') | ].
  split; [exact Hterms | ].
  intros statics valuation Hvalid Hsat Htags (v & Hv & Hsatv & Htagsv).
  destruct (Hvals statics valuation v Hvalid Hsat Htags Htagsv Hv Hsatv)
    as (valuation' & Hext & Hsat' & Htags').
  exists valuation'.
  split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | exact I]]].
Qed.

(* THE SAME FROM THE CLAIM WITHOUT THE SIMPLES ([equation_sound_claims],
   SimplifyTermsCallsPortSpec.v) AND THE PREMISE OF THE CALL
   ([equation_terms_calls]): the witness is the one reading of the
   claim; that it has the simples of the environment given at the
   normal mode is the premise, which is of each reading
   ([equation_sound_at_call], SimplifyTermsCallsPortProofs.v). The
   walk of the equations takes this lemma, and the walk of the
   unknown types (SimplifyJoinUnknownTypesStatesProofs.v) takes it
   too: the lemma above was for that walk when it took the claim of
   every state. *)
Lemma equation_sound_shown_later (te : T.Typing_env.t)
    (nm : SimplifyPort.decl.Name.t) (ty : T.t) (tenv : Typing_env.t)
    (x : variable) (t : flambda_type) (s0 : ocaml_state) :
  typing_env_fits tenv ->
  type_fits tenv t ->
  equation_keeps_calls St Rs te nm ty s0 ->
  equation_terms_calls St Rs te nm ty s0 ->
  later_ok St s0 (te, nm, ty) (T.Typing_env.add_equation te nm ty)
    (fun s te' s' =>
       env_reads (Rs s) te tenv ->
       reads_at tnm nmr s nm (Name_var x) ->
       type_reads (Rs s) ty t ->
       exists tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv'
         /\ shown tenv
              (fun statics valuation =>
                 exists v : value,
                   FlambdaMapSpec.lookup x valuation = Some v
                   /\ type_satisfied statics valuation v t
                   /\ type_tags_of_blocks valuation t)
              tenv' (fun _ _ => True)).
Proof.
  intros Hfits Htfits Hkeeps Hterms n s Hoks Hst Hx.
  pose proof
    (equation_sound_at_call St Rs Dn tnm nmr HQs te nm ty tenv (Name_var x) t
       s0 Hterms n s Hoks Hst Hx)
    as Hok1.
  pose proof (wp_and _ _ _ n s Hok1 (Hkeeps n s Hoks Hst Hx)) as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  clear H Hok1. intros te' s' [Hok' Hkeeps'] Hte Hnm Hty.
  destruct (Hok' (conj Hte (conj Hnm (conj Hty (conj Hfits Htfits)))))
    as (tenv' & Hte' & Hvals & Hsame).
  exists tenv'. split; [exact Hte' | ].
  split; [exact (Hkeeps' tenv tenv' Hte Hte') | ].
  split; [exact Hsame | ].
  intros statics valuation Hvalid Hsat Htags (v & Hv & Hsatv & Htagsv).
  destruct (Hvals statics valuation v Hvalid Hsat Htags Htagsv Hv Hsatv)
    as (valuation' & Hext & Hsat' & Htags').
  exists valuation'.
  split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | exact I]]].
Qed.

(* A meet, of two types that a variable's value has, asked after
   [s0]: the inputs read at the state of the call; THE WITNESS OF THE
   CLAIM is the type and the environment read at the state after,
   and what the meet keeps and that it keeps the simples at the
   normal name mode (premises of every reading) are applied to
   it. *)
Lemma meet_shown_later (te : T.Typing_env.t) (ty1 ty2 : T.t)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) (x : variable)
    (s0 : ocaml_state) :
  Typing_env.mem None tenv (Name_var x) = true ->
  meet_keeps_calls St Rs te ty1 ty2 s0 ->
  meet_terms_calls St Rs te ty1 ty2 s0 ->
  later_ok St s0 (te, ty1, ty2) (T.meet te ty1 ty2)
    (fun s answer s' =>
       meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
       match answer with
       | SimplifyPort.decl.Or_bottom.Bottom =>
         forall (statics : static_env) (valuation : env) (v : value),
           meet_valued statics valuation tenv t1 t2 ->
           ~ (type_satisfied statics valuation v t1
              /\ type_satisfied statics valuation v t2)
       | SimplifyPort.decl.Or_bottom.Ok (ty, te1) =>
         exists (t : flambda_type) (tenv1 : Typing_env.t),
           type_reads (Rs s') ty t
           /\ env_reads (Rs s') te1 tenv1
           /\ type_fits tenv1 t
           /\ shown tenv
                (fun statics valuation =>
                   exists v : value,
                     FlambdaMapSpec.lookup x valuation = Some v
                     /\ type_satisfied statics valuation v t1
                     /\ type_satisfied statics valuation v t2
                     /\ type_tags_of_blocks valuation t1
                     /\ type_tags_of_blocks valuation t2)
                tenv1
                (fun statics valuation =>
                   exists v : value,
                     FlambdaMapSpec.lookup x valuation = Some v
                     /\ type_satisfied statics valuation v t
                     /\ type_tags_of_blocks valuation t)
       end).
Proof.
  intros Hknown Hkeeps Hterms n s Hoks Hst Hx.
  pose proof (meet_witness_ok St Rs HM te ty1 ty2 tenv t1 t2 n s Hoks Hx)
    as Hw.
  pose proof (meet_bottom_ok St Rs HM te ty1 ty2 tenv t1 t2 n s Hoks Hx)
    as Hb.
  pose proof
    (wp_and _ _ _ n s Hw
       (wp_and _ _ _ n s Hb
          (wp_and _ _ _ n s (Hkeeps n s Hoks Hst Hx)
             (Hterms n s Hoks Hst Hx))))
    as H.
  eapply wp_weaken; [exact H | | intros e s' _; exact I].
  clear H Hw Hb. intros answer s' (Hw' & Hb' & Hkeeps' & Hterms') Hasked.
  specialize (Hw' Hasked). specialize (Hb' Hasked).
  specialize (Hterms' tenv t1 t2 Hasked).
  destruct answer as [[ty te1] | ]; cbv beta iota.
  - destruct (Hw' ty te1 eq_refl) as (tenv1 & t & Hte1 & Ht & Hvals).
    destruct Hasked as (Hte & Hty1 & Hty2 & Hwf).
    destruct (Hkeeps' ty te1 tenv tenv1 t1 t eq_refl Hte Hte1 Hty1 Ht)
      as (Hkept & Hfits & _).
    exists t, tenv1.
    split; [exact Ht | split; [exact Hte1 | split; [exact Hfits | ]]].
    split; [exact Hkept | ].
    split; [exact (Hterms' ty te1 tenv1 t eq_refl Hte1 Ht) | ].
    intros statics valuation Hvalid Hsat Htags
      (v & Hv & Hv1 & Hv2 & Htags1 & Htags2).
    destruct
      (Hvals statics valuation v
         (conj Hvalid (conj Hsat (conj Htags (conj Htags1 Htags2)))) Hv1 Hv2)
      as (valuation' & Hext & Hsat' & Hvt & Htags' & Htagst).
    exists valuation'.
    split; [exact Hext | split; [exact Hsat' | split; [exact Htags' | ]]].
    exists v. split; [rewrite (Hext x Hknown); exact Hv | ].
    split; [exact Hvt | exact Htagst].
  - exact (Hb' eq_refl).
Qed.

(* The equation of a step of the loop, after what was shown before it,
   made at a state [s] that follows its anchor [sa]; and then the rest
   [k] of the loop from the state after, at which the nest of the rest
   is anchored. *)
Lemma equation_step_later {B : Type}
    (bps : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty1 : T.t)
    (tenv tenv1 : Typing_env.t) (i : item) (t1 : flambda_type)
    (k : T.Typing_env.t -> M B) (Q : B -> ocaml_state -> Prop) (n : nat)
    (sa s : ocaml_state) :
  call_keeps St (te1, nm, ty1) (T.Typing_env.add_equation te1 nm ty1) ->
  ok St s ->
  stays St sa s ->
  held St s (te1, nm, ty1) ->
  env_reads (Rs s) te1 tenv1 ->
  reads_at tnm nmr s nm (Name_var (fst (fst i))) ->
  type_reads (Rs s) ty1 t1 ->
  typing_env_fits tenv1 ->
  type_fits tenv1 t1 ->
  shown tenv (fun statics valuation => item_holds statics valuation i) tenv1
    (fun statics valuation =>
       exists v : value,
         FlambdaMapSpec.lookup (fst (fst i)) valuation = Some v
         /\ type_satisfied statics valuation v t1
         /\ type_tags_of_blocks valuation t1) ->
  equation_keeps_calls St Rs te1 nm ty1 sa
  /\ equation_terms_calls St Rs te1 nm ty1 sa
  /\ later_ok St sa (te1, nm, ty1) (T.Typing_env.add_equation te1 nm ty1)
       (fun _ te' sb => loop_asks_calls St Rs te' bps tys sb) ->
  (forall (te' : T.Typing_env.t) (s' : ocaml_state) (tenv' : Typing_env.t),
     ok St s' -> held St s' te' -> grows St s s' -> stays St s s' ->
     env_reads (Rs s') te' tenv' ->
     shown tenv (fun statics valuation => item_holds statics valuation i)
       tenv' (fun _ _ => True) ->
     loop_asks_calls St Rs te' bps tys s' ->
     wp (k te') Q any_exn n s') ->
  wp (bind (T.Typing_env.add_equation te1 nm ty1) k) Q any_exn n s.
Proof.
  intros K Hok Hsa Hx Hte1 Hnm Hty1 Hfits Htfits Hbefore
    [Hkeeps [Hterms Hrest]] Hk.
  apply
    (wp_step2 St (te1, nm, ty1) _ k _ _ Q n s K Hok Hx
       (equation_sound_shown_later te1 nm ty1 tenv1 (fst (fst i)) t1 sa Hfits
          Htfits Hkeeps Hterms n s Hok Hsa Hx)
       (Hrest n s Hok Hsa Hx)).
  intros te' s' Hshown Hasks Hok' Hte' Hg Hst.
  destruct (Hshown Hte1 Hnm Hty1) as (tenv' & Hr & Hsh).
  exact
    (Hk te' s' tenv' Hok' Hte' Hg Hst Hr
       (shown_trans tenv tenv1 tenv' _ _ _ Hbefore Hsh) Hasks).
Qed.

End Steps.

(* ======================================================================== *)
(* 3. The loop, over any record of states whose calls keep                  *)
(* ======================================================================== *)

(* THE CALLS OF THE WALK KEEP THE STATES: a premise of the lemma of
   this section, which is of every record of states. Of the states of
   record it is shown, call by call, in section 4. *)
Record loop_keeps (St : states) : Prop := {
  k_to_list :
    forall params' : SimplifyPort.decl.Bound_parameters.t,
      call_keeps St params'
        (SimplifyPort.decl.Bound_parameters.to_list params');
  k_check :
    call_keeps St tt (SimplifyPort.decl.Flambda_features.check_invariants tt);
  k_name :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      call_keeps St p (SimplifyPort.decl.Bound_parameter.name p);
  k_kind :
    forall p : SimplifyPort.decl.Bound_parameter.t,
      call_keeps St p (SimplifyPort.decl.Bound_parameter.kind p);
  k_useful :
    forall ks : K.With_subkind.t,
      call_keeps St ks (K.With_subkind.has_useful_subkind_info ks);
  k_raw :
    forall ks : K.With_subkind.t, call_keeps St ks (K.With_subkind.kind ks);
  k_width :
    forall te : T.Typing_env.t,
      call_keeps St te (T.Typing_env.machine_width te);
  k_unknown :
    forall (am : option SimplifyPort.decl.Alloc_mode.For_types.t)
      (w : SimplifyPort.decl.Target_system.Machine_width.t)
      (ks : K.With_subkind.t),
      call_keeps St (am, w, ks) (T.unknown_with_subkind am w ks);
  k_meet :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t),
      call_keeps St (te, ty1, ty2) (T.meet te ty1 ty2);
  k_bottom : forall k : K.t, call_keeps St k (T.bottom k);
  k_add :
    forall (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (ty : T.t),
      call_keeps St (te, nm, ty) (T.Typing_env.add_equation te nm ty);
  (* The answer [Ok] of a meet taken apart: a declared value. *)
  k_ok :
    forall r : SimplifyPort.decl.Or_bottom.t (T.t * T.Typing_env.t),
      call_keeps St r
        (ret
           match r with
           | SimplifyPort.decl.Or_bottom.Ok x => Some x
           | _ => None
           end)
}.

(* What a state holds of an answer [Ok] of a meet, it holds of the type
   and of the environment answered: by the value of the list that
   takes the answer apart, AT THAT STATE (a value makes no step). *)
Lemma held_ok_parts (St : states) (HK : loop_keeps St) (s : ocaml_state)
    (ty : T.t) (te : T.Typing_env.t) :
  ok St s -> held St s (SimplifyPort.decl.Or_bottom.Ok (ty, te)) ->
  held St s ty /\ held St s te.
Proof.
  intros Hok H.
  pose proof
    (k_ok St HK (SimplifyPort.decl.Or_bottom.Ok (ty, te)) 0 s Hok H) as W.
  unfold wp in W. rewrite run_ret in W. destruct W as (_ & Hh & _ & _).
  pose (c1 := dcode_of T.t). pose (c2 := dcode_of T.Typing_env.t).
  pose (c := dcode_of (T.t * T.Typing_env.t)).
  apply (proj1 (held_some_at St c s (ty, te))) in Hh.
  exact (proj1 (held_pair_at St c1 c2 s ty te) Hh).
Qed.

(* The parameters with the types of their arguments fit. *)
Lemma items_fit (R : readings) (tenv : Typing_env.t) (xs : list variable) :
  forall (kinds : list (flambda_kind * param_subkind)) (tys : list T.t)
    (ts : list flambda_type) (args : list simple),
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = true) xs ->
    Forall2
      (fun ty k =>
         forall t : flambda_type,
           type_reads R ty t -> type_fits tenv t /\ kind t = fst k)
      tys kinds ->
    Forall2 (type_reads R) tys ts ->
    Forall2 (fun t s => get_alias_opt t = Some s) ts args ->
    Forall (item_fits tenv) (items_of xs kinds ts).
Proof.
  induction xs as [ | x xs IH];
    intros kinds tys ts args Hknown Htys Hts Halias; [constructor | ].
  destruct kinds as [ | k kinds]; [constructor | ].
  destruct ts as [ | t ts]; [constructor | ].
  inversion Hts as [ | ty t0 tys1 ts0 Ht Hts']; subst.
  inversion Htys as [ | ty0 k0 tys2 kinds0 Hty Htys']; subst.
  inversion Halias as [ | t1 s ts1 args1 Hs Halias']; subst.
  inversion Hknown as [ | x0 xs0 Hx Hknown']; subst.
  cbn [items_of]. constructor.
  - destruct (Hty t Ht) as [Htfits Hkind].
    split; [exact Hx | split; [exact Htfits | split; [exact Hkind | ]]].
    exact (alias_no_tags t s Hs).
  - exact (IH kinds tys1 ts args1 Hknown' Htys' Hts' Halias').
Qed.

Lemma add_equations_on_params_ok (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop) :
  stays_laws St -> type_env_follow St Rs -> view_follows St tv ->
  view_follows St tnm -> loop_keeps St ->
  meet_claims St Rs ->
  equation_sound_claims St Rs tnm nmr ->
  subkind_claims St Rs (subkind_of X) ->
  parameter_claims St Rs X J tv vr tnm nmr ->
  forall (te : T.Typing_env.t) (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple),
    if_returns_okp St
      (equations_start St Rs X J tv vr te params' tys tenv params kinds args)
      (te, params', tys)
      (SimplifyPort.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun _ te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv').
Proof.
  intros L F FV FN HK HM HQ HS HP te is_recursive params' tys tenv params
    kinds args n s0 Hok0
    (Hte & [Hparams Hkinds] & Hargs & (Hfits & Hknown & Htys) & Hasks) Hx.
  held_split L.
  destruct (arg_types_split (Rs s0) tys args Hargs) as (ts & Hts & Halias).
  unfold SimplifyPort.Join_points.add_equations_on_params.
  walk L (k_to_list St HK params')
    with (params_to_list_ok St Rs X J tv vr tnm nmr HP params')
    as bps s1 Hbps.
  cbv zeta.
  rewrite <- Hbps in Hparams, Hkinds, Hasks. clear Hbps.
  (* The variables of the parameters read the same at the state after
     the list is taken. *)
  assert
    (Hvars :
       Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x) bps
         params).
  { revert Hparams. apply Forall2_impl. intros p x Hpx.
    apply (reads_at_stays St _ _ _ tv vr s0 s1 _ x FV); [stays_chain L | ].
    exact Hpx. }
  clear Hparams.
  pose proof
    (items_fit (Rs s0) tenv params kinds tys ts args Hknown Htys Hts Halias)
    as Hitems.
  apply
    (wp_weaken _
       (fun te' s' =>
          exists tenv' : Typing_env.t,
            env_reads (Rs s') te' tenv'
            /\ added tenv (items_of params kinds ts) tenv')
       _ any_exn any_exn);
    [ | intros te' s' (tenv' & Hte' & Hadded); exists tenv';
        split; [exact Hte' | ];
        exact
          (added_equations_added tenv tenv' _ kinds ts args Halias Hitems
             Hadded)
      | intros e s' H'; exact H'].
  match goal with
  | |- wp (?F _ _ _) _ _ _ _ => set (loop := F)
  end.
  (* THE LOOP, from a state [s] that follows the anchor [sx] of its
     nest. *)
  assert
    (Hloop :
       forall bps0 : list SimplifyPort.decl.Bound_parameter.t,
         held St s1 bps0 ->
         forall (xs : list variable) (tys1 : list T.t)
           (te0 : T.Typing_env.t) (tenv0 : Typing_env.t)
           (kinds0 : list (flambda_kind * param_subkind))
           (ts0 : list flambda_type) (sx s : ocaml_state),
           ok St s -> stays St s1 s -> grows St s1 s -> stays St sx s ->
           held St s te0 ->
           held St s tys1 -> env_reads (Rs s) te0 tenv0 ->
           typing_env_fits tenv0 ->
           Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x)
             bps0 xs ->
           Forall2
             (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
             bps0 kinds0 ->
           Forall2 (type_reads (Rs s)) tys1 ts0 ->
           Forall (item_fits tenv0) (items_of xs kinds0 ts0) ->
           loop_asks_calls St Rs te0 bps0 tys1 sx ->
           wp (loop te0 bps0 tys1)
             (fun te' s' =>
                exists tenv' : Typing_env.t,
                  env_reads (Rs s') te' tenv'
                  /\ added tenv0 (items_of xs kinds0 ts0) tenv')
             any_exn n s).
  { clear Hasks Hitems Hkinds Hknown Htys Hts Halias Hargs Hte Hfits Hvars.
    induction bps0 as [ | p bps0 IH];
      intros Hbps0 xs tys1 te0 tenv0 kinds0 ts0 sx s Hsok Hst Hgr Hstx Hte0h
        Htys1h Hte0 Hfits0 Hxs0 Hkinds0 Hts0 Hitems0 Hasks0.
    - (* No parameter is left. *)
      inversion Hxs0; subst.
      unfold loop. cbv beta iota. unfold seq.
      walk L (k_check St HK) as b sa.
      match goal with
      | |- context [if ?c then _ else _] => destruct c
      end.
      + (* The check of the numbers fails: the function stops. *)
        apply wp_never_returns; [ | intros e s'; exact I].
        apply bind_first_never. apply bind_first_never.
        apply bind_second_never. intros a sb b0 sc.
        apply fatal_errorf_args_never_returns.
      + apply wp_bind. apply wp_ret. apply wp_ret.
        exists tenv0.
        split; [carry_te F L Hte0 | exact (added_nil tenv0 Hfits0)].
    - unfold loop. cbv beta iota. fold loop.
      apply held_params_cons in Hbps0. destruct Hbps0 as [Hp Hbps0].
      destruct tys1 as [ | ty tys1]; cbv beta iota.
      + (* More parameters than types: the function stops. *)
        apply wp_never_returns; [ | intros e s'; exact I].
        apply bind_second_never. intros a sa b sb.
        apply fatal_errorf_args_never_returns.
      + apply held_types_cons in Htys1h. destruct Htys1h as [Htyh Htys1h].
        inversion Hkinds0 as [ | p0 k bps1 kinds' Hk Hkinds']; subst.
        inversion Hts0 as [ | ty0 t tys0 ts' Ht Hts']; subst.
        inversion Hxs0 as [ | p1 x bps2 xs' Hx Hxs']; subst.
        cbn [items_of] in Hitems0 |- *.
        inversion Hitems0 as [ | i items Hi Hitems']; subst.
        cbn [loop_asks_calls] in Hasks0. cbv beta zeta in Hasks0.
        destruct k as [k sk].
        destruct Hi as (Hknown & Htfits & Hkind & Htags).
        cbn [fst snd] in Hknown, Htfits, Hkind, Htags.
        (* The rest of the loop, from the state [s'] after the equation:
           its nest is anchored at [s'], which follows itself. *)
        assert
          (Hrest :
             forall sy : ocaml_state,
               stays St s sy -> grows St s sy ->
               forall (te' : T.Typing_env.t) (s' : ocaml_state)
                 (tenv' : Typing_env.t),
                 ok St s' -> held St s' te' -> grows St sy s' ->
                 stays St sy s' -> env_reads (Rs s') te' tenv' ->
                 shown tenv0
                   (fun statics valuation =>
                      item_holds statics valuation (x, (k, sk), t))
                   tenv' (fun _ _ => True) ->
                 loop_asks_calls St Rs te' bps0 tys1 s' ->
                 wp (loop te' bps0 tys1)
                   (fun te'' s'' =>
                      exists tenv'' : Typing_env.t,
                        env_reads (Rs s'') te'' tenv''
                        /\ added tenv0
                             ((x, (k, sk), t) :: items_of xs' kinds' ts')
                             tenv'')
                   any_exn n s').
        { intros sy Hsy Hgy te' s' tenv' Hok' Hte'h Hg' Hst' Hte' Hstep
            Hasks'.
          pose proof (stays_trans St L s sy s' Hsy Hst') as Hss'.
          pose proof (grows_trans St s sy s' Hgy Hg') as Hgs'.
          eapply wp_weaken;
            [ apply (IH Hbps0 xs' tys1 te' tenv' kinds' ts' s' s' Hok');
              [ exact (stays_trans St L s1 s s' Hst Hss')
              | exact (grows_trans St s1 s s' Hgr Hgs')
              | exact (stays_refl St L s')
              | exact Hte'h
              | exact (held_later St s s' tys1 Htys1h Hgs')
              | exact Hte'
              | exact (proj1 (proj1 Hstep))
              | exact Hxs'
              | exact Hkinds'
              | exact (types_read_later St Rs F s s' tys1 ts' Hss' Htys1h Hts')
              | exact
                  (Forall_weaken _ _ _
                     (fun i Hi =>
                        item_fits_kept tenv0 tenv' i (proj1 Hstep) Hi)
                     Hitems')
              | exact Hasks' ]
            | intros te'' s'' (tenv'' & Hte'' & Hadded); exists tenv'';
              split; [exact Hte'' | ];
              exact (added_cons tenv0 tenv' tenv'' _ _ Hitems' Hstep Hadded)
            | intros e s'' H'; exact H' ]. }
        walk2 L (k_name St HK p)
          with (param_name_ok St Rs X J tv vr tnm nmr HP p)
          and Hasks0 as nm sa Hnm Hasks1.
        (* The name reads, at the state after, as the variable of the
           parameter; and so it does later. *)
        assert (Hnm1 : reads_at tnm nmr sa nm (Name_var x)).
        { apply Hnm.
          exact (reads_at_stays St _ _ _ tv vr s1 s _ x FV Hst Hx). }
        walk2 L (k_kind St HK p)
          with (param_kind_ok St Rs X J tv vr tnm nmr HP p)
          and Hasks1 as ks sb Hks Hasks2.
        subst ks.
        walk L (k_useful St HK _) with Hasks2 as useful sc Hasks3.
        assert
          (Hnm_at :
             forall sy : ocaml_state,
               stays St sa sy -> reads_at tnm nmr sy nm (Name_var x)).
        { intros sy Hsy.
          exact (reads_at_stays St _ _ _ tnm nmr sa sy nm _ FN Hsy Hnm1). }
        destruct useful; cbv beta iota in Hasks3 |- *.
        * (* Its subkind says something: a meet, then an equation. *)
          walk2 L (k_raw St HK _)
            with (subkind_kind_ok St Rs X J tv vr tnm nmr HP _ k sk Hk)
            and Hasks3 as raw_kind sd Hraw Hasks4.
          walk L (k_width St HK te0) with Hasks4 as width se Hasks5.
          destruct Hasks5 as [Hwidth Hasks5]. subst width.
          walk2 L (k_unknown St HK None _ _)
            with
              (subkind_type_witness_ok St Rs (subkind_of X) HS None _ k sk
                 Hk)
            and Hasks5 as ty_kind sf Hun Hasks6.
          destruct Hun as (t1 & Ht1 & Hkind1 & _ & Hnames & Hwf1 & Hvalues).
          destruct Hasks6 as [Hmk [Hmt Hasks6]].
          assert (Hasked : meet_asked (Rs sf) te0 ty_kind ty tenv0 t1 t).
          { split; [carry_te F L Hte0 | ]. split; [exact Ht1 | ].
            split; [carry_te F L Ht | ].
            split; [exact Hfits0 | ].
            split; [exact (names_nothing_fits tenv0 t1 Hnames Hwf1) | ].
            split; [exact Htfits | ]. rewrite Hkind1, Hkind. reflexivity. }
          walk2 L (k_meet St HK te0 ty_kind ty)
            with
              (meet_shown_later St Rs HM te0 ty_kind ty tenv0 t1 t x sf
                 Hknown Hmk Hmt)
            and Hasks6 as answer sg Hans Hasks7.
          specialize (Hans Hasked).
          destruct answer as [[meet_ty te1] | ];
            cbv beta iota in Hans, Hasks7 |- *.
          -- destruct Hans as (t' & tenv1 & Ht' & Hte1 & Hfits' & Hshown).
             match goal with
             | Hh : held St sg (SimplifyPort.decl.Or_bottom.Ok _) |- _ =>
                 destruct
                   (held_ok_parts St HK sg meet_ty te1 ltac:(assumption) Hh)
                   as [Hmth Hte1h]
             end.
             eapply
               (equation_step_later St Rs _ tnm nmr HQ bps0 tys1 te1 nm
                  meet_ty tenv0 tenv1 (x, (k, sk), t) t' _ _ n sg sg
                  (k_add St HK te1 nm meet_ty));
               [ assumption
               | stays_chain L
               | held_solve L
               | exact Hte1
               | apply Hnm_at; stays_chain L
               | exact Ht'
               | exact (proj1 (proj1 Hshown))
               | exact Hfits'
               |
               | exact Hasks7
               | apply Hrest; [stays_chain L | grows_chain] ].
             refine (shown_weaken tenv0 tenv1 _ _ _ _ _ _ Hshown).
             ++ intros statics valuation _ _ _ (v & Hv & Hvk & Hat & Hvt).
                exists v. split; [exact Hv | ].
                split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                split; [exact Hvt | ].
                destruct Hnames as (_ & _ & Hnotags & _).
                split; [exact (no_tags valuation t1 Hnotags) | ].
                exact (no_tags valuation t Htags).
             ++ intros statics valuation H'. exact H'.
          -- (* The meet is bottom: no valuation is as asked. *)
             walk2 L (k_bottom St HK raw_kind)
               with (bottom_reads_ok St Rs X J tv vr tnm nmr HP raw_kind)
               and Hasks7 as ty_bottom sh Hbot Hasks8.
             eapply
               (equation_step_later St Rs _ tnm nmr HQ bps0 tys1 te0 nm
                  ty_bottom tenv0 tenv0 (x, (k, sk), t)
                  (bottom (kind_of raw_kind)) _ _ n sh sh
                  (k_add St HK te0 nm ty_bottom));
               [ assumption
               | stays_chain L
               | held_solve L
               | carry_te F L Hte0
               | apply Hnm_at; stays_chain L
               | exact Hbot
               | exact Hfits0
               | exact (bottom_fits tenv0 _)
               |
               | exact Hasks8
               | apply Hrest; [stays_chain L | grows_chain] ].
             apply
               (shown_weaken tenv0 tenv0 (fun _ _ => False) _
                  (fun _ _ => False) _);
               [ | intros statics valuation H'; destruct H'
                 | exact (shown_same tenv0 (fun _ _ => False) Hfits0)].
             intros statics valuation Hvalid Hsat Htagsv
               (v & Hv & Hvk & Hat & Hvt).
             apply (Hans statics valuation v).
             ++ destruct Hnames as (_ & _ & Hnotags & _).
                split; [exact Hvalid | split; [exact Hsat | ]].
                split; [exact Htagsv | ].
                split; [exact (no_tags valuation t1 Hnotags) | ].
                exact (no_tags valuation t Htags).
             ++ split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                exact Hvt.
        * (* Its subkind says nothing: the equation. *)
          eapply
            (equation_step_later St Rs _ tnm nmr HQ bps0 tys1 te0 nm ty tenv0
               tenv0 (x, (k, sk), t) t _ _ n sc sc (k_add St HK te0 nm ty));
            [ assumption
            | stays_chain L
            | held_solve L
            | carry_te F L Hte0
            | apply Hnm_at; stays_chain L
            | carry_te F L Ht
            | exact Hfits0
            | exact Htfits
            |
            | exact Hasks3
            | apply Hrest; [stays_chain L | grows_chain] ].
          refine
            (shown_weaken tenv0 tenv0 _ _ _ _ _ _
               (shown_same tenv0
                  (fun statics valuation =>
                     item_holds statics valuation (x, (k, sk), t))
                  Hfits0)).
          -- intros statics valuation _ _ _ H'. exact H'.
          -- intros statics valuation (v & Hv & _ & _ & Hvt).
             exists v. split; [exact Hv | split; [exact Hvt | ]].
             exact (no_tags valuation t Htags). }
  apply (Hloop bps ltac:(assumption) params tys te tenv kinds ts s0 s1);
    [ assumption
    | stays_chain L
    | grows_chain
    | stays_chain L
    | held_solve L
    | held_solve L
    | carry_te F L Hte
    | exact Hfits
    | exact Hvars
    | exact Hkinds
    | apply (types_read_later St Rs F s0 s1 tys ts);
      [stays_chain L | held_solve L | exact Hts]
    | exact Hitems
    | exact Hasks ].
Qed.

(* ======================================================================== *)
(* 4. The statement, at the states of record                                *)
(* ======================================================================== *)

(* The twelve calls of the walk keep the states of record: each is in
   the list of record. *)
Lemma record_loop_keeps (starts : run_start -> Prop) :
  loop_keeps (record_states starts).
Proof.
  constructor.
  - intro params'.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Bound_parameters.to_list p))
      params'
      using (in_list calls_Bound_parameters).
  - keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Flambda_features.check_invariants p))
      tt
      using (in_list calls_Flambda_features).
  - intro p.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_parameter.name p))
      p
      using (in_list calls_Bound_parameter).
  - intro p.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_parameter.kind p))
      p
      using (in_list calls_Bound_parameter).
  - intro ks.
    keeps_by
      (mk_call _ _ (fun p => K.With_subkind.has_useful_subkind_info p)) ks
      using (in_list calls_Flambda_kind).
  - intro ks.
    keeps_by (mk_call _ _ (fun p => K.With_subkind.kind p)) ks
      using (in_list calls_Flambda_kind).
  - intro te.
    keeps_by (mk_call _ _ (fun p => T.Typing_env.machine_width p)) te
      using (in_list calls_Flambda2_types).
  - intros am w ks.
    keeps_by
      (mk_call _ _
         (fun p => T.unknown_with_subkind (F (F p)) (S (F p)) (S p)))
      (am, w, ks)
      using (in_list calls_Flambda2_types).
  - intros te ty1 ty2.
    keeps_by (mk_call _ _ (fun p => T.meet (F (F p)) (S (F p)) (S p)))
      (te, ty1, ty2)
      using (in_list calls_Flambda2_types).
  - intro k.
    keeps_by (mk_call _ _ (fun p => T.bottom p)) k
      using (in_list calls_Flambda2_types).
  - intros te nm ty.
    keeps_by
      (mk_call _ _
         (fun p => T.Typing_env.add_equation (F (F p)) (S (F p)) (S p)))
      (te, nm, ty)
      using (in_list calls_Flambda2_types).
  - intro r.
    keeps_by
      (mk_call _ _
         (fun r : SimplifyPort.decl.Or_bottom.t (T.t * T.Typing_env.t) =>
            ret
              match r with
              | SimplifyPort.decl.Or_bottom.Ok x1 => Some x1
              | _ => None
              end))
      r
      using (in_values values_Or_bottom).
Qed.

Theorem equations_on_params_states : equations_on_params_states_statement.
Proof.
  intros starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP.
  exact
    (add_equations_on_params_ok (record_states starts) Rs X J tv vr tnm nmr
       (reached_stays_laws list_of_record (simplify_start starts)
          (simplify_seed starts))
       F FV FN (record_loop_keeps starts) HM HQ HS HP).
Qed.

(* ====================================================================== *)
(* A LATER PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [equations_names_states], WAS WRITTEN AS A FILE OF
   ITS OWN: it has its head comment, the files that it requires, and its
   text. Where its head comment says "this file", it speaks of this
   part. *)

(* THE SECOND STATEMENT OF THE
   UNIT OF THE EQUATIONS ON THE PARAMETERS OF A CONTINUATION
   ([equations_names_states_statement],
   SimplifyJoinEquationsStatementsSpec.v), PROVED: the walk of
   SimplifyJoinEquationsStatementsProofs.v again, with the second
   nest beside the first at each call ([later_both]) and, of the
   environment that each meet and each equation answers, that it
   knows no new name.

   WHAT THE WALK USES is what the first walk uses, and of the second
   nest the premise of each call: that a meet and an equation add no
   name is asked of every reading; the walk applies it to the
   witness of the claim. WHERE "THIS STATE FOLLOWS THE ANCHOR" COMES
   FROM is the same: the two nests have the same anchors. The first
   call is made at the state after the list of the parameters is
   taken, which follows the state of the call of the text by the
   keeping of that one call of the list; every other call is made at
   the very state that its anchor is ([stays] is reflexive).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypeWellFormedSpec
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Flambda2_types Flambda_features Flambda_kind Name Or_bottom Target_system
  Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyJoinEquationsProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyEquationClaimsPortSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinParametersPortSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinEquationsStatementsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The equation of a step, with the names                                *)
(* ======================================================================== *)

(* The equation of a step of the loop ([equation_step_later]), with the
   names: the environment that it answers knows no name that the
   environment of the start of the step did not; and then the rest
   [k] of the loop from the state after, at which the two nests of
   the rest are anchored. *)
Lemma equation_step_names_later (St : states) (Rs : ocaml_state -> readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop) (HQ : equation_sound_claims St Rs tnm nmr)
    {B : Type} (bps : list SimplifyPort.decl.Bound_parameter.t)
    (tys : list T.t) (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
    (ty1 : T.t) (tenv tenv1 : Typing_env.t) (i : item) (t1 : flambda_type)
    (k : T.Typing_env.t -> M B) (Q : B -> ocaml_state -> Prop) (n : nat)
    (sa s : ocaml_state) :
  call_keeps St (te1, nm, ty1) (T.Typing_env.add_equation te1 nm ty1) ->
  ok St s ->
  stays St sa s ->
  held St s (te1, nm, ty1) ->
  env_reads (Rs s) te1 tenv1 ->
  reads_at tnm nmr s nm (Name_var (fst (fst i))) ->
  type_reads (Rs s) ty1 t1 ->
  typing_env_fits tenv1 ->
  type_fits tenv1 t1 ->
  shown tenv (fun statics valuation => item_holds statics valuation i) tenv1
    (fun statics valuation =>
       exists v : value,
         FlambdaMapSpec.lookup (fst (fst i)) valuation = Some v
         /\ type_satisfied statics valuation v t1
         /\ type_tags_of_blocks valuation t1) ->
  no_new_name tenv tenv1 ->
  equation_keeps_calls St Rs te1 nm ty1 sa
  /\ equation_terms_calls St Rs te1 nm ty1 sa
  /\ later_ok St sa (te1, nm, ty1) (T.Typing_env.add_equation te1 nm ty1)
       (fun _ te' sb => loop_asks_calls St Rs te' bps tys sb) ->
  equation_adds_no_name_calls St Rs te1 nm ty1 sa
  /\ later_ok St sa (te1, nm, ty1) (T.Typing_env.add_equation te1 nm ty1)
       (fun _ te' sb => loop_adds_no_name_calls St Rs te' bps tys sb) ->
  (forall (te' : T.Typing_env.t) (s' : ocaml_state) (tenv' : Typing_env.t),
     ok St s' -> held St s' te' -> grows St s s' -> stays St s s' ->
     env_reads (Rs s') te' tenv' ->
     shown tenv (fun statics valuation => item_holds statics valuation i)
       tenv' (fun _ _ => True) ->
     loop_asks_calls St Rs te' bps tys s' ->
     no_new_name tenv tenv' ->
     loop_adds_no_name_calls St Rs te' bps tys s' ->
     wp (k te') Q any_exn n s') ->
  wp (bind (T.Typing_env.add_equation te1 nm ty1) k) Q any_exn n s.
Proof.
  intros K Hok Hsa Hx Hte1 Hnm Hty1 Hfits Htfits Hbefore Hnn
    [Hkeeps [Hterms Hrest]] [Hno Hrestn] Hk.
  apply
    (wp_step2 St (te1, nm, ty1) _ k _ _ Q n s K Hok Hx
       (wp_and _ _ _ n s
          (equation_sound_shown_later St Rs Dn tnm nmr HQ te1 nm ty1 tenv1
             (fst (fst i)) t1 sa Hfits Htfits Hkeeps Hterms n s Hok Hsa Hx)
          (Hrest n s Hok Hsa Hx))
       (wp_and _ _ _ n s (Hno n s Hok Hsa Hx) (Hrestn n s Hok Hsa Hx))).
  intros te' s' [Hshown Hasks] [Hno' Hnames] Hok' Hte' Hg Hst.
  destruct (Hshown Hte1 Hnm Hty1) as (tenv' & Hr & Hsh).
  apply
    (Hk te' s' tenv' Hok' Hte' Hg Hst Hr
       (shown_trans tenv tenv1 tenv' _ _ _ Hbefore Hsh) Hasks);
    [ | exact Hnames].
  intros nme Hn. exact (Hnn nme (Hno' tenv1 tenv' Hte1 Hr nme Hn)).
Qed.

(* ======================================================================== *)
(* 2. The loop, over any record of states whose calls keep                  *)
(* ======================================================================== *)

Lemma add_equations_on_params_names_ok (St : states)
    (Rs : ocaml_state -> readings) (X : expr_readings) (J : join_readings)
    {Dv Dn : Type} (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop) :
  stays_laws St -> type_env_follow St Rs -> view_follows St tv ->
  view_follows St tnm -> loop_keeps St ->
  meet_claims St Rs ->
  equation_sound_claims St Rs tnm nmr ->
  subkind_claims St Rs (subkind_of X) ->
  parameter_claims St Rs X J tv vr tnm nmr ->
  forall (te : T.Typing_env.t) (is_recursive : bool)
    (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
    (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple),
    if_returns_okp St
      (equations_names_start St Rs X J tv vr te params' tys tenv params
         kinds args)
      (te, params', tys)
      (SimplifyPort.Join_points.add_equations_on_params te is_recursive
         params' tys)
      (fun _ te' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') te' tenv'
           /\ equations_added tenv params kinds args tenv'
           /\ no_new_name tenv tenv').
Proof.
  intros L F FV FN HK HM HQ HS HP te is_recursive params' tys tenv params
    kinds args n s0 Hok0
    [(Hte & [Hparams Hkinds] & Hargs & (Hfits & Hknown & Htys) & Hasks)
       Hadds]
    Hx.
  held_split L.
  destruct (arg_types_split (Rs s0) tys args Hargs) as (ts & Hts & Halias).
  (* The codes of the inputs of the calls at which the two nests are
     joined. *)
  pose (cp := dcode_of SimplifyPort.decl.Bound_parameter.t).
  pose (cks := dcode_of K.With_subkind.t).
  pose (cte := dcode_of T.Typing_env.t).
  pose
    (cu :=
       dcode_of
         (option SimplifyPort.decl.Alloc_mode.For_types.t
          * SimplifyPort.decl.Target_system.Machine_width.t
          * K.With_subkind.t)).
  pose (cm := dcode_of (T.Typing_env.t * T.t * T.t)).
  pose (ckd := dcode_of K.t).
  unfold SimplifyPort.Join_points.add_equations_on_params.
  walk L (k_to_list St HK params')
    with (params_to_list_ok St Rs X J tv vr tnm nmr HP params')
    as bps s1 Hbps.
  cbv zeta.
  rewrite <- Hbps in Hparams, Hkinds, Hasks, Hadds. clear Hbps.
  (* The variables of the parameters read the same at the state after
     the list is taken. *)
  assert
    (Hvars :
       Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x) bps
         params).
  { revert Hparams. apply Forall2_impl. intros p x Hpx.
    apply (reads_at_stays St _ _ _ tv vr s0 s1 _ x FV); [stays_chain L | ].
    exact Hpx. }
  clear Hparams.
  pose proof
    (items_fit (Rs s0) tenv params kinds tys ts args Hknown Htys Hts Halias)
    as Hitems.
  apply
    (wp_weaken _
       (fun te' s' =>
          exists tenv' : Typing_env.t,
            env_reads (Rs s') te' tenv'
            /\ added tenv (items_of params kinds ts) tenv'
            /\ no_new_name tenv tenv')
       _ any_exn any_exn);
    [ | intros te' s' (tenv' & Hte' & Hadded & Hnn); exists tenv';
        split; [exact Hte' | split; [ | exact Hnn]];
        exact
          (added_equations_added tenv tenv' _ kinds ts args Halias Hitems
             Hadded)
      | intros e s' H'; exact H'].
  match goal with
  | |- wp (?F _ _ _) _ _ _ _ => set (loop := F)
  end.
  (* THE LOOP, from a state [s] that follows the anchor [sx] of its two
     nests. *)
  assert
    (Hloop :
       forall bps0 : list SimplifyPort.decl.Bound_parameter.t,
         held St s1 bps0 ->
         forall (xs : list variable) (tys1 : list T.t)
           (te0 : T.Typing_env.t) (tenv0 : Typing_env.t)
           (kinds0 : list (flambda_kind * param_subkind))
           (ts0 : list flambda_type) (sx s : ocaml_state),
           ok St s -> stays St s1 s -> grows St s1 s -> stays St sx s ->
           held St s te0 ->
           held St s tys1 -> env_reads (Rs s) te0 tenv0 ->
           typing_env_fits tenv0 ->
           Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x)
             bps0 xs ->
           Forall2
             (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
             bps0 kinds0 ->
           Forall2 (type_reads (Rs s)) tys1 ts0 ->
           Forall (item_fits tenv0) (items_of xs kinds0 ts0) ->
           loop_asks_calls St Rs te0 bps0 tys1 sx ->
           loop_adds_no_name_calls St Rs te0 bps0 tys1 sx ->
           wp (loop te0 bps0 tys1)
             (fun te' s' =>
                exists tenv' : Typing_env.t,
                  env_reads (Rs s') te' tenv'
                  /\ added tenv0 (items_of xs kinds0 ts0) tenv'
                  /\ no_new_name tenv0 tenv')
             any_exn n s).
  { clear Hasks Hadds Hitems Hkinds Hknown Htys Hts Halias Hargs Hte Hfits
      Hvars.
    induction bps0 as [ | p bps0 IH];
      intros Hbps0 xs tys1 te0 tenv0 kinds0 ts0 sx s Hsok Hst Hgr Hstx Hte0h
        Htys1h Hte0 Hfits0 Hxs0 Hkinds0 Hts0 Hitems0 Hasks0 Hadds0.
    - (* No parameter is left. *)
      inversion Hxs0; subst.
      unfold loop. cbv beta iota. unfold seq.
      walk L (k_check St HK) as b sa.
      match goal with
      | |- context [if ?c then _ else _] => destruct c
      end.
      + (* The check of the numbers fails: the function stops. *)
        apply wp_never_returns; [ | intros e s'; exact I].
        apply bind_first_never. apply bind_first_never.
        apply bind_second_never. intros a sb b0 sc.
        apply fatal_errorf_args_never_returns.
      + apply wp_bind. apply wp_ret. apply wp_ret.
        exists tenv0. split; [carry_te F L Hte0 | ].
        split; [exact (added_nil tenv0 Hfits0) | intros nme Hn; exact Hn].
    - unfold loop. cbv beta iota. fold loop.
      apply held_params_cons in Hbps0. destruct Hbps0 as [Hp Hbps0].
      destruct tys1 as [ | ty tys1]; cbv beta iota.
      + (* More parameters than types: the function stops. *)
        apply wp_never_returns; [ | intros e s'; exact I].
        apply bind_second_never. intros a sa b sb.
        apply fatal_errorf_args_never_returns.
      + apply held_types_cons in Htys1h. destruct Htys1h as [Htyh Htys1h].
        inversion Hkinds0 as [ | p0 k bps1 kinds' Hk Hkinds']; subst.
        inversion Hts0 as [ | ty0 t tys0 ts' Ht Hts']; subst.
        inversion Hxs0 as [ | p1 x bps2 xs' Hx Hxs']; subst.
        cbn [items_of] in Hitems0 |- *.
        inversion Hitems0 as [ | i items Hi Hitems']; subst.
        cbn [loop_asks_calls] in Hasks0. cbv beta zeta in Hasks0.
        cbn [loop_adds_no_name_calls] in Hadds0. cbv beta zeta in Hadds0.
        destruct k as [k sk].
        destruct Hi as (Hknown & Htfits & Hkind & Htags).
        cbn [fst snd] in Hknown, Htfits, Hkind, Htags.
        (* The rest of the loop, from the state [s'] after the equation:
           its two nests are anchored at [s'], which follows itself. *)
        assert
          (Hrest :
             forall sy : ocaml_state,
               stays St s sy -> grows St s sy ->
               forall (te' : T.Typing_env.t) (s' : ocaml_state)
                 (tenv' : Typing_env.t),
                 ok St s' -> held St s' te' -> grows St sy s' ->
                 stays St sy s' -> env_reads (Rs s') te' tenv' ->
                 shown tenv0
                   (fun statics valuation =>
                      item_holds statics valuation (x, (k, sk), t))
                   tenv' (fun _ _ => True) ->
                 loop_asks_calls St Rs te' bps0 tys1 s' ->
                 no_new_name tenv0 tenv' ->
                 loop_adds_no_name_calls St Rs te' bps0 tys1 s' ->
                 wp (loop te' bps0 tys1)
                   (fun te'' s'' =>
                      exists tenv'' : Typing_env.t,
                        env_reads (Rs s'') te'' tenv''
                        /\ added tenv0
                             ((x, (k, sk), t) :: items_of xs' kinds' ts')
                             tenv''
                        /\ no_new_name tenv0 tenv'')
                   any_exn n s').
        { intros sy Hsy Hgy te' s' tenv' Hok' Hte'h Hg' Hst' Hte' Hstep
            Hasks' Hnn' Hadds'.
          pose proof (stays_trans St L s sy s' Hsy Hst') as Hss'.
          pose proof (grows_trans St s sy s' Hgy Hg') as Hgs'.
          eapply wp_weaken;
            [ apply (IH Hbps0 xs' tys1 te' tenv' kinds' ts' s' s' Hok');
              [ exact (stays_trans St L s1 s s' Hst Hss')
              | exact (grows_trans St s1 s s' Hgr Hgs')
              | exact (stays_refl St L s')
              | exact Hte'h
              | exact (held_later St s s' tys1 Htys1h Hgs')
              | exact Hte'
              | exact (proj1 (proj1 Hstep))
              | exact Hxs'
              | exact Hkinds'
              | exact (types_read_later St Rs F s s' tys1 ts' Hss' Htys1h Hts')
              | exact
                  (Forall_weaken _ _ _
                     (fun i Hi =>
                        item_fits_kept tenv0 tenv' i (proj1 Hstep) Hi)
                     Hitems')
              | exact Hasks'
              | exact Hadds' ]
            | intros te'' s'' (tenv'' & Hte'' & Hadded & Hnn''); exists tenv'';
              split; [exact Hte'' | ];
              split;
                [exact
                   (added_cons tenv0 tenv' tenv'' _ _ Hitems' Hstep Hadded)
                | intros nme Hn; exact (Hnn' nme (Hnn'' nme Hn))]
            | intros e s'' H'; exact H' ]. }
        walk2 L (k_name St HK p)
          with (param_name_ok St Rs X J tv vr tnm nmr HP p)
          and (later_both St sx cp _ _ _ _ Hasks0 Hadds0)
          as nm sa Hnm Hboth.
        destruct Hboth as [Hasks1 Hadds1].
        (* The name reads, at the state after, as the variable of the
           parameter; and so it does later. *)
        assert (Hnm1 : reads_at tnm nmr sa nm (Name_var x)).
        { apply Hnm.
          exact (reads_at_stays St _ _ _ tv vr s1 s _ x FV Hst Hx). }
        walk2 L (k_kind St HK p)
          with (param_kind_ok St Rs X J tv vr tnm nmr HP p)
          and (later_both St sa cp _ _ _ _ Hasks1 Hadds1)
          as ks sb Hks Hboth.
        destruct Hboth as [Hasks2 Hadds2].
        subst ks.
        walk L (k_useful St HK _)
          with (later_both St sb cks _ _ _ _ Hasks2 Hadds2)
          as useful sc Hboth.
        destruct Hboth as [Hasks3 Hadds3].
        assert
          (Hnm_at :
             forall sy : ocaml_state,
               stays St sa sy -> reads_at tnm nmr sy nm (Name_var x)).
        { intros sy Hsy.
          exact (reads_at_stays St _ _ _ tnm nmr sa sy nm _ FN Hsy Hnm1). }
        destruct useful; cbv beta iota in Hasks3, Hadds3 |- *.
        * (* Its subkind says something: a meet, then an equation. *)
          walk2 L (k_raw St HK _)
            with (subkind_kind_ok St Rs X J tv vr tnm nmr HP _ k sk Hk)
            and (later_both St sc cks _ _ _ _ Hasks3 Hadds3)
            as raw_kind sd Hraw Hboth.
          destruct Hboth as [Hasks4 Hadds4].
          walk L (k_width St HK te0)
            with (later_both St sd cte _ _ _ _ Hasks4 Hadds4)
            as width se Hboth.
          destruct Hboth as [[Hwidth Hasks5] Hadds5]. subst width.
          walk2 L (k_unknown St HK None _ _)
            with
              (subkind_type_witness_ok St Rs (subkind_of X) HS None _ k sk
                 Hk)
            and (later_both St se cu _ _ _ _ Hasks5 Hadds5)
            as ty_kind sf Hun Hboth.
          destruct Hun as (t1 & Ht1 & Hkind1 & _ & Hnames & Hwf1 & Hvalues).
          destruct Hboth as [[Hmk [Hmt Hasks6]] [Hmn Hadds6]].
          assert (Hasked : meet_asked (Rs sf) te0 ty_kind ty tenv0 t1 t).
          { split; [carry_te F L Hte0 | ]. split; [exact Ht1 | ].
            split; [carry_te F L Ht | ].
            split; [exact Hfits0 | ].
            split; [exact (names_nothing_fits tenv0 t1 Hnames Hwf1) | ].
            split; [exact Htfits | ]. rewrite Hkind1, Hkind. reflexivity. }
          walk2 L (k_meet St HK te0 ty_kind ty)
            with
              (meet_shown_later St Rs HM te0 ty_kind ty tenv0 t1 t x sf
                 Hknown Hmk Hmt)
            and
              (later_both St sf cm _ _ _ _ Hasks6
                 (later_both St sf cm _ _ _ _ Hmn Hadds6))
            as answer sg Hans Hboth.
          destruct Hboth as (Hasks7 & Hmn' & Hadds7).
          specialize (Hans Hasked).
          destruct answer as [[meet_ty te1] | ];
            cbv beta iota in Hans, Hasks7, Hadds7 |- *.
          -- destruct Hans as (t' & tenv1 & Ht' & Hte1 & Hfits' & Hshown).
             match goal with
             | Hh : held St sg (SimplifyPort.decl.Or_bottom.Ok _) |- _ =>
                 destruct
                   (held_ok_parts St HK sg meet_ty te1 ltac:(assumption) Hh)
                   as [Hmth Hte1h]
             end.
             eapply
               (equation_step_names_later St Rs _ tnm nmr HQ bps0 tys1 te1
                  nm meet_ty tenv0 tenv1 (x, (k, sk), t) t' _ _ n sg sg
                  (k_add St HK te1 nm meet_ty));
               [ assumption
               | stays_chain L
               | held_solve L
               | exact Hte1
               | apply Hnm_at; stays_chain L
               | exact Ht'
               | exact (proj1 (proj1 Hshown))
               | exact Hfits'
               |
               | exact
                   (Hmn' meet_ty te1 tenv0 tenv1 eq_refl (proj1 Hasked) Hte1)
               | exact Hasks7
               | exact Hadds7
               | apply Hrest; [stays_chain L | grows_chain] ].
             refine (shown_weaken tenv0 tenv1 _ _ _ _ _ _ Hshown).
             ++ intros statics valuation _ _ _ (v & Hv & Hvk & Hat & Hvt).
                exists v. split; [exact Hv | ].
                split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                split; [exact Hvt | ].
                destruct Hnames as (_ & _ & Hnotags & _).
                split; [exact (no_tags valuation t1 Hnotags) | ].
                exact (no_tags valuation t Htags).
             ++ intros statics valuation H'. exact H'.
          -- (* The meet is bottom: no valuation is as asked. *)
             walk2 L (k_bottom St HK raw_kind)
               with (bottom_reads_ok St Rs X J tv vr tnm nmr HP raw_kind)
               and (later_both St sg ckd _ _ _ _ Hasks7 Hadds7)
               as ty_bottom sh Hbot Hboth.
             destruct Hboth as [Hasks8 Hadds8].
             eapply
               (equation_step_names_later St Rs _ tnm nmr HQ bps0 tys1 te0
                  nm ty_bottom tenv0 tenv0 (x, (k, sk), t)
                  (bottom (kind_of raw_kind)) _ _ n sh sh
                  (k_add St HK te0 nm ty_bottom));
               [ assumption
               | stays_chain L
               | held_solve L
               | carry_te F L Hte0
               | apply Hnm_at; stays_chain L
               | exact Hbot
               | exact Hfits0
               | exact (bottom_fits tenv0 _)
               |
               | intros nme Hn; exact Hn
               | exact Hasks8
               | exact Hadds8
               | apply Hrest; [stays_chain L | grows_chain] ].
             apply
               (shown_weaken tenv0 tenv0 (fun _ _ => False) _
                  (fun _ _ => False) _);
               [ | intros statics valuation H'; destruct H'
                 | exact (shown_same tenv0 (fun _ _ => False) Hfits0)].
             intros statics valuation Hvalid Hsat Htagsv
               (v & Hv & Hvk & Hat & Hvt).
             apply (Hans statics valuation v).
             ++ destruct Hnames as (_ & _ & Hnotags & _).
                split; [exact Hvalid | split; [exact Hsat | ]].
                split; [exact Htagsv | ].
                split; [exact (no_tags valuation t1 Hnotags) | ].
                exact (no_tags valuation t Htags).
             ++ split; [exact (Hvalues statics valuation v Hvk Hat) | ].
                exact Hvt.
        * (* Its subkind says nothing: the equation. *)
          eapply
            (equation_step_names_later St Rs _ tnm nmr HQ bps0 tys1 te0 nm
               ty tenv0 tenv0 (x, (k, sk), t) t _ _ n sc sc
               (k_add St HK te0 nm ty));
            [ assumption
            | stays_chain L
            | held_solve L
            | carry_te F L Hte0
            | apply Hnm_at; stays_chain L
            | carry_te F L Ht
            | exact Hfits0
            | exact Htfits
            |
            | intros nme Hn; exact Hn
            | exact Hasks3
            | exact Hadds3
            | apply Hrest; [stays_chain L | grows_chain] ].
          refine
            (shown_weaken tenv0 tenv0 _ _ _ _ _ _
               (shown_same tenv0
                  (fun statics valuation =>
                     item_holds statics valuation (x, (k, sk), t))
                  Hfits0)).
          -- intros statics valuation _ _ _ H'. exact H'.
          -- intros statics valuation (v & Hv & _ & _ & Hvt).
             exists v. split; [exact Hv | split; [exact Hvt | ]].
             exact (no_tags valuation t Htags). }
  apply (Hloop bps ltac:(assumption) params tys te tenv kinds ts s0 s1);
    [ assumption
    | stays_chain L
    | grows_chain
    | stays_chain L
    | held_solve L
    | held_solve L
    | carry_te F L Hte
    | exact Hfits
    | exact Hvars
    | exact Hkinds
    | apply (types_read_later St Rs F s0 s1 tys ts);
      [stays_chain L | held_solve L | exact Hts]
    | exact Hitems
    | exact Hasks
    | exact Hadds ].
Qed.

(* ======================================================================== *)
(* 3. The statement, at the states of record                                *)
(* ======================================================================== *)

Theorem equations_names_states : equations_names_states_statement.
Proof.
  intros starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP.
  exact
    (add_equations_on_params_names_ok (record_states starts) Rs X J tv vr tnm
       nmr
       (reached_stays_laws list_of_record (simplify_start starts)
          (simplify_seed starts))
       F FV FN (record_loop_keeps starts) HM HQ HS HP).
Qed.

(* ====================================================================== *)
(* THE LAST PART OF THIS FILE, FROM HERE TO THE END, WAS WRITTEN AS A
   FILE OF ITS OWN: it has its head comment, the files that it requires,
   and its text. Where its head comment says "this file", it speaks of
   this part. *)

(* A DRAFT, ON THE KIT OF CODES. THE TWO STATEMENTS OF THE UNIT OF THE
   EQUATIONS ON THE PARAMETERS OF A CONTINUATION, EACH WITH ITS WHOLE
   PREMISE AS ONE DEFINITION OVER A MACHINE
   ([equations_on_params_machine_statement],
   [equations_names_machine_statement],
   SimplifyJoinEquationsStatementsSpec.v), PROVED.

   WHAT IS PROVED.
   - [port_equations_groups_iff]: the instance, at the machine of
     the text, of what both statements take of the laws and of the
     claims is the premises of the statements at the states of
     record, one by one (the law by the kit's equivalence
     [type_env_follow_iff]; each group by its own, proved in the
     files of proofs beside the groups).
   - [equations_machine_statement_iff],
     [equations_names_machine_statement_iff]: each statement with
     the one premise is the statement at the states of record: the
     premises are the same, said as one definition.
   - [equations_on_params_machine], [equations_names_machine]: THE
     TWO STATEMENTS WITH THE ONE PREMISE, from the two theorems at
     the states of record.
   THE COMPUTATION AND THE CONCLUSION of each statement are at the
   machine of the text: these are not statements of every machine.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Alloc_mode Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Or_bottom Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyEnvironmentsPortSpec SimplifyEnvironmentsPortProofs
  SimplifyJoinParametersPortSpec SimplifyJoinParametersPortProofs
  SimplifyJoinEquationsPremiseSpec SimplifyJoinEquationsStatesSpec
  SimplifyJoinEquationsStatesProofs SimplifyJoinEquationsStatementsSpec.
Import ListNotations.

Theorem port_equations_groups_iff : port_equations_groups_iff_statement.
Proof.
  intros St Rs X J Dv Dn tv vr tnm nmr.
  unfold port_equations_groups, gequations_groups.
  split; intros (H0 & H1 & H2 & H3 & H4 & H5 & H6).
  - split; [exact (proj2 (type_env_follow_iff St Rs) H0) | ].
    split; [exact H1 | split; [exact H2 | ]].
    split; [exact (proj1 (port_meet_claims_iff St Rs) H3) | ].
    split.
    { exact (proj1 (port_equation_sound_claims_iff St Rs Dn tnm nmr) H4). }
    split.
    { exact (proj1 (port_subkind_claims_iff St Rs (subkind_of X)) H5). }
    exact
      (proj1 (port_parameter_claims_iff St Rs X J Dv Dn tv vr tnm nmr) H6).
  - split; [exact (proj1 (type_env_follow_iff St Rs) H0) | ].
    split; [exact H1 | split; [exact H2 | ]].
    split; [exact (proj2 (port_meet_claims_iff St Rs) H3) | ].
    split.
    { exact (proj2 (port_equation_sound_claims_iff St Rs Dn tnm nmr) H4). }
    split.
    { exact (proj2 (port_subkind_claims_iff St Rs (subkind_of X)) H5). }
    exact
      (proj2 (port_parameter_claims_iff St Rs X J Dv Dn tv vr tnm nmr) H6).
Qed.

Theorem equations_machine_statement_iff : equations_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP te
      is_recursive params' tys tenv params kinds args n s Hok Hstart Hheld.
    apply
      (H starts Rs X J Dv Dn tv vr tnm nmr te is_recursive params' tys tenv
         params kinds args n s).
    unfold port_equations_premise, gequations_premise.
    split.
    { exact
        (proj2 (port_equations_groups_iff _ Rs X J Dv Dn tv vr tnm nmr)
           (conj F (conj FV (conj FN (conj HM (conj HQ (conj HS HP))))))). }
    split; [exact Hok | split; [exact Hheld | ]].
    exact
      (proj2
         (port_equations_start_iff _ Rs X J Dv tv vr te params' tys tenv
            params kinds args s)
         Hstart).
  - intros H starts Rs X J Dv Dn tv vr tnm nmr te is_recursive params' tys
      tenv params kinds args n s Hprem.
    unfold port_equations_premise, gequations_premise in Hprem.
    destruct Hprem as (G & Hok & Hheld & Hstart).
    destruct (proj1 (port_equations_groups_iff _ Rs X J Dv Dn tv vr tnm nmr) G)
      as (F & FV & FN & HM & HQ & HS & HP).
    exact
      (H starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP te
         is_recursive params' tys tenv params kinds args n s Hok
         (proj1
            (port_equations_start_iff _ Rs X J Dv tv vr te params' tys tenv
               params kinds args s)
            Hstart)
         Hheld).
Qed.

Theorem equations_names_machine_statement_iff : equations_names_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP te
      is_recursive params' tys tenv params kinds args n s Hok Hstart Hheld.
    apply
      (H starts Rs X J Dv Dn tv vr tnm nmr te is_recursive params' tys tenv
         params kinds args n s).
    unfold port_equations_names_premise, gequations_names_premise.
    split.
    { exact
        (proj2 (port_equations_groups_iff _ Rs X J Dv Dn tv vr tnm nmr)
           (conj F (conj FV (conj FN (conj HM (conj HQ (conj HS HP))))))). }
    split; [exact Hok | split; [exact Hheld | ]].
    exact
      (proj2
         (port_equations_names_start_iff _ Rs X J Dv tv vr te params' tys
            tenv params kinds args s)
         Hstart).
  - intros H starts Rs X J Dv Dn tv vr tnm nmr te is_recursive params' tys
      tenv params kinds args n s Hprem.
    unfold port_equations_names_premise, gequations_names_premise in Hprem.
    destruct Hprem as (G & Hok & Hheld & Hstart).
    destruct (proj1 (port_equations_groups_iff _ Rs X J Dv Dn tv vr tnm nmr) G)
      as (F & FV & FN & HM & HQ & HS & HP).
    exact
      (H starts Rs X J Dv Dn tv vr tnm nmr F FV FN HM HQ HS HP te
         is_recursive params' tys tenv params kinds args n s Hok
         (proj1
            (port_equations_names_start_iff _ Rs X J Dv tv vr te params' tys
               tenv params kinds args s)
            Hstart)
         Hheld).
Qed.

(* THE FIRST STATEMENT WITH THE ONE PREMISE. *)
Theorem equations_on_params_machine : equations_on_params_machine_statement.
Proof.
  exact (proj2 equations_machine_statement_iff equations_on_params_states).
Qed.

(* THE SECOND STATEMENT WITH THE ONE PREMISE. *)
Theorem equations_names_machine : equations_names_machine_statement.
Proof.
  exact (proj2 equations_names_machine_statement_iff equations_names_states).
Qed.
