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


(* The proof of the statement of SimplifyReifyBindsSpec.v. Nothing here
   needs review but that the theorem has the statement of its name.
   Nothing is assumed in this file: the readings, the groups of
   contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of
   the compiler: it steps through the Rocq text of Simplify by the
   names of that text, and writes out no function of it.

   The way: the text of [try_to_reify] is stepped through once, for
   all the answers of [T.reify]. The accumulator reads as the
   environment after the binding, so the type that [TE.find] returns
   reads as the type that that environment finds for the variable.
   The two functions that the text gives [T.reify] are taken from the
   goal and are not written here. Then, by the answer:
   - an answer to lift where the text does not lift, an answer that
     nothing is known, and a [Simple] that is the variable: the text
     returns the pair given;
   - Invalid: the type found has no value, and the model's lemma
     [reified_invalid_no_value] gives, of every [Let] that the
     environment follows, the premise of the rule of a [Let] that
     goes wrong;
   - another [Simple]: [DE.add_equation_on_variable] and
     [DA.with_denv] run as their texts; the claims of the equation
     give the one environment that the accumulator returned reads as,
     and the text of [DA.with_denv] leaves the record of the uses;
     the model's lemmas [reified_simple_does_as] and
     [let_starts_after_alias] give the two facts about every [Let]
     that the environment follows. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaMeetEnvProofs.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  FlambdaModelTagsSpec FlambdaModelArgumentFitsProofs SimplifyBindingProofs
  FlambdaModelReifyRunsProofs SimplifyReifyBindsSpec.
Import ListNotations.

Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.

(* [T.reify]: what the four claims say of its answer, together, with
   what else is known of it ([rest]). *)
Lemma reify_step (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (HR : reification R X name_of var_of kind_of) (te : T.Typing_env.t)
    (f g : SimplifyPort.decl.Variable_.t -> M bool) (ty : T.t)
    (tenv : Typing_env.t) (t : flambda_type)
    (rest : T.reification_result -> Prop) :
  env_reads R te tenv ->
  type_reads R ty t ->
  well_formed_input tenv t ->
  if_returns (T.reify te f g te ty) rest ->
  if_returns (T.reify te f g te ty)
    (fun answer =>
       rest answer
       /\ (forall s : Simple.t,
             answer = T.Simple s ->
             exists s_m : simple,
               simple_reads R s s_m
               /\ Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true
               /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t)
               /\ only_value_of tenv t s_m)
       /\ (answer = T.Invalid_ -> no_value_of tenv t)).
Proof.
  intros Henv Hty Hwf Hrest.
  pose proof (reify_simple_reads R X name_of var_of kind_of HR te f g ty tenv t
                Henv Hty Hwf) as H1.
  pose proof (reify_simple_in_terms R X name_of var_of kind_of HR te f g ty
                tenv t Henv Hty Hwf) as H2.
  pose proof (reify_simple_only_value R X name_of var_of kind_of HR te f g ty
                tenv t Henv Hty Hwf) as H3.
  pose proof (reify_invalid R X name_of var_of kind_of HR te f g ty tenv t
                Henv Hty Hwf) as H4.
  eapply if_returns_weaken;
    [exact
       (if_returns_conj _ _ _ H1
          (if_returns_conj _ _ _ H2
             (if_returns_conj _ _ _ H3 (if_returns_conj _ _ _ H4 Hrest)))) | ].
  intros answer (L1 & L2 & L3 & L4 & L5). cbv beta in *.
  split; [exact L5 | ]. split; [ | exact L4].
  intros s Hs. destruct (L1 s Hs) as (s_m & Hreads). exists s_m.
  destruct (L2 s s_m Hs Hreads) as (Hmem & Hkind).
  exact (conj Hreads (conj Hmem (conj Hkind (L3 s s_m Hs Hreads)))).
Qed.

Theorem try_to_reify_binds : try_to_reify_binds_statement.
Proof.
  intros R X name_of var_of kind_of subkind_of HT HD HE HR dacc dbg term x
    kind_c allow_lifting tenv1 x_m Hacc Hx Hscope Hfits Hasks.
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X HT dacc tenv1 s0 Hacc) as Henv.
  destruct Hx as (Hxvar & _).
  unfold reify_binds_asks in Hasks.
  unfold SimplifyPort.lifting.Reification.try_to_reify.
  (* The name mode, the variable, the environment. *)
  m_with Hasks as mode Hmode.
  m_with (if_returns_conj _ _ _ Hxvar Hmode) as v Hv.
  cbv beta in Hv. destruct Hv as (Hvx & Hv).
  m_with (if_returns_conj _ _ _ (rat_ret _ _ _ (text_da_denv X HT dacc)) Hv)
    as denv Hdenv.
  cbv beta in Hdenv. destruct Hdenv as (Hdenv_is & Hdenv). subst denv.
  (* The type found. *)
  m_assoc.
  m_with (if_returns_conj _ _ _
            (variable_name R name_of var_of kind_of HD v) Hdenv)
    as nm Hnm.
  cbv beta in Hnm. destruct Hnm as (Hname & Hnm). rewrite Hvx in Hname.
  m_assoc.
  m_with (if_returns_conj _ _ _
            (rat_ret _ _ _ (text_de_typing_env X HT _)) Hnm)
    as te Hte.
  cbv beta in Hte. destruct Hte as (Hte_is & Hte). subst te.
  m_with (if_returns_conj _ _ _
            (find_reads R X name_of var_of kind_of HR _ nm kind_c tenv1
               (Name_var x_m) Henv Hname
               (mem_at_a_mode tenv1 Name_mode.normal (Name_var x_m) Hscope))
            Hte)
    as ty Hty.
  cbv beta in Hty. destruct Hty as ((t & Hfind & Htyreads) & Hty).
  m_with (if_returns_conj _ _ _
            (rat_ret _ _ _ (text_de_typing_env X HT _)) Hty)
    as te' Hte'.
  cbv beta in Hte'. destruct Hte' as (Hte'_is & Hte'). subst te'.
  (* [T.reify]: the two functions of the text are taken from the
     goal. *)
  pose proof
    (found_type_well_formed tenv1 x_m (Some (kind_of kind_c)) t
       (proj1 (proj2 Hfits)) Hfind)
    as Hwf.
  eapply if_returns_bind.
  { eapply
      (reify_step R X name_of var_of kind_of HR _ _ _ ty tenv1 t _ Henv
         Htyreads Hwf).
    apply Hte'.
    - intros var Q HQ. exact HQ.
    - intros var Q HQ. eapply if_returns_bind; [exact HQ | ].
      intros found Hfound. exact Hfound. }
  intros answer (Hanswer & Hsimple & Hinvalid).
  destruct answer as [to_lift | s | | ]; cbn [answer_binds] in Hanswer.
  - (* An answer to lift, where the text does not lift. *)
    m_with Hanswer as normal Hnormal. rewrite Hnormal. m_ret.
    left. reflexivity.
  - (* A simple. *)
    destruct (Hsimple s eq_refl) as (s_m & Hsreads & Hsmem & Hskind & Honly).
    m_with (if_returns_conj _ _ _
              (simple_of_variable R X name_of var_of kind_of HR v) Hanswer)
      as sv Hsv.
    cbv beta in Hsv. destruct Hsv as (Hsvreads & Hsv). rewrite Hvx in Hsvreads.
    m_with (if_returns_conj _ _ _
              (simples_equal R X name_of var_of kind_of HR s sv s_m (Var x_m)
                 Hsreads Hsvreads)
              Hsv)
      as same Hsame.
    cbv beta in Hsame. destruct Hsame as (Hsame_is & Hkeeps).
    destruct same.
    + (* It is the variable. *)
      m_ret. left. reflexivity.
    + (* Another simple. *)
      specialize (Hkeeps eq_refl). unfold alias_equation_keeps in Hkeeps.
      assert (Hother : s_m <> Var x_m).
      { intro Heq. discriminate (proj2 Hsame_is Heq). }
      (* The alias type. *)
      m_assoc. m_assoc.
      m_with (if_returns_conj _ _ _
                (kind_of_type R name_of var_of kind_of HD ty t Htyreads)
                Hkeeps)
        as k Hk.
      cbv beta in Hk. destruct Hk as (Hk_is & Hk).
      m_with (if_returns_conj _ _ _
                (alias_type_reads R X name_of var_of kind_of HR k s s_m
                   Hsreads)
                Hk)
        as alias Halias.
      cbv beta in Halias. destruct Halias as (Haliasreads & Halias).
      rewrite Hk_is in Haliasreads.
      (* The equation: the function runs as its text. *)
      m_assoc.
      eapply if_returns_bind.
      { apply
          (via_text _ _ _ _
             (fun t' : DEt.t =>
                exists tenv2 : Typing_env.t,
                  env_reads R (DEt.typing_env t') tenv2
                  /\ typing_env_kept tenv1 tenv2
                  /\ (forall (statics : static_env) (valuation : env)
                        (w : value),
                        statics_valid statics ->
                        typing_env_satisfied_strictly statics valuation tenv1 ->
                        tags_of_blocks valuation tenv1 ->
                        type_tags_of_blocks valuation
                          (alias_type_of (FlambdaTypeGrammar.kind t) s_m) ->
                        value_of_name valuation (Name_var x_m) = Some w ->
                        type_satisfied statics valuation w
                          (alias_type_of (FlambdaTypeGrammar.kind t) s_m) ->
                        exists valuation' : env,
                          extended_from tenv1 valuation valuation'
                          /\ typing_env_satisfied_strictly statics valuation'
                               tenv2
                          /\ tags_of_blocks valuation' tenv2)
                  /\ forall s' : simple,
                       Typing_env.mem_simple (Some Name_mode.normal) tenv2 s'
                       = Typing_env.mem_simple (Some Name_mode.normal) tenv1
                           s')
             (text_de_add_equation_on_variable R X name_of var_of kind_of HR
                _ v alias));
          [ | intros denv2 H; exact H].
        unfold DEt.add_equation_on_variable.
        m_assoc.
        m_with (if_returns_conj _ _ _
                  (variable_name R name_of var_of kind_of HD v) Halias)
          as nm' Hnm'.
        cbv beta in Hnm'. destruct Hnm' as (Hname' & Heqkeeps).
        rewrite Hvx in Hname'.
        m_with (equation_step R name_of subkind_of HE _ nm' alias tenv1
                  (Name_var x_m)
                  (alias_type_of (FlambdaTypeGrammar.kind t) s_m)
                  (conj Henv
                     (conj Hname'
                        (conj Haliasreads
                           (conj Hfits
                              (type_fits_alias tenv1
                                 (FlambdaTypeGrammar.kind t) s_m
                                 (mem_simple_at_mode tenv1 Name_mode.normal
                                    s_m Hsmem)
                                 Hskind)))))
                  Heqkeeps)
          as te2 Hte2.
        m_ret. exact Hte2. }
      intros denv2 (tenv2 & Hreads2 & Hkept2 & Hok2 & Hterms2).
      (* The accumulator with that environment. *)
      m_with (rat_ret _ _ _
                (text_da_with_denv R X name_of var_of kind_of HR dacc denv2))
        as dacc2 Hdacc2.
      cbv beta in Hdacc2.
      (* The term. *)
      m_assoc. m_any denv3. m_any machine_width.
      m_with (simple_created R X name_of var_of kind_of HR s) as created
        Hcreated.
      rewrite Hcreated.
      m_with (term_of_created R X name_of var_of kind_of HR machine_width
                (SimplifyPort.decl.Flambda.Simple s))
        as sn Hsn.
      cbn [is_the_term] in Hsn.
      m_ret. right. exists s, s_m, tenv2.
      split; [exact Hsn | ]. split; [exact Hsreads | ].
      split; [ | split; [ | split; [exact Hkept2 | ]]].
      * apply (text_env_accumulator R X HT). unfold accumulator_typing_env.
        cbn [snd]. rewrite Hdacc2. exact Hreads2.
      * unfold cue_of. cbn [snd]. rewrite Hdacc2. reflexivity.
      * intros good good' tenv kind d Hstarts. split.
        -- intro Hheap.
           exact
             (reified_simple_does_as good good' tenv tenv1 x_m kind d
                (Some (kind_of kind_c)) t s_m Hstarts Hscope Hfind Honly
                Hother Hsmem Hheap).
        -- intros Hvalid Hgkept.
           exact
             (let_starts_after_alias good good' tenv tenv1 tenv2 x_m kind d
                (Some (kind_of kind_c)) t s_m Hstarts Hscope Hfind Honly
                Hvalid Hgkept Hterms2 Hok2).
  - (* Nothing is known. *)
    m_ret. left. reflexivity.
  - (* Invalid. *)
    m_ret. unfold reified_binds. cbn [fst].
    intros good good' tenv kind d Hstarts.
    exact
      (reified_invalid_no_value good good' tenv tenv1 x_m kind d
         (Some (kind_of kind_c)) t Hstarts Hscope Hfind (Hinvalid eq_refl)).
Qed.
