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

(* The proofs of the three statements of
   SimplifyNamedReifyBindsPortSpec.v: [reify_called_is_at],
   [port_join_premise_iff] and [reify_called_binds_machine].

   HOW.
   - [reify_called_is_at]: by the definitions.
   - [port_join_premise_iff]: part by part. Seven groups use the
     unit's equivalences between the form over a machine at the
     machine of the text and the form of the states
     ([state_laws_iff], [port_reify_text_held_iff],
     [port_value_text_claims_iff], [port_reify_text_claims_iff],
     [port_reification_ok_iff], [port_name_kind_claims_iff],
     [port_equation_claims_iff]); the variable-reading follows law
     agrees definitionally; the claim of text by
     [port_runs_as_text] (SimplifyRunsAsTextProofs.v); the runs of
     the call by what a run of the machine of the text is
     ([port_returned]); the start condition inside the caller's
     condition by [port_reify_binds_start_iff].
   - [reify_called_binds_machine]: THROUGH THE STATEMENT OVER EVERY
     MACHINE. [gjoin_gives_unit_premise], at the machine of the text,
     gives the whole premise of the unit at the state of the call
     and the run of the text; the theorem of the unit in its form
     with one premise (from [reify_machine_statement_iff] and
     [try_to_reify_binds_states]) says what holds of what the text
     returns from that state; the text returned ([wp_of_returned]).

   This file follows no file of the compiler. *)

From Stdlib Require Import String.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda_kind Flambda_primitive Or_invalid
  Reification Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyRunsAsTextSpec
  SimplifyRunsAsTextProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyStateLawsSpec SimplifyExprStateLawsSpec
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyMachineReadingsSpec SimplifyValueTextsMachineSpec
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyReifyBindsMachineSpec SimplifyReifyBindsStatesProofs
  SimplifyNamedReifyBindsMachineSpec SimplifyNamedReifyBindsMachineProofs
  SimplifyNamedReifyBindsPortSpec.

(* A run of the machine of the text returned exactly where the run of
   the monad returned. *)
Lemma port_returned {A : Type} (m : M A) (n : nat) (s : ocaml_state)
    (a : A) (s' : ocaml_state) :
  m_run port_machine A m n s = GReturned a s'
  <-> Port_monad.run m n s = Returned a s'.
Proof.
  cbn [m_run port_machine]. split; intro H.
  - destruct (Port_monad.run m n s) as [a0 s0 | e s0 | ]; cbn in H;
      try discriminate H.
    inversion H. reflexivity.
  - rewrite H. reflexivity.
Qed.

Theorem reify_called_is_at : reify_called_is_at_statement.
Proof.
  intros St s9 n prim x dbg1 term dacc1.
  unfold reify_called, reify_called_at. split; intro H; exact H.
Qed.

Theorem port_join_premise_iff : port_join_premise_iff_statement.
Proof.
  intros starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr prim x dbg1 term
    dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out.
  unfold port_join_premise, gjoin_premise, greify_groups,
    gtry_reify_text_claim, greify_called_at, gprimitive_answer_gives_start,
    reify_groups, reify_called_at, primitive_answer_gives_start.
  split.
  - intros [(Laws & HH & HV & HVT & HT & G & GN & GE)
              [Htext [(Hok & Hheld & Hst & Hk & Hrun)
                        (Hscope & Hfits & Hstart)]]].
    split.
    { split; [exact (proj2 (state_laws_iff _ Rs tc cr N tn nr) Laws) | ].
      split; [exact (proj1 (port_reify_text_held_iff _ Xs) HH) | ].
      split; [exact HV | ].
      split; [exact (proj1 (port_value_text_claims_iff Xs) HVT) | ].
      split; [exact (proj1 (port_reify_text_claims_iff Xs) HT) | ].
      split.
      { exact (proj1 (port_reification_ok_iff _ Rs Vs kind_of tc cr) G). }
      split.
      { exact
          (proj1 (port_name_kind_claims_iff _ Rs ND tnm nmr Vs kind_of) GN). }
      exact (proj1 (port_equation_claims_iff _ Rs ND tnm nmr) GE). }
    split.
    { constructor. intros dacc dbg term0 x0 kind allow0.
      exact
        (proj2 (port_runs_as_text _ _ _ _ _)
           (Htext dacc dbg term0 x0 kind allow0)). }
    split.
    { split; [exact Hok | ].
      split; [exact Hheld | ].
      split; [exact Hst | ].
      split; [exact (proj1 (port_returned _ _ _ _ _) Hk) | ].
      exact (proj1 (port_returned _ _ _ _ _) Hrun). }
    split; [exact Hscope | ].
    split; [exact Hfits | ].
    intros s1' kind' Hok' Hst' Hheld' [n' [s0' Hk']].
    exact
      (proj1
         (port_reify_binds_start_iff _ Rs Xs ND tnm nmr Vs kind_of dacc1 x
            kind' allow tenv1 x_m s1')
         (Hstart s1' kind' Hok' Hst' Hheld'
            (ex_intro _ n'
               (ex_intro _ s0' (proj2 (port_returned _ _ _ _ _) Hk'))))).
  - intros [(Laws & HH & HV & HVT & HT & G & GN & GE)
              [Htext [(Hok & Hheld & Hst & Hk & Hrun)
                        (Hscope & Hfits & Hstart)]]].
    split.
    { split; [exact (proj1 (state_laws_iff _ Rs tc cr N tn nr) Laws) | ].
      split; [exact (proj2 (port_reify_text_held_iff _ Xs) HH) | ].
      split; [exact HV | ].
      split; [exact (proj2 (port_value_text_claims_iff Xs) HVT) | ].
      split; [exact (proj2 (port_reify_text_claims_iff Xs) HT) | ].
      split.
      { exact (proj2 (port_reification_ok_iff _ Rs Vs kind_of tc cr) G). }
      split.
      { exact
          (proj2 (port_name_kind_claims_iff _ Rs ND tnm nmr Vs kind_of) GN). }
      exact (proj2 (port_equation_claims_iff _ Rs ND tnm nmr) GE). }
    split.
    { intros dacc dbg term0 x0 kind allow0.
      exact
        (proj1 (port_runs_as_text _ _ _ _ _)
           (text_try_to_reify Htext dacc dbg term0 x0 kind allow0)). }
    split.
    { split; [exact Hok | ].
      split; [exact Hheld | ].
      split; [exact Hst | ].
      split; [exact (proj2 (port_returned _ _ _ _ _) Hk) | ].
      exact (proj2 (port_returned _ _ _ _ _) Hrun). }
    split; [exact Hscope | ].
    split; [exact Hfits | ].
    intros s1' kind' Hok' Hst' Hheld' [n' [s0' Hk']].
    exact
      (proj2
         (port_reify_binds_start_iff _ Rs Xs ND tnm nmr Vs kind_of dacc1 x
            kind' allow tenv1 x_m s1')
         (Hstart s1' kind' Hok' Hst' Hheld'
            (ex_intro _ n'
               (ex_intro _ s0' (proj1 (port_returned _ _ _ _ _) Hk'))))).
Qed.

Theorem reify_called_binds_machine : reify_called_binds_machine_statement.
Proof.
  intros starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr prim x dbg1 term
    dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out Hprem.
  unfold port_join_premise in Hprem.
  apply gjoin_gives_unit_premise in Hprem.
  destruct Hprem as [Hunit Htext].
  pose proof
    (proj2 reify_machine_statement_iff try_to_reify_binds_states starts Rs
       Xs ND tnm nmr Vs kind_of tc cr N tn nr dacc1 dbg1 term x kind_c allow
       tenv1 x_m n s1 Hunit) as Hwp.
  exact
    (wp_of_returned _ _ n s1 out s2 (proj1 (port_returned _ _ _ _ _) Htext)
       Hwp).
Qed.
