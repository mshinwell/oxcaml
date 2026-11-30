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

(* ON THE STATES OVER CODES. The proofs of the two statements
   of SimplifyNamedReifyBindsSpec.v: [reify_called_binds] and
   [primitive_arm_reify_binds].

   HOW. At the call ([reify_called_binds]): [reify_called] gives the
   state [s1] of the call, with [ok], after the state where
   [simplify_primitive] returned, holding the six arguments, and the
   two runs that returned ([P.result_kind'] of the primitive, ending
   at [s1]; the declared [try_to_reify], from [s1]). What is held of
   the six gives what is held of the three ([held_split],
   [held_solve], with the laws of [stays] at the states of record).
   For an environment and a variable of the model that have
   [primitive_answer_gives_start], that condition is used AT [s1],
   with the run of [P.result_kind'] as its witness: it gives the
   start condition of [try_to_reify_binds_states]
   (SimplifyReifyBindsStatesProofs.v), and that theorem, with the
   groups, says what holds of what the TEXT returns from [s1]. The
   claim of text ([text_try_to_reify]) turns the run of the declared
   function that returned into the run of the text that returned the
   same pair at the same state ([run_bind], [run_ret]); so the pair
   has the conclusion ([wp_of_returned]).
   The arm ([primitive_arm_reify_binds]): the walk
   ([primitive_arm_reaches_reify], SimplifyNamedReachProofs.v), then
   the first statement at its call.

   NOTHING OF THE TEXT OF [try_to_reify] IS WALKED HERE, and no claim
   or law is used except through the theorem of the unit and the one
   field [text_try_to_reify].

   This file follows no file of the compiler. *)

From Stdlib Require Import String.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
Require SimplifyPort.lifting.Reification.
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
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyNamedReachProofs
  SimplifyReifyBindsStatesProofs SimplifyNamedReifyBindsSpec.

(* The declared [try_to_reify] returned [out] at [s2]: under the claim
   of text, so did its text. *)
Lemma text_returned_as_declared (HRT : reification_text)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (kind_c : SimplifyPort.decl.Flambda_kind.t) (allow : bool) (n : nat)
    (s1 s2 : ocaml_state)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * SimplifyPort.decl.Downwards_acc.t) :
  Port_monad.run
    (SimplifyPort.decl.Reification.try_to_reify dacc dbg term x kind_c
       allow) n s1
  = Returned out s2 ->
  Port_monad.run
    (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
       allow) n s1
  = Returned out s2.
Proof.
  intro Hrun.
  rewrite <- (text_try_to_reify HRT dacc dbg term x kind_c allow n s1).
  rewrite run_bind, Hrun. apply run_ret.
Qed.

Theorem reify_called_binds : reify_called_binds_statement.
Proof.
  intros starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr
    [Laws [HH [HV [HVTs [HTs [G [GN GE]]]]]]] HRT s9 n prim x dbg1 term
    dacc1
    [s0 [s1 [s2 [kind_c [allow [out [Hok [Hheld [Hst [Hk Hrun]]]]]]]]]].
  pose proof (arm_Lr starts) as L.
  held_split L.
  assert (Hheld3 : held (record_states starts) s1 (dacc1, x, kind_c))
    by held_solve L.
  exists s1, kind_c, allow, out, s2.
  split; [exact Hok | ].
  split; [exact Hheld3 | ].
  split; [exact Hst | ].
  split; [exact Hrun | ].
  intros tenv1 x_m [Hscope [Hfits Hstart]].
  pose proof
    (Hstart s1 kind_c Hok Hst Hheld3 (ex_intro _ n (ex_intro _ s0 Hk)))
    as Hs.
  pose proof
    (try_to_reify_binds_states starts Rs Xs ND tnm nmr Vs kind_of tc cr N
       tn nr Laws HH HV HVTs HTs G GN GE dacc1 dbg1 term x kind_c allow
       tenv1 x_m Hscope Hfits n s1 Hok Hs Hheld3) as Hwp.
  exact
    (wp_of_returned _ _ n s1 out s2
       (text_returned_as_declared HRT dacc1 dbg1 term x kind_c allow n s1
          s2 out Hrun)
       Hwp).
Qed.

Theorem primitive_arm_reify_binds : primitive_arm_reify_binds_statement.
Proof.
  intros starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr Groups HRT dacc
    pattern prim dbg sfb n s s' answer Hok Hheld Hrun.
  destruct
    (primitive_arm_reaches_reify starts dacc pattern prim dbg sfb n s s'
       answer Hok Hheld Hrun)
    as [Hmode | [x [dbg1 [r [s9 [Hpat [Hcalled Hreify]]]]]]].
  - left. exact Hmode.
  - right. exists x, dbg1, r, s9.
    split; [exact Hpat | ].
    split; [exact Hcalled | ].
    intros term dacc1 Hasks.
    exact
      (reify_called_binds starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr
         Groups HRT s9 n prim x dbg1 term dacc1 (Hreify term dacc1 Hasks)).
Qed.
