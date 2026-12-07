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


(* THE JOINT EXAMPLE OF THE BINDING OF THE VARIABLE OF A RESULT IN THE
   FORM THAT A [Let] TAKES: A CLOSED EXAMPLE, NOT A RESULT ABOUT THE
   COMPILER. The theorem is [keeps_terms_carried]
   (SimplifyBindingFullyStatesSpec.v); its statement over a machine
   takes ONE PREMISE, the conjunction [gbinding_fully_premise]
   (SimplifyBindingFullyMachineSpec.v): the fourteen conjuncts of the
   premise of the binding, and three more. HERE THAT CONJUNCTION
   HOLDS, WHOLE, ON THE TOY OF SimplifyBindingJointExample.v, with its
   machine, its record of states, its readings, codes and views as
   they are there: AT THE STATE AFTER THE MAKER OF A VARIABLE HAS RUN,
   of the variable made ([jf_whole_premise_made]), and at the first
   start, of the variable 0 ([jf_whole_premise]). AND IT IS FALSE,
   with the values of the first start, at a state of another history
   ([jf_premise_false_elsewhere]).

   THE TOY is that file's; its head says what its calls stand for in
   the compiler: the maker of a variable stands for a call that makes
   an entry; the name of a variable stands for a call that makes
   none, and writes nothing at the toy. WHAT THIS FILE ADDS TO IT: THE
   RECORD OF THE USES of an accumulator, which is the second part of
   its text, THE UNIT ([jtext_cue]); the text of that record is the
   record ([jcue_text]).

   WHAT IS PROVED.
   - THE TWO LAWS OF THE TEXTS ([jf_text_follows]): the text of an
     accumulator held, and the text of a record of uses held, read
     the same at a later state.
   - THE NEST ([jf_nest_holds]): of the first accumulator, every
     bound variable at the normal mode, the unknown type of the naked
     immediates, and EVERY STATE: each of the six calls asked from
     the states after the state where the one before ended; of the
     last, the typing environment that the equation answers has a
     reading that keeps the reading of the typing environment given.
   - THE WHOLE PREMISE, the seventeen conjuncts, at the two states
     above. The fourteen are [jb_whole_premise_made] and
     [jb_whole_premise] of the toy's file.
   - THE RUN ([jf_binding_run]): from the state after the maker's
     call, a state with [ok] that holds the three inputs, the six
     calls of the nest return one after another and leave the state;
     the two typing environments of the nest read there as the
     model's definition of [x2], which keeps itself. THE RECORD OF
     THE USES of the accumulator that the declared call answers is
     that of the accumulator given. The reading of the accumulator
     answered keeps the empty environment: so [typing_env_fits] HOLDS
     OF THAT READING, the first part of what [typing_env_kept] says.
   - THE PREMISE NEEDS ITS STATE ([jf_premise_false_elsewhere]): the
     second start is a state of the record with [ok] that holds the
     same three inputs and is not after the first start. THE WHOLE
     CONJUNCTION, WITH THE VALUES OF THE FIRST START, IS FALSE THERE;
     at the first start it holds. The conjunct that is false there
     is shown apart: the bound variable does not read as [x0] from
     the states after the second start.

   WHAT IT DOES NOT SHOW, AND THE LIMITS THAT STAND. Those of the
   head of SimplifyBindingJointExample.v, and these.
   - THE THEOREM IS NOT APPLIED TO THE TOY.
   - THE TWO LAWS HOLD FOR A REASON OF THE TOY: its texts do not read
     the state, and its record of uses is the unit. So the Example
     shows that the two laws can hold with the rest; it shows
     nothing of a text that reads a table, and the equality of the
     records of uses is of two units.
   - THE NEST HOLDS FOR A REASON OF THE TOY: its equation leaves the
     model's environment as it is, and the reading of an environment
     does not see the equations; so the reading of what the equation
     answers is the same environment of the model, which keeps itself
     because [typing_env_fits] holds of it. NOTHING IS SHOWN OF AN
     EQUATION THAT CHANGES THE MODEL'S ENVIRONMENT. It holds of every
     state for that reason:
     THE TOY DOES NOT SHOW THAT ASKING THE NEST FROM THE STATES AFTER
     THE STATE OF THE CALL IS LESS than asking it from every state.
   - THE THREE NEW CONJUNCTS ARE NOT WHAT FAILS at the second start:
     the conjunction is false there by a conjunct of the fourteen
     (the reading of the bound variable).
   - NO FAILURE OF THE PREMISE OF THE VARIABLE MADE IS SHOWN (the head
     of the toy's file says why).
   - The nest is shown for the bound variables at the normal mode
     only.
   Nothing of the compiler. If no machine, states, readings and calls
   satisfied the seventeen conjuncts together, this file would not
   compile.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List Arith Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaMeetStepsProofs.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyBindingSpec SimplifyUnaryBindsProofs SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyValueTextsMachineSpec
  SimplifyNameKindMachineSpec SimplifyDefinitionsMachineSpec
  SimplifyEquationClaimsSpec SimplifyBindingMachineSpec
  SimplifyBindingFullyMachineSpec BindingToyModel BindingToyModelX2
  SimplifyBindingJointExample.
Import ListNotations.

(* The code of a type of the toy, from its text: as in
   SimplifyBindingJointExample.v, where the hint is of that file
   only. *)
#[local] Hint Extern 0 (Coded jo jEl Empty_set jEl1 ?A) =>
  let c := code_struct jo Empty_set toy_leaf A in
  exact (@Build_Coded jo jEl Empty_set jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 1. The record of the uses, and the two laws of the texts                 *)
(* ======================================================================== *)

(* THE RECORD OF THE USES OF THE TOY: the second part of the text of an
   accumulator, which is the unit; the text of that record is the
   record. *)
Definition jtext_cue (t : jdenv * unit) : unit := snd t.
Definition jcue_text (_ : jstate) (u : unit) : unit := u.

(* THE TWO LAWS OF THE TEXTS: the text of an accumulator held, and the
   text of a record of uses held, read the same at a later state. *)
Definition jf_text_follows_statement : Prop :=
  creading_follows jstates c_dacc jda_text
  /\ creading_follows jstates c_unit jcue_text.

Theorem jf_text_follows : jf_text_follows_statement.
Proof. split; intros s s' x _ _; reflexivity. Qed.

(* ======================================================================== *)
(* 2. The nest                                                              *)
(* ======================================================================== *)

(* THE NEST OF THE STATE [s0], of the first accumulator, a bound
   variable and the unknown type of the naked immediates. *)
Definition jf_nest (x : jvar * bool) (s0 : jstate) : Prop :=
  gbinding_keeps_after jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty
    c_unit c_bvar c_kd c_name c_var c_bvar c_denv c_dat jreadings jda_text
    jtext_denv jde_te jname_var jkind_of jbv_var jcreate_var jadd_definition
    jadd_equation jdacc0 x jty0 s0.

(* The model's empty environment has no name. *)
Lemma create_has_no_name (y : variable) :
  Typing_env.mem None Typing_env.create (Name_var y) = false.
Proof. reflexivity. Qed.

(* THE NEST HOLDS OF EVERY BOUND VARIABLE AT THE NORMAL MODE AND OF EVERY
   STATE: the six calls are run one after another; the equation of
   the toy leaves the model's environment as it is, and
   [typing_env_fits] holds of the environment that the model's
   definition of a variable makes from the empty environment. *)
Definition jf_nest_holds_statement : Prop :=
  forall (v : jvar) (s0 : jstate), jf_nest (v, true) s0.

Theorem jf_nest_holds : jf_nest_holds_statement.
Proof.
  intros v s0.
  unfold jf_nest, gbinding_keeps_after, glater_ok, gif_returns_okp.
  intros n1 s1 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros n3 s3 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros n4 s4 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros n5 s5 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros n6 s6 _ _ _. unfold gwp. cbn [m_run jb]. cbn.
  intros tenv tenv' [-> _] [-> _]. cbn [te_env].
  destruct
    (defined_kept Typing_env.create (jvars s3 v) kni
       (create_has_no_name (jvars s3 v)) create_fits)
    as [Hf _].
  split; [exact Hf | ].
  split; [intros t H; exact H | ].
  split; [intros sm k H; exact H | intros nm H; exact H].
Qed.

(* ======================================================================== *)
(* 3. The whole premise                                                     *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM, the one conjunction
   [gbinding_fully_premise] (SimplifyBindingFullyMachineSpec.v), AT THE
   TOY: of the first accumulator, a bound variable, the unknown type
   of the naked immediates, a variable of the model and a state. *)
Definition jf_whole_premise_at (x : jvar * bool) (x_m : variable)
    (s : jstate) : Prop :=
  gbinding_fully_premise jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty
    c_unit c_bvar c_kd c_name c_var c_bvar c_denv c_dat c_det c_unit variable
    bool unit jreadings jnames jnmr jvars kd_of true jda_text jde_text
    jtext_denv jde_te jcue_text jda_denv jde_typing_env jda_add_variable
    jda_add_variable_text jde_add_variable jde_add_variable_text jname_var
    jkind_of jbv_var jbv_mode jcreate_var jadd_definition jadd_equation
    toy_good toy_good' jdacc0 x jty0 Typing_env.create x_m (unknown kni)
    toy_d s.

(* AT THE STATE AFTER THE MAKER OF A VARIABLE, of the variable made. *)
Definition jf_whole_premise_made_statement : Prop :=
  jf_whole_premise_at jx2 x2 jsv.

Theorem jf_whole_premise_made : jf_whole_premise_made_statement.
Proof.
  unfold jf_whole_premise_made_statement, jf_whole_premise_at,
    gbinding_fully_premise.
  split; [exact jb_whole_premise_made | ].
  split; [exact (proj1 jf_text_follows) | ].
  split; [exact (proj2 jf_text_follows) | exact (jf_nest_holds (Jv 1) jsv)].
Qed.

(* AT THE FIRST START, of the variable 0. *)
Definition jf_whole_premise_statement : Prop := jf_whole_premise_at jx0 x0 js0.

Theorem jf_whole_premise : jf_whole_premise_statement.
Proof.
  unfold jf_whole_premise_statement, jf_whole_premise_at,
    gbinding_fully_premise.
  split; [exact jb_whole_premise | ].
  split; [exact (proj1 jf_text_follows) | ].
  split; [exact (proj2 jf_text_follows) | exact (jf_nest_holds (Jv 0) js0)].
Qed.

(* ======================================================================== *)
(* 4. The run, the nest at its calls, and the record of the uses            *)
(* ======================================================================== *)

(* THE BINDING OF THE VARIABLE MADE, RUN FROM THE STATE AFTER THE MAKER'S
   CALL, with what the three new conjuncts are about. THE SIX CALLS OF
   THE NEST return there, one after another, and the state is left as
   it is; the typing environment that the definition answers and the
   one that the equation answers read there as the model's definition
   of [x2], WHICH KEEPS ITSELF. THE RECORD OF THE USES of the
   accumulator answered is that of the accumulator given. And of the
   reading of the accumulator answered: it keeps the empty
   environment, so [typing_env_fits] HOLDS OF THAT READING. *)
Definition jf_binding_run_statement : Prop :=
  gok jstates jsv /\ gheld jstates jsv (jdacc0, jx2, jty0)
  (* the six calls of the nest *)
  /\ m_run jb _ (jkind_of jty0) 0 jsv = GReturned (JKind kni) jsv
  /\ m_run jb _ (jcreate_var jx2) 0 jsv = GReturned jx2 jsv
  /\ m_run jb _
       (jadd_definition
          (gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
             jda_text jtext_denv jde_te jsv jdacc0)
          jx2 (JKind kni))
       0 jsv
     = GReturned (JTe je2 []) jsv
  /\ m_run jb _ (jbv_var jx2) 0 jsv = GReturned (Jv 1) jsv
  /\ m_run jb _ (jname_var (Jv 1)) 0 jsv = GReturned (Jn 1) jsv
  /\ m_run jb _ (jadd_equation (JTe je2 []) (Jn 1) jty0) 0 jsv
     = GReturned jte2 jsv
  (* what the nest says of the two typing environments *)
  /\ r_env (jreadings jsv) (JTe je2 []) je2
  /\ r_env (jreadings jsv) jte2 je2
  /\ typing_env_kept je2 je2
  (* the declared call, and THE RECORD OF THE USES *)
  /\ m_run jb _ (jda_add_variable jdacc0 jx2 jty0) 0 jsv
     = GReturned jdacc2 jsv
  /\ gaccumulator_uses jo jEl Empty_set jEl1 jb c_dacc c_dat c_unit unit
       jda_text jtext_cue jcue_text jsv jdacc2
     = gaccumulator_uses jo jEl Empty_set jEl1 jb c_dacc c_dat c_unit unit
         jda_text jtext_cue jcue_text jsv jdacc0
  (* the environment answered keeps the one given: it fits *)
  /\ typing_env_kept Typing_env.create je2
  /\ typing_env_fits je2.

Theorem jf_binding_run : jf_binding_run_statement.
Proof.
  unfold jf_binding_run_statement.
  pose proof
    (defined_kept Typing_env.create x2 kni (create_has_no_name x2)
       create_fits)
    as Hkept.
  split; [exact (proj1 j_variable_maker_call) | ].
  split; [exact j_seed_held_made | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [exact (je2_reads []) | ]. split; [exact (je2_reads _) | ].
  split.
  { split; [exact (proj1 Hkept) | ].
    split; [intros t H; exact H | ].
    split; [intros sm k H; exact H | intros nm H; exact H]. }
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [exact Hkept | exact (proj1 Hkept)].
Qed.

(* ======================================================================== *)
(* 5. The premise needs its state                                           *)
(* ======================================================================== *)

(* THE FAILURE: THE WHOLE PREMISE, WITH THE VALUES OF THE FIRST START, IS
   FALSE AT THE SECOND START, a state of the record with [gok] that
   holds the same three inputs and is not after the first start. At
   the first start it holds. The conjunct that is false there, shown
   apart: the bound variable does not read as [x0] from the states
   after the second start. *)
Definition jf_premise_false_elsewhere_statement : Prop :=
  gok jstates jt0
  /\ gheld jstates jt0 (jdacc0, jx0, jty0)
  /\ ~ gstays jstates js0 jt0
  /\ jf_whole_premise_at jx0 x0 js0
  /\ ~ gbound_variable_reads jo jEl Empty_set jEl1 jb jstates c_bvar jvars
         true jbv_var jbv_mode jt0 jx0 x0
  /\ ~ jf_whole_premise_at jx0 x0 jt0.

Theorem jf_premise_false_elsewhere : jf_premise_false_elsewhere_statement.
Proof.
  unfold jf_premise_false_elsewhere_statement.
  assert (Hh : gheld jstates jt0 (jdacc0, jx0, jty0)).
  { split; [split; [ | split; [ | exact I]] | ]; intros _;
      apply creached_seed; exact (conj (or_intror eq_refl) eq_refl). }
  assert
    (Hb :
       ~ gbound_variable_reads jo jEl Empty_set jEl1 jb jstates c_bvar jvars
           true jbv_var jbv_mode jt0 jx0 x0).
  { intros [H _].
    pose proof
      (H 0 jt0 j_ok_other (cstays_refl jstates jb_stays_laws jt0)
         (proj2 (proj1 Hh)))
      as H1.
    unfold gwp in H1. cbn in H1. discriminate H1. }
  split; [exact j_ok_other | ]. split; [exact Hh | ].
  split.
  { intro H. destruct (j_stays_app js0 jt0 H) as [r E]. discriminate E. }
  split; [exact jf_whole_premise | ].
  split; [exact Hb | ].
  intro H. unfold jf_whole_premise_at, gbinding_fully_premise in H.
  destruct H as [H _]. unfold gbinding_premise in H.
  exact (Hb (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
    (proj2 (proj2 (proj2 (proj2 H)))))))))))))).
Qed.
