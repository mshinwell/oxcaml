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

(* CR mshinwell: one toy function of this file, jtry_reify, is an
   adaptation, for the toy machine, of the structure of control and
   of calls of a function of the Rocq text of Simplify: try_to_reify
   (lifting/Reification.v, lines 281 to 333: the calls in their order,
   the four cases of the answer of the reification, the test of
   equality and the calls after it). Three things of that function
   are left out: the lifting, the machine width and the two functions
   that the text gives the reification. The toy's arguments, types
   and answers are its own. That file of the text follows
   middle_end/flambda2/simplify/lifting/reification.ml (the function:
   its lines 156 to 199) and carries its header. This original file
   has the MIT header of the files written for these proofs; the
   transcription rule gives that donor's LGPL 2.1/linking-exception
   notice. Are additional donor credits needed for this definition? *)

(* AN EXAMPLE: THE WHOLE PREMISE OF THE JOINED STATEMENT
   ([gjoin_premise], SimplifyNamedReifyBindsMachineSpec.v) AT THE TOY
   MACHINE OF THE UNIT (SimplifyReifyBindsJointExample.v, by its
   bytes: its machine, its list of calls, its states, its codes, its
   readings, its views and its texts, with nothing changed and
   nothing added to them). IT IS A CLOSED EXAMPLE, AND NOT A RESULT
   ABOUT THE COMPILER.

   WHAT IS SHOWN, on that one machine.
   - [walk_stand_in]: THE STAND-IN FOR THE ANSWER OF THE FUNCTION THAT
     SIMPLIFIES A PRIMITIVE IS THE ANSWER OF ONE LISTED CALL OF THE
     TOY: [jwith_denv] of the first accumulator and an environment
     that has one equation, for the variable (that environment is
     held at the first state: a listed call makes it from what the
     first state holds). The call returns, at the first state, an
     accumulator [jaccP] that is not the first accumulator; it is
     held there.
   - [walk_text_run]: the toy's function of the reification
     ([jtry_reify]), of that accumulator, RETURNS from the first
     state, and THE MAKER OF THE TOY RUNS INSIDE IT: the state after
     has one entry more, the identifier answered is not held before,
     and the accumulator returned has the equation of the variable
     with the alias of that identifier.
   - [walk_call_state_eligible]: the first state is a state that the
     caller's condition speaks of: it has [ok], it comes after the
     state of the answer, it holds the accumulator, the bound
     variable and the kind, and the toy's function of the kind
     returned that kind there.
   - [walk_caller_condition]: THE CALLER'S CONDITION
     ([gprimitive_answer_gives_start]) HOLDS of the stand-in's
     answer, for the model's environment and variable of the toy.
   - [walk_join_premise]: THE WHOLE PREMISE OF THE JOIN HOLDS, as the
     one definition [gjoin_premise]: the eight groups (the theorems
     of the unit's Example), the claim of text, the call, the
     caller's condition.
   - [walk_unit_premise_derived]: THE WHOLE PREMISE OF THE UNIT AT THE
     STATE OF THE CALL, AND THE RUN OF THE TEXT, ARE DERIVED from it
     by the statement over every machine
     ([gjoin_gives_unit_premise],
     SimplifyNamedReifyBindsMachineProofs.v): NOT PROVED AGAIN BY
     HAND. [walk_unit_whole_premise] is its first part: the
     definition [greify_binds_premise] of the unit
     (SimplifyReifyBindsMachineSpec.v), at the toy, of the stand-in's
     answer.
   - TWO CLOSED FAILURES OF THE CALLER'S CONDITION, at the same
     accumulator, state and calls:
     [walk_fails_other_environment]: for another environment of the
     model (the empty one), the start condition is FALSE at the
     state of the call: the typing environment of the text of the
     accumulator does not read as it. So the caller's condition is
     false of it.
     [walk_fails_other_variable]: for another variable of the model,
     the start condition is FALSE at the state of the call: the
     variable of the bound variable does not read as it. So the
     caller's condition is false of it.
     Each is shown at a state that the condition speaks of
     ([walk_call_state_eligible]), so the condition is not empty of
     content at the toy.

   THE LIMITS, IN PLAIN WORDS.
   - THE FIFTH CLAIM OF TEXT HOLDS AT THE TOY BECAUSE THE DECLARED
     FUNCTION IS THE TEXT THERE: [jtry_reify] is given as both. So
     this file shows only that the field can hold; it shows nothing
     of a declared function that is another thing than its text.
   - THE STAND-IN IS ONE LISTED CALL. NOTHING ABOUT THE FUNCTION THAT
     SIMPLIFIES A PRIMITIVE IS EXERCISED: the toy has no such
     function and no primitive, and no run of the arm of
     [simplify_named] is shown. THAT THE CALLER'S CONDITION HOLDS
     HERE IS OF THE STAND-IN; it stays unproved of every actual
     caller in Simplify's text. "A primitive" is a type of the toy
     and "the kind of its result" is the toy's listed call of the
     kind of a type; the debugging information is the one value of
     [unit]; the term is a simple.
   - THE THEOREM OF THE UNIT IS STILL NOT APPLIED TO THE TOY, and the
     joined statement is not either: both are of the machine of
     Simplify's Rocq text. [jtry_reify] is a computation of the toy
     WRITTEN HERE AFTER THE TEXT OF [try_to_reify]
     (lifting/Reification.v 281 to 333): the calls of that text in
     their order and its four cases, each call the toy's, without
     the lifting, the machine width and the two functions that the
     text gives the reification. It is not that text, and no
     function of Simplify runs in it. What it returns from the first
     state is shown ([walk_text_run]: the answer, the state after, the
     new identifier held after and not before, the type of the
     variable of the accumulator returned). NO CONCLUSION IN THE
     UNIT'S SENSE IS DRAWN AT THE TOY: nothing of [reified_binds],
     which is of the model, is proved of that answer.
   - THE LIMITS OF THE UNIT'S EXAMPLE ALL STAND (its head): a simple,
     a variable and a name share one code; every typing environment
     and every accumulator has as its reading ONE environment of the model;
     the conditions on the calls hold of every argument and from
     every state ([jbinds_calls_hold]), so the caller's condition is
     easy here and the toy does not tell a condition asked after a
     state from one asked from every state; the find answers for one
     kind; no call raises; no lifting is met.
   - The caller's condition is a condition that suffices, chosen for
     this join. That it is needed, or the least one, is not shown.
   Nothing of the compiler.

   ONE DEFINITION OF THIS FILE, [jtry_reify], IS AN ADAPTATION, for
   the toy machine, of the structure of control and of calls of a
   function of the Rocq text of Simplify, [try_to_reify]
   (lifting/Reification.v 281 to 333), which that text has from the
   compiler's file simplify/lifting/reification.ml (156 to 199). By a
   reading made for this file, of each line of it
   outside comments that has fun, let, match, if or the toy's bind
   and of the definition around that line, no other definition
   writes out or adapts a function of that text. *)

From Stdlib Require Import List Arith ZArith Bool Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeMeaningSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyReifyWitnessSpec SimplifyReifyBindsSpec SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyNameKindMachineSpec ReifyToyModel
  SimplifyEquationClaimsSpec SimplifyValueTextsMachineSpec
  SimplifyReifyBindsMachineSpec SimplifyReifyBindsJointExample
  SimplifyNamedReifyBindsMachineSpec SimplifyNamedReifyBindsMachineProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The stand-in, and the toy's function of the reification               *)
(* ======================================================================== *)

(* The type of the variable; the environment that has its equation;
   THE ANSWER OF THE STAND-IN: the accumulator with that environment. *)
Definition jtyP : jty := JOne (Tagged 7).

Definition jdenvP : jdenv := JDenv true [(Jid 0, jtyP)].

Definition jaccP : jdacc := JAcc jdenvP (Jid 0).

(* THE TOY'S FUNCTION OF THE REIFICATION, a computation of the toy
   that is not in its list, AN ADAPTATION OF [try_to_reify] of the
   Rocq text of Simplify (lifting/Reification.v 281 to 333): the
   calls of the nest in their order;
   then, of a simple that is not the simple of the variable, the
   kind, the alias, the two declared calls of the claims of text of
   the unit, and the term. Of a lifting, of "cannot" and of the
   simple of the variable it answers the term and the accumulator
   given; of "invalid", no term. IT LIFTS NOTHING. *)
Definition jtry_reify (dacc : jdacc) (dbg : unit) (term : jid) (x : jbvar)
    (kind : bool) (allow_lifting : bool)
    : m_comp jm (option jid * jdacc) :=
  jbind (jbv_mode x) (fun _ =>
  jbind (jbv_var x) (fun v =>
  jbind (jda_denv dacc) (fun denv =>
  jbind (jname_var v) (fun nm =>
  jbind (jde_typing_env denv) (fun te =>
  jbind (jfind te nm (Some kind)) (fun ty =>
  jbind (jde_typing_env denv) (fun te' =>
  jbind (jreify denv te' ty) (fun answer =>
    match janswer_case answer with
    | shape_simple s =>
      jbind (jsimple_var v) (fun sv =>
      jbind (jequal s sv) (fun same =>
        if same then jret (Some term, dacc)
        else
          jbind (jtype_kind ty) (fun k =>
          jbind (jalias k s) (fun alias =>
          jbind (jadd_eq_var denv v alias) (fun denv' =>
          jbind (jwith_denv dacc denv') (fun dacc' =>
          jbind (jcreate_simple s) (fun named =>
          jbind (jcreate_term tt named) (fun sn =>
            jret (Some sn, dacc')))))))))
    | shape_lift => jret (Some term, dacc)
    | shape_cannot => jret (Some term, dacc)
    | shape_invalid => jret (None, dacc)
    end)))))))).

(* What it returns of the stand-in's answer, from the first state. *)
Definition jdenvQ : jdenv :=
  JDenv true [(Jid 0, JAlias true (Jid 1)); (Jid 0, jtyP)].

Definition jaccQ : jdacc := JAcc jdenvQ (Jid 0).

Definition jout : option jid * jdacc := (Some (Jid 1), jaccQ).

(* What is held at the first state. *)
Lemma jtyP_held0 : cheld jstates c_ty j0 jtyP.
Proof. exact (proj1 (proj2 jfound0)). Qed.

Lemma jdenvP_held0 : cheld jstates c_denv j0 jdenvP.
Proof.
  assert (Hx : cheld jstates (ccall_in jaddv_call) j0 (jdenv0, Jid 0, jtyP)).
  { split; [split; [exact jdenv0_held0 | exact jid0_held0] | ].
    exact jtyP_held0. }
  exact
    (proj1
       (proj2
          (jkeeps jaddv_call _ 0 j0 j0 jdenvP jc_add_eq_var jok0 Hx eq_refl))).
Qed.

Lemma jstand_in_input0 :
  cheld jstates (ccall_in jwith_call) j0 (jacc0, jdenvP).
Proof. split; [exact jacc0_held0 | exact jdenvP_held0]. Qed.

Lemma jstand_in_kept :
  jok j0 /\ cheld jstates c_acc j0 jaccP /\ cgrows jstates j0 j0
  /\ cstays jstates j0 j0.
Proof.
  exact
    (jkeeps jwith_call _ 0 j0 j0 jaccP jc_with_denv jok0 jstand_in_input0
       eq_refl).
Qed.

Lemma jaccP_held0 : cheld jstates c_acc j0 jaccP.
Proof. exact (proj1 (proj2 jstand_in_kept)). Qed.

Lemma jstays00 : cstays jstates j0 j0.
Proof.
  exact (cafter_refl joname jEl jo1name jEl1 jm jcalls jstart jseed j0).
Qed.

(* THE STAND-IN: one listed call, from the first state, of inputs
   held; its answer is held at the first state and is not the first
   accumulator; the type of the variable of its answer is the type
   of the equation. *)
Definition walk_stand_in_statement : Prop :=
  jcalls jwith_call
  /\ cok jstates j0
  /\ cheld jstates (c_pair c_acc c_denv) j0 (jacc0, jdenvP)
  /\ m_run jm _ (jwith_denv jacc0 jdenvP) 0 j0 = GReturned jaccP j0
  /\ cheld jstates c_acc j0 jaccP
  /\ jaccP <> jacc0
  /\ r_type_of_variable (jreadings j0) jaccP jx0 = Some jtyP.

Theorem walk_stand_in : walk_stand_in_statement.
Proof.
  split; [exact jc_with_denv | ].
  split; [exact jok0 | ].
  split; [exact jstand_in_input0 | ].
  split; [reflexivity | ].
  split; [exact jaccP_held0 | ].
  split; [discriminate | reflexivity].
Qed.

(* THE RUN OF THE TOY'S FUNCTION OF THE REIFICATION, of the stand-in's
   answer, from the first state: it returns, the maker ran inside it
   (the state after is the state of the unit's Example after its
   maker; the identifier answered is held after and not before), and
   the type of the variable of the accumulator returned is the alias
   of that identifier. *)
Definition walk_text_run_statement : Prop :=
  m_run jm _ (jtry_reify jaccP tt (Jid 0) jx0 true true) 0 j0
  = GReturned jout j1
  /\ j1 = j0 ++ [ECst (Tagged 7)]
  /\ cheld jstates c_id j1 (Jid 1)
  /\ ~ cheld jstates c_id j0 (Jid 1)
  /\ r_type_of_variable (jreadings j1) jaccQ jx0
     = Some (JAlias true (Jid 1)).

Theorem walk_text_run : walk_text_run_statement.
Proof.
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact (proj1 (proj2 jmade1)) | ].
  split; [exact jnot_id1_0 | reflexivity].
Qed.

(* ======================================================================== *)
(* 2. The caller's condition at the toy                                     *)
(* ======================================================================== *)

(* The start condition of the unit at the toy ([greify_binds_start]),
   and the caller's condition at the toy
   ([gprimitive_answer_gives_start]): a primitive is a type of the
   toy, and the kind of its result is the kind of that type. *)
Definition jwalk_start (dacc : jdacc) (x : jbvar) (kind : bool)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s : jstate) : Prop :=
  greify_binds_start joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty c_id
    c_bvar c_id c_id c_bool c_denv c_answer c_bool jreadings unit jtn jnmr
    kind_of_toy jacc_te janswer_case jbv_mode jbv_var jda_denv jname_var
    jde_typing_env jfind jreify jis_normal jsimple_var jequal jtype_kind
    jalias jadd_equation jvar dacc x kind allow_lifting tenv1 x_m s.

Definition jwalk_condition (prim : jty) (x : jbvar) (dacc1 : jdacc)
    (allow : bool) (tenv1 : Typing_env.t) (x_m : variable) (s9 : jstate)
    : Prop :=
  gprimitive_answer_gives_start joname jEl jo1name jEl1 jm jstates c_acc
    c_env c_ty c_id c_bvar c_id c_id c_bool c_denv c_answer c_bool c_datext
    unit jty jreadings jtn jnmr jvar kind_of_toy jda_text jtext_denv jde_te
    janswer_case jbv_mode jbv_var jda_denv jname_var jde_typing_env jfind
    jreify jis_normal jsimple_var jequal jtype_kind jalias jadd_equation
    jtype_kind prim x dacc1 allow tenv1 x_m s9.

(* A STATE THAT THE CALLER'S CONDITION SPEAKS OF, for the stand-in's
   answer [jaccP] at the first state, the bound variable [jx0] and
   the primitive [jtyP]: it has [ok], it comes after the first
   state, it holds the three, and the function of the kind returned
   the kind there. *)
Definition jeligible (s1 : jstate) (kind_c : bool) : Prop :=
  cok jstates s1
  /\ cstays jstates j0 s1
  /\ cheld jstates (c_pair (c_pair c_acc c_bvar) c_bool) s1
       (jaccP, jx0, kind_c)
  /\ exists (n : nat) (s0 : jstate),
       m_run jm _ (jtype_kind jtyP) n s0 = GReturned kind_c s1.

Definition walk_call_state_eligible_statement : Prop := jeligible j0 true.

Theorem walk_call_state_eligible : walk_call_state_eligible_statement.
Proof.
  split; [exact jok0 | ].
  split; [exact jstays00 | ].
  split.
  { split; [split; [exact jaccP_held0 | ] | exact I].
    split; [exact jid0_held0 | exact I]. }
  exists 0, j0. reflexivity.
Qed.

(* THE CALLER'S CONDITION HOLDS of the stand-in's answer, for the
   model's environment and variable of the toy. *)
Definition walk_caller_condition_statement : Prop :=
  jwalk_condition jtyP jx0 jaccP true tenv0 sum_variable j0.

Theorem walk_caller_condition : walk_caller_condition_statement.
Proof.
  split; [exact variable_in_terms | ].
  split; [exact tenv0_fits | ].
  intros s1 kind_c _ Hst _ _.
  split; [reflexivity | ].
  split.
  - intros n s _ Hst' _. unfold gwp. cbn. unfold jvar.
    rewrite
      (jafter0_var s
         (cafter_trans joname jEl jo1name jEl1 jm jcalls jstart jseed j0 s1
            s Hst Hst')).
    reflexivity.
  - exact (jbinds_calls_hold _ _ _ _ _ _ _).
Qed.

(* ======================================================================== *)
(* 3. The whole premise of the join, and what is derived from it            *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE JOIN ([gjoin_premise]) AT THE TOY: the
   same definition, at the toy's machine, states, codes, readings,
   views, texts and calls, of the stand-in's answer, the bound
   variable of the variable, the model's environment and variable
   of ReifyToyModel.v; the call is made at the first state and ends
   at the state after the maker. The declared function of the
   reification and its text are ONE computation. *)
Definition walk_join_premise_statement : Prop :=
  gjoin_premise joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty c_id
    c_bvar c_id c_id c_bool c_denv c_answer c_id c_unit c_id c_bool c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_datext c_detext c_unit descr
    unit unit jty (option jid * jdacc)%type jreadings jnum jtc cr_toy jtn jnr
    jtn jnmr jvar kind_of_toy jda_text jde_text jtext_denv jde_te
    janswer_case JSimple JInvalid (fun v : jid => v)
    (fun term sn : jid => sn = term) jbv_mode jbv_var jda_denv jname_var
    jde_typing_env jfind jreify jis_normal jsimple_var jequal jtype_kind
    jalias jadd_equation jcreate_simple jcreate_term jelements jpair_elements
    jadd_eq_var jadd_eq_var_text jwith_denv jwith_denv_text jtype_kind
    jtry_reify jtry_reify jtyP jx0 tt (Jid 0) jaccP tenv0 sum_variable j0 0
    j0 j0 j1 true true jout.

Theorem walk_join_premise : walk_join_premise_statement.
Proof.
  unfold walk_join_premise_statement, gjoin_premise.
  split.
  { (* the eight groups: the theorems of the unit's Example *)
    unfold greify_groups.
    split; [exact joint_state_laws | ].
    split; [exact joint_reify_text_held | ].
    split; [exact joint_variable_follows | ].
    split; [exact joint_value_text_claims | ].
    split; [exact joint_text_claims | ].
    split; [exact joint_reification_ok | ].
    split; [exact joint_name_kind_claims | ].
    exact joint_equation_claims. }
  split.
  { (* the claim of text: the declared function is the text *)
    intros dacc dbg term x kind allow n s.
    destruct (m_run jm _ (jtry_reify dacc dbg term x kind allow) n s);
      reflexivity. }
  split.
  { (* the call *)
    split; [exact jok0 | ].
    split.
    { split; [ | exact I].
      split; [ | exact I].
      split; [ | split; [exact jid0_held0 | exact I]].
      split; [ | exact jid0_held0].
      split; [exact jaccP_held0 | exact I]. }
    split; [exact jstays00 | ].
    split; reflexivity. }
  exact walk_caller_condition.
Qed.

(* THE WHOLE PREMISE OF THE UNIT AT THE STATE OF THE CALL, AND THE RUN
   OF THE TEXT, DERIVED: the statement over every machine, at the
   toy, of [walk_join_premise]. *)
Definition walk_unit_premise_derived_statement : Prop :=
  gunit_premise_at_call joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty
    c_id c_bvar c_id c_id c_bool c_denv c_answer c_id c_unit c_id c_bool c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_datext c_detext c_unit descr
    unit unit (option jid * jdacc)%type jreadings jnum jtc cr_toy jtn jnr jtn
    jnmr jvar kind_of_toy jda_text jde_text jtext_denv jde_te janswer_case
    JSimple JInvalid (fun v : jid => v) (fun term sn : jid => sn = term)
    jbv_mode jbv_var jda_denv jname_var jde_typing_env jfind jreify
    jis_normal jsimple_var jequal jtype_kind jalias jadd_equation
    jcreate_simple jcreate_term jelements jpair_elements jadd_eq_var
    jadd_eq_var_text jwith_denv jwith_denv_text jtry_reify tt (Jid 0) jaccP
    jx0 tenv0 sum_variable 0 j0 j1 true true jout.

Theorem walk_unit_premise_derived : walk_unit_premise_derived_statement.
Proof.
  pose proof walk_join_premise as H.
  unfold walk_join_premise_statement in H.
  apply gjoin_gives_unit_premise in H.
  exact H.
Qed.

(* ITS FIRST PART IS THE DEFINITION OF THE UNIT, [greify_binds_premise]:
   the statement of [joint_whole_premise] of the unit's Example with
   the stand-in's answer in the place of the first accumulator. *)
Definition walk_unit_whole_premise_statement : Prop :=
  greify_binds_premise joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty
    c_id c_bvar c_id c_id c_bool c_denv c_answer c_id c_unit c_id c_bool c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_datext c_detext descr unit unit
    jreadings jnum jtc cr_toy jtn jnr jtn jnmr jvar kind_of_toy jda_text
    jde_text jtext_denv jde_te janswer_case JSimple JInvalid
    (fun v : jid => v) (fun term sn : jid => sn = term) jbv_mode jbv_var
    jda_denv jname_var jde_typing_env jfind jreify jis_normal jsimple_var
    jequal jtype_kind jalias jadd_equation jcreate_simple jcreate_term
    jelements jpair_elements jadd_eq_var jadd_eq_var_text jwith_denv
    jwith_denv_text jaccP jx0 true true tenv0 sum_variable j0.

Theorem walk_unit_whole_premise : walk_unit_whole_premise_statement.
Proof. exact (proj1 walk_unit_premise_derived). Qed.

(* ======================================================================== *)
(* 4. Two closed failures of the caller's condition                         *)
(* ======================================================================== *)

(* FOR ANOTHER ENVIRONMENT OF THE MODEL, the empty one: it is not the
   environment of the toy; at the state of the call the start
   condition is false (the typing environment of the text of the
   accumulator does not read as it); so the caller's condition is
   false. *)
Definition walk_fails_other_environment_statement : Prop :=
  Typing_env.create <> tenv0
  /\ ~ jwalk_start jaccP jx0 true true Typing_env.create sum_variable j0
  /\ ~ jwalk_condition jtyP jx0 jaccP true Typing_env.create sum_variable j0.

Theorem walk_fails_other_environment : walk_fails_other_environment_statement.
Proof.
  assert (Hne : Typing_env.create <> tenv0).
  { intro E. pose proof variable_in_terms as H. rewrite <- E in H.
    vm_compute in H. discriminate H. }
  assert (Hstart :
            ~ jwalk_start jaccP jx0 true true Typing_env.create sum_variable
                j0).
  { intros [Henv _]. exact (Hne Henv). }
  split; [exact Hne | ].
  split; [exact Hstart | ].
  intros [_ [_ H]].
  destruct walk_call_state_eligible as (Hok & Hst & Hheld & Hk).
  exact (Hstart (H j0 true Hok Hst Hheld Hk)).
Qed.

(* FOR ANOTHER VARIABLE OF THE MODEL: it is not the variable of the
   toy; at the state of the call the start condition is false (the
   variable of the bound variable does not read as it); so the
   caller's condition is false. *)
Definition walk_fails_other_variable_statement : Prop :=
  jother <> sum_variable
  /\ ~ jwalk_start jaccP jx0 true true tenv0 jother j0
  /\ ~ jwalk_condition jtyP jx0 jaccP true tenv0 jother j0.

Theorem walk_fails_other_variable : walk_fails_other_variable_statement.
Proof.
  assert (Hne : jother <> sum_variable) by discriminate.
  assert (Hstart : ~ jwalk_start jaccP jx0 true true tenv0 jother j0).
  { intros [_ [Hbv _]].
    assert (Hx : cheld jstates c_bvar j0 jx0).
    { split; [exact jid0_held0 | exact I]. }
    pose proof (Hbv 0 j0 jok0 jstays00 Hx) as Hw.
    unfold gwp in Hw. cbn in Hw. exact (Hne (eq_sym Hw)). }
  split; [exact Hne | ].
  split; [exact Hstart | ].
  intros [_ [_ H]].
  destruct walk_call_state_eligible as (Hok & Hst & Hheld & Hk).
  exact (Hstart (H j0 true Hok Hst Hheld Hk)).
Qed.

Print Assumptions walk_stand_in.
Print Assumptions walk_text_run.
Print Assumptions walk_call_state_eligible.
Print Assumptions walk_caller_condition.
Print Assumptions walk_join_premise.
Print Assumptions walk_unit_premise_derived.
Print Assumptions walk_unit_whole_premise.
Print Assumptions walk_fails_other_environment.
Print Assumptions walk_fails_other_variable.
