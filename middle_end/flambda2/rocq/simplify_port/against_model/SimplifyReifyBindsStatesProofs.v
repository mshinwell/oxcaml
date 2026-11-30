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

(* THE PROOFS of SimplifyReifyBindsStatesSpec.v: the theorem
   [try_to_reify_binds_states], its companion [try_to_reify_keeps_states],
   and that the instances of the forms over a machine are the forms
   over [M].

   WHAT IS PROVED, in the order of the file.
   1 to 4. The instances of the forms over a machine are the forms
      over [M] (the statements that end in [_iff_statement]); the
      ties of the cases of an answer; the group [reification] gives
      the two claims of text of this unit; the two forms of the law
      of the texts ([port_reify_text_held_iff],
      [text_held_laws_give]).
   5. Each declared call of the two walks is in the list of record,
      so it keeps the states (the lemmas [keeps_...]); what is held
      of a value that a call of the list makes or takes apart.
   6. Of the monad; the tactics of a step of a nest.
   7. What the proof uses of the equality of two simples.
   8. THE THEOREM.
   9. THE COMPANION.
   10. The statement whose one premise is the whole premise as a
      conjunction over a machine, at the machine of the text, is the
      statement ([reify_machine_statement_iff]).

   HOW THE THEOREM IS PROVED. The text of [try_to_reify] is stepped
   through once, for all the answers of [T.reify], at the states of
   record. Each declared call of the walk is shown in the list of
   record (the call of [T.reify] that the text makes by its entry
   among the calls of the text, each other by the declared calls of
   its module), so it keeps: the state after has [ok], holds the
   answer and what the state before held, and comes after the state
   before ([stays]).
   - WHAT IS USED OF [stays], AND WHERE. At the states of record
     [stays] is reflexive and transitive ([reached_stays_laws],
     proved of the set reached).
     (a) THE NEST. Each level is asked from the states that come
         after the state where the call before ended. THE TEXT MAKES
         ITS NEXT CALL EXACTLY AT THAT STATE; so each level is taken
         at its own anchor, by the reflexivity of [stays]. The steps
         that take a level are written with a tactic that uses the
         reflexivity and no other fact of [stays] ([walk_nest],
         [walk_nest2]; the level of the typing environment that is
         taken through its text, by [stays_refl] in the term).
     (b) THE READING OF THE BOUND VARIABLE is asked from the states
         that come after the start. It is taken ONCE, at the call of
         [Bound_var.var] that the text makes, at the state after the
         first call of the text. That this state comes after the
         start is the fact [stays] that the keeping of
         [Bound_var.name_mode] leaves.
     (c) A READING MADE AT A STATE IS CARRIED TO A LATER ONE by
         [follows] of [state_laws], for a value held, along the facts
         [stays] of the calls between the two states (the
         transitivity); the reading of the variable by the law of
         [Vs], the same way.
   - THE TEXT OF THE ACCUMULATOR IS READ AT THE STATE OF THE START
     ([Xs s0]): the nest reads it at the state at which its first
     call is asked, and the proof takes that call at the start. Its
     typing environment is held there by [reify_text_held] and the
     two projections of the text's records, which are in the list
     ([held_accumulator_env]); THAT IT READS THERE AS [tenv1] IS THE
     FIRST PART OF THE START CONDITION, as it is given: no call is
     run for it.
   - A NAME IS READ THROUGH THE VIEW AT ONE STATE. The name of the
     variable is read at the state after the call of [Name.var] that
     makes it. The typing environment between that call and the find
     is taken through its text, AT THE SAME STATE
     ([wp_bind_returned]); so the find reads the name at the state
     where it was made. In the text of the equation the call of
     [T.Typing_env.add_equation] comes at once after the call of
     [Name.var]. No law that a name read is read the same later is
     used.
   - THE TYPE FOUND: its reading is the level of the find of the nest
     ([found_type_reads]), taken at the call of the find that the
     text makes. Its three conditions are given there: the typing
     environment reads as [tenv1] (the reading of the start, carried
     by [follows]); the name reads through the view (at the state
     where it was made); the model's environment knows the name (by
     [in_scope_in_terms]). No claim of the find is used.
   - THE SIMPLE THAT [T.reify] ANSWERS is read at the state after the
     call: by the reading of the state before where it was held
     there, by the table of constants of the state after where it is
     a constant made or found ([table_reads_const]).
   - THE EQUALITY: where [Simple.equal] answers false of the simple
     answered and the simple of the variable, the first does not read
     as the variable ([equal_false_not_the_variable], proved in this
     file). If it did, the two would be one identifier
     ([vars_by_table] and [names_one_law] of [state_laws]), and
     [Simple.equal] of a simple and itself answers true
     ([simple_equal_self_ok]). Where it answers true nothing of the
     equality is used.
   - THE EQUATION: the declared function runs as its text, and the
     text is stepped through from the same state ([via_text_wp]); the
     claim of the adding is [equation_ok] of [equation_claims].
   - THE NAME OF A VARIABLE AND THE KIND OF A TYPE are claimed by the
     group [name_kind_claims] of a shared file.
   - THE ACCUMULATOR RETURNED: [DA.with_denv] runs as its text at the
     reading of every state ([if_returns_all]); so the accumulator
     returned reads ([text_env_gives_accumulator], of the shared file
     SimplifyValueTextsStatesProofs.v, from the two claims of text of
     a value), and its record of the uses of continuations is that
     of the accumulator given, at the reading of the last state.
   The model's side is the lemmas of FlambdaModelReifyRunsProofs.v.

   HOW THE COMPANION IS PROVED. The same walk with the lemmas
   [keeps_...] only ([keeps_add_equation] is for the theorem: the
   companion does not use it). No reading, no table, no claim of a
   call and no law of the states is used: what is held of a pair is
   so by computation.
   - THE NEST ([reify_does_not_lift_calls], a condition of the state
     of the call of the text) IS USED AT ONE PLACE: where [T.reify]
     answers [Lift], its last level says that [Name_mode.is_normal]
     of the name mode and the flag are not both true, so the text
     takes the branch that does not lift. To come to that level, each
     level before it is taken at the call of the text that it names,
     at its own anchor, as in (a).
   - The facts [stays] that the keeping of the calls leaves, and the
     transitivity of [stays], give the conclusion: the state at the
     return comes after the start.
   - WHAT IS HELD AT THE RETURN. The pair returned is held where its
     two parts are. The accumulator is the one given, or the answer of
     a call that keeps. The term in [Or_invalid.Ok], and
     [Or_invalid.Invalid], are held because the list has the
     constructor and the constant as calls, and a call of the list
     keeps ([held_ok_made], [held_invalid_made]); the simple of an
     answer [Simple] because the list has the call that takes an
     answer apart ([held_reified_simple]).
   - NOT STEPPED THROUGH: the branch that lifts ([create_static_const]
     and [lift]); the nest excludes it. Nothing is said of a raise.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out no
   function of it. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Int_ids Name Name_mode
  Option Or_invalid Simple Simplified_named Symbol_projection Target_system
  Variable_.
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
  FlambdaModelReifyRunsProofs SimplifyMachineSpec SimplifyMachineProofs
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyRunsAsTextSpec SimplifyRunsAsTextProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyStateLawsSpec
  SimplifyExprStateLawsSpec SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyMachineReadingsSpec
  SimplifyValueTextsMachineSpec SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesSpec
  SimplifyNameKindStatesProofs SimplifyEquationClaimsPortSpec
  SimplifyEquationClaimsPortProofs SimplifyReifyBindsMachineSpec
  SimplifyReifyBindsStatesSpec.
From SimplifyPortAgainstModel Require SimplifyExprRewriteReadingsSpec.
Import ListNotations.

(* Short names for the Rocq text of two files of Simplify. *)
Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.

(* The codes of the inputs of the calls. *)
#[local] Abbreviation c_bv := (dcode_of SimplifyPort.decl.Bound_var.t).
#[local] Abbreviation c_vr := (dcode_of SimplifyPort.decl.Variable_.t).
#[local] Abbreviation c_da := (dcode_of DA.t).
#[local] Abbreviation c_de := (dcode_of DE.t).
#[local] Abbreviation c_ty := (dcode_of T.t).
#[local] Abbreviation c_mode := (dcode_of SimplifyPort.decl.Name_mode.t).
#[local] Abbreviation c_smp := (dcode_of Simple.t).

(* ======================================================================== *)
(* 1. The cases of an answer                                                *)
(* ======================================================================== *)

Theorem answer_case_ties : answer_case_ties_statement.
Proof.
  split.
  { intros a v. split; [ | intros ->; reflexivity].
    destruct a; cbn; intro H; try discriminate H.
    injection H as ->. reflexivity. }
  split.
  { intro a. split; [ | intros ->; reflexivity].
    destruct a; cbn; intro H; try discriminate H. reflexivity. }
  split.
  { intro a. split; [ | intros ->; reflexivity].
    destruct a; cbn; intro H; try discriminate H. reflexivity. }
  intro a. split; [ | intros [l ->]; reflexivity].
  destruct a as [l | s | | ]; cbn; intro H; try discriminate H.
  exists l. reflexivity.
Qed.

Theorem accumulator_typing_env_is : accumulator_typing_env_is_statement.
Proof. intros X dacc. reflexivity. Qed.

(* ======================================================================== *)
(* 2. The bound variable and the nests                                      *)
(* ======================================================================== *)

Theorem port_bound_variable_reads_iff : port_bound_variable_reads_iff_statement.
Proof.
  intros St Vs x x_m s0. apply iff_sym.
  pose (cx := c_bv).
  exact (port_later_ok_iff St s0 cx _ x _ _ _ (fun _ _ _ => iff_refl _)).
Qed.

Lemma port_alias_equation_keeps_calls_iff (St : states)
    (Rs : ocaml_state -> readings) (te0 : T.Typing_env.t)
    (v : SimplifyPort.decl.Variable_.t) (ty : T.t) (s : Simple.t)
    (s0 : ocaml_state) :
  alias_equation_keeps_calls St Rs te0 v ty s s0
  <-> galias_equation_keeps_calls opaque0 El_o0 opaque1 El_o1 port_machine St
        c_da (dcode_of T.Typing_env.t) c_ty c_smp c_bv
        (dcode_of SimplifyPort.decl.Name.t) c_vr (dcode_of K.t)
        (fun st => port_readings (Rs st)) SimplifyPort.decl.Name.var T.kind
        T.alias_type_of T.Typing_env.add_equation te0 v ty s s0.
Proof.
  unfold alias_equation_keeps_calls, galias_equation_keeps_calls.
  pose (c1 := c_ty). apply (port_later_ok_iff St s0 c1 _ ty).
  intros _ k s1.
  pose (c2 := dcode_of (K.t * Simple.t)).
  apply (port_later_ok_iff St s1 c2 _ (k, s)). intros _ alias s2.
  pose (c3 := c_vr). apply (port_later_ok_iff St s2 c3 _ v).
  intros _ nm s3.
  pose (c4 := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  exact
    (port_later_ok_iff St s3 c4 _ (te0, nm, alias) _ _ _
       (fun _ _ _ => iff_refl _)).
Qed.

Lemma port_answer_binds_calls_iff (St : states)
    (Rs : ocaml_state -> readings) (te0 : T.Typing_env.t)
    (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (ty : T.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) :
  answer_binds_calls St Rs te0 mode v ty allow_lifting answer s0
  <-> ganswer_binds_calls opaque0 El_o0 opaque1 El_o1 port_machine St c_da
        (dcode_of T.Typing_env.t) c_ty c_smp c_bv
        (dcode_of SimplifyPort.decl.Name.t) c_vr (dcode_of K.t)
        (dcode_of T.reification_result) c_mode
        (fun st => port_readings (Rs st)) answer_case
        SimplifyPort.decl.Name.var SimplifyPort.decl.Name_mode.is_normal
        SimplifyPort.decl.Simple.var SimplifyPort.decl.Simple.equal T.kind
        T.alias_type_of T.Typing_env.add_equation te0 mode v ty allow_lifting
        answer s0.
Proof.
  unfold answer_binds_calls, ganswer_binds_calls.
  destruct answer as [l | s | | ]; cbn [answer_case].
  - pose (c1 := c_mode).
    exact (port_later_ok_iff St s0 c1 _ mode _ _ _ (fun _ _ _ => iff_refl _)).
  - pose (c1 := c_vr). apply (port_later_ok_iff St s0 c1 _ v).
    intros _ sv s1.
    pose (c2 := dcode_of (Simple.t * Simple.t)).
    apply (port_later_ok_iff St s1 c2 _ (s, sv)). intros _ same s2.
    split; intros H E;
      [apply (proj1 (port_alias_equation_keeps_calls_iff St Rs te0 v ty s s2))
      | apply
          (proj2 (port_alias_equation_keeps_calls_iff St Rs te0 v ty s s2))];
      exact (H E).
  - apply iff_refl.
  - apply iff_refl.
Qed.

Theorem port_reify_binds_calls_iff : port_reify_binds_calls_iff_statement.
Proof.
  intros St Rs Xs ND tnm nmr kind_of dacc x kind allow_lifting tenv1 x_m s0.
  apply iff_sym.
  unfold port_reify_binds_calls, greify_binds_calls, reify_binds_calls.
  pose (c1 := c_bv). apply (port_later_ok_iff St s0 c1 _ x).
  intros sa mode s1.
  apply (port_later_ok_iff St s1 c1 _ x). intros _ v s2.
  pose (c3 := c_da). apply (port_later_ok_iff St s2 c3 _ dacc).
  intros _ denv s3.
  pose (c4 := c_vr). apply (port_later_ok_iff St s3 c4 _ v).
  intros _ nm s4.
  pose (c5 := c_de). apply (port_later_ok_iff St s4 c5 _ denv).
  intros _ te s5.
  pose
    (c6 :=
       dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * option K.t)).
  apply (port_later_ok_iff St s5 c6 _ (te, nm, Some kind)). intros sc ty s6.
  (* The reading of the type found is the same on the two sides, by
     the definitions. *)
  apply and_iff_compat_l.
  apply (port_later_ok_iff St s6 c5 _ denv). intros _ te' s7.
  pose (c8 := dcode_of (DE.t * T.Typing_env.t * T.t)).
  apply (port_later_ok_iff St s7 c8 _ (denv, te', ty)). intros _ answer s8.
  exact
    (port_answer_binds_calls_iff St Rs _ mode v ty allow_lifting answer s8).
Qed.

Theorem port_does_not_lift_calls_iff : port_does_not_lift_calls_iff_statement.
Proof.
  intros St dacc x kind allow_lifting s0. apply iff_sym.
  unfold port_reify_does_not_lift_calls, greify_does_not_lift_calls,
    reify_does_not_lift_calls.
  pose (c1 := c_bv). apply (port_later_ok_iff St s0 c1 _ x).
  intros _ mode s1.
  apply (port_later_ok_iff St s1 c1 _ x). intros _ v s2.
  pose (c3 := c_da). apply (port_later_ok_iff St s2 c3 _ dacc).
  intros _ denv s3.
  pose (c4 := c_vr). apply (port_later_ok_iff St s3 c4 _ v).
  intros _ nm s4.
  pose (c5 := c_de). apply (port_later_ok_iff St s4 c5 _ denv).
  intros _ te s5.
  pose
    (c6 :=
       dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * option K.t)).
  apply (port_later_ok_iff St s5 c6 _ (te, nm, Some kind)). intros _ ty s6.
  apply (port_later_ok_iff St s6 c5 _ denv). intros _ te' s7.
  pose (c8 := dcode_of (DE.t * T.Typing_env.t * T.t)).
  apply (port_later_ok_iff St s7 c8 _ (denv, te', ty)). intros _ answer s8.
  destruct answer as [l | s | | ]; cbn [answer_case];
    try apply iff_refl.
  pose (c9 := c_mode).
  exact (port_later_ok_iff St s8 c9 _ mode _ _ _ (fun _ _ _ => iff_refl _)).
Qed.

Theorem port_reify_binds_start_iff : port_reify_binds_start_iff_statement.
Proof.
  intros St Rs Xs ND tnm nmr Vs kind_of dacc x kind allow_lifting tenv1 x_m
    s.
  unfold port_reify_binds_start, greify_binds_start, reify_binds_start.
  split; intros (H1 & H2 & H3); (split; [exact H1 | split]).
  - exact (proj1 (port_bound_variable_reads_iff St Vs x x_m s) H2).
  - exact
      (proj1
         (port_reify_binds_calls_iff St Rs Xs ND tnm nmr kind_of dacc x kind
            allow_lifting tenv1 x_m s)
         H3).
  - exact (proj2 (port_bound_variable_reads_iff St Vs x x_m s) H2).
  - exact
      (proj2
         (port_reify_binds_calls_iff St Rs Xs ND tnm nmr kind_of dacc x kind
            allow_lifting tenv1 x_m s)
         H3).
Qed.

(* ======================================================================== *)
(* 3. The claims of text                                                    *)
(* ======================================================================== *)

Theorem port_reify_text_claims_iff : port_reify_text_claims_iff_statement.
Proof.
  intro Xs. unfold port_reify_text_claims. split.
  - intros [H3 H4] s. constructor.
    + intros denv v ty. apply (proj2 (port_runs_as_text _ _ _ _ _)).
      exact (H3 s denv v ty).
    + intros dacc denv. apply (proj2 (port_runs_as_text _ _ _ _ _)).
      exact (H4 s dacc denv).
  - intro H. constructor.
    + intros sx denv v ty. apply (proj1 (port_runs_as_text _ _ _ _ _)).
      exact (reify_text_add_equation_on_variable _ (H sx) denv v ty).
    + intros sx dacc denv. apply (proj1 (port_runs_as_text _ _ _ _ _)).
      exact (reify_text_with_denv _ (H sx) dacc denv).
Qed.

Theorem reification_gives_text_claims : reification_gives_text_claims_statement.
Proof.
  intros R X name_of var_of kind_of G. constructor.
  - exact (text_de_add_equation_on_variable _ _ _ _ _ G).
  - exact (text_da_with_denv _ _ _ _ _ G).
Qed.

(* THE TWO FORMS OF THE LAW OF THE TEXTS: the instance over a machine
   is the group in the form of the states (the two forms of a reading
   that gives a value held are one, by the definitions); and the
   group [text_held_laws] gives the two. *)
Theorem port_reify_text_held_iff : port_reify_text_held_iff_statement.
Proof.
  intros St Xs. unfold port_reify_text_held. split.
  - intros [H1 H2]. constructor; [exact H1 | exact H2].
  - intros [H1 H2]. constructor; [exact H1 | exact H2].
Qed.

Theorem text_held_laws_give : text_held_laws_give_statement.
Proof.
  intros St Xs Ws H. constructor.
  - exact (da_text_held _ _ _ H).
  - exact (de_text_held _ _ _ H).
Qed.

(* ======================================================================== *)
(* 4. The group of the reification                                          *)
(* ======================================================================== *)

Theorem port_reification_ok_iff : port_reification_ok_iff_statement.
Proof.
  intros St Rs Vs kind_of tc cr. unfold port_reification_ok.
  pose (c2 := dcode_of (DE.t * T.Typing_env.t * T.t)).
  pose (c3 := c_vr).
  pose (c4 := c_smp).
  pose (c7 := dcode_of (K.t * Simple.t)).
  pose
    (c9 :=
       dcode_of
         (SimplifyPort.decl.Target_system.Machine_width.t * Named.t)).
  split.
  - intros [H2 H3 H4 H7 H8 H9]. constructor.
    + intros denv te ty tenv t.
      exact
        (proj2
           (port_if_returns_ok_iff St c2 _ (denv, te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 denv te ty tenv t)).
    + intros v.
      exact
        (proj2
           (port_if_returns_ok_iff St c3 _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 v)).
    + intros s.
      exact
        (proj2
           (port_if_returns_ok_iff St c4 _ s _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 s)).
    + intros k s s_m.
      exact
        (proj2
           (port_if_returns_ok_iff St c7 _ (k, s) _ _ _
              (fun _ _ _ => iff_refl _))
           (H7 k s s_m)).
    + intros s.
      exact
        (proj2
           (port_if_returns_ok_iff St c4 _ s _ _ _
              (fun _ _ _ => iff_refl _))
           (H8 s)).
    + intros mw term.
      exact
        (proj2
           (port_if_returns_ok_iff St c9 _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H9 mw term)).
  - intros [H2 H3 H4 H7 H8 H9]. constructor.
    + intros denv te ty tenv t.
      exact
        (proj1
           (port_if_returns_ok_iff St c2 _ (denv, te, ty) _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 denv te ty tenv t)).
    + intros v.
      exact
        (proj1
           (port_if_returns_ok_iff St c3 _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 v)).
    + intros s.
      exact
        (proj1
           (port_if_returns_ok_iff St c4 _ s _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 s)).
    + intros k s s_m.
      exact
        (proj1
           (port_if_returns_ok_iff St c7 _ (k, s) _ _ _
              (fun _ _ _ => iff_refl _))
           (H7 k s s_m)).
    + intros s.
      exact
        (proj1
           (port_if_returns_ok_iff St c4 _ s _ _ _
              (fun _ _ _ => iff_refl _))
           (H8 s)).
    + intros mw term.
      exact
        (proj1
           (port_if_returns_ok_iff St c9 _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H9 mw term)).
Qed.

(* ======================================================================== *)
(* 5. The calls of the walk are in the list of record                       *)
(* ======================================================================== *)

(* What a call that keeps and returns a value without a step answers is
   held at the state of the call: the state after is that state. *)
Lemma held_of_keeps_ret (St : states) (cx ca : dcode) (x : dEl cx)
    (a : dEl ca) (s : ocaml_state) :
  call_keeps St x (ret a) -> ok St s -> held St s x -> held St s a.
Proof.
  intros H Hok Hx. specialize (H 0 s Hok Hx). unfold wp, ends in H.
  rewrite run_ret in H. exact (proj1 (proj2 H)).
Qed.

Section The_calls.

  Context (starts : run_start -> Prop).

  #[local] Abbreviation St := (record_states starts).

  Lemma Lr : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma keeps_name_mode (x : SimplifyPort.decl.Bound_var.t) :
    call_keeps St x (SimplifyPort.decl.Bound_var.name_mode x).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_var.name_mode p))
      x using (in_list calls_Bound_var).
  Qed.

  Lemma keeps_bound_var (x : SimplifyPort.decl.Bound_var.t) :
    call_keeps St x (SimplifyPort.decl.Bound_var.var x).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_var.var p)) x
      using (in_list calls_Bound_var).
  Qed.

  Lemma keeps_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma keeps_name_var (v : SimplifyPort.decl.Variable_.t) :
    call_keeps St v (SimplifyPort.decl.Name.var v).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Name.var p)) v
      using (in_list calls_Name).
  Qed.

  Lemma keeps_typing_env (denv : DE.t) :
    call_keeps St denv (DE.typing_env denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.typing_env p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_find (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
      (k : K.t) :
    call_keeps St (te, nm, Some k) (T.Typing_env.find te nm (Some k)).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => T.Typing_env.find (F (F p)) (S (F p)) (S p)))
      (te, nm, Some k) using (in_list calls_Flambda2_types).
  Qed.

  (* The call of [T.reify] that the text makes. *)
  Lemma keeps_reify (denv : DE.t) (te : T.Typing_env.t) (ty : T.t) :
    call_keeps St (denv, te, ty) (reify_with_tests denv te ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => reify_with_tests (F (F p)) (S (F p)) (S p)))
      (denv, te, ty) using (in_text text_calls_lifting).
  Qed.

  Lemma keeps_is_normal (mode : SimplifyPort.decl.Name_mode.t) :
    call_keeps St mode (SimplifyPort.decl.Name_mode.is_normal mode).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Name_mode.is_normal p)) mode
      using (in_list calls_Name_mode).
  Qed.

  Lemma keeps_simple_var (v : SimplifyPort.decl.Variable_.t) :
    call_keeps St v (SimplifyPort.decl.Simple.var v).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Simple.var p)) v
      using (in_list calls_Simple).
  Qed.

  Lemma keeps_simple_equal (s t : Simple.t) :
    call_keeps St (s, t) (SimplifyPort.decl.Simple.equal s t).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Simple.equal (F p) (S p)))
      (s, t) using (in_list calls_Simple).
  Qed.

  Lemma keeps_kind (ty : T.t) : call_keeps St ty (T.kind ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.kind p)) ty
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_alias_type_of (k : K.t) (s : Simple.t) :
    call_keeps St (k, s) (T.alias_type_of k s).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.alias_type_of (F p) (S p))) (k, s)
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_add_equation_on_variable (denv : DE.t)
      (v : SimplifyPort.decl.Variable_.t) (ty : T.t) :
    call_keeps St (denv, v, ty)
      (SimplifyPort.decl.Downwards_env.add_equation_on_variable denv v ty).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            SimplifyPort.decl.Downwards_env.add_equation_on_variable
              (F (F p)) (S (F p)) (S p)))
      (denv, v, ty) using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_add_equation (te : T.Typing_env.t)
      (nm : SimplifyPort.decl.Name.t) (ty : T.t) :
    call_keeps St (te, nm, ty) (T.Typing_env.add_equation te nm ty).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => T.Typing_env.add_equation (F (F p)) (S (F p)) (S p)))
      (te, nm, ty) using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_with_denv (dacc : DA.t) (denv : DE.t) :
    call_keeps St (dacc, denv)
      (SimplifyPort.decl.Downwards_acc.with_denv dacc denv).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Downwards_acc.with_denv (F p) (S p)))
      (dacc, denv) using (in_list calls_Downwards_acc).
  Qed.

  Lemma keeps_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_create_simple (s : Simple.t) :
    call_keeps St s (Named.create_simple s).
  Proof.
    keeps_by (mk_call _ _ (fun p => Named.create_simple p)) s
      using (in_list calls_Flambda).
  Qed.

  Lemma keeps_create
      (machine_width : SimplifyPort.decl.Target_system.Machine_width.t)
      (term : Named.t) :
    call_keeps St (machine_width, term)
      (SimplifyPort.decl.Simplified_named.create machine_width term).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplified_named.create (F p) (S p)))
      (machine_width, term) using (in_list calls_Simplified_named).
  Qed.

  (* The simple of an answer [Simple] is held where the answer is: the
     list has the call that takes an answer apart, and it keeps. *)
  Lemma held_reified_simple (s : ocaml_state) (v : Simple.t) :
    ok St s -> held St s (T.Simple v) -> held St s v.
  Proof.
    intros Hok H.
    assert
      (Hk : call_keeps St (T.Simple v) (ret (Some v))).
    { keeps_by
        (mk_call _ _
           (fun r : T.reification_result =>
              ret (match r with
                   | T.Simple x1 => Some x1
                   | _ => None
                   end)))
        (T.Simple v) using (in_values values_Flambda2_types). }
    pose (cx := dcode_of T.reification_result).
    pose (ca := dcode_of (option Simple.t)).
    exact (held_of_keeps_ret St cx ca (T.Simple v) (Some v) s Hk Hok H).
  Qed.

  (* A term in [Or_invalid.Ok], and [Or_invalid.Invalid], are held: the
     list has the constructor and the constant, and each keeps. *)
  Lemma held_ok_made (s : ocaml_state)
      (v : SimplifyPort.decl.Simplified_named.t) :
    ok St s -> held St s v -> held St s (SimplifyPort.decl.Or_invalid.Ok v).
  Proof.
    intros Hok H.
    assert
      (Hk : call_keeps St v (ret (SimplifyPort.decl.Or_invalid.Ok v))).
    { keeps_by
        (mk_call _ _
           (fun p : SimplifyPort.decl.Simplified_named.t =>
              ret (SimplifyPort.decl.Or_invalid.Ok p)))
        v using (in_values values_Or_invalid). }
    pose (cx := dcode_of SimplifyPort.decl.Simplified_named.t).
    pose
      (ca :=
         dcode_of
           (SimplifyPort.decl.Or_invalid.t
              SimplifyPort.decl.Simplified_named.t)).
    exact
      (held_of_keeps_ret St cx ca v (SimplifyPort.decl.Or_invalid.Ok v) s Hk
         Hok H).
  Qed.

  Lemma held_invalid_made (s : ocaml_state) :
    ok St s ->
    held St s
      (@SimplifyPort.decl.Or_invalid.Invalid
         SimplifyPort.decl.Simplified_named.t).
  Proof.
    intro Hok.
    assert
      (Hk :
         call_keeps St tt
           (ret
              (@SimplifyPort.decl.Or_invalid.Invalid
                 SimplifyPort.decl.Simplified_named.t))).
    { keeps_by
        (mk_call _ _
           (fun _ : unit =>
              ret
                (@SimplifyPort.decl.Or_invalid.Invalid
                   SimplifyPort.decl.Simplified_named.t)))
        tt using (in_values values_Or_invalid). }
    pose (cx := dcode_of unit).
    pose
      (ca :=
         dcode_of
           (SimplifyPort.decl.Or_invalid.t
              SimplifyPort.decl.Simplified_named.t)).
    exact (held_of_keeps_ret St cx ca tt _ s Hk Hok I).
  Qed.

  (* THE TYPING ENVIRONMENT OF AN ACCUMULATOR HELD, as the text of the
     state has it, is held: the two records of the text by
     [reify_text_held], each field by its projection, which is in the
     list. *)
  Lemma held_accumulator_env (Xs : ocaml_state -> expr_readings)
      (dacc : DA.t) (s : ocaml_state) :
    reify_text_held St Xs -> ok St s -> held St s dacc ->
    held St s (accumulator_typing_env (Xs s) dacc).
  Proof.
    intros HH Hok Hd.
    pose proof (reify_da_text_held _ _ HH s dacc Hok Hd) as Hda.
    cbv beta in Hda.
    pose (c_dat := dcode_of DAt.t).
    pose (c_de := dcode_of DE.t).
    pose (c_det := dcode_of DEt.t).
    pose (c_te := dcode_of T.Typing_env.t).
    assert (Hdenv : held St s (DAt.denv (da_text (Xs s) dacc))).
    { exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_dat c_de DAt.denv _ s
           ltac:(in_tvalues tvalues_env_Downwards_acc) Hok Hda). }
    pose proof (reify_de_text_held _ _ HH s _ Hok Hdenv) as Hde.
    cbv beta in Hde.
    exact
      (held_of_ret_call list_of_record (simplify_start starts)
         (simplify_seed starts) c_det c_te DEt.typing_env _ s
         ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 6. Of the monad                                                          *)
(* ======================================================================== *)

(* What holds of what a call returns, for each index, holds for all. *)
Lemma if_returns_all {A Ix : Type} (m : M A) (Q : Ix -> A -> Prop) :
  (forall i : Ix, if_returns m (Q i)) ->
  if_returns m (fun a => forall i : Ix, Q i a).
Proof.
  intros H n s. unfold wp, ends.
  destruct (Port_monad.run m n s) as [a s' | e s' | ] eqn:E;
    [ | exact I | exact I].
  intro i. specialize (H i n s). unfold wp, ends in H. rewrite E in H.
  exact H.
Qed.

(* What is known of what a run returns holds of what it returned. *)
Lemma wp_of_returned {A : Type} (m : M A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) (a : A) (s' : ocaml_state) :
  Port_monad.run m n s = Returned a s' -> wp m Q any_exn n s -> Q a s'.
Proof. intros E H. unfold wp, ends in H. rewrite E in H. exact H. Qed.

(* A run that returned, then the rest. *)
Lemma wp_bind_returned {A B : Type} (m : M A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) (a : A)
    (s' : ocaml_state) :
  Port_monad.run m n s = Returned a s' -> wp (k a) Q any_exn n s' ->
  wp (bind m k) Q any_exn n s.
Proof. intros E H. unfold wp in *. rewrite run_bind, E. exact H. Qed.

(* ======================================================================== *)
(* 7. The equality against the simple of a variable                         *)
(* ======================================================================== *)

Theorem equal_false_not_the_variable : equal_false_not_the_variable_statement.
Proof.
  intros St Rs tc cr N tn nr alias_of Laws Hself s sv s_m x_m n st Hok
    Hheld.
  pose (c := dcode_of Simple.t).
  destruct (proj1 (held_pair_at St c c st s sv) Hheld) as [Hs Hsv].
  pose proof (Hself s n st Hok Hs) as Hrefl.
  unfold wp, ends in *.
  destruct (Port_monad.run (SimplifyPort.decl.Simple.equal s sv) n st)
    as [e st' | ex st' | ] eqn:Erun; [ | exact I | exact I].
  intros Hr Hrv He Heq. subst s_m.
  (* The two identifiers are one. *)
  assert (Hone : s = sv).
  { apply (names_one_law _ _ _ _ _ _ _ Laws st s sv x_m Hok).
    - exact (proj1 (vars_by_table _ _ _ _ _ _ _ Laws st s x_m Hok Hs) Hr).
    - exact
        (proj1 (vars_by_table _ _ _ _ _ _ _ Laws st sv x_m Hok Hsv) Hrv). }
  subst sv. rewrite Erun in Hrefl. rewrite Hrefl in He. discriminate He.
Qed.

(* ONE STEP OF THE WALK BY A CLAIM OF A NEST: the call keeps ([K]),
   and the claim [C], asked from the states after its anchor, is
   taken at the state of the step. IN THIS TEXT THE STATE OF THE STEP
   IS THE ANCHOR (the text makes the call at the state where the call
   before ended): that it comes after the anchor is the reflexivity
   of [stays], and the tactic uses no other fact of [stays]. *)
#[local] Ltac nest_side L :=
  cbv beta; first [ assumption | exact (stays_refl _ L _) | held_solve L ].

Tactic Notation "walk_nest" constr(L) open_constr(K) "with" open_constr(C)
    "as" ident(a) ident(s') ident(H) :=
  walk_assoc;
  eapply (wp_step _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C; nest_side L | ];
  intros a s' H ? ? ? ?; cbv beta in H.

(* The same with two facts of what the call returns: a claim [C1], by
   the tactic of a step of SimplifyStatesProofs.v, and the level [C2]
   of a nest, taken at its anchor as above. *)
Tactic Notation "walk_nest2" constr(L) open_constr(K) "with"
    open_constr(C1) "and" open_constr(C2) "as" ident(a) ident(s') ident(H1)
    ident(H2) :=
  walk_assoc;
  eapply (wp_step2 _ _ _ _ _ _ _ _ _ K);
  [ walk_side L | walk_side L | eapply C1; walk_side L
  | eapply C2; nest_side L | ];
  intros a s' H1 H2 ? ? ? ?; cbv beta in H1, H2.

(* ======================================================================== *)
(* 8. The theorem                                                           *)
(* ======================================================================== *)

Theorem try_to_reify_binds_states : try_to_reify_binds_states_statement.
Proof.
  intros starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr Laws HH HV HVTs
    HTs G GN GE dacc dbg term x kind_c allow_lifting tenv1 x_m Hscope Hfits
    n s0 Hok0 Hstart Hheld.
  cbv beta in Hstart. unfold reify_binds_start in Hstart.
  destruct Hstart as (Henv0 & Hxv & Hasks).
  pose proof (Lr starts) as L.
  pose proof (follows _ _ _ _ _ _ _ Laws) as Fo.
  pose proof (consts _ _ _ _ _ _ _ Laws) as Cs.
  pose proof (HVTs s0) as HVT.
  pose proof (HTs s0) as HT.
  unfold bound_variable_var_reads in Hxv.
  held_split L.
  assert (Hd0 : held (record_states starts) s0 dacc) by assumption.
  (* The typing environment of the accumulator, read at the start: it
     reads as [tenv1] by the start condition, and it is held. *)
  pose proof (held_accumulator_env starts Xs dacc s0 HH Hok0 Hd0) as Hte0.
  unfold accumulator_typing_env in Henv0, Hte0.
  unfold reify_binds_calls in Hasks.
  unfold SimplifyPort.lifting.Reification.try_to_reify.
  (* The name mode, the variable, the environment. *)
  walk_nest L (keeps_name_mode starts x) with Hasks as mode s1 Hmode.
  walk_nest2 L (keeps_bound_var starts x) with Hxv and Hmode as v s2 Hvx Hv.
  assert (Hv2 : held (record_states starts) s2 v) by assumption.
  (* The variable reads as [x_m] at every later state. *)
  assert (Hvar :
    forall s : ocaml_state,
      stays (record_states starts) s2 s -> Vs s v = x_m).
  { intros s Hst. rewrite (HV s2 s v Hst Hv2). exact Hvx. }
  walk_nest2 L (keeps_denv starts dacc)
    with (rat_ret _ _ _ (reify_text_da_denv (Xs s0) HVT dacc)) and Hv
    as denv s3 Hdenv_is Hdenv.
  subst denv.
  (* The name of the variable: read through the view at the state
     after the call that makes it. *)
  walk_nest2 L (keeps_name_var starts v)
    with (variable_name_ok _ _ _ _ _ _ GN v) and Hdenv
    as nm s4 Hname Hnm.
  rewrite (Hvar s3 ltac:(stays_chain L)) in Hname.
  (* The typing environment, through its text, at the same state. *)
  walk_assoc.
  destruct
    (rat_ret_returns _ _ _ n s4
       (reify_text_de_typing_env (Xs s0) HVT
          (DAt.denv (da_text (Xs s0) dacc))))
    as (te & Hrun & Hte_is).
  cbv beta in Hte_is. subst te.
  assert (Hte4 :
    held (record_states starts) s4
      (denv_typing_env (Xs s0) (DAt.denv (da_text (Xs s0) dacc))))
    by held_solve L.
  pose proof
    (wp_of_returned _ _ _ _ _ _ Hrun
       (Hnm n s4 ltac:(assumption) (stays_refl _ L s4)
          ltac:(held_solve L)))
    as Hte.
  cbv beta in Hte.
  apply (wp_bind_returned _ _ _ _ _ _ _ Hrun). cbv beta.
  (* The type found: its reading is the level of the find of the
     nest. The name is read at the state of this call. *)
  walk_nest L (keeps_find starts _ nm kind_c) with Hte as ty s6 Hty.
  destruct Hty as [Hfound Hty]. unfold found_type_reads in Hfound.
  destruct (Hfound ltac:(carry Fo L Henv0) Hname
              (mem_at_a_mode tenv1 Name_mode.normal (Name_var x_m) Hscope))
    as (t & Hfind & Htyreads).
  walk_nest2 L (keeps_typing_env starts _)
    with (rat_ret _ _ _ (reify_text_de_typing_env (Xs s0) HVT _)) and Hty
    as te' s7 Hte'_is Hte'.
  subst te'.
  (* The call of [T.reify] that the text makes. *)
  pose proof
    (found_type_well_formed tenv1 x_m (Some (kind_of kind_c)) t
       (proj1 (proj2 Hfits)) Hfind)
    as Hwf.
  walk_nest2 L (keeps_reify starts (DAt.denv (da_text (Xs s0) dacc)) _ ty)
    with (reify_ok _ _ _ _ _ _ G (DAt.denv (da_text (Xs s0) dacc)) _ ty
            tenv1 t)
    and Hte' as answer s8 Hreify Hanswer.
  destruct (Hreify ltac:(carry Fo L Henv0) ltac:(carry Fo L Htyreads) Hwf)
    as (Hsimple & Hinvalid).
  destruct answer as [to_lift | s | | ]; cbn [answer_binds_calls] in Hanswer.
  - (* An answer to lift, where the text does not lift. *)
    walk_nest L (keeps_is_normal starts mode) with Hanswer as normal s9
      Hnormal.
    rewrite Hnormal. apply wp_ret. left. reflexivity.
  - (* A simple: read at the state after the call. *)
    destruct (Hsimple s eq_refl) as (s_m & Hreads & Hsmem & Hskind & Honly).
    assert (Hs8 : held (record_states starts) s8 s).
    { apply (held_reified_simple starts s8 s); assumption. }
    assert (Hsreads : simple_reads (Rs s8) s s_m).
    { destruct Hreads as [[Hheld7 Hr7] | (d & c & Hd & Hc & ->)].
      - carry Fo L Hr7.
      - exact
          (table_reads_const (record_states starts) Rs tc cr s8 s d c Cs
             ltac:(assumption) Hs8 Hd Hc). }
    walk_nest2 L (keeps_simple_var starts v)
      with (simple_of_variable_ok _ _ _ _ _ _ G v) and Hanswer
      as sv s9 Hsvreads Hsv.
    rewrite (Hvar s8 ltac:(stays_chain L)) in Hsvreads.
    walk_nest2 L (keeps_simple_equal starts s sv)
      with (equal_false_not_the_variable _ Rs tc cr N tn nr _ Laws
              (simple_equal_self_ok _ _ _ _ _ _ G) s sv s_m x_m)
      and Hsv as same s10 Hsame_is Hkeeps.
    specialize (Hsame_is ltac:(carry Fo L Hsreads) Hsvreads).
    destruct same.
    + (* Equality answers true; the text returns the original term. *)
      apply wp_ret. left. reflexivity.
    + (* Another simple. *)
      specialize (Hkeeps eq_refl).
      unfold alias_equation_keeps_calls, accumulator_typing_env in Hkeeps.
      assert (Hother : s_m <> Var x_m) by exact (Hsame_is eq_refl).
      (* The alias type. *)
      walk_nest2 L (keeps_kind starts ty)
        with (kind_of_type_ok _ _ _ _ _ _ GN ty t) and Hkeeps
        as k s11 Hk_is Hk.
      specialize (Hk_is ltac:(carry Fo L Htyreads)).
      walk_nest2 L (keeps_alias_type_of starts k s)
        with (alias_type_ok _ _ _ _ _ _ G k s s_m) and Hk
        as alias s12 Haliasreads Halias.
      specialize (Haliasreads ltac:(carry Fo L Hsreads)).
      rewrite Hk_is in Haliasreads.
      (* The equation: the declared function keeps, and runs as its
         text; the text is stepped through from the same state. *)
      walk_assoc.
      eapply (wp_step (record_states starts) _ _ _ _ _ n s12
                (keeps_add_equation_on_variable starts _ v alias));
        [ assumption | held_solve L | | ].
      { apply
          (via_text_wp _ _ _
             (fun (t' : DEt.t) (s' : ocaml_state) =>
                exists tenv2 : Typing_env.t,
                  env_reads (Rs s') (DEt.typing_env t') tenv2
                  /\ held (record_states starts) s' (DEt.typing_env t')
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
             n s12
             (reify_text_add_equation_on_variable _ HT _ v alias)).
        unfold DEt.add_equation_on_variable.
        (* The name again: read through the view at the state after
           the call that makes it, which is the state of the call of
           the equation. *)
        walk_nest2 L (keeps_name_var starts v)
          with (variable_name_ok _ _ _ _ _ _ GN v) and Halias
          as nm' s12a Hname' Heqkeeps.
        rewrite (Hvar s12 ltac:(stays_chain L)) in Hname'.
        unfold equation_keeps_calls in Heqkeeps.
        walk_nest2 L
          (keeps_add_equation starts
             (denv_typing_env (Xs s0) (DAt.denv (da_text (Xs s0) dacc))) nm'
             alias)
          with (equation_ok _ _ _ _ GE
                  (denv_typing_env (Xs s0) (DAt.denv (da_text (Xs s0) dacc)))
                  nm' alias tenv1 (Name_var x_m)
                  (alias_type_of (FlambdaTypeGrammar.kind t) s_m))
          and Heqkeeps as te2 s13 Heq Hkept.
        apply wp_ret.
        assert (Henv12 :
          env_reads (Rs s12a)
            (denv_typing_env (Xs s0) (DAt.denv (da_text (Xs s0) dacc)))
            tenv1)
          by carry Fo L Henv0.
        assert (Halias12 :
          type_reads (Rs s12a) alias
            (alias_type_of (FlambdaTypeGrammar.kind t) s_m))
          by carry Fo L Haliasreads.
        destruct (Heq
                    (conj Henv12
                       (conj Hname'
                          (conj Halias12
                             (conj Hfits
                                (type_fits_alias tenv1
                                   (FlambdaTypeGrammar.kind t) s_m
                                   (mem_simple_at_mode tenv1 Name_mode.normal
                                      s_m Hsmem)
                                   Hskind))))))
          as (tenv2 & Hreads2 & Hok2 & Hterms2).
        exists tenv2.
        split; [exact Hreads2 | ]. split; [assumption | ].
        split; [exact (Hkept tenv1 tenv2 Henv12 Hreads2) | ].
        split; [exact Hok2 | exact Hterms2]. }
      intros denv2 s13 (tenv2 & Hreads2 & Hheld2 & Hkept2 & Hok2 & Hterms2)
        Hok13 Hdenv2 Hg13 Hst13.
      (* The accumulator with that environment: its text, at the
         reading of every state. *)
      walk L (keeps_with_denv starts dacc denv2)
        with (if_returns_all
                (SimplifyPort.decl.Downwards_acc.with_denv dacc denv2)
                (fun (si : ocaml_state) (a : DA.t) =>
                   da_text (Xs si) a
                   = DAt.update_denv (da_text (Xs si) dacc) denv2)
                (fun si : ocaml_state =>
                   rat_ret _ _ _
                     (reify_text_with_denv _ (HTs si) dacc denv2)))
        as dacc2 s14 Hdacc2.
      (* The term. *)
      walk L (keeps_denv starts dacc2) as denv3 s15.
      walk L (keeps_machine_width starts denv3) as machine_width s16.
      walk L (keeps_create_simple starts s)
        with (create_simple_ok _ _ _ _ _ _ G s) as created s17 Hcreated.
      subst created.
      walk L (keeps_create starts machine_width _)
        with (term_of_created_ok _ _ _ _ _ _ G machine_width
                (SimplifyPort.decl.Flambda.Simple s))
        as sn s18 Hsn.
      cbn [is_the_term] in Hsn.
      apply wp_ret. right. exists s, s_m, tenv2.
      split; [exact Hsn | ]. split; [carry Fo L Hsreads | ].
      split; [ | split; [ | split; [exact Hkept2 | ]]].
      * apply (text_env_gives_accumulator (Rs s18) (Xs s0) HVT).
        unfold accumulator_typing_env. cbn [snd]. rewrite (Hdacc2 s0).
        carry Fo L Hreads2.
      * unfold cue_of. cbn [snd]. rewrite (Hdacc2 s18). reflexivity.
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
    apply wp_ret. left. reflexivity.
  - (* Invalid. *)
    apply wp_ret. unfold reified_binds. cbn [fst].
    intros good good' tenv kind d Hstarts.
    exact
      (reified_invalid_no_value good good' tenv tenv1 x_m kind d
         (Some (kind_of kind_c)) t Hstarts Hscope Hfind (Hinvalid eq_refl)).
Qed.

(* ======================================================================== *)
(* 9. The companion                                                         *)
(* ======================================================================== *)

Theorem no_flag_does_not_lift : no_flag_does_not_lift_statement.
Proof.
  intros St dacc x kind s0. unfold reify_does_not_lift_calls.
  do 8
    (intros ? ? ? ? ?; apply wp_any; [intros ? ? | intros ? ?; exact I];
     cbv beta).
  match goal with
  | |- match ?a with _ => _ end => destruct a
  end;
    try exact I.
  intros ? ? ? ? ?.
  apply wp_any; [intros normal ?; apply Bool.andb_false_r | ].
  intros ? ?. exact I.
Qed.

(* One level of a nest: what the first gives at a call, the second
   has there. *)
#[local] Ltac nest_level H :=
  let n := fresh "n" in
  let s := fresh "s" in
  let Hok := fresh "Hok" in
  let Hst := fresh "Hst" in
  let Hh := fresh "Hh" in
  intros n s Hok Hst Hh;
  eapply wp_weaken;
    [exact (H n s Hok Hst Hh) | | intros ? ? He; exact He];
  clear H; intros ? ? H; cbv beta in H |- *.

Theorem reify_calls_do_not_lift : reify_calls_do_not_lift_statement.
Proof.
  intros St Rs Xs ND tnm nmr kind_of dacc x kind allow_lifting tenv1 x_m s0
    H.
  unfold reify_binds_calls in H. unfold reify_does_not_lift_calls.
  do 6 nest_level H.
  (* The level of the find: the companion takes the next level and
     not the reading of the type found. *)
  destruct H as [_ H].
  do 2 nest_level H.
  match goal with
  | |- match ?a with _ => _ end => destruct a
  end;
    cbn [answer_binds_calls] in H; [exact H | exact I | exact I | exact I].
Qed.

(* THE WALK OF THE TEXT WITH THE LEMMAS [keeps_...] ONLY: at each
   return the state is of the record, comes after the start and holds
   the pair. THE NEST IS USED ONCE, where the answer is to lift: its
   last level says that the text does not lift. Each level of the nest
   is taken at the state where the call before ended, which is its
   anchor ([stays] is reflexive there). *)
Theorem try_to_reify_keeps_states : try_to_reify_keeps_states_statement.
Proof.
  intros starts dacc dbg term x kind_c allow_lifting n s0 Hok0 Hasks Hheld.
  pose proof (Lr starts) as L.
  cbv beta in Hasks. unfold reify_does_not_lift_calls in Hasks.
  held_split L.
  unfold SimplifyPort.lifting.Reification.try_to_reify.
  walk_nest L (keeps_name_mode starts x) with Hasks as mode s1 Hmode.
  walk_nest L (keeps_bound_var starts x) with Hmode as v s2 Hv.
  walk_nest L (keeps_denv starts dacc) with Hv as denv s3 Hdenv.
  walk_nest L (keeps_name_var starts v) with Hdenv as nm s4 Hnm.
  walk_nest L (keeps_typing_env starts denv) with Hnm as te s5 Hte.
  walk_nest L (keeps_find starts te nm kind_c) with Hte as ty s6 Hty.
  walk_nest L (keeps_typing_env starts denv) with Hty as te' s7 Hte'.
  walk_nest L (keeps_reify starts denv te' ty) with Hte' as answer s8
    Hanswer.
  destruct answer as [to_lift | s | | ].
  - (* An answer to lift, where the text does not lift. *)
    walk_nest L (keeps_is_normal starts mode) with Hanswer as normal s9
      Hnormal.
    rewrite Hnormal. apply wp_ret.
    split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
    assert
      (Hout :
         held (record_states starts) s9 (SimplifyPort.decl.Or_invalid.Ok term)).
    { apply (held_ok_made starts); [assumption | held_solve L]. }
    held_solve L.
  - (* A simple. *)
    assert (Hs8 : held (record_states starts) s8 s).
    { apply (held_reified_simple starts s8 s); assumption. }
    walk L (keeps_simple_var starts v) as sv s9.
    walk L (keeps_simple_equal starts s sv) as same s10.
    destruct same.
    + apply wp_ret.
      split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
      assert
        (Hout :
           held (record_states starts) s10
             (SimplifyPort.decl.Or_invalid.Ok term)).
      { apply (held_ok_made starts); [assumption | held_solve L]. }
      held_solve L.
    + walk L (keeps_kind starts ty) as k s11.
      walk L (keeps_alias_type_of starts k s) as alias s12.
      walk L (keeps_add_equation_on_variable starts denv v alias)
        as denv2 s13.
      walk L (keeps_with_denv starts dacc denv2) as dacc2 s14.
      walk L (keeps_denv starts dacc2) as denv3 s15.
      walk L (keeps_machine_width starts denv3) as machine_width s16.
      walk L (keeps_create_simple starts s) as created s17.
      walk L (keeps_create starts machine_width created) as sn s18.
      apply wp_ret.
      split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
      assert
        (Hout :
           held (record_states starts) s18
             (SimplifyPort.decl.Or_invalid.Ok sn)).
      { apply (held_ok_made starts); [assumption | held_solve L]. }
      held_solve L.
  - (* Nothing is known. *)
    apply wp_ret.
    split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
    assert
      (Hout :
         held (record_states starts) s8 (SimplifyPort.decl.Or_invalid.Ok term)).
    { apply (held_ok_made starts); [assumption | held_solve L]. }
    held_solve L.
  - (* Invalid. *)
    apply wp_ret.
    split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
    pose proof (held_invalid_made starts s8 ltac:(assumption)) as Hout.
    held_solve L.
Qed.

(* ======================================================================== *)
(* 10. The statement with the whole premise over a machine                  *)
(* ======================================================================== *)

Theorem reify_machine_statement_iff : reify_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr Laws HH HV HVT
      HT G GN GE dacc dbg term x kind_c allow_lifting tenv1 x_m Hscope Hfits
      n s Hok Hstart Hheld.
    apply
      (H starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr dacc dbg term x
         kind_c allow_lifting tenv1 x_m n s).
    unfold port_reify_binds_premise, greify_binds_premise.
    split; [exact (proj1 (state_laws_iff _ Rs tc cr N tn nr) Laws) | ].
    split; [exact (proj2 (port_reify_text_held_iff _ Xs) HH) | ].
    split; [exact HV | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HVT) | ].
    split; [exact (proj2 (port_reify_text_claims_iff Xs) HT) | ].
    split.
    { exact (proj2 (port_reification_ok_iff _ Rs Vs kind_of tc cr) G). }
    split.
    { exact (proj2 (port_name_kind_claims_iff _ Rs ND tnm nmr Vs kind_of) GN). }
    split; [exact (proj2 (port_equation_claims_iff _ Rs ND tnm nmr) GE) | ].
    split; [exact Hscope | ].
    split; [exact Hfits | ].
    split; [exact Hok | ].
    split; [exact Hheld | ].
    exact
      (proj2
         (port_reify_binds_start_iff _ Rs Xs ND tnm nmr Vs kind_of dacc x
            kind_c allow_lifting tenv1 x_m s)
         Hstart).
  - intros H starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr dacc dbg term
      x kind_c allow_lifting tenv1 x_m n s Hprem.
    unfold port_reify_binds_premise, greify_binds_premise in Hprem.
    destruct Hprem
      as (Laws & HH & HV & HVT & HT & G & GN & GE & Hscope & Hfits & Hok
          & Hheld & Hstart).
    exact
      (H starts Rs Xs ND tnm nmr Vs kind_of tc cr N tn nr
         (proj2 (state_laws_iff _ Rs tc cr N tn nr) Laws)
         (proj1 (port_reify_text_held_iff _ Xs) HH) HV
         (proj1 (port_value_text_claims_iff Xs) HVT)
         (proj1 (port_reify_text_claims_iff Xs) HT)
         (proj1 (port_reification_ok_iff _ Rs Vs kind_of tc cr) G)
         (proj1 (port_name_kind_claims_iff _ Rs ND tnm nmr Vs kind_of) GN)
         (proj1 (port_equation_claims_iff _ Rs ND tnm nmr) GE) dacc dbg term
         x kind_c allow_lifting tenv1 x_m Hscope Hfits n s Hok
         (proj1
            (port_reify_binds_start_iff _ Rs Xs ND tnm nmr Vs kind_of dacc x
               kind_c allow_lifting tenv1 x_m s)
            Hstart)
         Hheld).
Qed.
