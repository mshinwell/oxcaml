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


(* THE STATEMENT OF THE UNIT OF THE
   PARAMETERS OF A CONTINUATION AT THE UNKNOWN TYPES OF THEIR SUBKINDS
   ([unknown_types_machine_statement],
   SimplifyJoinUnknownTypesStatesSpec.v), PROVED, with its whole
   premise as its one premise ([unknown_types_machine]). Nothing
   here needs review but that the theorem has the statement of its
   name. NOTHING IS ASSUMED IN THIS FILE: the readings, the laws, the
   groups of claims, the start and the nest are parts of the one
   premise of the theorem. NO EXAMPLE IS BUILT: that the whole
   premise holds at one machine is shown nowhere.

   THE WALK.
   - The premise is taken part by part in the form of the states
     ([port_unknown_types_premise_parts]), and each group in that
     form by its own theorem.
   - The declared call returns as its text (the first claim of
     text): what holds of every return of the text, from the state
     of the call, holds of the reading of every return of the call.
   - The text is the list of the parameters, then the declared map
     that makes the modes, then the declared map of two lists that
     makes the types ([unknown_types_text_is_parts]), then the text
     of [add_parameters], UNFOLDED: the list of the parameters
     again; the comparison of the two lengths, WALKED (the call
     keeps the states; where the declared comparison reports
     unequal the text ends in a fatal error and does not return:
     only that the call keeps the states is taken of it, and no
     claim that what it answers is right); then the declared fold
     of two lists.
     [add_parameters_text_is_fold] IS NOT USED: it
     gives the comparison as a computation of which nothing is
     known. That the function given to the fold is the one written
     in the Spec file ([unknown_typed_step]) is checked by Rocq
     where the lemma of the fold closes the walk.
   - Each of the three functions of lists returns as the function
     gone through from the first element (the other three claims of
     text), from a state that holds its inputs ([modes_made],
     [types_made], [fold_made]).
   - THE MODES ([modes_walk]), THE TYPES ([types_walk]) AND THE FOLD
     ([fold2_walk]), each by induction on the list of the
     parameters. Each step of the fold is the function of the text,
     WALKED CALL BY CALL ([typed_one_walk]; the definition of the
     variable by [define_variable0_asked], which carries the rest
     of the nest through the calls of the definition). NOTHING IS
     ASSUMED OF A STEP: that it keeps the states is shown, from its
     calls.
   - EACH DECLARED CALL OF THE WALK IS SHOWN IN THE LIST OF RECORD, so it
     keeps the states of record: four lemmas [keeps_...] here, each
     by the tactic over the list of the declared calls; those of
     SimplifyJoinDefineStatesProofs.v; and three fields of
     [record_loop_keeps] (SimplifyJoinEquationsStatementsProofs.v:
     the kind with a subkind of a parameter, the unknown type of a
     subkind, the adding of an equation). The width of the machine
     is a projection of the record of the text, which is in the
     list ([held_text_width]). Nothing is assumed of a call beside
     the claims of the groups and the nest.
   - THE MODEL'S PART is the landed one
     (SimplifyJoinUnknownTypesProofs.v: [type_made],
     [params_typed_nil], [params_typed_last]).

   WHERE "THIS STATE FOLLOWS THE ANCHOR" COMES FROM. Each call of the
   nest is asked from the states that follow its anchor: the state
   after the call before it in the nest, and for the first the
   state of the call of the text. THE TEXT MAKES CALLS THAT THE NEST
   HAS NOT, so at four places a call of the nest is not made at its
   anchor:
   - the first call that makes a mode, after the list of the
     parameters is taken: by the keeping of that call;
   - the call of the bound name of a parameter, after the calls, if
     the text makes any, on the replay history and on the variables
     defined by scope: by the keeping of those calls;
   - the call of the variable of the bound variable, after the
     calls, if any, on the variables defined at toplevel: by their
     keeping;
   - the first call of the fold, after the list of the parameters
     is taken again and the two lengths are compared: by the
     keeping of those two calls.
   Every other call of the nest is made at the very state that its
   anchor is. So this walk uses that [stays] is transitive as well
   as reflexive. Each lemma of a walk takes the state [sa] of an
   anchor beside the state [s] of the walk, with [stays St sa s],
   and says of what is asked next that it is asked at a state that
   the state after follows.

   WHAT IS USED OF THE PREMISE: each of the eleven parts of the
   groups, that the state has [ok] and holds the two inputs, and
   each of the seven parts of the start. OF THE GROUPS, FIELD BY
   FIELD: the two parts of the law of the readings; both fields of
   the group of a definition and both of the group
   of the name of a variable and the kind of a type; OF THE FIVE
   CLAIMS OF THE PARAMETERS, TWO (the list; the kind with a subkind
   of a parameter): the name of a parameter, the kind of a kind
   with a subkind and the bottom type of a kind are not used; the
   one claim of the variable of a parameter, the one of an
   equation, the one of the unknown type of a subkind; the four
   claims of text. OF THE NEST, the three things asked of each
   equation: that it keeps and that it keeps the simples at the
   normal name mode go, with the claim of an equation, to
   [equation_sound_shown_later]
   (SimplifyJoinEquationsStatementsProofs.v); that it adds no name
   is used of the reading of the environment given and of the
   reading that the lemma gives of the answer.
   WHAT THE UNIT BEFORE THE CODES HAD AND THIS PROOF DOES WITHOUT: the
   law that the view of the names follows the states (the name of
   the variable is read at the state after the call that makes it,
   and the equation is called at that state); a nest asked from
   every state of record; claims of text of every function;
   several fields of a definition, of every reading.

   THE ORDER. 1. Steps. 2. The calls of the text are in the list of
   record. 3. The allocation modes. 4. The types. 5. One parameter:
   its definition, with what is asked carried through it, and the
   equation of its type. 6. The fold over the parameters and the
   types. 7. The three functions of lists, each from its claim of
   text. 8. The text. 9. The statement.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [port_unknown_types_premise_parts], WAS WRITTEN AS
   A FILE OF ITS OWN: it has its head comment, the files that it
   requires, and its text. Where its head comment says "this file", it
   speaks of this part. *)

(* THE PARAMETERS OF A
   CONTINUATION AT THE UNKNOWN TYPES OF THEIR SUBKINDS: THE
   INSTANCES OVER A MACHINE ARE THE FORMS OF THE STATES, AND THE
   FUNCTIONS WRITTEN IN THE SPEC FILE ARE THOSE OF THE TEXT. Nothing
   here needs review but that each of the five theorems has the
   statement of its name (SimplifyJoinUnknownTypesStatesSpec.v).
   NOTHING IS ASSUMED IN THIS FILE. THE STATEMENT OF THE UNIT
   ([unknown_types_machine_statement]) IS NOT PROVED HERE: its proof
   is SimplifyJoinUnknownTypesStatesProofs.v, which uses three of
   these five by their names ([unknown_types_text_is_parts],
   [port_unknown_types_text_claims_iff],
   [port_unknown_types_premise_parts]) and the theorem of the nest
   through the last of the three. IT DOES NOT USE
   [add_parameters_text_is_fold]: it walks the comparison of the two
   lengths, which that theorem gives as a computation of which
   nothing is known.

   - [unknown_types_text_is_parts], [add_parameters_text_is_fold]: by
     computation. The witness of the second (the comparison of the
     two lengths, with its fatal error) is found by Rocq.
   - [port_unknown_types_text_claims_iff]: by the theorem that the
     form of a claim of text over a machine, at the machine of the
     text, is the form over the monad ([port_returns_as_text_iff],
     SimplifyJoinDefineStatesProofs.v), four times.
   - [port_unknown_types_asks_calls_iff]: by induction on the list
     of the parameters, three times (the modes, the types, the
     fold), with the kit's theorem that the form of a call after
     another over a machine is the form of the states
     ([port_later_ok_iff]), and the three lemmas of the unit of the
     equations for what is asked of an equation
     (SimplifyJoinEquationsStatesProofs.v).
   - [port_unknown_types_premise_parts]: by unfolding, and the
     theorem of the nest.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_acc Downwards_env Flambda2_types
  Flambda_debug_uid Flambda_kind List ListLabels Name Name_mode Simple
  Stdlib_ Target_system Variable_.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyJoinEquationsMachineSpec SimplifyJoinEquationsPremiseSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinEquationsStatesProofs
  SimplifyReturnsAsTextSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec SimplifyJoinDefineStatesProofs
  SimplifyJoinUnknownTypesMachineSpec SimplifyJoinUnknownTypesStatesSpec.
Import ListNotations.

#[local] Abbreviation bp_t := SimplifyPort.decl.Bound_parameter.t.
#[local] Abbreviation bps_t := SimplifyPort.decl.Bound_parameters.t.
#[local] Abbreviation mode_t := SimplifyPort.decl.Alloc_mode.For_types.t.
#[local] Abbreviation width_t :=
  SimplifyPort.decl.Target_system.Machine_width.t.
#[local] Abbreviation det_t := SimplifyPort.env.Downwards_env.t.
#[local] Abbreviation denv_t := SimplifyPort.decl.Downwards_env.t.

(* The codes of the declared types of the inputs of the calls. *)
#[local] Abbreviation c_te := (dcode_of T.Typing_env.t).
#[local] Abbreviation c_ty := (dcode_of T.t).
#[local] Abbreviation c_bp := (dcode_of bp_t).
#[local] Abbreviation c_nm := (dcode_of SimplifyPort.decl.Name.t).
#[local] Abbreviation c_ks := (dcode_of K.With_subkind.t).
#[local] Abbreviation c_kd := (dcode_of K.t).
#[local] Abbreviation c_mw := (dcode_of width_t).
#[local] Abbreviation c_am := (dcode_of mode_t).
#[local] Abbreviation c_bv := (dcode_of SimplifyPort.decl.Bound_var.t).
#[local] Abbreviation c_var := (dcode_of SimplifyPort.decl.Variable_.t).
#[local] Abbreviation c_uid :=
  (dcode_of SimplifyPort.decl.Flambda_debug_uid.t).
#[local] Abbreviation c_bn := (dcode_of SimplifyPort.decl.Bound_name.t).
#[local] Abbreviation t_da := SimplifyPort.decl.Downwards_acc.t.
#[local] Abbreviation t_smp := SimplifyPort.decl.Simple.t.

(* ======================================================================== *)
(* 1. The functions of the Spec file are those of the text                  *)
(* ======================================================================== *)

Theorem unknown_types_text_is_parts : unknown_types_text_is_parts_statement.
Proof. intros extra t params. reflexivity. Qed.

Theorem add_parameters_text_is_fold : add_parameters_text_is_fold_statement.
Proof. intros extra t params tys. eexists. reflexivity. Qed.

(* ======================================================================== *)
(* 2. The four claims of text                                               *)
(* ======================================================================== *)

Theorem port_unknown_types_text_claims_iff : port_unknown_types_text_claims_iff_statement.
Proof.
  intros St Xs. split.
  - intros [H1 H2 H3 H4]. constructor.
    + intros extra denv params.
      exact (proj2
               (port_returns_as_text_iff St (dcode_of (denv_t * bps_t)) _ _
                  (denv, params) _ _ _)
               (H1 extra denv params)).
    + intros l.
      exact (proj2
               (port_returns_as_text_iff St (dcode_of (list bp_t)) _ _ l _ _
                  _)
               (H2 l)).
    + intros width l modes.
      exact (proj2
               (port_returns_as_text_iff St
                  (dcode_of (width_t * list bp_t * list mode_t)) _ _
                  (width, l, modes) _ _ _)
               (H3 width l modes)).
    + intros extra t l tys.
      exact (proj2
               (port_returns_as_text_iff St
                  (dcode_of (det_t * list bp_t * list T.t)) _ _ (t, l, tys)
                  _ _ _)
               (H4 extra t l tys)).
  - intros [H1 H2 H3 H4]. constructor.
    + intros extra denv params.
      exact (proj1
               (port_returns_as_text_iff St (dcode_of (denv_t * bps_t)) _ _
                  (denv, params) _ _ _)
               (H1 extra denv params)).
    + intros l.
      exact (proj1
               (port_returns_as_text_iff St (dcode_of (list bp_t)) _ _ l _ _
                  _)
               (H2 l)).
    + intros width l modes.
      exact (proj1
               (port_returns_as_text_iff St
                  (dcode_of (width_t * list bp_t * list mode_t)) _ _
                  (width, l, modes) _ _ _)
               (H3 width l modes)).
    + intros extra t l tys.
      exact (proj1
               (port_returns_as_text_iff St
                  (dcode_of (det_t * list bp_t * list T.t)) _ _ (t, l, tys)
                  _ _ _)
               (H4 extra t l tys)).
Qed.

(* ======================================================================== *)
(* 3. The nest                                                              *)
(* ======================================================================== *)

Lemma unknown_modes_made_calls_iff (St : states) {A : Type} (l : list A) :
  forall (asked asked' : list mode_t -> ocaml_state -> Prop)
    (s0 : ocaml_state),
    (forall (modes : list mode_t) (s : ocaml_state),
       asked modes s <-> asked' modes s) ->
    unknown_modes_made_calls St l asked s0
    <-> gunknown_modes_made_calls opaque0 El_o0 opaque1 El_o1 port_machine
          St c_am SimplifyPort.decl.Alloc_mode.For_types.unknown l asked' s0.
Proof.
  induction l as [ | a l IH]; intros asked asked' s0 H.
  { exact (H [] s0). }
  cbn [unknown_modes_made_calls gunknown_modes_made_calls].
  pose (cu := dcode_of unit). apply (port_later_ok_iff St s0 cu _ tt).
  intros _ mode s1. apply IH. intros modes s. exact (H (mode :: modes) s).
Qed.

Lemma unknown_types_made_calls_iff (St : states) (width : width_t)
    (params : list bp_t) :
  forall (modes : list mode_t)
    (asked asked' : list T.t -> ocaml_state -> Prop) (s0 : ocaml_state),
    (forall (tys : list T.t) (s : ocaml_state),
       asked tys s <-> asked' tys s) ->
    unknown_types_made_calls St width params modes asked s0
    <-> gunknown_types_made_calls opaque0 El_o0 opaque1 El_o1 port_machine
          St c_ty c_bp c_ks c_mw c_am SimplifyPort.decl.Bound_parameter.kind
          T.unknown_with_subkind width params modes asked' s0.
Proof.
  induction params as [ | param params IH]; intros modes asked asked' s0 H.
  { destruct modes; [exact (H [] s0) | apply iff_refl]. }
  destruct modes as [ | mode modes]; [apply iff_refl | ].
  cbn [unknown_types_made_calls gunknown_types_made_calls].
  pose (cp := c_bp). apply (port_later_ok_iff St s0 cp _ param).
  intros _ ks s1.
  pose (cu := dcode_of (option mode_t * width_t * K.With_subkind.t)).
  apply (port_later_ok_iff St s1 cu _ (Some mode, width, ks)).
  intros _ ty s2. apply IH. intros tys s. exact (H (ty :: tys) s).
Qed.

Lemma unknown_fold_asks_calls_iff (St : states)
    (Rs : ocaml_state -> readings) (params : list bp_t) :
  forall (tys : list T.t) (te : T.Typing_env.t) (s0 : ocaml_state),
    unknown_fold_asks_calls St Rs te params tys s0
    <-> gunknown_fold_asks_calls opaque0 El_o0 opaque1 El_o1 port_machine St
          c_te c_ty c_bp c_nm c_kd c_bv c_var c_uid c_bn t_da t_smp
          SimplifyPort.decl.Name_mode.t (fun s => port_readings (Rs s))
          SimplifyPort.decl.Name_mode.normal
          SimplifyPort.decl.Bound_parameter.var_and_uid
          SimplifyPort.decl.Bound_var.create SimplifyPort.decl.Bound_var.var
          SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
          T.kind SimplifyPort.decl.Name.var T.Typing_env.add_equation te
          params tys s0.
Proof.
  induction params as [ | param params IH]; intros tys te s0.
  { destruct tys; apply iff_refl. }
  destruct tys as [ | ty tys]; [apply iff_refl | ].
  cbn [unknown_fold_asks_calls gunknown_fold_asks_calls].
  pose (cp := c_bp). apply (port_later_ok_iff St s0 cp _ param).
  intros _ vu s1.
  pose
    (cvu :=
       dcode_of
         (SimplifyPort.decl.Variable_.t
          * SimplifyPort.decl.Flambda_debug_uid.t)).
  apply (port_later_ok_iff St s1 cvu _ (fst vu, snd vu)).
  intros _ bv s2.
  pose (cty := c_ty). apply (port_later_ok_iff St s2 cty _ ty).
  intros _ k s3.
  pose (cbv := c_bv). apply (port_later_ok_iff St s3 cbv _ bv).
  intros _ the_name s4.
  pose
    (cd := dcode_of (T.Typing_env.t * SimplifyPort.decl.Bound_name.t * K.t)).
  apply (port_later_ok_iff St s4 cd _ (te, the_name, k)).
  intros _ te1 s5.
  apply (port_later_ok_iff St s5 cbv _ bv).
  intros _ v s6.
  pose (cv := c_var). apply (port_later_ok_iff St s6 cv _ v).
  intros _ nm s7.
  apply and_iff2; [exact (equation_keeps_calls_port St Rs te1 nm ty s7) | ].
  apply and_iff2; [exact (equation_terms_calls_port St Rs te1 nm ty s7) | ].
  apply and_iff2;
    [exact (equation_adds_no_name_calls_iff St Rs te1 nm ty s7) | ].
  pose (ce := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
  apply (port_later_ok_iff St s7 ce _ (te1, nm, ty)).
  intros _ te' s8. exact (IH tys te' s8).
Qed.

Theorem port_unknown_types_asks_calls_iff : port_unknown_types_asks_calls_iff_statement.
Proof.
  intros St Rs Xs J denv params' s. apply iff_sym.
  unfold port_unknown_types_asks_calls, gunknown_types_asks_calls,
    unknown_types_asks_calls.
  apply unknown_modes_made_calls_iff. intros modes s1.
  apply unknown_types_made_calls_iff. intros tys s2.
  exact (unknown_fold_asks_calls_iff St Rs _ tys _ s2).
Qed.

(* ======================================================================== *)
(* 4. The whole premise, part by part                                       *)
(* ======================================================================== *)

Theorem port_unknown_types_premise_parts : port_unknown_types_premise_parts_statement.
Proof.
  intros St Rs X Xs J Dv Dn tv vr tnm nmr Vs denv params' tenv params kinds
    s.
  pose proof (port_unknown_types_asks_calls_iff St Rs Xs J denv params' s)
    as Ha.
  split.
  - intros (G & Hok & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    split; [exact G | split; [exact Hok | split; [exact Hh | ]]].
    split; [exact H1 | split; [exact H2 | split; [exact H3 | ]]].
    split; [exact H4 | split; [exact H5 | split; [exact H6 | ]]].
    exact (proj1 Ha H7).
  - intros (G & Hok & Hh & H1 & H2 & H3 & H4 & H5 & H6 & H7).
    split; [exact G | split; [exact Hok | split; [exact Hh | ]]].
    split; [exact H1 | split; [exact H2 | split; [exact H3 | ]]].
    split; [exact H4 | split; [exact H5 | split; [exact H6 | ]]].
    exact (proj2 Ha H7).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_env Flambda2_types Flambda_debug_uid
  Flambda_kind List ListLabels Name Name_mode Target_system Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyJoinEquationsProofs
  SimplifyJoinDefineProofs SimplifyJoinUnknownTypesProofs SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyExprStateLawsSpec
  SimplifyMachineReadingsSpec SimplifyDefinitionsMachineSpec
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyEnvironmentsPortSpec SimplifyEnvironmentsPortProofs
  SimplifyJoinParametersMachineSpec SimplifyJoinParametersPortSpec
  SimplifyJoinParametersPortProofs SimplifyJoinEquationsPremiseSpec
  SimplifyJoinEquationsStatesSpec SimplifyJoinEquationsStatementsProofs
  SimplifyJoinUseEnvTextsSpec SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec SimplifyJoinDefineStatesSpec
  SimplifyJoinDefineStatesProofs SimplifyJoinUnknownTypesMachineSpec
  SimplifyJoinUnknownTypesStatesSpec SimplifyTermsCallsPortSpec
  SimplifyTermsCallsPortProofs.
Import ListNotations.

Module AM := SimplifyPort.decl.Alloc_mode.
Module MW := SimplifyPort.decl.Target_system.Machine_width.

(* ======================================================================== *)
(* 1. Steps                                                                 *)
(* ======================================================================== *)

(* The types made for a list of parameters, held, are made as they
   read at a state after. *)
Lemma types_made_later (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (X : expr_readings) (J : join_readings)
    (s s' : ocaml_state) (bps : list BP.t) (tys : list T.t) :
  stays St s s' -> held St s tys ->
  Forall2 (type_made (Rs s) X J) bps tys ->
  Forall2 (type_made (Rs s') X J) bps tys.
Proof.
  intros Hst Hh H. induction H as [ | p ty bps tys Hm _ IH]; [constructor | ].
  apply held_types_cons in Hh. destruct Hh as [Hty Htys].
  constructor; [ | exact (IH Htys)].
  destruct Hm as (k & sk & t & Hk & Ht & Hrest).
  exists k, sk, t. split; [exact Hk | split; [ | exact Hrest]].
  exact (type_reads_carried St Rs F s s' ty t Ht Hst Hty).
Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma keeps_unknown_mode : call_keeps St tt (AM.For_types.unknown tt).
  Proof.
    keeps_by (mk_call _ _ (fun p => AM.For_types.unknown p)) tt
      using (in_list calls_Alloc_mode).
  Qed.

  Lemma keeps_ty_kind (ty : T.t) : call_keeps St ty (T.kind ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.kind p)) ty
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_name_var (v : VS.t) :
    call_keeps St v (SimplifyPort.decl.Name.var v).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Name.var p)) v
      using (in_list calls_Name).
  Qed.

  Lemma keeps_compare_lengths (la : list BP.t) (lb : list T.t) :
    call_keeps St (la, lb) (SimplifyPort.decl.List.compare_lengths la lb).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p =>
            @SimplifyPort.decl.List.compare_lengths BP.t T.t (F p) (S p)))
      (la, lb) using (in_list calls_List).
  Qed.

  (* The width of the machine of the record of the text of an
     environment is held where the record is: by its projection,
     which is in the list. *)
  Lemma held_text_width (s : ocaml_state) (t : DEt.t) :
    ok St s -> held St s t -> held St s (DEt.machine_width t).
  Proof.
    intros Hok Ht.
    exact
      (held_of_ret_call list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of DEt.t) (dcode_of MW.t)
         DEt.machine_width t s ltac:(in_tvalues tvalues_env_Downwards_env)
         Hok Ht).
  Qed.

  (* ====================================================================== *)
  (* 3. The allocation modes                                                *)
  (* ====================================================================== *)

  (* THE MODES, from a state [s] that follows the anchor [sa] of the
     nest: one unknown mode for each element. The modes are held and
     are as many as the elements; and what is asked of them is asked
     at a state that the state after follows. *)
  Lemma modes_walk :
    forall (l : list BP.t) (asked : list AM.For_types.t -> ocaml_state -> Prop)
      (n : nat) (sa s : ocaml_state),
      ok St s -> stays St sa s -> unknown_modes_made_calls St l asked sa ->
      wp (map_from_first unknown_mode_of l)
        (fun modes s' =>
           ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' modes
           /\ Datatypes.length modes = Datatypes.length l
           /\ exists sb : ocaml_state, stays St sb s' /\ asked modes sb)
        any_exn n s.
  Proof.
    pose proof (Lb starts) as L.
    induction l as [ | a l IH]; intros asked n sa s Hok Hsa Hask;
      cbn [map_from_first unknown_modes_made_calls] in *.
    - apply wp_ret.
      split; [exact Hok | split; [apply grows_refl | split]].
      + apply (stays_refl St L).
      + split; [exact I | split; [reflexivity | ]].
        exists sa. split; [exact Hsa | exact Hask].
    - change (unknown_mode_of a) with (AM.For_types.unknown tt).
      walk L keeps_unknown_mode with Hask as mode s1 Hask1.
      eapply wp_then;
        [apply (IH (fun modes s0 => asked (mode :: modes) s0) n s1 s1);
         [assumption | stays_chain L | exact Hask1]
        | ].
      intros modes s2 (Hok2 & Hg2 & Hs2 & Hm & Hlen & sb & Hsb & Hasked).
      apply wp_ret.
      split; [exact Hok2 | split; [grows_chain | split; [stays_chain L | ]]].
      split; [held_solve L | ].
      split; [cbn [Datatypes.length]; rewrite Hlen; reflexivity | ].
      exists sb. split; [exact Hsb | exact Hasked].
  Qed.

End The_calls.

(* ======================================================================== *)
(* 4. The types                                                             *)
(* ======================================================================== *)

Section The_walk.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) {Dv Dn : Type} (tv : table_view VS.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> VS.t -> variable).

  Local Abbreviation St := (record_states starts).

  Context (TF : type_env_follow St Rs) (TH : port_de_text_held St Xs)
    (FV : view_follows St tv) (VV : port_variables_by_view St Vs tv vr)
    (HD : definitions_claims St Rs Vs kind_of)
    (HN : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HP : parameter_claims St Rs X J tv vr tnm nmr)
    (HPV : port_param_variable_claims St J)
    (HQ : equation_sound_claims St Rs tnm nmr)
    (HS : subkind_claims St Rs (subkind_of X))
    (HT : unknown_types_text_claims St Xs).

  (* THE TYPES, from a state [s] that follows the anchor [sa] of the
     nest: for each parameter and its mode, the kind with a subkind
     of the parameter, then the unknown type of it at the mode and
     the width, which is the 64-bit one where there is a parameter.
     The types are held and are made as the claims say, as they read
     at the state after; and what is asked of them is asked at a
     state that the state after follows. *)
  Lemma types_walk (width : MW.t) :
    forall (bps : list BP.t) (modes : list AM.For_types.t)
      (kinds : list (flambda_kind * param_subkind))
      (asked : list T.t -> ocaml_state -> Prop) (n : nat)
      (sa s : ocaml_state),
      ok St s -> stays St sa s -> held St s width -> held St s bps ->
      held St s modes ->
      Datatypes.length modes = Datatypes.length bps ->
      Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k) bps
        kinds ->
      (bps <> [] -> width = MW.mk_Sixty_four) ->
      unknown_types_made_calls St width bps modes asked sa ->
      wp (map2_from_first (unknown_type_of width) bps modes)
        (fun tys s' =>
           ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' tys
           /\ Forall2 (type_made (Rs s') X J) bps tys
           /\ exists sb : ocaml_state, stays St sb s' /\ asked tys sb)
        any_exn n s.
  Proof.
    pose proof (Lb starts) as L.
    pose proof (record_loop_keeps starts) as HK.
    pose proof HP as [Gto_list Gname Gkind Gsubkind Gbottom].
    pose proof HS as [Sunknown].
    induction bps as [ | p bps IH];
      intros modes kinds asked n sa s Hok Hsa Hw Hbps Hmodes Hlen Hkinds
        Hwidth Hask;
      destruct modes as [ | mode modes]; cbn [Datatypes.length] in Hlen;
      try discriminate Hlen;
      cbn [map2_from_first unknown_types_made_calls] in *.
    - apply wp_ret.
      split; [exact Hok | split; [apply grows_refl | split]].
      + apply (stays_refl St L).
      + split; [exact I | split; [constructor | ]].
        exists sa. split; [exact Hsa | exact Hask].
    - inversion Hkinds as [ | p0 k0 bps0 kinds0 Hk Hkinds']; subst.
      destruct k0 as [k sk].
      pose proof (Hwidth ltac:(discriminate)) as Ew. subst width.
      destruct Hbps as [Hp0 Hbps0].
      assert (Hp : held St s p) by exact Hp0.
      assert (Hbps' : held St s bps) by exact Hbps0.
      destruct Hmodes as [Hmode0 Hmodes0].
      assert (Hmode : held St s mode) by exact Hmode0.
      assert (Hmodes' : held St s modes) by exact Hmodes0.
      unfold unknown_type_of at 1.
      walk2 L (k_kind St HK p) with (Gkind p) and Hask as ks s1 Hks Hask1.
      subst ks.
      walk2 L (k_unknown St HK (Some mode) MW.mk_Sixty_four _)
        with (Sunknown (Some mode) _ k sk Hk) and Hask1 as ty s2 Hun Hask2.
      destruct Hun as (t & Ht & Hkind & _ & Hnn & Hwf & Hval).
      eapply wp_then;
        [apply
           (IH modes kinds0 (fun tys s0 => asked (ty :: tys) s0) n s2 s2);
         [assumption | stays_chain L | held_solve L | held_solve L
         | held_solve L | injection Hlen as Hlen; exact Hlen | exact Hkinds'
         | intros _; reflexivity | exact Hask2]
        | ].
      intros tys s3 (Hok3 & Hg3 & Hs3 & Htys & Hmade & sb & Hsb & Hasked).
      apply wp_ret.
      split; [exact Hok3 | split; [grows_chain | split; [stays_chain L | ]]].
      split; [held_solve L | ].
      split; [ | exists sb; split; [exact Hsb | exact Hasked]].
      constructor; [ | exact Hmade].
      exists k, sk, t. split; [exact Hk | ].
      split;
        [exact
           (type_reads_carried St Rs TF s2 s3 ty t Ht Hs3 ltac:(assumption))
        | ].
      split; [exact Hkind | split; [exact Hnn | ]].
      split; [exact Hwf | exact Hval].
  Qed.

  (* ====================================================================== *)
  (* 5. One parameter                                                       *)
  (* ====================================================================== *)

  (* THE DEFINITION OF A VARIABLE, walked, WITH WHAT IS ASKED CARRIED
     THROUGH IT, from a state [s] that follows the anchor [sa] of what
     is asked: [A] is asked of the typing environment that the
     definition answers and of the state after the definition,
     wherever the call of the bound name, asked after [sa], and then
     the definition, asked after the state after that call, return.
     It holds of the typing environment of what the function answers
     and of a state that the state after the function follows (the
     function makes calls after the definition). *)
  Lemma define_variable0_asked (extra : bool) (t : DEt.t) (x : BV.t)
      (k : K.t) (tenv : Typing_env.t) (x_m : variable)
      (A : T.Typing_env.t -> ocaml_state -> Prop) (n : nat)
      (sa s : ocaml_state) :
    ok St s -> stays St sa s -> held St s x -> held St s k ->
    fields_held starts s t ->
    bound_variable_reads_after St Vs s x x_m ->
    env_reads (Rs s) (DEt.typing_env t) tenv ->
    Typing_env.mem None tenv (Name_var x_m) = false ->
    typing_env_fits tenv ->
    later_ok St sa x (BN.create_var x)
      (fun _ the_name s1 =>
         later_ok St s1 (DEt.typing_env t, the_name, k)
           (T.Typing_env.add_definition (DEt.typing_env t) the_name k)
           (fun _ te' s2 => A te' s2)) ->
    wp (DEt.define_variable0 extra t x k)
      (fun t' s' =>
         ok St s' /\ grows St s s' /\ stays St s s'
         /\ fields_held starts s' t'
         /\ (exists sb : ocaml_state,
               stays St sb s' /\ A (DEt.typing_env t') sb)
         /\ exists tenv' : Typing_env.t,
              env_reads (Rs s') (DEt.typing_env t') tenv'
              /\ one_defined tenv x_m (kind_of k) tenv')
      any_exn n s.
  Proof.
    intros Hok Hsa Hx Hk (Hte & Hrh & Hl & Hd & Hv) Hbv Henv Hmem Hfits Hask.
    pose proof (Lb starts) as L. pose proof HD as [_ Djoined].
    unfold DEt.define_variable0.
    eapply wp_then;
      [exact (history_block starts extra t x n s Hok Hx Hrh) | ].
    intros rh s1 (Hok1 & Hg1 & Hs1 & Hrh1). cbv beta.
    eapply wp_then;
      [apply (scope_block starts extra t x k rh n s1); walk_side L | ].
    intros d s2 (Hok2 & Hg2 & Hs2 & Hd2). cbv beta.
    assert (Hst2 : stays St s s2) by stays_chain L.
    assert (Hx2 : held St s2 x) by held_solve L.
    walk2 L (keeps_create_var starts x)
      with (Djoined (DEt.typing_env t) x k tenv x_m s Hbv n s2 Hok2 Hst2 Hx2)
      and Hask as the_name s3 Hdef Hask1.
    assert (Hok3 : ok St s3) by assumption.
    assert
      (Hin3 : held St s3 (DEt.typing_env t, the_name, k)) by held_solve L.
    walk2 L (keeps_add_definition starts (DEt.typing_env t) the_name k)
      with (Hdef n s3 Hok3 (stays_refl St L s3) Hin3)
      and (Hask1 n s3 Hok3 (stays_refl St L s3) Hin3) as te' s4 Hte' HA.
    assert (Henv3 : env_reads (Rs s3) (DEt.typing_env t) tenv).
    { apply (env_later St Rs TF s s3 _ tenv Henv);
        [stays_chain L | exact Hte]. }
    destruct (Hte' Henv3 Hmem)
      as (tenv' & Hreads' & Hdok & Hdterms & Hdnames & Hdkept).
    assert (Hone : one_defined tenv x_m (kind_of k) tenv')
      by exact (conj (Hdkept Hfits) (conj Hdok (conj Hdterms Hdnames))).
    eapply wp_then;
      [apply (toplevel_block starts t x n s4); walk_side L | ].
    intros vdat s5 (Hok5 & Hg5 & Hs5 & Hv5). cbv beta.
    apply wp_ret.
    split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
    split.
    - split; [change (held St s5 te'); held_solve L | ].
      split; [change (held St s5 rh); held_solve L | ].
      split; [change (held St s5 (DEt.lifted t)); held_solve L | ].
      split; [change (held St s5 d); held_solve L | ].
      change (held St s5 vdat). held_solve L.
    - split; [exists s4; split; [stays_chain L | exact HA] | ].
      exists tenv'. split; [ | exact Hone].
      change (env_reads (Rs s5) te' tenv').
      apply (env_later St Rs TF s4 s5 te' tenv' Hreads');
        [stays_chain L | held_solve L].
  Qed.

  (* ONE PARAMETER AND ITS TYPE, by the function of the text, from a
     state [s1] that follows the anchor [sa] of the nest: the state
     holds them and the five fields, the variable of the parameter
     reads through the view as [x], the type as [t], which names
     nothing; and the nest is asked for this pair and the pairs
     after it. *)
  Lemma typed_one_walk (extra : bool) (t1 : DEt.t) (p : BP.t) (ty : T.t)
      (x : variable) (t : flambda_type) (tenv1 : Typing_env.t)
      (rest : list BP.t) (tys : list T.t) (n : nat) (sa s1 : ocaml_state) :
    ok St s1 -> stays St sa s1 -> held St s1 p -> held St s1 ty ->
    fields_held starts s1 t1 ->
    reads_at tv vr s1 (fst (param_parts J p)) x ->
    type_reads (Rs s1) ty t ->
    names_nothing t ->
    type_well_formed t = true ->
    env_reads (Rs s1) (DEt.typing_env t1) tenv1 ->
    Typing_env.mem None tenv1 (Name_var x) = false ->
    typing_env_fits tenv1 ->
    unknown_fold_asks_calls St Rs (DEt.typing_env t1) (p :: rest) (ty :: tys)
      sa ->
    wp (unknown_typed_step extra t1 p ty)
      (fun t' s' =>
         ok St s' /\ grows St s1 s' /\ stays St s1 s'
         /\ fields_held starts s' t'
         /\ (exists sb : ocaml_state,
               stays St sb s'
               /\ unknown_fold_asks_calls St Rs (DEt.typing_env t') rest tys
                    sb)
         /\ exists tenv_d tenv2 : Typing_env.t,
              env_reads (Rs s') (DEt.typing_env t') tenv2
              /\ one_defined tenv1 x (FlambdaTypeGrammar.kind t) tenv_d
              /\ shown tenv_d
                   (fun statics valuation =>
                      exists v : value,
                        FlambdaMapSpec.lookup x valuation = Some v
                        /\ type_satisfied statics valuation v t
                        /\ type_tags_of_blocks valuation t)
                   tenv2 (fun _ _ => True)
              /\ no_new_name tenv_d tenv2)
      any_exn n s1.
  Proof.
    intros Hok Hsa Hp Hty Hf Hx Ht Hnn Hwf Henv Hmem Hfits Hasks.
    pose proof (Lb starts) as L.
    pose proof (record_loop_keeps starts) as HK.
    pose proof HPV as [Gvar].
    pose proof HD as [Dbound _].
    pose proof HN as [Nname Nkind].
    pose proof Hf as (Hte1 & _).
    cbn [unknown_fold_asks_calls] in Hasks.
    unfold unknown_typed_step. pose (c_bp := dcode_of BP.t).
    (* The variable of the parameter. *)
    walk2 L (keeps_var_and_uid starts p) with (of_port St c_bp p _ _ (Gvar p))
      and Hasks as vu s2 Hvu Hasks1.
    destruct vu as [v uid].
    cbn [fst snd r_param_id port_param_readings] in Hvu, Hasks1.
    subst v. cbv beta iota. held_split L.
    pose proof (held_normal starts s2 ltac:(assumption)) as Hnormal.
    (* The bound variable. *)
    walk2 L (keeps_bv_create starts (fst (param_parts J p)) uid NMd.normal)
      with (Dbound (fst (param_parts J p)) uid) and Hasks1
      as bv s3 Hbv Hasks2.
    assert (Hv2 : Vs s2 (fst (param_parts J p)) = x).
    { apply VV; [assumption | ].
      change (reads_at tv vr s2 (fst (param_parts J p)) x).
      apply (reads_at_stays St _ _ _ tv vr s1 s2 _ x FV); [ | exact Hx].
      stays_chain L. }
    rewrite Hv2 in Hbv.
    unfold DEt.add_variable0.
    (* The kind of the type. *)
    walk2 L (keeps_ty_kind starts ty) with (Nkind ty t) and Hasks2
      as k s4 Hk Hasks3.
    assert (Ht3 : type_reads (Rs s3) ty t) by (carry_te TF L Ht).
    specialize (Hk Ht3).
    assert (Hf4 : fields_held starts s4 t1).
    { apply (fields_later starts s1 s4 t1 Hf). grows_chain. }
    assert (Henv4 : env_reads (Rs s4) (DEt.typing_env t1) tenv1)
      by (carry_te TF L Henv).
    assert (Hok4 : ok St s4) by assumption.
    assert (Hbv4 : held St s4 bv) by held_solve L.
    assert (Hk4 : held St s4 k) by assumption.
    assert (Hst34 : stays St s3 s4) by stays_chain L.
    pose proof (bound_variable_reads_later St L Vs s3 s4 bv x Hst34 Hbv)
      as Hbvr4.
    (* The definition, with the rest of the nest carried through it. *)
    eapply wp_then;
      [exact
         (define_variable0_asked extra t1 bv k tenv1 x _ n s4 s4 Hok4
            (stays_refl St L s4) Hbv4 Hk4 Hf4 Hbvr4 Henv4 Hmem Hfits Hasks3)
      | ].
    intros t2 s5
      (Hok5 & Hg5 & Hs5 & Hf5 & (sd & Hsd & HA) & tenv_d & Hte_d & Hone).
    cbv beta in HA |- *. rewrite Hk in Hone.
    pose proof Hf5 as (Hte5 & _).
    assert (Hst35 : stays St s3 s5) by stays_chain L.
    assert (Hbv5 : held St s5 bv) by held_solve L.
    (* The variable of the bound variable, and its name. *)
    walk2 L (keeps_bv_var starts bv)
      with (proj1 Hbv n s5 Hok5 Hst35 Hbv5) and HA as v' s6 Hv' Hasks5.
    walk2 L (keeps_name_var starts v') with (Nname v') and Hasks5
      as nm s7 Hnm Hasks6.
    rewrite Hv' in Hnm.
    destruct Hasks6 as (Hkeeps & Hterms & Hno & Hrest).
    assert (Hte7 : env_reads (Rs s7) (DEt.typing_env t2) tenv_d)
      by (carry_te TF L Hte_d).
    assert (Hty7 : type_reads (Rs s7) ty t) by (carry_te TF L Ht).
    assert (Hfits_d : typing_env_fits tenv_d) by exact (proj1 (proj1 Hone)).
    (* The equation: the claim of the group with what it keeps and
       that it keeps the simples at the normal name mode; that it
       adds no name; and the rest of the nest. *)
    pose (c_e := dcode_of (T.Typing_env.t * SimplifyPort.decl.Name.t * T.t)).
    walk L (k_add St HK (DEt.typing_env t2) nm ty)
      with
        (later_both St s7 c_e _ _ _ _
           (equation_sound_shown_later St Rs Dn tnm nmr HQ
              (DEt.typing_env t2) nm ty tenv_d x t s7 Hfits_d
              (names_nothing_fits tenv_d t Hnn Hwf) Hkeeps Hterms)
           (later_both St s7 c_e _ _ _ _ Hno Hrest))
      as te' s8 Heq.
    destruct Heq as (Hshown & Hno' & Hrest').
    destruct (Hshown Hte7 Hnm Hty7) as (tenv2 & Hte2 & Hsh).
    apply wp_ret.
    split; [assumption | split; [grows_chain | split; [stays_chain L | ]]].
    assert (Hg58 : grows St s5 s8) by grows_chain.
    destruct (fields_later starts s5 s8 t2 Hf5 Hg58)
      as (_ & Hb & Hc & Hd & He).
    split.
    - split; [change (held St s8 te'); assumption | ].
      split; [exact Hb | split; [exact Hc | split; [exact Hd | exact He]]].
    - split; [exists s8; split; [apply (stays_refl St L) | exact Hrest'] | ].
      exists tenv_d, tenv2.
      split; [exact Hte2 | split; [exact Hone | split; [exact Hsh | ]]].
      exact (Hno' tenv_d tenv2 Hte7 Hte2).
  Qed.

  (* ====================================================================== *)
  (* 6. The fold over the parameters and the types                          *)
  (* ====================================================================== *)

  (* THE FOLD, from a state [s1] that follows the anchor [sa] of the
     nest: [xs_pre] and [ks_pre] are the variables and the kinds of
     the parameters gone through, [tenv1] what the typing environment
     reached reads as. *)
  Lemma fold2_walk (extra : bool) (tenv : Typing_env.t) :
    forall (rest : list BP.t) (tys : list T.t)
      (xs_pre xs_rest : list variable)
      (ks_pre ks_rest : list (flambda_kind * param_subkind)) (t1 : DEt.t)
      (tenv1 : Typing_env.t) (n : nat) (sa s1 : ocaml_state),
      ok St s1 -> stays St sa s1 -> held St s1 rest -> held St s1 tys ->
      fields_held starts s1 t1 ->
      Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x) rest
        xs_rest ->
      Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
        rest ks_rest ->
      Forall2 (type_made (Rs s1) X J) rest tys ->
      NoDup (xs_pre ++ xs_rest) ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
        (xs_pre ++ xs_rest) ->
      env_reads (Rs s1) (DEt.typing_env t1) tenv1 ->
      params_typed tenv xs_pre ks_pre tenv1 ->
      unknown_fold_asks_calls St Rs (DEt.typing_env t1) rest tys sa ->
      wp (fold_left2_from_first (unknown_typed_step extra) t1 rest tys)
        (fun t' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (DEt.typing_env t') tenv'
             /\ params_typed tenv (xs_pre ++ xs_rest) (ks_pre ++ ks_rest)
                  tenv')
        any_exn n s1.
  Proof.
    induction rest as [ | p rest IH];
      intros tys xs_pre xs_rest ks_pre ks_rest t1 tenv1 n sa s1 Hok Hsa Hrest
        Htys Hf Hxs Hks Hmade Hnodup Hfresh Henv Htyped Hasks.
    - inversion Hxs; subst. inversion Hks; subst. inversion Hmade; subst.
      cbn [fold_left2_from_first]. apply wp_ret. exists tenv1.
      rewrite !app_nil_r. split; assumption.
    - inversion Hxs as [ | p0 x rest0 xs' Hx Hxs']; subst.
      inversion Hks as [ | p1 ksk rest1 ks' Hk Hks']; subst.
      inversion Hmade as [ | p2 ty rest2 tys' Hm Hmade']; subst.
      destruct ksk as [km sk]. pose proof (Lb starts) as L.
      destruct Hm as (km' & sk' & t & Hka & Ht & Hkt & Hnn & Hwf & Hval).
      rewrite Hk in Hka. injection Hka as <- <-.
      destruct Hrest as [Hp0 Hrest0].
      assert (Hp : held St s1 p) by exact Hp0.
      assert (Hrest' : held St s1 rest) by exact Hrest0.
      destruct Htys as [Hty0 Htys0].
      assert (Hty : held St s1 ty) by exact Hty0.
      assert (Htys' : held St s1 tys') by exact Htys0.
      assert (Hfits1 : typing_env_fits tenv1)
        by exact (proj1 (proj1 Htyped)).
      assert (Hfresh1 : Typing_env.mem None tenv1 (Name_var x) = false).
      { destruct (Typing_env.mem None tenv1 (Name_var x)) eqn:E;
          [exfalso | reflexivity].
        destruct Htyped as (_ & Hnames & _).
        apply (proj1 (Hnames _)) in E. destruct E as [(y & Hy & Heq) | E].
        - injection Heq as Heq. rewrite <- Heq in Hy.
          apply NoDup_remove_2 in Hnodup. apply Hnodup.
          apply in_or_app. left. exact Hy.
        - apply Forall_app in Hfresh. destruct Hfresh as [_ Hfresh].
          inversion Hfresh as [ | x0 xs0 Hx0 _]; subst.
          rewrite Hx0 in E. discriminate E. }
      cbn [fold_left2_from_first].
      eapply wp_then;
        [exact
           (typed_one_walk extra t1 p ty x t tenv1 rest tys' n sa s1 Hok Hsa
              Hp Hty Hf Hx Ht Hnn Hwf Henv Hfresh1 Hfits1 Hasks)
        | ].
      intros t2 s2
        (Hok2 & Hg2 & Hs2 & Hf2 & (sb & Hsb & Hasks2) & tenv_d & tenv2
         & Henv2 & Hone & Hshown & Hnonew).
      cbv beta.
      replace (xs_pre ++ x :: xs') with ((xs_pre ++ [x]) ++ xs')
        by (rewrite <- app_assoc; reflexivity).
      replace (ks_pre ++ (km, sk) :: ks')
        with ((ks_pre ++ [(km, sk)]) ++ ks')
        by (rewrite <- app_assoc; reflexivity).
      apply
        (IH tys' (xs_pre ++ [x]) xs' (ks_pre ++ [(km, sk)]) ks' t2 tenv2 n
           sb s2).
      + exact Hok2.
      + exact Hsb.
      + held_solve L.
      + held_solve L.
      + exact Hf2.
      + exact
          (ids_read_later St tv vr (fun p => fst (param_parts J p)) s1 s2
             rest xs' FV Hs2 Hxs').
      + exact Hks'.
      + exact (types_made_later St Rs TF X J s1 s2 rest tys' Hs2 Htys' Hmade').
      + rewrite <- app_assoc. exact Hnodup.
      + rewrite <- app_assoc. exact Hfresh.
      + exact Henv2.
      + destruct Hnn as (_ & _ & Htagn & _). rewrite Hkt in Hone.
        exact
          (params_typed_last tenv tenv1 tenv_d tenv2 xs_pre ks_pre x km sk t
             (proj1 (proj1 Hfits1)) Htyped Hone Hshown Hnonew Htagn Hval).
      + exact Hasks2.
  Qed.

  (* ====================================================================== *)
  (* 7. The three functions of lists, each from its claim of text           *)
  (* ====================================================================== *)

  (* The declared map that makes the modes, from a state that holds
     the list. *)
  Lemma modes_made (l : list BP.t)
      (asked : list AM.For_types.t -> ocaml_state -> Prop) (n : nat)
      (sa s : ocaml_state) :
    ok St s -> stays St sa s -> held St s l ->
    unknown_modes_made_calls St l asked sa ->
    wp (unknown_modes_map l)
      (fun modes s' =>
         ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' modes
         /\ Datatypes.length modes = Datatypes.length l
         /\ exists sb : ocaml_state, stays St sb s' /\ asked modes sb)
      any_exn n s.
  Proof.
    intros Hok Hsa Hl Hask. pose (c_l := dcode_of (list BP.t)).
    eapply
      (wp_of_text St c_l l _ _ _ _ _ n s (modes_map_as_text _ _ HT l) Hok Hl);
      [exact (modes_walk starts l asked n sa s Hok Hsa Hask)
      | intros a s' Hq; exact Hq].
  Qed.

  (* The declared map of two lists that makes the types, from a state
     that holds the width and the two lists. *)
  Lemma types_made (width : MW.t) (bps : list BP.t)
      (modes : list AM.For_types.t)
      (kinds : list (flambda_kind * param_subkind))
      (asked : list T.t -> ocaml_state -> Prop) (n : nat)
      (sa s : ocaml_state) :
    ok St s -> stays St sa s -> held St s width -> held St s bps ->
    held St s modes ->
    Datatypes.length modes = Datatypes.length bps ->
    Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k) bps
      kinds ->
    (bps <> [] -> width = MW.mk_Sixty_four) ->
    unknown_types_made_calls St width bps modes asked sa ->
    wp (unknown_types_map2 width bps modes)
      (fun tys s' =>
         ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' tys
         /\ Forall2 (type_made (Rs s') X J) bps tys
         /\ exists sb : ocaml_state, stays St sb s' /\ asked tys sb)
      any_exn n s.
  Proof.
    intros Hok Hsa Hw Hbps Hmodes Hlen Hkinds Hwidth Hask.
    pose (c_w := dcode_of (MW.t * list BP.t * list AM.For_types.t)).
    eapply
      (wp_of_text St c_w (width, bps, modes) _ _ _ _ _ n s
         (types_map2_as_text _ _ HT width bps modes) Hok
         (conj (conj Hw Hbps) Hmodes));
      [exact
         (types_walk width bps modes kinds asked n sa s Hok Hsa Hw Hbps
            Hmodes Hlen Hkinds Hwidth Hask)
      | intros a s' Hq; exact Hq].
  Qed.

  (* The declared fold of two lists that defines the parameters and
     gives them their types, from a state that holds the record of
     the text and the two lists. *)
  Lemma fold_made (extra : bool) (tenv : Typing_env.t) (bps : list BP.t)
      (tys : list T.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (t1 : DEt.t) (n : nat)
      (sa s1 : ocaml_state) :
    ok St s1 -> stays St sa s1 -> held St s1 t1 -> held St s1 bps ->
    held St s1 tys ->
    Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x) bps
      params ->
    Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k) bps
      kinds ->
    Forall2 (type_made (Rs s1) X J) bps tys ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    env_reads (Rs s1) (DEt.typing_env t1) tenv ->
    typing_env_fits tenv ->
    unknown_fold_asks_calls St Rs (DEt.typing_env t1) bps tys sa ->
    wp (unknown_typed_fold extra t1 bps tys)
      (fun t' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (DEt.typing_env t') tenv'
           /\ params_typed tenv params kinds tenv')
      any_exn n s1.
  Proof.
    intros Hok Hsa Ht1 Hbps Htys Hxs Hks Hmade Hnodup Hfresh Henv Hfits
      Hasks.
    pose (c_f := dcode_of (DEt.t * list BP.t * list T.t)).
    eapply
      (wp_of_text St c_f (t1, bps, tys) _ _ _ _ _ n s1
         (typed_fold_as_text _ _ HT extra t1 bps tys) Hok
         (conj (conj Ht1 Hbps) Htys));
      [exact
         (fold2_walk extra tenv bps tys [] params [] kinds t1 tenv n sa s1
            Hok Hsa Hbps Htys (held_text_fields starts s1 t1 Hok Ht1) Hxs Hks
            Hmade Hnodup Hfresh Henv (params_typed_nil tenv Hfits) Hasks)
      | intros a s' Hq; exact Hq].
  Qed.

  (* ====================================================================== *)
  (* 8. The text                                                            *)
  (* ====================================================================== *)

  (* THE CALL, from a state with [ok] that holds the environment and
     the parameters and at which the start holds. *)
  Lemma text_walk (extra : bool) (denv : DEd.t) (params' : BPs.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s (denv, params') ->
    unknown_types_start St Rs X Xs J tv vr denv params' tenv params kinds s ->
    wp (DEd.add_parameters_with_unknown_types extra None None denv params')
      (fun denv' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (port_de_te Xs s' denv') tenv'
           /\ params_typed tenv params kinds tenv')
      any_exn n s.
  Proof.
    intros Hok Hheld
      (Hread & [Hparams Hkinds] & Hfits & Hnodup & Hfresh & Hwidth & Hasks).
    pose proof (Lb starts) as L.
    destruct Hheld as [Hdenv0 Hparams0].
    assert (Hdenv : held St s denv) by exact Hdenv0.
    assert (Hparams' : held St s params') by exact Hparams0.
    pose (c_in := dcode_of (DEd.t * BPs.t)).
    apply
      (wp_of_text St c_in (denv, params') _ _ _ _
         (fun t' s' =>
            exists tenv' : Typing_env.t,
              env_reads (Rs s') (DEt.typing_env t') tenv'
              /\ params_typed tenv params kinds tenv')
         n s (add_unknown_as_text _ _ HT extra denv params') Hok);
      [exact (conj Hdenv Hparams') | | intros a s' Hq; exact Hq].
    cbv beta. rewrite unknown_types_text_is_parts.
    assert (Ht : held St s (port_de_text Xs s denv))
      by exact (TH s denv Hok Hdenv).
    destruct (held_text_fields starts s _ Hok Ht) as (Hte & _).
    pose proof HP as [Gto_list Gname Gkind Gsubkind Gbottom].
    unfold unknown_types_asks_calls in Hasks.
    (* The list of the parameters. *)
    walk L (keeps_to_list starts params') with (Gto_list params')
      as bps s1 Hbps.
    subst bps.
    assert
      (Hwidth' :
         SimplifyJoinReadingsSpec.params_of J params' <> [] ->
         DEt.machine_width (port_de_text Xs s denv) = MW.mk_Sixty_four).
    { intro Hne. apply Hwidth. intro Hnil. subst params.
      inversion Hparams as [E | ]. apply Hne. symmetry. exact E. }
    (* The modes. *)
    assert (Hok1 : ok St s1) by assumption.
    assert (Hst1 : stays St s s1) by stays_chain L.
    assert (Hbps1 : held St s1 (SimplifyJoinReadingsSpec.params_of J params'))
      by assumption.
    eapply wp_then;
      [exact (modes_made _ _ n s s1 Hok1 Hst1 Hbps1 Hasks) | ].
    intros modes s2 (Hok2 & Hg2 & Hs2 & Hmodes & Hlen & sb & Hsb & Hasks1).
    cbv beta in Hasks1 |- *.
    (* The types. *)
    assert (Hw2 : held St s2 (DEt.machine_width (port_de_text Xs s denv))).
    { apply (held_later St s s2); [ | grows_chain].
      exact (held_text_width starts s _ Hok Ht). }
    assert (Hbps2 : held St s2 (SimplifyJoinReadingsSpec.params_of J params'))
      by held_solve L.
    eapply wp_then;
      [exact
         (types_made _ _ modes kinds _ n sb s2 Hok2 Hsb Hw2 Hbps2 Hmodes Hlen
            Hkinds Hwidth' Hasks1)
      | ].
    intros tys s3 (Hok3 & Hg3 & Hs3 & Htys & Hmade & sc & Hsc & Hasks2).
    cbv beta in Hasks2 |- *.
    (* The text of [add_parameters]: the list again, the comparison of
       the two lengths, the fold. *)
    unfold DEt.add_parameters. cbv zeta.
    walk L (keeps_to_list starts params') with (Gto_list params')
      as bps s4 Hbps.
    subst bps. unfold seq.
    walk L
      (keeps_compare_lengths starts
         (SimplifyJoinReadingsSpec.params_of J params') tys)
      as c s5.
    cbv beta.
    destruct (int_neq c _).
    { apply wp_never. apply bind_first_never. intros a s'.
      apply bind_second_never. intros a0 s0 b s0'. unfold fatal_errorf4.
      apply fatal_errorf_args_never_returns. }
    apply wp_bind. apply wp_ret.
    assert (Hst5 : stays St s s5) by stays_chain L.
    assert (Hst35 : stays St s3 s5) by stays_chain L.
    assert (Hsc5 : stays St sc s5) by stays_chain L.
    assert (Hread5 : env_reads (Rs s5) (port_de_te Xs s denv) tenv)
      by exact (env_later St Rs TF s s5 _ tenv Hread Hst5 Hte).
    exact
      (fold_made extra tenv (SimplifyJoinReadingsSpec.params_of J params') tys
         params kinds (port_de_text Xs s denv) n sc s5 ltac:(assumption) Hsc5
         ltac:(held_solve L) ltac:(held_solve L) ltac:(held_solve L)
         (ids_read_later St tv vr (fun p => fst (param_parts J p)) s s5 _
            params FV Hst5 Hparams)
         Hkinds (types_made_later St Rs TF X J s3 s5 _ tys Hst35 Htys Hmade)
         Hnodup Hfresh Hread5 Hfits Hasks2).
  Qed.

End The_walk.

(* ======================================================================== *)
(* 9. The statement                                                         *)
(* ======================================================================== *)

Theorem unknown_types_machine : unknown_types_machine_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs extra denv params' tenv
    params kinds n s Hprem.
  destruct
    (proj1
       (port_unknown_types_premise_parts (record_states starts) Rs X Xs J Dv
          Dn tv vr tnm nmr Vs denv params' tenv params kinds s)
       Hprem)
    as (G & Hok & Hheld & Hstart).
  destruct G as (TEF & TH & FV & VV & HDp & HNp & HPp & HPV & HQp & HSp & HTp).
  exact
    (text_walk starts Rs X Xs J tv vr tnm nmr Vs
       (proj2 (type_env_follow_iff (record_states starts) Rs) TEF) TH FV VV
       (proj1
          (port_definitions_claims_iff (record_states starts) Rs Vs kind_of)
          HDp)
       (proj1
          (port_name_kind_claims_iff (record_states starts) Rs Dn tnm nmr Vs
             kind_of)
          HNp)
       (proj1
          (port_parameter_claims_iff (record_states starts) Rs X J Dv Dn tv
             vr tnm nmr)
          HPp)
       HPV
       (proj1
          (port_equation_sound_claims_iff (record_states starts) Rs Dn tnm
             nmr)
          HQp)
       (proj1
          (port_subkind_claims_iff (record_states starts) Rs (subkind_of X))
          HSp)
       (proj1
          (port_unknown_types_text_claims_iff (record_states starts) Xs) HTp)
       extra denv params' tenv params kinds n s Hok Hheld Hstart).
Qed.
