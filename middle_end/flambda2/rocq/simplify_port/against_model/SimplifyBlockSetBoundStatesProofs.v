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

(* THE PROOF OF THE STATEMENT OF
   SimplifyBlockSetBoundStatesSpec.v ([block_set_bound]): a store to a
   field of a block with its result bound, at the states of record;
   of the statement with the landed [result_binds_as]
   ([block_set_binds_scoped]), A COROLLARY; and of the statement over
   a machine ([block_set_bound_machine]), by the equivalence of
   SimplifyBlockSetBoundStatesPremiseProofs.v.

   THE WAY. The function is one declared call, [SPR.create_unit]. BY
   THE CLAIM OF TEXT ([bound_create_unit_as_text]), what holds of
   every return of the text of that call, from the state of the
   call, holds of the reading of every return of the call
   ([bs_wp_of_text]). THE TEXT IS WALKED, call by call, by the tactics
   of SimplifyStatesProofs.v, as the first writer's theorem of
   physical equality with its result bound is proved
   (SimplifyPhysBoundStatesProofs.v, not among the files of this
   unit). Each of the eight calls of the text (six declared
   functions) is in the list of record and keeps the states: the
   lemmas [k_...] here, and [keeps_denv] and [keeps_da_add_variable]
   of SimplifyBindingStatesProofs.v, used as they are.
    1. The environment of the accumulator and the width of the
       machine: of these two calls only that each keeps the states
       is used.
    2. The number 0 and the type of one tagged immediate: by the
       claim [bound_type_tagged_zero_ok] the type reads, at the state
       after the second call, as the model's type of the one tagged
       immediate 0.
    3. [DA.add_variable]: THE BINDING ([variable_starts_st], by
       [add_variable_starts_carried] of SimplifyBindingStatesProofs
       .v). At the state of that call: the typing environment of
       the text of the accumulator reads as the environment of the
       [Let] (it reads so at the start, and [text_env_carried] takes
       the reading there); the type reads (2); the bound variable
       reads from the states after ([later_ok_later]). Of the
       model's type: it fits every environment ([this_const_fits],
       FlambdaModelResultTypesFitProofs.v); it has no variable and
       no name under a [Get_tag] relation, and its kind is that of
       the values (by computation); every value of the store has it
       ([block_set_runs_typed], FlambdaModelBlockSetRunsProofs.v).
    4. The text of [create] ([create_kept]): the environment and the
       width again, and [Simplified_named.create], whose record has
       the term given (the claim [bound_named_of_term_ok]). The text
       then returns the record of that term, the flag false and the
       accumulator that the binding answered.
   WHAT THE RESULT GIVES ([kept_bound]). The term of the result is the
   term given: the store on two simples that read at the start. THE
   TWO SIMPLES ARE HELD AT THE START ([held_term_simples]: by two
   entries of the list of record and [held_of_inverse]; the held
   term is not taken apart, and no premise is added). So they read
   at the state after as at the start (the law of the reading of a
   simple), and the term reads there as the model's store, which
   runs as itself. The flag is false. The accumulator is the one
   that the binding answered.

   WHAT IS USED OF THE PREMISE, IN THIS PROOF. OF THE FIVE LAWS THAT THE
   READINGS FOLLOW THE STATES, THREE: of a simple, of a type, of an
   environment. THE TWO OF THE TYPE OF A VARIABLE IN AN ACCUMULATOR ARE
   NOT USED: they come with the group. Each other part of the premise
   is used here or is handed to the binding: the two laws that the
   text of a value held is held; the two claims of text of a value
   and the two of the adding of a variable; the three claims on the
   calls of the walk; the name of a variable and the kind of a type,
   the definition, the equation; the five conditions of no state;
   that the state of the call has [ok] and holds the accumulator, the
   term and the variable; the inputs read; the bound variable read
   from the states after. THIS DESCRIBES THE USES IN THIS PROOF. It
   does not show that a part is necessary, and it says nothing of
   what the proof of the binding uses of what it is handed.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the groups are
   premises, and each claim of a group is assumed. No additional
   assumption is made here beyond the premises stated and the
   imported framework.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE PART FROM HERE TO THE NEXT LINE OF EQUALS SIGNS WAS A FILE OF ITS
   OWN IN THE UNIT, SimplifyBlockSetBoundStatesPremiseProofs.v:
   its head comment, the files that it requires, and its text. *)

(* A STORE TO A FIELD OF A BLOCK
   WITH ITS RESULT BOUND: THE PROOFS OF THE STATEMENTS OF
   SimplifyBlockSetBoundStatesSpec.v THAT DO NOT NEED THE WALK OF THE
   TEXT. THE STATEMENT OF THE UNIT ([block_set_bound_statement]) IS NOT
   PROVED HERE: it, its corollary and the statement over a machine
   are proved in SimplifyBlockSetBoundStatesProofs.v. That file
   takes two of the six theorems of this file: the first below (for
   the corollary) and the last (for the statement over a machine).

   WHAT IS PROVED, six theorems, each with the statement of its name:
   - the result bound, read through the text of its accumulator,
     gives the landed [result_binds_as] at the reading of the state
     ([as_text_gives_landed]): by the two claims of
     text of a value at the state;
   - a claim that a call returns as its text, over the monad of the
     text, is the claim over a machine at the machine of the text
     ([bs_returns_as_text_iff]). IT IS THE THEOREM
     [port_returns_as_text_iff] OF MY UNIT OF THE DEFINITION OF THE
     PARAMETERS (SimplifyJoinDefineTextProofs.v), PROVED AGAIN, with
     the two lemmas of a run that it needs: that file is not among
     the files of this unit;
   - the instance over a machine of the three claims is the three
     claims in the form of the states
     ([port_block_set_claims_iff]);
   - the landed group [block_access] at one reading gives the three
     claims at that reading taken at every state
     ([block_access_gives_claims]). The claim of text: a run of the
     declared function that returns is, by the landed claim, a run
     of the text that returns the reading, at the same state. THIS
     DERIVES A GUARDED CLAIM FROM A LANDED ONE THAT IS ASKED AT EVERY
     FUEL AND FROM EVERY STATE; it is no evidence that either holds
     of the compiler;
   - the inputs read through the text give the landed reading of the
     inputs ([block_set_inputs_read_of_text]);
   - THE STATEMENT OVER A MACHINE AND THE STATEMENT ARE ONE
     ([block_set_machine_iff]): premise by premise,
     by the equivalence of each group with its instance. NEITHER IS
     PROVED HERE.
   NOTHING HERE IS PROVED OF THE COMPILER: each theorem carries a claim
   from one way of writing it to another, or from a wider claim to a
   narrower one. NO THEOREM HERE SAYS WHAT THE FUNCTION RETURNS. No
   additional assumption is made here beyond the premises stated
   and the imported framework.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyStateLawsSpec SimplifyMachineSpec SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesSpec
  SimplifyNameKindStatesProofs SimplifyDefinitionsStatesSpec
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortSpec
  SimplifyEquationClaimsPortProofs SimplifyBindingStatesSpec
  SimplifyBindingStatesProofs SimplifyReturnsAsTextSpec
  SimplifyBlockSetBoundMachineSpec SimplifyBlockSetBoundStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyReturnsAsTextProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The result bound, and the landed form                                 *)
(* ======================================================================== *)

Theorem as_text_gives_landed : result_binds_as_text_gives_landed_statement.
Proof.
  intros reads good good' St Rs Xs x_m kind tenv d r s' HV H.
  unfold result_binds_as_text in H. unfold result_binds_as.
  destruct r as [simplified | f]; [ | exact H].
  destruct (SPR.simplified_named simplified) as [sn | ]; [ | exact H].
  destruct H as (d' & tenv' & Hterm & Hruns & Henv & _ & _ & Hstarts).
  exists d', tenv'.
  split; [exact Hterm | split; [exact Hruns | split; [ | exact Hstarts]]].
  exact
    (text_env_gives_accumulator (Rs s') (Xs s') HV (SPR.dacc simplified)
       tenv' Henv).
Qed.

(* ======================================================================== *)
(* 3. The three claims                                                      *)
(* ======================================================================== *)

Definition c_bs_in : dcode := dcode_of (DA.t * Bound_var.t * Named.t).
Definition c_bs_mw : dcode :=
  dcode_of SimplifyPort.decl.Target_system.Machine_width.t.
Definition c_bs_imm : dcode := dcode_of SimplifyPort.decl.Target_ocaml_int.t.
Definition c_bs_mt : dcode :=
  dcode_of (SimplifyPort.decl.Target_system.Machine_width.t * Named.t).

Theorem port_block_set_claims_iff : port_block_set_bound_claims_iff_statement.
Proof.
  intros St Rs. unfold port_block_set_bound_claims. split.
  - intros [H1 H2 H3]. constructor.
    + intros dacc x term.
      exact
        (proj2
           (bs_returns_as_text_iff St c_bs_in _ _ (dacc, x, term) _ _ _)
           (H1 dacc x term)).
    + intros mw.
      apply
        (proj2
           (port_if_returns_ok_iff St c_bs_mw _ mw _ _ _
              (fun s a s' =>
                 port_later_ok_iff St s' c_bs_imm _ a _ _ _
                   (fun _ _ _ => iff_refl _)))).
      exact (H2 mw).
    + intros mw term.
      exact
        (proj2
           (port_if_returns_ok_iff St c_bs_mt _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 mw term)).
  - intros [H1 H2 H3]. constructor.
    + intros dacc x term.
      exact
        (proj1
           (bs_returns_as_text_iff St c_bs_in _ _ (dacc, x, term) _ _ _)
           (H1 dacc x term)).
    + intros mw.
      apply
        (proj1
           (port_if_returns_ok_iff St c_bs_mw _ mw _ _ _
              (fun s a s' =>
                 port_later_ok_iff St s' c_bs_imm _ a _ _ _
                   (fun _ _ _ => iff_refl _)))).
      exact (H2 mw).
    + intros mw term.
      exact
        (proj1
           (port_if_returns_ok_iff St c_bs_mt _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 mw term)).
Qed.

Theorem block_access_gives_claims : block_access_gives_claims_statement.
Proof.
  intros R HK St. constructor.
  - (* The claim of text: where the declared function returns, the
       landed claim gives the run of the text. *)
    intros dacc x term n s r s' _ _ Hr.
    pose proof (text_create_unit R HK dacc x term n s) as Ht.
    rewrite run_bind, Hr, run_ret in Ht.
    symmetry. exact Ht.
  - intros mw n s _ _.
    pose proof (type_this_tagged_zero R HK mw n s) as H1.
    unfold wp, Kit_laws.ends in H1. unfold wp, Kit_laws.ends.
    destruct
      (Port_monad.run (SimplifyPort.decl.Target_ocaml_int.zero mw) n s)
      as [i s1 | e s1 | ]; [ | exact I | exact I].
    intros n2 s2 _ _ _. exact (H1 n2 s2).
  - intros mw term n s _ _.
    exact (named_of_term R HK mw term n s).
Qed.

(* ======================================================================== *)
(* 4. The inputs read through the text                                      *)
(* ======================================================================== *)

Theorem block_set_inputs_read_of_text : block_set_inputs_read_of_text_statement.
Proof.
  intros R X B dacc term tenv d HV
    (Henv & block & new & block_m & new_m & Hs & Rb & Rn).
  destruct Hs
    as (kind & init & field & dbg0 & kind_m & init_m & Hterm & Hk & Hi & Hd).
  unfold block_set_inputs_read.
  split; [exact (text_env_gives_accumulator R X HV dacc tenv Henv) | ].
  exists (P.Binary (P.Block_set kind init field) block new), dbg0.
  split; [exact Hterm | ].
  cbn [block_set_reads].
  exists kind_m, init_m, block_m, new_m.
  split; [exact Hk | split; [exact Hi | split; [exact Rb | ]]].
  split; [exact Rn | exact Hd].
Qed.

(* ======================================================================== *)
(* 5. The statement with the whole premise over a machine                   *)
(* ======================================================================== *)

Theorem block_set_machine_iff : block_set_bound_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs B Dn tnm nmr Vs kind_of
      (Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE)
      good good' access_kind init field dacc term dbg arg1 arg1_ty arg2
      arg2_ty x tenv d x_m (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s Hok
      [Hin Hx] Hheld.
    apply
      (H starts Rs Xs B Dn tnm nmr Vs kind_of good good' access_kind init
         field dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv d x_m n s).
    unfold port_block_set_bound_premise, gblock_set_bound_premise.
    split; [exact (proj1 (readings_follow_iff _ Rs) Laws) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HV) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HB) | ].
    split; [exact (proj2 (port_block_set_claims_iff _ Rs) HC) | ].
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split.
    { unfold block_set_model_premises.
      repeat (split; [assumption | ]). assumption. }
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Hin | ].
    exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx).
  - intros H starts Rs Xs B Dn tnm nmr Vs kind_of good good' access_kind init
      field dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv d x_m n s Hprem.
    unfold port_block_set_bound_premise, gblock_set_bound_premise in Hprem.
    destruct Hprem
      as (Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE & Hm & Hok & Hheld
          & Hin & Hx).
    destruct Hm as (Hfresh & Hwf & Hfitting & Hvalid & Hgood).
    refine
      (H starts Rs Xs B Dn tnm nmr Vs kind_of _ good good' access_kind init
         field dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv d x_m
         (conj Hfresh (conj Hwf (conj Hfitting (conj Hvalid Hgood)))) n s Hok
         (conj Hin
            (proj1 (var_reads_after_iff _ Vs s x x_m) Hx))
         Hheld).
    unfold block_set_bound_premise.
    split; [exact (proj2 (readings_follow_iff _ Rs) Laws) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj1 (port_value_text_claims_iff Xs) HV) | ].
    split; [exact (proj1 (port_binding_text_claims_iff Xs) HB) | ].
    split; [exact (proj1 (port_block_set_claims_iff _ Rs) HC) | ].
    split.
    { exact
        (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    exact (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS THE UNIT HAD IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaModelTagsSpec FlambdaModelResultTypesFitProofs
  FlambdaModelBlockSetRunsProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyStateLawsSpec SimplifyValueTextsStatesSpec
  SimplifyValueTextsStatesProofs SimplifyDefinitionsStatesSpec
  SimplifyBindingStatesSpec SimplifyBindingStatesProofs
  SimplifyReturnsAsTextSpec SimplifyBlockSetBoundMachineSpec
  SimplifyBlockSetBoundStatesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. A call that returns as its text                                       *)
(* ======================================================================== *)

(* What holds of every return of the text, from the state of the
   call, holds of the reading of every return of the call. (It is
   [wp_of_text] of my unit of the definition of the parameters,
   SimplifyJoinDefineStatesProofs.v, PROVED AGAIN: that file is not
   among the files of this unit.) *)
Lemma bs_wp_of_text (St : states) (cy : dcode) {A C : Type} (y : dEl cy)
    (m : M A) (read : ocaml_state -> A -> C) (text : ocaml_state -> M C)
    (Q : A -> ocaml_state -> Prop) (Qt : C -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  returns_as_text St y m read text -> ok St s -> held St s y ->
  wp (text s) Qt any_exn n s ->
  (forall (a : A) (s' : ocaml_state), Qt (read s' a) s' -> Q a s') ->
  wp m Q any_exn n s.
Proof.
  intros HT Hok Hy Hw Himp. unfold wp in *.
  destruct (Port_monad.run m n s) as [a s' | e s' | ] eqn:E;
    [ | exact I | exact I].
  rewrite (HT n s a s' Hok Hy E) in Hw. exact (Himp a s' Hw).
Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section Keeps.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma k_machine_width (denv : DE.t) :
    call_keeps St denv (DE.machine_width denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.machine_width p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma k_zero (mw : SimplifyPort.decl.Target_system.Machine_width.t) :
    call_keeps St mw (SimplifyPort.decl.Target_ocaml_int.zero mw).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => SimplifyPort.decl.Target_ocaml_int.zero p)) mw
      using (in_list calls_Target_ocaml_int).
  Qed.

  Lemma k_this_tagged_immediate (i : SimplifyPort.decl.Target_ocaml_int.t) :
    call_keeps St i (T.this_tagged_immediate i).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.this_tagged_immediate p)) i
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma k_named_create
      (mw : SimplifyPort.decl.Target_system.Machine_width.t)
      (term : Named.t) :
    call_keeps St (mw, term)
      (SimplifyPort.decl.Simplified_named.create mw term).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => SimplifyPort.decl.Simplified_named.create (F p) (S p)))
      (mw, term) using (in_list calls_Simplified_named).
  Qed.

End Keeps.

(* ======================================================================== *)
(* 3. The walk                                                              *)
(* ======================================================================== *)

Section The_bound.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (B : block_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind).

  Local Abbreviation St := (record_states starts).

  Context (F : readings_follow St Rs)
    (HHa : reading_held St (fun s => da_text (Xs s)))
    (HHe : reading_held St (fun s => de_text (Xs s)))
    (HV : forall s : ocaml_state, value_text_claims (Xs s))
    (HB : forall s : ocaml_state, binding_text_claims (Xs s))
    (HC : block_set_bound_claims St Rs)
    (HNK : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HD : definition_joined St Rs Vs kind_of definition_holds)
    (HE : equation_claims St Rs tnm nmr).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (d : named) (x_m : variable) (s0 : ocaml_state).
  Context (Hok0 : ok St s0) (Hheld0 : held St s0 (dacc, term, x))
    (Hint : block_set_inputs_read_text (Rs s0) (Xs s0) B dacc term tenv d)
    (Hx : bound_variable_reads_after St Vs s0 x x_m).
  Context (Hfresh : Typing_env.mem None tenv (Name_var x_m) = false)
    (Hwf : typing_env_well_formed tenv = true)
    (Hfitting : typing_env_fits tenv) (Hvalid : good_valid good)
    (Hgood : good_kept_by_binding good good' tenv x_m Value d).

  Local Abbreviation bound :=
    (fun (r : SPR.t) (s' : ocaml_state) =>
       result_binds_as_text (fun R => block_result_term_reads R B) good good'
         St Rs Xs x_m Value tenv d r s'
       /\ does_not_reify r).

  (* ---------------------------------------------------------------- *)
  (* What a state after the start has                                 *)
  (* ---------------------------------------------------------------- *)

  Lemma Lk : stays_laws St.
  Proof. exact (Lb starts). Qed.

  (* What the start holds, one by one. *)
  Lemma held_at_start : held St s0 dacc /\ held St s0 term /\ held St s0 x.
  Proof.
    pose proof Hheld0 as Hh. held_split Lk.
    repeat split; assumption.
  Qed.

  (* The typing environment of the text of the accumulator, read at
     a state after the start, reads as the environment of the
     [Let]. *)
  Lemma env_at (s : ocaml_state) :
    stays St s0 s ->
    env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv.
  Proof.
    intro Hst. destruct held_at_start as (Hd0 & _).
    pose proof Hint as (Henv & _).
    exact
      (text_env_carried starts Rs Xs (readings_follow_type_env St Rs F) HHa
         HHe HV dacc tenv s0 s Hok0 Hd0 Hst Henv).
  Qed.

  (* The bound variable reads from the states after it. *)
  Lemma variable_reads_at (s : ocaml_state) :
    stays St s0 s -> bound_variable_reads_after St Vs s x x_m.
  Proof.
    intro Hst. destruct Hx as [Hv Hm].
    pose (c_x := dcode_of Bound_var.t).
    split.
    - exact (later_ok_later St s0 s c_x _ x _ _ Lk Hst Hv).
    - exact (later_ok_later St s0 s c_x _ x _ _ Lk Hst Hm).
  Qed.

  (* THE TWO SIMPLES OF A TERM HELD ARE HELD. NOT BY TAKING THE HELD TERM
     APART: the code of a term is opaque, and holding a value of an
     inductive type says nothing of its fields (the head of
     SimplifyStatesSpec.v). BY TWO ENTRIES OF THE LIST OF RECORD, each a
     call that returns at once: the one that answers [Some] of the
     arguments of [Prim] ([values_Flambda], SimplifyDeclCallsSpec.v
     2914 to 2919), then the one that answers [Some] of the arguments
     of [Binary] ([values_Flambda_primitive], 5586 to 5591). What such
     a call answers, from a state with [ok] that holds its input, is
     held at that state ([held_of_inverse], SimplifyHeldLawsProofs.v).
     NO PREMISE IS ADDED FOR IT. (It is [held_term_simples] of the first
     writer's unit of physical equality with its result bound,
     SimplifyPhysBoundStatesProofs.v, PROVED AGAIN: that file is not
     among the files of this unit.) *)
  Lemma held_term_simples (prim : P.binary_primitive) (a1 a2 : Simple.t)
      (dbg' : Debuginfo.t) (s : ocaml_state) :
    ok St s ->
    held St s (SimplifyPort.decl.Flambda.Prim (P.Binary prim a1 a2) dbg') ->
    held St s a1 /\ held St s a2.
  Proof.
    intros Hok Ht.
    pose (c_t := dcode_of Named.t).
    pose (c_pd := dcode_of (P.t * Debuginfo.t)).
    pose (c_p := dcode_of P.t).
    pose (c_b := dcode_of (P.binary_primitive * Simple.t * Simple.t)).
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_t c_pd
         (fun r : SimplifyPort.decl.Flambda.named =>
            match r with
            | SimplifyPort.decl.Flambda.Prim x1 x2 => Some (x1, x2)
            | _ => None
            end)
         (SimplifyPort.decl.Flambda.Prim (P.Binary prim a1 a2) dbg')
         (P.Binary prim a1 a2, dbg') s ltac:(in_values values_Flambda) Hok
         Ht eq_refl)
      as Hp.
    change (held St s (P.Binary prim a1 a2, dbg')) in Hp.
    held_split Lk.
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_p c_b
         (fun r : P.t =>
            match r with
            | P.Binary x1 x2 x3 => Some (x1, x2, x3)
            | _ => None
            end)
         (P.Binary prim a1 a2) (prim, a1, a2) s
         ltac:(in_values values_Flambda_primitive) Hok ltac:(assumption)
         eq_refl)
      as Hb.
    change (held St s (prim, a1, a2)) in Hb.
    held_split Lk. split; assumption.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The binding                                                      *)
  (* ---------------------------------------------------------------- *)

  (* THE VARIABLE OF THE RESULT GETS A TYPE that reads, at a state
     after the start, as the type of the one tagged immediate 0: the
     typing environment of the text of the accumulator answered
     reads, at the state after and at every later state, as an
     environment under which the variable is in scope and the [Let]
     starts. By the binding ([add_variable_starts_carried]). *)
  Lemma variable_starts_st (ty : T.t) (n : nat) (s : ocaml_state) :
    ok St s -> stays St s0 s -> held St s (dacc, x, ty) ->
    type_reads (Rs s) ty (this_tagged_immediate 0) ->
    wp (DA.add_variable dacc x ty)
      (fun dacc' s' =>
         exists tenv' : Typing_env.t,
           env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
           /\ in_scope_in_terms tenv' x_m
           /\ (forall s1 : ocaml_state,
                 stays St s' s1 ->
                 env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                   tenv')
           /\ let_starts good good' tenv x_m Value d tenv')
      any_exn n s.
  Proof.
    intros Hok Hst Hheld Hty.
    pose proof Hint as (_ & block & new & block_m & new_m & Hs & _ & _).
    destruct Hs
      as (kind & init & field & dbg0 & kind_m & init_m & _ & _ & _ & Hd).
    change Value with (FlambdaTypeGrammar.kind (this_tagged_immediate 0)).
    apply
      (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of
         (readings_follow_type_env St Rs F) HHa HHe HV HB HNK HD HE good
         good' dacc x ty tenv x_m (this_tagged_immediate 0) d Hwf Hfresh
         Hfitting).
    - exact (this_const_fits tenv (Tagged_immediate 0)).
    - intros y Hy. destruct Hy.
    - rewrite Hd.
      exact (block_set_runs_typed tenv kind_m init_m _ block_m new_m).
    - exact Hvalid.
    - intros statics hp hp' rd rd' vars valuation v _ _ _ nm w Hn.
      destruct Hn.
    - exact Hgood.
    - exact Hok.
    - split; [exact (env_at s Hst) | ].
      split; [exact Hty | exact (variable_reads_at s Hst)].
    - exact Hheld.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The result that the text makes                                   *)
  (* ---------------------------------------------------------------- *)

  (* Of a result as the text has it, at a state after the start: it is
     made of a term that is the term given, with the flag false and
     an accumulator whose text reads, at that state and at every
     later state, as an environment under which the variable is in
     scope and the [Let] starts. *)
  Let kept (rt : SimplifyPort.Simplify_primitive_result.t)
      (s' : ocaml_state) : Prop :=
    stays St s0 s'
    /\ exists (sn : SimplifyPort.decl.Simplified_named.t) (dacc' : DA.t)
         (tenv' : Typing_env.t),
         rt
         = SimplifyPort.decl.Simplified_named.Simplified
             {| SimplifyPort.Simplify_primitive_result.simplified_named :=
                  SimplifyPort.decl.Or_invalid.Ok sn;
                SimplifyPort.Simplify_primitive_result.try_reify := false;
                SimplifyPort.Simplify_primitive_result.dacc := dacc' |}
         /\ port_is_term term sn
         /\ env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
         /\ in_scope_in_terms tenv' x_m
         /\ (forall s1 : ocaml_state,
               stays St s' s1 ->
               env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc') tenv')
         /\ let_starts good good' tenv x_m Value d tenv'.

  (* THE TEXT OF [create], on an accumulator that reads so, from a state
     after the start that holds it and the term. *)
  Lemma create_kept (dacc' : DA.t) (tenv' : Typing_env.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> stays St s0 s -> held St s dacc' -> held St s term ->
    in_scope_in_terms tenv' x_m ->
    (forall s1 : ocaml_state,
       stays St s s1 ->
       env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc') tenv') ->
    let_starts good good' tenv x_m Value d tenv' ->
    wp (SimplifyPort.Simplify_primitive_result.create term false dacc') kept
      any_exn n s.
  Proof.
    intros Hok Hst Hheld Hterm Hscope Hlater Hstarts.
    pose proof Lk as L.
    unfold SimplifyPort.Simplify_primitive_result.create.
    walk L (keeps_denv starts dacc') as denv s1.
    walk L (k_machine_width starts denv) as mw s2.
    walk L (k_named_create starts mw term)
      with (bound_named_of_term_ok St Rs HC mw term) as sn s3 Hsn.
    apply wp_ret.
    split; [stays_chain L | ].
    exists sn, dacc', tenv'.
    split; [reflexivity | ].
    split; [exact Hsn | ].
    split; [apply Hlater; stays_chain L | ].
    split; [exact Hscope | ].
    split; [ | exact Hstarts].
    intros s4 Hst4. apply Hlater. stays_chain L.
  Qed.

  (* SUCH A RESULT OF THE TEXT IS THE READING OF A RESULT THAT GIVES THE
     [Let] WHAT ITS RULES TAKE. The term of the result is the store
     given; its two simples are held at the start, so they read at
     the state after as they read at the start. *)
  Lemma kept_bound (r : SPR.t) (s' : ocaml_state) :
    kept (result_text r) s' -> bound r s'.
  Proof.
    intros (Hst & sn & dacc' & tenv' & Heq & Hnamed & Henv' & Hscope
            & Hlater & Hstarts).
    pose proof Hint as (_ & block & new & block_m & new_m & Hs & Rb & Rn).
    destruct Hs
      as (kind & init & field & dbg0 & kind_m & init_m & Hterm & Hk & Hi
          & Hd).
    destruct held_at_start as (_ & Ht0 & _).
    assert (Hparts : held St s0 block /\ held St s0 new).
    { apply (held_term_simples (P.Block_set kind init field) block new dbg0
               s0 Hok0).
      rewrite <- Hterm. exact Ht0. }
    destruct Hparts as [Hhb Hhn].
    destruct r as [simplified | f]; [ | discriminate Heq].
    cbn [result_text] in Heq.
    injection Heq as Hsn Hflag Hdacc.
    unfold port_is_term in Hnamed. rewrite Hterm in Hnamed.
    cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds_as_text. rewrite Hsn. cbv beta iota.
      exists d, tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [ | split; [exact Henv' | ]]].
      + cbn [block_result_term_reads]. right. cbn [block_set_reads].
        exists kind_m, init_m, block_m, new_m.
        split; [exact Hk | split; [exact Hi | ]].
        split;
          [exact (simple_reads_later St Rs F s0 s' block block_m Rb Hst Hhb)
          | ].
        split;
          [exact (simple_reads_later St Rs F s0 s' new new_m Rn Hst Hhn)
          | exact Hd].
      + intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
      + split; [exact Hscope | split; [exact Hlater | exact Hstarts]].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The whole function                                               *)
  (* ---------------------------------------------------------------- *)

  Lemma simplify_bound_st (access_kind : P.Block_access_kind.t)
      (init : P.Init_or_assign.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (n : nat) :
    wp
      (SimplifyPort.Simplify_binary_primitive.simplify_block_set access_kind
         init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x)
      bound any_exn n s0.
  Proof.
    pose proof Lk as L.
    destruct held_at_start as (Hd0 & Ht0 & Hx0).
    pose proof Hok0 as Hok0'.
    unfold SimplifyPort.Simplify_binary_primitive.simplify_block_set.
    pose (c_in := dcode_of (DA.t * Bound_var.t * Named.t)).
    apply
      (bs_wp_of_text St c_in (dacc, x, term) _ _ _ bound kept n s0
         (bound_create_unit_as_text St Rs HC dacc x term) Hok0);
      [ held_solve L | | exact kept_bound ].
    cbv beta.
    unfold SimplifyPort.Simplify_primitive_result.create_unit.
    walk L (keeps_denv starts dacc) as denv s1.
    walk L (k_machine_width starts denv) as mw s2.
    walk L (k_zero starts mw) with (bound_type_tagged_zero_ok St Rs HC mw)
      as i s3 Hi.
    walk L (k_this_tagged_immediate starts i) with Hi as ty s4 Hty.
    walk_assoc.
    eapply (wp_step _ _ _ _ _ _ _ _ (keeps_da_add_variable starts dacc x ty));
      [ walk_side L | walk_side L
      | exact
          (variable_starts_st ty n s4 ltac:(assumption) ltac:(stays_chain L)
             ltac:(held_solve L) Hty)
      | ].
    intros dacc' s5 (tenv' & Henv' & Hscope & Hlater & Hstarts) Hok5 Hdacc5
      Hg5 Hst5.
    exact
      (create_kept dacc' tenv' n s5 Hok5 ltac:(stays_chain L) Hdacc5
         ltac:(held_solve L) Hscope Hlater Hstarts).
  Qed.

End The_bound.

(* ======================================================================== *)
(* 4. The theorem, the corollary, and the statement over a machine          *)
(* ======================================================================== *)

Theorem block_set_bound : block_set_bound_statement.
Proof.
  intros starts Rs Xs B Dn tnm nmr Vs kind_of
    (F & HHa & HHe & HV & HB & HC & HNK & HD & HE)
    good good' access_kind init field dacc term dbg arg1 arg1_ty arg2 arg2_ty
    x tenv d x_m (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s0 Hok0
    [Hint Hx] Hheld0.
  exact
    (simplify_bound_st starts Rs Xs B Dn tnm nmr Vs kind_of F HHa HHe HV HB
       HC HNK HD HE good good' dacc term x tenv d x_m s0 Hok0 Hheld0 Hint Hx
       Hfresh Hwf Hfitting Hvalid Hgood access_kind init field dbg arg1
       arg1_ty arg2 arg2_ty n).
Qed.

(* THE STATEMENT WITH THE LANDED [result_binds_as]: a corollary. The
   reading of the accumulator through its text gives the landed
   reading, under the two claims of text of a value at the state
   after. *)
Theorem block_set_binds_scoped : block_set_binds_scoped_statement.
Proof.
  intros starts Rs Xs B Dn tnm nmr Vs kind_of Hprem good good' access_kind
    init field dacc term dbg arg1 arg1_ty arg2 arg2_ty x tenv d x_m Hb n s0
    Hok0 Hstart Hheld0.
  eapply wp_weaken;
    [ exact
        (block_set_bound starts Rs Xs B Dn tnm nmr Vs kind_of Hprem good
           good' access_kind init field dacc term dbg arg1 arg1_ty arg2
           arg2_ty x tenv d x_m Hb n s0 Hok0 Hstart Hheld0)
    | | intros e s' He; exact He ].
  intros r s' [Hr Hflag]. split; [ | exact Hflag].
  destruct Hprem as (_ & _ & _ & HV & _).
  exact
    (as_text_gives_landed
       (fun R => block_result_term_reads R B) good good' _ Rs Xs x_m _ tenv
       d r s' (HV s') Hr).
Qed.

(* THE STATEMENT OVER A MACHINE: by the equivalence. *)
Theorem block_set_bound_machine : block_set_bound_machine_statement.
Proof.
  exact (proj2 block_set_machine_iff block_set_bound).
Qed.
