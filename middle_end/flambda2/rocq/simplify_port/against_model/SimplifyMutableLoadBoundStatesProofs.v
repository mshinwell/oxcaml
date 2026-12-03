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
   SimplifyMutableLoadBoundStatesSpec.v ([mutable_load_bound]): a load
   marked mutable with its result bound, at the states of record; of
   the statement with the landed [result_binds_as]
   ([mutable_load_binds_scoped]), A COROLLARY; and of the statement
   over a machine ([mutable_load_bound_machine]), by the equivalence
   of the first part of this file.

   THE WAY. BY A WALK OF THE FUNCTION, call by call, by the tactics of
   SimplifyStatesProofs.v, as the unit before (the store to a field
   of a block, SimplifyBlockSetBoundStatesProofs.v) is proved. Each
   declared call that is walked is in the list of record and keeps
   the states: four lemmas [k_...] here, two of the unit before
   ([k_machine_width], [k_named_create]) and two of
   SimplifyBindingStatesProofs.v ([keeps_denv],
   [keeps_da_add_variable]), used as they are.
    1. [Simple.is_const] of the argument, at the state of the call,
       where THE START says that the argument reads as [arg_m] (the
       claim alone gives no reading). BY [load_constant_is_constant_ok],
       if the answer is yes, [arg_m] is a constant.
    2. WHERE IT ANSWERS YES: the declared [SPR.create_invalid]. By the
       claim [load_create_invalid_ok] the result is Invalid; and a
       load from a constant has no value
       ([load_of_constant_never_runs],
       FlambdaModelBlockLoadRunsProofs.v). Nothing is asked of the
       flag of an Invalid result.
    3. WHERE IT ANSWERS NO: [P.result_kind'] of the primitive given.
       THE PRIMITIVE IS HELD at the state of the call because the
       term is ([held_prim_of_term]). It is a load with an access
       kind of values (the start says that the access kind reads),
       so by the claim [load_result_kind_ok] the kind returned reads
       as the kind of the values.
    4. The declared [SPR.create_unknown] on that kind. BY THE CLAIM OF
       TEXT ([load_create_unknown_as_text]), what holds of every
       return of the text of that call, from the state of the call,
       holds of the reading of every return of the call
       ([bs_wp_of_text] of the unit before). The text is walked:
       a. [T.unknown] of the kind: by the claim
          [load_type_unknown_ok] the type reads, at the state after,
          as the model's unknown type of what the kind reads as,
          which is the kind of the values (3);
       b. [DA.add_variable]: THE BINDING ([variable_starts_st], by
          [add_variable_starts_carried] of
          SimplifyBindingStatesProofs.v). At the state of that
          call: the typing environment of the text of the
          accumulator reads as the environment of the [Let] (it
          reads so at the start, and [text_env_carried] takes the
          reading there); the type reads (a); the bound variable
          reads from the states after ([later_ok_later]). Of the
          model's type: it fits every environment ([unknown_fits]);
          it has no variable and no name under a [Get_tag] relation,
          and its kind is that of the values (by computation); every
          value of the load has it ([block_load_runs_typed]). The
          two facts named are of FlambdaModelBlockLoadRunsProofs.v;
       c. the text of [create] ([create_kept]): the environment of
          the accumulator, the width of the machine, and
          [Simplified_named.create], whose record has the term given
          (the claim [load_named_of_term_ok]). The text then returns
          the record of that term, the flag false and the
          accumulator that the binding answered.
   WHAT THE RESULT GIVES, WHERE IT HAS A TERM ([kept_bound]). The term
   of the result is the term given: the load of a simple that reads
   at the start as [arg_m]. THAT SIMPLE IS HELD AT THE START
   ([held_prim_of_term], then [held_unary_arg]: each by an entry of
   the list of record and [held_of_inverse]; the held term is not
   taken apart, and no premise is added). So it reads at the state
   after as at the start (the law of the reading of a simple), and
   the term reads there as the model's load, which runs as itself.
   The flag is false. The accumulator is the one that the binding
   answered.

   WHAT IS USED OF THE PREMISE, IN THIS PROOF. OF THE FIVE LAWS THAT THE
   READINGS FOLLOW THE STATES, THREE: of a simple, of a type, of an
   environment. THE TWO OF THE TYPE OF A VARIABLE IN AN ACCUMULATOR ARE
   NOT USED: they come with the group. Each other part of the premise
   is used here or is handed to the binding: the two laws that the
   text of a value held is held; the two claims of text of a value
   and the two of the adding of a variable; the six claims on the
   calls of the walk; the name of a variable and the kind of a type,
   the definition, the equation; the five conditions of no state;
   that the state of the call has [ok] and holds the accumulator, the
   term, the argument and the variable; the inputs read; the bound
   variable read from the states after. THIS DESCRIBES THE USES IN THIS
   PROOF. It does not show that a part is necessary, and it says
   nothing of what the proof of the binding uses of what it is
   handed.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the groups are
   premises, and each claim of a group is assumed. No additional
   assumption is made here beyond the premises stated and the
   imported framework.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [load_machine_iff], WAS WRITTEN AS A FILE OF ITS
   OWN: it has its head comment, the files that it requires, and its
   text. Where its head comment says "this file", it speaks of this
   part. *)

(* A LOAD MARKED MUTABLE WITH ITS
   RESULT BOUND: THE PROOFS OF THE STATEMENTS OF
   SimplifyMutableLoadBoundStatesSpec.v THAT DO NOT NEED THE WALK OF
   THE TEXT. THE STATEMENT OF THE UNIT ([mutable_load_bound_statement])
   IS NOT PROVED HERE: it, its corollary and the statement over a
   machine are proved in SimplifyMutableLoadBoundStatesProofs.v. That
   file takes one of the four theorems of this file: the last (for
   the statement over a machine).

   WHAT IS PROVED, four theorems, each with the statement of its name:
   - the instance over a machine of the six claims is the six claims
     in the form of the states ([mutable_load_claims_iff]);
   - the landed groups [makers] and [block_access] at one reading
     give the six claims at that reading taken at every state, at
     the landed reading of a kind ([landed_give_load_claims]). The
     claim of text: a run of the declared function that returns is,
     by the landed claim, a run of the text that returns the
     reading, at the same state. THIS DERIVES GUARDED CLAIMS FROM
     LANDED ONES THAT ARE ASKED AT EVERY FUEL AND FROM EVERY STATE; it
     is no evidence that either holds of the compiler;
   - the inputs read through the text give the landed reading of the
     inputs, for some access kind, mark and field of which the
     model's term is the load ([load_inputs_read_of_text]);
   - THE STATEMENT OVER A MACHINE AND THE STATEMENT ARE ONE
     ([load_machine_iff]): premise by
     premise, by the equivalence of each group with its instance.
     NEITHER IS PROVED HERE.
   One theorem of the unit before is taken here:
   [bs_returns_as_text_iff]
   (SimplifyReturnsAsTextProofs.v). NOTHING HERE IS PROVED OF THE
   COMPILER: each theorem carries a claim from one way of writing it to
   another, or from a wider claim to a narrower one. NO THEOREM HERE
   SAYS WHAT THE FUNCTION RETURNS. No additional assumption is made here
   beyond the premises stated and the imported framework.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Mutability Name Name_mode Or_invalid Simple Simplified_named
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
  SimplifyBlockSetBoundStatesSpec SimplifyBlockSetBoundStatesProofs
  SimplifyMutableLoadBoundMachineSpec SimplifyMutableLoadBoundStatesSpec.
From SimplifyPortAgainstModel Require Import SimplifyReturnsAsTextProofs.
Import ListNotations.

(* ======================================================================== *)
(* 1. The six claims                                                        *)
(* ======================================================================== *)

Definition c_ml_smp : dcode := dcode_of Simple.t.
Definition c_ml_dacc : dcode := dcode_of DA.t.
Definition c_ml_prim : dcode := dcode_of P.t.
Definition c_ml_kd : dcode := dcode_of K.t.
Definition c_ml_in : dcode :=
  dcode_of (DA.t * Bound_var.t * K.t * Named.t).
Definition c_ml_mt : dcode :=
  dcode_of (SimplifyPort.decl.Target_system.Machine_width.t * Named.t).

Theorem mutable_load_claims_iff : port_mutable_load_bound_claims_iff_statement.
Proof.
  intros St Rs kind_of. unfold port_mutable_load_bound_claims. split.
  - intros [H1 H2 H3 H4 H5 H6]. constructor.
    + intros v.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ml_smp _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros dacc.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ml_dacc _ dacc _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc)).
    + intros p Hp.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ml_prim _ p _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 p Hp)).
    + intros k.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ml_kd _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 k)).
    + intros dacc x k term.
      exact
        (proj2
           (bs_returns_as_text_iff St c_ml_in _ _ (dacc, x, k, term) _ _ _)
           (H5 dacc x k term)).
    + intros mw term.
      exact
        (proj2
           (port_if_returns_ok_iff St c_ml_mt _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H6 mw term)).
  - intros [H1 H2 H3 H4 H5 H6]. constructor.
    + intros v.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ml_smp _ v _ _ _
              (fun _ _ _ => iff_refl _))
           (H1 v)).
    + intros dacc.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ml_dacc _ dacc _ _ _
              (fun _ _ _ => iff_refl _))
           (H2 dacc)).
    + intros p Hp.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ml_prim _ p _ _ _
              (fun _ _ _ => iff_refl _))
           (H3 p Hp)).
    + intros k.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ml_kd _ k _ _ _
              (fun _ _ _ => iff_refl _))
           (H4 k)).
    + intros dacc x k term.
      exact
        (proj1
           (bs_returns_as_text_iff St c_ml_in _ _ (dacc, x, k, term) _ _ _)
           (H5 dacc x k term)).
    + intros mw term.
      exact
        (proj1
           (port_if_returns_ok_iff St c_ml_mt _ (mw, term) _ _ _
              (fun _ _ _ => iff_refl _))
           (H6 mw term)).
Qed.

(* A load with an access kind of values, written out. *)
Lemma load_of_values_inv (p : P.t) :
  port_load_of_values p ->
  exists (tag : SimplifyPort.decl.Or_unknown.t
                  SimplifyPort.decl.Tag.Scannable.t)
    (size : SimplifyPort.decl.Or_unknown.t
              SimplifyPort.decl.Target_ocaml_int.t)
    (field_kind : P.Block_access_field_kind.t)
    (mut : SimplifyPort.decl.Mutability.t)
    (field : SimplifyPort.decl.Target_ocaml_int.t) (arg : Simple.t),
    p
    = P.Unary
        (P.Block_load (P.Block_access_kind.Values tag size field_kind) mut
           field)
        arg.
Proof.
  destruct p as [n0 | u a | b a1 a2 | t a1 a2 a3 | q a1 a2 a3 a4 | v l];
    try (intros []).
  destruct u; try (intros []).
  match goal with
  | |- port_load_of_values (P.Unary (P.Block_load ?k _ _) _) -> _ =>
      destruct k; intros Hp; [ | destruct Hp | destruct Hp]
  end.
  do 6 eexists. reflexivity.
Qed.

Theorem landed_give_load_claims : landed_give_load_claims_statement.
Proof.
  intros R HM HK St. constructor.
  - (* Whether a simple is a constant: the landed claim takes one
       reading of the simple as a premise; here the reading is that
       of THE STATE OF THE CALL, and it is a premise inside what is
       said of the answer. At one reading taken at every state the
       two say the same. *)
    intros v n s _ _. unfold wp.
    destruct (Port_monad.run (Simple.is_const v) n s) as [b s1 | e s1 | ]
      eqn:E; [ | exact I | exact I].
    intros v_m Hv.
    pose proof (constant_is_constant R HK v v_m Hv n s) as H.
    unfold wp in H. rewrite E in H. exact H.
  - intros dacc n s _ _. exact (make_invalid R HM dacc n s).
  - (* The kind of the result: [K.Value] reads as the kind of the
       values at the landed reading of a kind. *)
    intros p Hp n s _ _.
    destruct (load_of_values_inv p Hp)
      as (tag & size & field_kind & mut & field & arg & ->).
    eapply wp_weaken;
      [ exact (result_kind_of_load R HK tag size field_kind mut field arg n s)
      | | intros e s' He; exact He ].
    intros k s' Hk. cbv beta in Hk. rewrite Hk. reflexivity.
  - intros k n s _ _. exact (type_unknown R HK k n s).
  - (* The claim of text: where the declared function returns, the
       landed claim gives the run of the text. *)
    intros dacc x k term n s r s' _ _ Hr.
    pose proof (text_create_unknown R HK dacc x k term n s) as Ht.
    rewrite run_bind, Hr, run_ret in Ht.
    symmetry. exact Ht.
  - intros mw term n s _ _.
    exact (named_of_term R HK mw term n s).
Qed.

(* ======================================================================== *)
(* 2. The inputs read through the text                                      *)
(* ======================================================================== *)

Theorem load_inputs_read_of_text : block_load_inputs_read_of_text_statement.
Proof.
  intros R X B dacc term prim arg tenv arg_m d HV (Henv & Harg & a & Hl & Ra).
  destruct Hl
    as (kind & mut & field & dbg0 & kind_m & Hprim & Hterm & Hk & Hd).
  exists kind_m, mut, (int_of B field).
  split; [ | exact Hd].
  unfold block_load_inputs_read.
  split; [exact (text_env_gives_accumulator R X HV dacc tenv Henv) | ].
  split; [exact Harg | ].
  exists kind, field, a, dbg0.
  split; [exact Hprim | split; [exact Hterm | split; [exact Hk | ]]].
  split; [reflexivity | exact Ra].
Qed.

(* ======================================================================== *)
(* 3. The statement with the whole premise over a machine                   *)
(* ======================================================================== *)

Theorem load_machine_iff : mutable_load_bound_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs B Dn tnm nmr Vs kind_of
      (Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE)
      good good' access_kind field original_prim dacc term dbg arg arg_ty x
      tenv d arg_m x_m (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s Hok
      [Hin Hx] Hheld.
    apply
      (H starts Rs Xs B Dn tnm nmr Vs kind_of good good' access_kind field
         original_prim dacc term dbg arg arg_ty x tenv d arg_m x_m n s).
    unfold port_mutable_load_bound_premise, gmutable_load_bound_premise.
    split; [exact (proj1 (readings_follow_iff _ Rs) Laws) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HV) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HB) | ].
    split.
    { exact (proj2 (mutable_load_claims_iff _ Rs kind_of) HC). }
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split.
    { unfold mutable_load_model_premises.
      repeat (split; [assumption | ]). assumption. }
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Hin | ].
    exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx).
  - intros H starts Rs Xs B Dn tnm nmr Vs kind_of good good' access_kind
      field original_prim dacc term dbg arg arg_ty x tenv d arg_m x_m n s
      Hprem.
    unfold port_mutable_load_bound_premise, gmutable_load_bound_premise
      in Hprem.
    destruct Hprem
      as (Laws & HHa & HHe & HV & HB & HC & HNK & HD & HE & Hm & Hok & Hheld
          & Hin & Hx).
    destruct Hm as (Hfresh & Hwf & Hfitting & Hvalid & Hgood).
    refine
      (H starts Rs Xs B Dn tnm nmr Vs kind_of _ good good' access_kind field
         original_prim dacc term dbg arg arg_ty x tenv d arg_m x_m
         (conj Hfresh (conj Hwf (conj Hfitting (conj Hvalid Hgood)))) n s Hok
         (conj Hin
            (proj1 (var_reads_after_iff _ Vs s x x_m) Hx))
         Hheld).
    unfold mutable_load_bound_premise.
    split; [exact (proj2 (readings_follow_iff _ Rs) Laws) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj1 (port_value_text_claims_iff Xs) HV) | ].
    split; [exact (proj1 (port_binding_text_claims_iff Xs) HB) | ].
    split.
    { exact (proj1 (mutable_load_claims_iff _ Rs kind_of) HC). }
    split.
    { exact
        (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    exact (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive
  SimplifyPort.Simplify_primitive_result.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Mutability Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaModelTagsSpec FlambdaModelBlockLoadRunsProofs SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextValuesSpec SimplifyTextCallsSpec SimplifyListTactics
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyStateLawsSpec
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyBindingStatesProofs SimplifyReturnsAsTextSpec
  SimplifyBlockSetBoundStatesSpec
  SimplifyBlockSetBoundStatesProofs SimplifyMutableLoadBoundMachineSpec
  SimplifyMutableLoadBoundStatesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section Keeps.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma k_is_const (v : Simple.t) : call_keeps St v (Simple.is_const v).
  Proof.
    keeps_by (mk_call _ _ (fun p => Simple.is_const p)) v
      using (in_list calls_Simple).
  Qed.

  Lemma k_create_invalid (dacc : DA.t) :
    call_keeps St dacc (SPR.create_invalid dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => SPR.create_invalid p)) dacc
      using (in_list calls_Simplify_primitive_result).
  Qed.

  Lemma k_result_kind (p : P.t) : call_keeps St p (P.result_kind' p).
  Proof.
    keeps_by (mk_call _ _ (fun p => P.result_kind' p)) p
      using (in_list calls_Flambda_primitive).
  Qed.

  Lemma k_unknown (k : K.t) : call_keeps St k (T.unknown k).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.unknown p)) k
      using (in_list calls_Flambda2_types).
  Qed.

End Keeps.

(* ======================================================================== *)
(* 2. The walk                                                              *)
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
    (HC : mutable_load_bound_claims St Rs kind_of)
    (HNK : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HD : definition_joined St Rs Vs kind_of definition_holds)
    (HE : equation_claims St Rs tnm nmr).
  Context (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : DA.t) (term : Named.t) (prim : P.t) (arg : Simple.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (d : named) (arg_m : simple)
    (x_m : variable) (s0 : ocaml_state).
  Context (Hok0 : ok St s0) (Hheld0 : held St s0 (dacc, term, arg, x))
    (Hint :
       block_load_inputs_read_text (Rs s0) (Xs s0) B dacc term prim arg tenv
         arg_m d)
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
  Lemma held_at_start :
    held St s0 dacc /\ held St s0 term /\ held St s0 arg /\ held St s0 x.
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

  (* THE PRIMITIVE OF A TERM HELD IS HELD, AND THE ARGUMENT OF A UNARY
     PRIMITIVE HELD IS HELD. NOT BY TAKING THE HELD VALUE APART: the
     codes of a term and of a primitive are opaque, and holding a
     value of an inductive type says nothing of its fields (the head
     of SimplifyStatesSpec.v). BY AN ENTRY OF THE LIST OF RECORD, a call
     that returns at once: for the first, the one that answers
     [Some] of the arguments of [Prim] ([values_Flambda],
     SimplifyDeclCallsSpec.v 2914 to 2919); for the second, the one
     that answers [Some] of the arguments of [Unary]
     ([values_Flambda_primitive], 5574 to 5579). What such a call
     answers, from a state with [ok] that holds its input, is held at
     that state ([held_of_inverse], SimplifyHeldLawsProofs.v). NO
     PREMISE IS ADDED FOR IT. *)
  Lemma held_prim_of_term (p : P.t) (dbg' : Debuginfo.t) (s : ocaml_state) :
    ok St s -> held St s (SimplifyPort.decl.Flambda.Prim p dbg') ->
    held St s p.
  Proof.
    intros Hok Ht.
    pose (c_t := dcode_of Named.t).
    pose (c_pd := dcode_of (P.t * Debuginfo.t)).
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_t c_pd
         (fun r : SimplifyPort.decl.Flambda.named =>
            match r with
            | SimplifyPort.decl.Flambda.Prim x1 x2 => Some (x1, x2)
            | _ => None
            end)
         (SimplifyPort.decl.Flambda.Prim p dbg') (p, dbg') s
         ltac:(in_values values_Flambda) Hok Ht eq_refl)
      as Hp.
    change (held St s (p, dbg')) in Hp.
    held_split Lk. assumption.
  Qed.

  Lemma held_unary_arg (u : P.unary_primitive) (a : Simple.t)
      (s : ocaml_state) :
    ok St s -> held St s (P.Unary u a) -> held St s a.
  Proof.
    intros Hok Hp.
    pose (c_p := dcode_of P.t).
    pose (c_u := dcode_of (P.unary_primitive * Simple.t)).
    pose proof
      (held_of_inverse list_of_record (simplify_start starts)
         (simplify_seed starts) c_p c_u
         (fun r : P.t =>
            match r with
            | P.Unary x1 x2 => Some (x1, x2)
            | _ => None
            end)
         (P.Unary u a) (u, a) s ltac:(in_values values_Flambda_primitive)
         Hok Hp eq_refl)
      as Hu.
    change (held St s (u, a)) in Hu.
    held_split Lk. assumption.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The binding                                                      *)
  (* ---------------------------------------------------------------- *)

  (* THE VARIABLE OF THE RESULT GETS A TYPE that reads, at a state
     after the start, as the unknown type of the kind of the values:
     the typing environment of the text of the accumulator answered
     reads, at the state after and at every later state, as an
     environment under which the variable is in scope and the [Let]
     starts. By the binding ([add_variable_starts_carried]). *)
  Lemma variable_starts_st (ty : T.t) (n : nat) (s : ocaml_state) :
    ok St s -> stays St s0 s -> held St s (dacc, x, ty) ->
    type_reads (Rs s) ty (FlambdaTypeGrammar.unknown Value) ->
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
    pose proof Hint as (_ & _ & a & Hl & _).
    destruct Hl
      as (kind & mut & field & dbg0 & kind_m & _ & _ & _ & Hd).
    change Value
      with (FlambdaTypeGrammar.kind (FlambdaTypeGrammar.unknown Value)).
    apply
      (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of
         (readings_follow_type_env St Rs F) HHa HHe HV HB HNK HD HE good
         good' dacc x ty tenv x_m (FlambdaTypeGrammar.unknown Value) d Hwf
         Hfresh Hfitting).
    - exact (unknown_fits tenv Value).
    - intros y Hy. destruct Hy.
    - rewrite Hd.
      exact
        (block_load_runs_typed tenv kind_m (mutability_of_compiler mut)
           (int_of B field) arg_m).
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
     scope and the [Let] starts. (As [kept] of the unit before.) *)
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
      with (load_named_of_term_ok St Rs kind_of HC mw term) as sn s3 Hsn.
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
     [Let] WHAT ITS RULES TAKE. The term of the result is the load
     given; its simple is held at the start, so it reads at the state
     after as it reads at the start. *)
  Lemma kept_bound (r : SPR.t) (s' : ocaml_state) :
    kept (result_text r) s' -> bound r s'.
  Proof.
    intros (Hst & sn & dacc' & tenv' & Heq & Hnamed & Henv' & Hscope
            & Hlater & Hstarts).
    pose proof Hint as (_ & _ & a & Hl & Ra).
    destruct Hl
      as (kind & mut & field & dbg0 & kind_m & Hprim & Hterm & Hkind & Hd).
    destruct held_at_start as (_ & Ht0 & _ & _).
    assert (Hha : held St s0 a).
    { apply (held_unary_arg (P.Block_load kind mut field) a s0 Hok0).
      rewrite <- Hprim.
      apply (held_prim_of_term prim dbg0 s0 Hok0).
      rewrite <- Hterm. exact Ht0. }
    destruct r as [simplified | f]; [ | discriminate Heq].
    cbn [result_text] in Heq.
    injection Heq as Hsn Hflag Hdacc.
    unfold port_is_term in Hnamed. rewrite Hterm in Hnamed.
    cbn [is_the_term] in Hnamed.
    split.
    - unfold result_binds_as_text. rewrite Hsn. cbv beta iota.
      exists d, tenv'. rewrite Hnamed, Hdacc.
      split; [ | split; [ | split; [exact Henv' | ]]].
      + cbn [block_result_term_reads]. left. rewrite Hprim.
        cbn [block_load_reads].
        exists kind_m, arg_m.
        split; [exact Hkind | ].
        split;
          [exact (simple_reads_later St Rs F s0 s' a arg_m Ra Hst Hha)
          | exact Hd].
      + intros statics hp hp' rd rd' vars v _ Hrun. exact Hrun.
      + split; [exact Hscope | split; [exact Hlater | exact Hstarts]].
    - unfold does_not_reify. rewrite Hsn. exact Hflag.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The whole function                                               *)
  (* ---------------------------------------------------------------- *)

  Lemma simplify_bound_st (access_kind : P.Block_access_kind.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (dbg : Debuginfo.t)
      (arg_ty : T.t) (n : nat) :
    wp
      (SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load
         access_kind field prim dacc term dbg arg arg_ty x)
      bound any_exn n s0.
  Proof.
    pose proof Lk as L.
    destruct held_at_start as (Hd0 & Ht0 & Ha0 & Hx0).
    pose proof Hint as (Henv & Harg & a & Hl & Ra).
    destruct Hl
      as (kind & mut & fld & dbg0 & kind_m & Hprim & Hterm & Hkind & Hd).
    assert (Hp0 : held St s0 prim).
    { apply (held_prim_of_term prim dbg0 s0 Hok0).
      rewrite <- Hterm. exact Ht0. }
    pose proof Hok0 as Hok0'.
    unfold SimplifyPort.Simplify_unary_primitive.simplify_mutable_block_load.
    walk L (k_is_const starts arg)
      with (load_constant_is_constant_ok St Rs kind_of HC arg) as b s1 Hb.
    destruct b.
    - (* A constant: Invalid, and the load has no value. *)
      destruct (Hb arg_m Harg eq_refl) as (c & Hc).
      walk_end L (k_create_invalid starts dacc)
        with (load_create_invalid_ok St Rs kind_of HC dacc) as r s2 Hr.
      destruct r as [simplified | f]; [ | destruct Hr].
      cbn [is_invalid_result] in Hr.
      split.
      + unfold result_binds_as_text. rewrite Hr. rewrite Hd, Hc.
        exact
          (load_of_constant_never_runs tenv kind_m
             (mutability_of_compiler mut) (int_of B fld) c).
      + unfold does_not_reify. rewrite Hr. exact I.
    - (* No constant: the term stays, with the unknown type. *)
      assert (Hlv : port_load_of_values prim).
      { rewrite Hprim.
        destruct kind; [exact I | discriminate Hkind | discriminate Hkind]. }
      walk L (k_result_kind starts prim)
        with (load_result_kind_ok St Rs kind_of HC prim Hlv) as k s2 Hk.
      pose (c_in := dcode_of (DA.t * Bound_var.t * K.t * Named.t)).
      apply
        (bs_wp_of_text St c_in (dacc, x, k, term) _ _ _ bound kept n s2
           (load_create_unknown_as_text St Rs kind_of HC dacc x k term)
           ltac:(assumption));
        [ held_solve L | | exact kept_bound ].
      cbv beta.
      unfold SimplifyPort.Simplify_primitive_result.create_unknown.
      walk L (k_unknown starts k)
        with (load_type_unknown_ok St Rs kind_of HC k) as ty s3 Hty.
      rewrite Hk in Hty.
      walk_assoc.
      eapply
        (wp_step _ _ _ _ _ _ _ _ (keeps_da_add_variable starts dacc x ty));
        [ walk_side L | walk_side L
        | exact
            (variable_starts_st ty n s3 ltac:(assumption)
               ltac:(stays_chain L) ltac:(held_solve L) Hty)
        | ].
      intros dacc' s4 (tenv' & Henv' & Hscope & Hlater & Hstarts) Hok4 Hdacc4
        Hg4 Hst4.
      exact
        (create_kept dacc' tenv' n s4 Hok4 ltac:(stays_chain L) Hdacc4
           ltac:(held_solve L) Hscope Hlater Hstarts).
  Qed.

End The_bound.

(* ======================================================================== *)
(* 3. The theorem, the corollary, and the statement over a machine          *)
(* ======================================================================== *)

Theorem mutable_load_bound : mutable_load_bound_statement.
Proof.
  intros starts Rs Xs B Dn tnm nmr Vs kind_of
    (F & HHa & HHe & HV & HB & HC & HNK & HD & HE)
    good good' access_kind field original_prim dacc term dbg arg arg_ty x
    tenv d arg_m x_m (Hfresh & Hwf & Hfitting & Hvalid & Hgood) n s0 Hok0
    [Hint Hx] Hheld0.
  exact
    (simplify_bound_st starts Rs Xs B Dn tnm nmr Vs kind_of F HHa HHe HV HB
       HC HNK HD HE good good' dacc term original_prim arg x tenv d arg_m x_m
       s0 Hok0 Hheld0 Hint Hx Hfresh Hwf Hfitting Hvalid Hgood access_kind
       field dbg arg_ty n).
Qed.

(* THE STATEMENT WITH THE LANDED [result_binds_as]: a corollary. The
   reading of the accumulator through its text gives the landed
   reading, under the two claims of text of a value at the state
   after ([as_text_gives_landed] of the unit before). *)
Theorem mutable_load_binds_scoped : mutable_load_binds_scoped_statement.
Proof.
  intros starts Rs Xs B Dn tnm nmr Vs kind_of Hprem good good' access_kind
    field original_prim dacc term dbg arg arg_ty x tenv d arg_m x_m Hb n s0
    Hok0 Hstart Hheld0.
  eapply wp_weaken;
    [ exact
        (mutable_load_bound starts Rs Xs B Dn tnm nmr Vs kind_of Hprem good
           good' access_kind field original_prim dacc term dbg arg arg_ty x
           tenv d arg_m x_m Hb n s0 Hok0 Hstart Hheld0)
    | | intros e s' He; exact He ].
  intros r s' [Hr Hflag]. split; [ | exact Hflag].
  destruct Hprem as (_ & _ & _ & HV & _).
  exact
    (as_text_gives_landed
       (fun R => block_result_term_reads R B) good good' _ Rs Xs x_m _ tenv
       d r s' (HV s') Hr).
Qed.

(* THE STATEMENT OVER A MACHINE: by the equivalence. *)
Theorem mutable_load_bound_machine : mutable_load_bound_machine_statement.
Proof.
  exact
    (proj2 load_machine_iff mutable_load_bound).
Qed.
