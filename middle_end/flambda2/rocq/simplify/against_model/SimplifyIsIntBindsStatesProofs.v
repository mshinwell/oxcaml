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

(* CR mshinwell: the lines 368 to 370 at 9e0849ea41 (in
   [add_then_create_binds_false]) write out the tail of [DA.add_variable]
   and then [SPR.create] with the flag false of Simplify_unary_primitive.v,
   lines 372 to 373 (simplify_unary_primitive.ml, lines 248 to 249). That
   text is Simplify_unary_primitive.v of the Rocq text, which follows
   middle_end/flambda2/simplify/simplify_unary_primitive.ml (Git blob
   10de6d9b44969d0e3948ac61e2cbf5fb2ea666fd), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. It is written for these proofs, and is not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). THE PROOFS OF THE TWO STATEMENTS OF
   SimplifyIsIntBindsStatesSpec.v:
   - [simplify_is_int_binds_states] (row 111);
   - [simplify_is_int_cases_states] (row 129).

   The numbers of rows are those of a list of statements about Simplify
   which this tree has not; a number with no name beside it names
   nothing in this tree. THE LANDED STATEMENTS of the numbers of this
   file that this file does not name: 91
   [opaque_identity_binds_statement] (SimplifyUnaryBindsSpec.v); 109
   [simplify_tag_immediate_binds], 110 [simplify_box_number_binds], 111
   [simplify_is_int_binds], 129 [simplify_is_int_cases], 130
   [simplify_get_tag_cases] (SimplifyUnaryBindsProofs.v); 169
   [simplify_is_int_correct], 170 [simplify_get_tag_correct]
   (SimplifyUnaryPrimitivesProofs.v).

   THE WAY. ROW 111, by a walk of the text of the function, call by
   call, at one fuel, with no nest: the answer of the prover in the
   run walked is taken apart. THAT EACH CALL KEEPS THE STATES IS NO
   PREMISE: each is an entry of the kit's list of record (the lemmas
   of SimplifyIsIntGetTagStatesProofs.v, the proofs of rows 169, 170 and
   130, and [k_unknown] here).
   - [DA.typing_env], by its claim at the reading of the start; the
     reading of the type of the argument carried to the state after
     (the law [te_type_follows] of the binding);
   - [T.prove_is_int], by the narrowed claim AT true AND AT false FOR
     THE ONE CALL ([wp_and]), with the guard: its first part is the
     premise [argument_typed], its second the narrowing premise;
   - IT PROVES [b]: the model's prover proves [b]. [DA.denv] and
     [DE.machine_width], their keeping only. [Target_ocaml_int.bool_]
     by its claim, which gives the claim on [T.this_naked_immediate]:
     the type made reads as [bool_type b]. THE TWO LAST CALLS
     ([add_then_create_binds_false]): the reading of the accumulator
     carried to the state of the add ([text_env_carried]);
     [DA.add_variable] BY THE THEOREM OF THE BINDING
     ([add_variable_starts_carried]) AT [bool_type b], with the four
     properties of the model at that type ([bool_type_binds_facts]:
     it fits, by the landed [this_const_fits]; it has no free
     variable; every value of the primitive has it, by the landed
     [is_int_proved_typed]; no name of it is under a [Get_tag]
     relation); [SPR.create] with the flag false BY ITS TWO CLAIMS
     ([wp_and]): the result made, and its flag; the witness of
     [result_binds_states] at the state after, and [does_not_reify]
     from the flag;
   - IT DOES NOT KNOW ([create_unknown_binds]): [SPR.create_unknown]
     at [K.naked_immediate], which is held (a declared value of the
     list), BY ITS TWO CLAIMS ([wp_and]). OF THE COMPOSITE, from every
     state after the state of the call of the text that holds the
     inputs: [T.unknown] by its claim; the reading of the
     accumulator carried to that state; [DA.add_variable] by the
     theorem of the binding at the unknown type of the naked
     immediates (it fits, it has no free variable, every value of the
     primitive has it, no tag: the landed [unknown_fits],
     [free_variables_unknown], [unknown_kind_correct] and
     [unknown_tags_hold]).
     [ib_create_unknown_adds] carries that to the accumulator of the
     result; [ib_unknown_flag] gives [does_not_reify]. The proof of
     row 91, at this kind.
   ROW 129. With [variant_only]: the relational primitive (the lemma
   [relation_is_int_kept] of rows 169, 170 and 130): the term is
   kept. Without: row 111.

   WHAT THE PROOFS USE OF THE PREMISES. The eight premises of the
   binding (handed to the two theorems of the binding; the law of
   the reading of a type once more, across [DA.typing_env]); the
   eight claims; [argument_typed]; [well_formed_input]; the narrowing
   premise; the five conditions of [binds_premises_states]; the
   parts of the start; that the state of the call has [ok] and holds
   the inputs; row 129: that the term is a primitive and that the
   state holds the argument (the relational arm). The laws of [stays]
   are a lemma at the states of record ([Lb],
   SimplifyBindingStatesProofs.v), not a premise. THIS DESCRIBES THE
   USES IN THIS PROOF; it does not show that a part is necessary.

   NOTHING HERE IS PROVED OF THE COMPILER: the laws and the claims are
   premises, and each is assumed. NO ADDITIONAL ASSUMPTION IS MADE IN
   THIS FILE BEYOND THE STATED PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler: it steps through the
   Rocq text of Simplify by the names of that text, and writes out
   no function of it. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [correct_claims_give_is_int_binds_claims], WAS
   WRITTEN AS A FILE OF ITS OWN: it has its head comment, the files that
   it requires, and its text. Where its head comment says "this file",
   it speaks of this part. *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). FOUR BRIDGES OF THE STATEMENTS OF
   SimplifyIsIntBindsStatesSpec.v ([Is_int] for the [Let]; rows 111
   and 129). THE TWO STATEMENTS ARE NOT PROVED IN THIS FILE (they are
   proved in SimplifyIsIntBindsStatesProofs.v, which uses none of the
   four), and none of the four says what a function returns.
   1. [is_int_binds_kinds]: the landed kind of the [Let]
      ([unary_kind] of [Is_int]), the kind of the alias type of a
      boolean and the kind of the unknown type of the naked
      immediates are the kind of the naked immediates. By
      computation.
   2. [is_int_binds_types]: THE TYPES AT WHICH THE PROOFS USE THE THEOREM
      OF THE BINDING ARE THE LANDED [is_int_types]: the alias type of
      1 or of 0, and the unknown type of the naked immediates. By
      computation.
   3. [groups_give_is_int_binds_claims]: five groups in the
      form of the states and the claim on [DA.typing_env] give the
      eight claims: the claim on the prover by bridge 1 of rows 169,
      170 and 130; [ib_type_unknown] by [nb_type_unknown] AND the
      field [naked_immediate_reads_ok] (the lemma
      [type_unknown_at_naked_immediate]); the others each by one
      field. One way.
   4. [correct_claims_give_is_int_binds_claims]: THE CLAIMS OF ROW 169
      GIVE FOUR OF THE EIGHT (those on [DA.typing_env], on the prover,
      on [Target_ocaml_int.bool_] with [T.this_naked_immediate], and
      on [SPR.create]: the result made), each by the field of the
      same text; the other four from three groups, as in 3.
      One way.
   BRIDGES 3 AND 4 TAKE WHOLE GROUPS: [unary_makers_ok], which has the
   field [no_singleton_ok]; (3) [unary_provers_ok], whose one field
   is the claim on the prover without the guard;
   [need_meet_binds_claims], which has a fourth field of another
   call; [result_flags_claims]. THE TWO THEOREMS DO NOT TAKE THOSE
   GROUPS. The claim on [DA.typing_env] is a premise of 3: the claim
   that its text is taken from is not in this tree.
   NO ADDITIONAL ASSUMPTION IS MADE IN THIS FILE BEYOND THE STATED
   PREMISES AND THE IMPORTED FRAMEWORK.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec.
From SimplifyPortAgainstModel Require Import
  SimplifyIsIntGetTagStatesProofs SimplifyIsIntBindsStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec.
Import ListNotations.

Theorem is_int_binds_kinds : is_int_binds_kinds_statement.
Proof.
  split; [intros variant_only; reflexivity | ].
  split; [intros b; destruct b; reflexivity | reflexivity].
Qed.

Theorem is_int_binds_types : is_int_binds_types_statement.
Proof.
  split.
  - intros b. right. destruct b; [right; reflexivity | left; reflexivity].
  - left. reflexivity.
Qed.

(* THE CLAIM ON [T.unknown] AT [K.naked_immediate], with the model's
   kind written out: from the claim at every kind AND the law
   of the reading of the constant [K.naked_immediate]. *)
Lemma type_unknown_at_naked_immediate (St : states)
    (Rs : ocaml_state -> readings) :
  need_meet_binds_claims St Rs ->
  kind_of_compiler K.naked_immediate
  = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate ->
  if_returns_ok St K.naked_immediate (T.unknown K.naked_immediate)
    (fun _ ty s' => type_reads (Rs s') ty naked_immediate_unknown).
Proof.
  intros HN HK n s Hok Hheld.
  eapply wp_weaken;
    [ exact (nb_type_unknown _ _ HN K.naked_immediate n s Hok Hheld)
    | | intros e s' He; exact He ].
  intros ty s' H. cbv beta in H. unfold naked_immediate_unknown.
  rewrite <- HK. exact H.
Qed.

Theorem groups_give_is_int_binds_claims : groups_give_is_int_binds_claims_statement.
Proof.
  intros St Rs Xs HP HU HM HN HF HTA. constructor.
  - exact HTA.
  - exact (prove_is_int_ok_gives_narrow St Rs (prove_is_int_ok _ _ HP)).
  - exact (this_bool_ok _ _ HU).
  - exact (make_result_ok _ _ _ HM).
  - exact (flag_of_create_ok _ HF).
  - exact (type_unknown_at_naked_immediate St Rs HN
             (naked_immediate_reads_ok _ _ HU)).
  - intros dacc x term Q.
    exact (nb_create_unknown_adds _ _ HN dacc x K.naked_immediate term Q).
  - intros dacc x term.
    exact (nb_flag _ _ HN dacc x K.naked_immediate term).
Qed.

Theorem correct_claims_give_is_int_binds_claims : correct_claims_give_is_int_binds_claims_statement.
Proof.
  intros St Rs Xs HR HN HU HF. constructor.
  - exact (ir_typing_env _ _ _ HR).
  - exact (ir_prove _ _ _ HR).
  - exact (ir_this_bool _ _ _ HR).
  - exact (ir_make_result _ _ _ HR).
  - exact (flag_of_create_ok _ HF).
  - exact (type_unknown_at_naked_immediate St Rs HN
             (naked_immediate_reads_ok _ _ HU)).
  - intros dacc x term Q.
    exact (nb_create_unknown_adds _ _ HN dacc x K.naked_immediate term Q).
  - intros dacc x term.
    exact (nb_flag _ _ HN dacc x K.naked_immediate term).
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Bound_var Name Target_ocaml_int
  Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyPrimitivesProofs
  FlambdaSimplifyPassSpec.
From OxCamlFlambda2Types Require FlambdaTypeCreatorsProofs.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec SimplifyStatesProofs
  SimplifyReachedSpec SimplifyReachedProofs SimplifyDeclCallsSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs
  SimplifyHeldLawsRecordSpec SimplifyHeldLawsRecordProofs
  SimplifyValueTextsStatesProofs SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesProofs SimplifyEquationClaimsPortProofs
  SimplifyBindingStatesProofs SimplifyBoxTagCorrectStatesProofs
  SimplifyIsIntGetTagStatesProofs SimplifyIsIntBindsStatesSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelIsIntProvedSpec FlambdaModelIsIntProvedProofs
  FlambdaModelResultTypesFitProofs.
From SimplifyPortAgainstModel Require SimplifyUnaryPrimitivesProofs
  SimplifyUnaryPrimitivesSpec SimplifyUnaryBindsProofs SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryKindsProofs SimplifyResultBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The call [T.unknown], and a claim under a condition                   *)
(* ======================================================================== *)

Lemma k_unknown (starts : run_start -> Prop) (k : K.t) :
  call_keeps (record_states starts) k (T.unknown k).
Proof.
  keeps_by (mk_call _ _ (fun p => T.unknown p)) k
    using (in_list calls_Flambda2_types).
Qed.

(* A postcondition under a condition that reads no result: it is
   enough to show the run where the condition holds. *)
Lemma wp_under {A : Type} (H : Prop) (m : M A)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  (H -> wp m Q any_exn n s) -> wp m (fun a s' => H -> Q a s') any_exn n s.
Proof.
  intros Hw. unfold wp, ends in *.
  destruct (Port_monad.run m n s); [ | exact I | exact I ].
  intros Hh. exact (Hw Hh).
Qed.

(* ======================================================================== *)
(* 2. The model's side: what the theorem of the binding asks of the type    *)
(* ======================================================================== *)

(* THE KIND OF THE [Let], and of the alias type of a boolean. *)
Lemma kind_bool_type (b : bool) :
  FlambdaTypeGrammar.kind (bool_type b)
  = SimplifyUnaryBindsSpec.unary_kind (FlambdaPrimitiveModel.Is_int false).
Proof. destruct b; reflexivity. Qed.

(* THE FOUR PREMISES OF THE MODEL THAT THE THEOREM OF THE BINDING ASKS OF THE
   TYPE GIVEN TO THE VARIABLE, at the alias type of the boolean that
   the model's prover proves: it fits; it has no free variable; every
   value of the primitive has it; no name of it is under a [Get_tag]
   relation. By the lemmas that the landed proof names
   (SimplifyUnaryBindsProofs.v 870 to 874). *)
Lemma bool_type_binds_facts (tenv : Typing_env.t) (arg_m : simple)
    (ty_m : flambda_type) (b : bool) :
  argument_typed tenv arg_m ty_m ->
  FlambdaProvers.Provers.prove_is_int tenv ty_m
  = Some (FlambdaProvers.Proof_of_property.Proved b) ->
  type_fits tenv (bool_type b)
  /\ (forall y : variable,
        In y (free_variables (bool_type b)) -> in_scope_in_terms tenv y)
  /\ runs_typed tenv
       (SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Is_int false) arg_m)
       (bool_type b)
  /\ tag_names (bool_type b) = [].
Proof.
  intros Hargty Hprover.
  split; [exact (this_const_fits tenv _) | ].
  split; [intros y Hy; exact (False_ind _ Hy) | ].
  split; [ | reflexivity].
  exact
    (SimplifyUnaryBindsProofs.runs_typed_canonical tenv
       (FlambdaPrimitiveModel.Is_int false) arg_m ty_m _ Hargty
       (fun a Hta => is_int_proved_typed tenv a ty_m b Hta Hprover)).
Qed.

(* ======================================================================== *)
(* 3. The two arms that bind                                                *)
(* ======================================================================== *)

Section The_binds.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind).

  #[local] Abbreviation St := (record_states starts).

  Context (HL : type_env_follow St Rs)
    (HHa : reading_held St (fun s => da_text (Xs s)))
    (HHe : reading_held St (fun s => de_text (Xs s)))
    (HVs : forall s : ocaml_state, value_text_claims (Xs s))
    (HTs : forall s : ocaml_state, binding_text_claims (Xs s))
    (HNK : name_kind_claims St Rs tnm nmr Vs kind_of)
    (HD : definition_joined St Rs Vs kind_of definition_holds)
    (HE : equation_claims St Rs tnm nmr)
    (HC : is_int_binds_claims St Rs Xs).

  (* THE ARM OF "PROVED", ITS TWO LAST CALLS: [DA.add_variable] of a type
     that reads as [ty_m], by the theorem of the binding at the state
     of the add, then [SPR.create] WITH THE FLAG false by its two
     claims, from a state [s] after the state [s0] of the call of the
     text. The lemma [add_then_create_binds] of rows 109 and 110 with
     the other flag and the claim on the flag. *)
  Lemma add_then_create_binds_false
      (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
      (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (x_m : variable) (d : named) (ty : T.t) (ty_m : flambda_type)
      (kind_m : flambda_kind) (s0 : ocaml_state) (n : nat) (s : ocaml_state) :
    FlambdaTypeGrammar.kind ty_m = kind_m ->
    binds_premises_states good good' tenv x_m d kind_m ->
    reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s0 ->
    type_fits tenv ty_m
    /\ (forall y : variable,
          In y (free_variables ty_m) -> in_scope_in_terms tenv y)
    /\ runs_typed tenv d ty_m
    /\ tag_names ty_m = [] ->
    ok St s0 -> held St s0 dacc ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x -> held St s ty ->
    type_reads (Rs s) ty ty_m ->
    wp
      (let* dacc0 := DA.add_variable dacc x ty in
       SPR.create term false dacc0)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m kind_m tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.
  Proof.
    intros Hkind (Hfresh & Hwf & Hfits & Hgv & Hgk) (Henv & Hterm & Hx)
      (Hfit & Hfree & Hruns & Htags) Hok0 Hd0 Hok Hst Hd Ht Hxh Hty Hreads.
    subst kind_m.
    pose proof (Lb starts) as L.
    assert (Hacc : env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv)
      by exact
           (text_env_carried starts Rs Xs HL HHa HHe HVs dacc tenv s0 s Hok0
              Hd0 Hst Henv).
    assert
      (Hb :
         wp (DA.add_variable dacc x ty)
           (fun dacc' s' =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ (forall s1 : ocaml_state,
                      stays St s' s1 ->
                      env_reads (Rs s1) (accumulator_typing_env (Xs s1) dacc')
                        tenv')
                /\ let_starts good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv')
           any_exn n s).
    { apply
        (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of HL
           HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m ty_m d Hwf
           Hfresh Hfits Hfit Hfree Hruns Hgv).
      - intros statics hp hp' rd rd' vars valuation v _ _ _ nm w Hin.
        rewrite Htags in Hin. destruct Hin.
      - exact Hgk.
      - exact Hok.
      - split; [exact Hacc | ].
        split; [exact Hreads | ].
        split.
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj1 Hx)).
        + exact (later_ok_later _ s0 s (dcode_of Bound_var.t) _ x _ _ L Hst
                   (proj2 Hx)).
      - held_solve L. }
    eapply
      (wp_step _ _ _ _ _ _ _ _ (keeps_da_add_variable starts dacc x ty));
      [ assumption | held_solve L | exact Hb | ].
    intros dacc' s1 (tenv' & Hr' & _ & Hlater & Hls) Hok1 Hh1 Hg1 Hst1.
    eapply (wp_end _ _ _ _ _ _ _ (k_create starts term false dacc'));
      [ assumption | held_solve L
      | apply wp_and;
        [ eapply (ib_make_result _ _ _ HC term false dacc');
          [assumption | held_solve L]
        | eapply (ib_flag _ _ _ HC term false dacc');
          [assumption | held_solve L] ]
      | ].
    intros r s2 (Hr & Hflag) Hok2 Hh2 Hg2 Hst2. cbv beta in Hr, Hflag.
    assert (Hterm2 : term_reads_as (Rs s2) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    unfold result_made_of in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ];
      [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm2 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc.
    split; [exact (Hlater s2 Hst2) | exact Hls].
  Qed.

  (* THE ARM OF "UNKNOWN": [SPR.create_unknown] AT [K.naked_immediate],
     from a state [s] after the state [s0] of the call of the text. BY
     ITS THREE CLAIMS: of the composite ([T.unknown] of the kind, then
     [DA.add_variable]) the theorem of the binding gives, from every
     state after [s0], the reading of the accumulator returned and
     [let_starts]; the claim carries that to the accumulator of the
     result; the claim on the flag gives [does_not_reify]. The proof
     of row 91 at this kind, with the reading of the accumulator
     carried from [s0]. *)
  Lemma create_unknown_binds
      (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
      (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (x_m : variable) (arg_m : simple) (s0 : ocaml_state) (n : nat)
      (s : ocaml_state) :
    let u := FlambdaPrimitiveModel.Is_int false in
    let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
    binds_premises_states good good' tenv x_m d
      (SimplifyUnaryBindsSpec.unary_kind u) ->
    reinterp_cases_start St Rs Xs Vs dacc term x tenv x_m d s0 ->
    ok St s0 -> held St s0 dacc ->
    ok St s -> stays St s0 s -> held St s dacc -> held St s term ->
    held St s x ->
    wp (SPR.create_unknown dacc x K.naked_immediate term)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.
  Proof.
    intros u d (Hfresh & Hwf & Hfits & Hgv & Hgk) (Henv & Hterm & Hx) Hok0
      Hd0 Hok Hst Hd Ht Hxh.
    pose proof (Lb starts) as L.
    pose proof (naked_immediate_held starts s Hok) as Hk.
    (* THE COMPOSITE, from every state after [s0] that holds the
       inputs. *)
    pose (Q := fun (sq : ocaml_state) (dacc' : DA.t) (s' : ocaml_state) =>
                 stays St s0 sq ->
                 exists tenv' : Typing_env.t,
                   env_reads (Rs s') (accumulator_typing_env (Xs s') dacc')
                     tenv'
                   /\ let_starts good good' tenv x_m
                        (SimplifyUnaryBindsSpec.unary_kind u) d tenv').
    assert (HQ :
              if_returns_ok St (dacc, x, K.naked_immediate, term)
                (port_unknown_then_add dacc x K.naked_immediate) Q).
    { intros nq sq Hokq Hhq. unfold Q. apply wp_under. intros Hstq.
      held_split L.
      unfold port_unknown_then_add.
      walk L (k_unknown starts K.naked_immediate)
        with (ib_type_unknown _ _ _ HC) as ty s5 Hty.
      assert (Hacc5 :
        env_reads (Rs s5) (accumulator_typing_env (Xs s5) dacc) tenv)
        by exact
             (text_env_carried starts Rs Xs HL HHa HHe HVs dacc tenv s0 s5
                Hok0 Hd0 ltac:(stays_chain L) Henv).
      assert (Hb :
                wp (DA.add_variable dacc x ty)
                  (fun dacc' s' =>
                     exists tenv' : Typing_env.t,
                       env_reads (Rs s')
                         (accumulator_typing_env (Xs s') dacc') tenv'
                       /\ in_scope_in_terms tenv' x_m
                       /\ (forall s1 : ocaml_state,
                             stays St s' s1 ->
                             env_reads (Rs s1)
                               (accumulator_typing_env (Xs s1) dacc') tenv')
                       /\ let_starts good good' tenv x_m
                            (FlambdaTypeGrammar.kind naked_immediate_unknown)
                            d tenv')
                  any_exn nq s5).
      { apply
          (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of HL
             HHa HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m
             naked_immediate_unknown d Hwf Hfresh Hfits).
        - exact (SimplifyUnaryBindsProofs.unknown_fits tenv _).
        - intros y Hin. unfold naked_immediate_unknown in Hin.
          rewrite SimplifyUnaryBindsProofs.free_variables_unknown in Hin.
          destruct Hin.
        - exact
            (SimplifyUnaryKindsProofs.unknown_kind_correct tenv
               (FlambdaPrimitiveModel.Unary u) [arg_m]).
        - exact Hgv.
        - exact (SimplifyUnaryBindsProofs.unknown_tags_hold good tenv x_m d _).
        - exact Hgk.
        - assumption.
        - split; [exact Hacc5 | ].
          split; [exact Hty | ].
          split.
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj1 Hx)).
          + exact (later_ok_later _ s0 s5 (dcode_of Bound_var.t) _ x _ _ L
                     ltac:(stays_chain L) (proj2 Hx)).
        - held_solve L. }
      apply (wp_weaken _ _ _ _ _ _ _ Hb); [ | intros; exact I ].
      intros dacc' s' (tenv' & Hr' & _ & _ & Hls).
      exists tenv'. exact (conj Hr' Hls). }
    (* The one call of the text, by its two claims together. *)
    eapply (wp_end _ _ _ _ _ _ _
              (k_create_unknown starts dacc x K.naked_immediate term));
      [ assumption | held_solve L
      | apply wp_and;
        [ eapply (ib_create_unknown_adds _ _ _ HC dacc x term Q HQ);
          [assumption | held_solve L]
        | eapply (ib_unknown_flag _ _ _ HC dacc x term);
          [assumption | held_solve L] ]
      | ].
    intros r s4 ((dacc' & Hr & HQ4) & Hflag) Hok4 Hh4 Hg4 Hst4.
    cbv beta in Hr, Hflag.
    destruct (HQ4 Hst) as (tenv' & Hr' & Hls).
    assert (Hterm4 : term_reads_as (Rs s4) term d)
      by (apply Hterm; [assumption | stays_chain L | held_solve L]).
    unfold port_result_is in Hr. unfold result_flag_is in Hflag.
    unfold result_binds_states, SimplifyResultBindsSpec.does_not_reify.
    destruct r as [simplified | rw]; [ | destruct Hr].
    destruct Hr as (Hdacc & Hsn).
    destruct (SPR.simplified_named simplified) as [sn | ]; [ | destruct Hsn].
    split; [ | exact Hflag].
    exists d, tenv'.
    split; [exact (Hterm4 _ Hsn) | ].
    split; [intros statics hp hp' rd rd' vars v _ Hrun; exact Hrun | ].
    rewrite Hdacc. exact (conj Hr' Hls).
  Qed.

End The_binds.

(* ======================================================================== *)
(* 4. Row 111                                                               *)
(* ======================================================================== *)

Theorem simplify_is_int_binds_states : simplify_is_int_binds_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    good good' dacc term arg arg_ty x tenv x_m arg_m ty_m u d Hargty Hwf
    Hnarrow Hm n s0 Hok0 (Hstart & Hty0) Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  unfold is_int_simplify, U.simplify_is_int. cbv beta iota.
  pose proof Hstart as (Henv & _ & _).
  assert (Hguard : prover_guard tenv ty_m)
    by exact (conj (ex_intro _ arg_m Hargty) Hnarrow).
  walk L (k_typing_env starts dacc)
    with (ib_typing_env _ _ _ HC dacc tenv) as te s1 Hte.
  specialize (Hte Henv).
  assert (Hty1 : type_reads (Rs s1) arg_ty ty_m).
  { unfold type_reads in Hty0 |- *.
    rewrite (te_type_follows _ _ HL s0 s1 arg_ty ltac:(stays_chain L)
               ltac:(assumption)).
    exact Hty0. }
  (* The prover, by its claim at true and at false. *)
  walk_assoc.
  eapply (wp_step _ _ _ _ _ _ _ _ (k_prove_is_int starts te arg_ty));
    [ assumption | held_solve L
    | apply wp_and;
      [ eapply (ib_prove _ _ _ HC true te arg_ty tenv ty_m);
        [assumption | held_solve L]
      | eapply (ib_prove _ _ _ HC false te arg_ty tenv ty_m);
        [assumption | held_solve L] ]
    | ].
  intros answer s2 (Htrue & Hfalse) Hok2 Hh2 Hg2 Hst2.
  cbv beta in Htrue, Hfalse.
  specialize (Htrue Hte Hty1 Hwf Hguard).
  specialize (Hfalse Hte Hty1 Hwf Hguard).
  destruct answer as [b | ]; cbv beta iota.
  - (* Proved: the variable gets the alias type of the boolean. *)
    assert (Hprover :
      FlambdaProvers.Provers.prove_is_int tenv ty_m
      = Some (FlambdaProvers.Proof_of_property.Proved b)).
    { destruct b; [exact (Htrue eq_refl) | exact (Hfalse eq_refl)]. }
    walk L (keeps_denv starts dacc) as denv s3.
    walk L (k_machine_width starts denv) as mw s4.
    walk L (k_bool starts mw b)
      with (ib_this_bool _ _ _ HC mw b) as i s5 Hbool.
    walk L (k_this_naked_immediate starts i) with Hbool as ty s6 Hty.
    apply (add_then_create_binds_false starts Rs Xs Dn tnm nmr Vs kind_of HL
             HHa HHe HVs HTs HNK HD HE HC good good' dacc term x tenv x_m d
             ty (bool_type b) (SimplifyUnaryBindsSpec.unary_kind u) s0 n s6
             (kind_bool_type b) Hm Hstart
             (bool_type_binds_facts tenv arg_m ty_m b Hargty Hprover));
      first [ exact Hty | assumption | stays_chain L | held_solve L ].
  - (* Unknown: the variable gets the unknown type of its kind. *)
    apply (create_unknown_binds starts Rs Xs Dn tnm nmr Vs kind_of HL HHa
             HHe HVs HTs HNK HD HE HC good good' dacc term x tenv x_m arg_m
             s0 n s2 Hm Hstart);
      first [ assumption | stays_chain L | held_solve L ].
Qed.

(* ======================================================================== *)
(* 5. Row 129                                                               *)
(* ======================================================================== *)

Theorem simplify_is_int_cases_states : simplify_is_int_cases_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE HC
    good good' variant_only dacc term arg arg_ty x tenv x_m arg_m ty_m u d
    Hprim Hargty Hwf Hnarrow Hm n s0 Hok0 Hstart Hheld.
  pose proof (Lb starts) as L.
  held_split L.
  destruct variant_only.
  - (* The relation: NOT COVERED, the term is kept. *)
    unfold is_int_simplify, U.simplify_is_int. cbv beta iota.
    eapply wp_weaken;
      [ apply (relation_is_int_kept starts (ib_make_result _ _ _ HC) dacc
                 term arg arg_ty x n s0 Hprim);
        assumption
      | intros r s' Hr; right; split; [reflexivity | exact Hr]
      | intros; exact I ].
  - (* Without [variant_only]: row 111. *)
    eapply wp_weaken;
      [ apply (simplify_is_int_binds_states starts Rs Xs Dn tnm nmr Vs
                 kind_of HL HHa HHe HVs HTs HNK HD HE HC good good' dacc term
                 arg arg_ty x tenv x_m arg_m ty_m Hargty Hwf Hnarrow Hm n s0
                 Hok0 Hstart);
        held_solve L
      | intros r s' Hr; left; exact Hr
      | intros; exact I ].
Qed.
