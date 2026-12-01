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

(* CR mshinwell: the statements of [scope_block_quiet] and
   [toplevel_block_quiet] write out, adapted, two executable blocks of
   [define_variable0] of [env/Downwards_env.v], which follows
   [middle_end/flambda2/simplify/env/downwards_env.ml], lines 202 to 217
   and 222 to 225. The first specializes [extra] to false; local names
   and let-bindings differ. This file has the MIT header of an
   original file: are more credits owed? See PROVENANCE.md. *)

(* THE PROOFS OF THE STATEMENTS OF SimplifyBindingStatesSpec.v.
   [add_variable_starts_carried], THE THEOREM: the walk of the text of
   [DA.add_variable] and of [DE.add_variable] at the states of record
   ([add_variable_walk]), which gives the reading at the state after,
   that the variable is in scope and [let_starts]; then the reading
   carried to the later states ([text_env_carried]), from the state
   after, which has [ok] and holds the accumulator returned because
   [DA.add_variable] is itself a call of the list.
   [add_variable_starts_states], which concludes less: a corollary.
   [binding_machine_statement_iff]: the statement over a machine and
   the theorem are one, premise by premise, by the equivalence of
   each group with its instance; the two laws of the texts, the start
   condition on the accumulator and on the type are the same in the
   two forms by the definitions. The three small statements on the
   claims of text and the laws of the texts; the two on the joined
   field of the definition.

   EACH DECLARED CALL OF THE TEXT IS SHOWN IN THE LIST OF RECORD, so it
   keeps the states of record: sixteen lemmas [keeps_...] (fifteen
   calls of the text, and [DA.add_variable] itself), each by the
   tactic of SimplifyListTactics.v over the list of the declared
   calls. Nothing is assumed of a call beside the claims of the
   groups.
   WHAT IS HELD. The record of the text of the accumulator and of its
   environment, by the two laws of the texts; their fields by the
   projections of the list ([held_text_fields]): the environment of
   the accumulator, and of the record of that environment the typing
   environment, the replay history, the lifted variables, the
   variables defined by scope and the variables defined at toplevel.
   THE CALLS THAT THE BINDING DOES NOT READ (the replay history, the
   variables defined by scope, the variables defined at toplevel) are
   walked only to keep the states: [scope_block_quiet],
   [toplevel_block_quiet].
   THE CLAIMS, each a field of a group in the form of the states: the
   kind of the type and the name of the variable ([kind_of_type_ok],
   [variable_name_ok]); the definition, ONE FIELD WITH ONE WITNESS,
   TAKEN ALONE ([definition_joined]): the walk takes the one reading
   of the environment answered that the field gives, with its four
   properties, and asks nothing of another reading; the equation
   ([equation_ok]), in the same form.
   WHAT IS USED OF [stays]. At the states of record [stays] is
   reflexive and transitive ([reached_stays_laws]).
   - The reading of the bound variable is asked from the states after
     the state of the call. It is taken twice: as the premise of the
     nest of the definition, at the state of the call itself; and at
     the call of [Bound_var.var] that the text makes before the name
     of the variable, by the facts [stays] that the keeping of the
     calls before it leaves (the transitivity).
   - The first call of the nest of the definition is taken at the
     call of [Bound_name.create_var] of the text, several calls after
     the state of the call of the function, by the same facts; the
     second at the state where the first ended (the reflexivity).
   - A reading of an environment, and of a type, made at a state is
     carried to a later one by the two laws [type_env_follow]
     ([carry_te]), along the facts [stays] of the calls between. NO
     OTHER ASSUMED LAW OF A READING IS USED. What is proved of the
     states of record is used: that a call of the list keeps them,
     and the facts [stays] and what is held that the keeping leaves.
   THE TEXT OF THE ACCUMULATOR GIVEN IS READ AT THE STATE OF THE CALL:
   its typing environment reads there as the environment, by the
   premise. The walk ends with the typing environment of the text of
   the accumulator returned, THAT TEXT READ AT THE STATE OF THE CALL,
   which reads at the state after. THE TEXT READ AT THE STATE AFTER has
   a typing environment that reads the same there: by the two claims
   of text of a value at the two states, through the two declared
   calls that they name ([text_env_gives_accumulator], then
   [accumulator_gives_text_env], SimplifyValueTextsStatesProofs.v).
   The end is the model's rule [let_starts_extended], as in the proof
   of the first theorem (SimplifyBindingProofs.v).
   IN SCOPE: the simples that may occur in terms under the
   environment that the equation answers are those of the environment
   that the definition answers, which are those of the model's
   definition of the variable; under that one the variable is in
   scope ([add_variable_definition_in_scope], of the model).
   CARRIED ([text_env_carried]): the typing environment of the text
   read at the earlier state is held there ([held_text_fields]); its
   reading is carried to the later state ([te_env_reads_later]); and
   the text read at the later state has a typing environment that
   reads the same, by the two claims of text of a value at the two
   states, as above.

   The statements of [scope_block_quiet] and [toplevel_block_quiet]
   write out adapted blocks of the ported [define_variable0], as the
   comment under the notice and PROVENANCE.md explain. The proofs
   also walk the ported text and use the earlier binding proofs. *)

From Stdlib Require Import ZArith Bool List String.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_parameter Bound_var
  Downwards_acc Downwards_env Flambda2_types Flambda_kind Int_ids
  Lifted_cont_params Name Replay_history Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvRefinementProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyApplyContProofs
  FlambdaModelExitsProofs FlambdaModelPrimitiveRunsProofs SimplifyBindingSpec
  SimplifyBindingProofs SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStatesProofs SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics SimplifyStateLawsSpec SimplifyExprStateLawsSpec
  SimplifyHeldLawsSpec SimplifyHeldLawsProofs SimplifyMachineSpec
  SimplifyRunsAsTextSpec SimplifyRunsAsTextProofs
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyValueTextsStatesSpec SimplifyValueTextsStatesProofs
  SimplifyNameKindStatesSpec SimplifyNameKindStatesProofs
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyEquationClaimsPortSpec SimplifyEquationClaimsPortProofs
  SimplifyBindingMachineSpec SimplifyBindingStatesSpec.
Import ListNotations.

Module DAt := SimplifyPort.env.Downwards_acc.
Module DEt := SimplifyPort.env.Downwards_env.
Module BV := SimplifyPort.decl.Bound_var.
Module RH := SimplifyPort.decl.Replay_history.
Module VS := SimplifyPort.decl.Variable_.
Module BP := SimplifyPort.decl.Bound_parameter.
Module LCP := SimplifyPort.decl.Lifted_cont_params.

(* ======================================================================== *)
(* 1. Steps                                                                 *)
(* ======================================================================== *)

(* A computation that never returns. *)
Lemma wp_never {A : Type} (m : M A) (Q : A -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  (forall (a : A) (s' : ocaml_state), Port_monad.run m n s <> Returned a s') ->
  wp m Q any_exn n s.
Proof.
  intro H. unfold wp.
  destruct (Port_monad.run m n s) as [a s' | e s' | ] eqn:E;
    [exact (False_ind _ (H a s' eq_refl)) | exact I | exact I].
Qed.

(* A step with a property of the answer and of the state after, then
   the rest from every such answer and state. *)
Lemma wp_then {A B : Type} (m : M A) (k : A -> M B)
    (Q1 : A -> ocaml_state -> Prop) (Q : B -> ocaml_state -> Prop)
    (n : nat) (s : ocaml_state) :
  wp m Q1 any_exn n s ->
  (forall (a : A) (s1 : ocaml_state), Q1 a s1 -> wp (k a) Q any_exn n s1) ->
  wp (bind m k) Q any_exn n s.
Proof.
  intros Hm Hk. apply wp_bind.
  eapply wp_weaken; [exact Hm | exact Hk | intros e s' He; exact He].
Qed.

(* A value that is returned, then the rest. *)
Lemma wp_ret_then {A B : Type} (a : A) (k : A -> M B)
    (Q : B -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  wp (k a) Q any_exn n s -> wp (bind (ret a) k) Q any_exn n s.
Proof. intro H. exact H. Qed.

(* ======================================================================== *)
(* 2. The calls of the text are in the list of record                       *)
(* ======================================================================== *)

Section The_calls.

  Context (starts : run_start -> Prop).

  Local Abbreviation St := (record_states starts).

  Lemma Lb : stays_laws St.
  Proof.
    exact
      (reached_stays_laws list_of_record (simplify_start starts)
         (simplify_seed starts)).
  Qed.

  Lemma keeps_denv (dacc : DA.t) : call_keeps St dacc (DA.denv dacc).
  Proof.
    keeps_by (mk_call _ _ (fun p => DA.denv p)) dacc
      using (in_list calls_Downwards_acc).
  Qed.

  Lemma keeps_typing_env (denv : DE.t) :
    call_keeps St denv (DE.typing_env denv).
  Proof.
    keeps_by (mk_call _ _ (fun p => DE.typing_env p)) denv
      using (in_list calls_Downwards_env).
  Qed.

  Lemma keeps_kind (ty : T.t) : call_keeps St ty (T.kind ty).
  Proof.
    keeps_by (mk_call _ _ (fun p => T.kind p)) ty
      using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_bv_var (x : BV.t) : call_keeps St x (BV.var x).
  Proof.
    keeps_by (mk_call _ _ (fun p => BV.var p)) x
      using (in_list calls_Bound_var).
  Qed.

  Lemma keeps_debug_uid (x : BV.t) : call_keeps St x (BV.debug_uid x).
  Proof.
    keeps_by (mk_call _ _ (fun p => BV.debug_uid p)) x
      using (in_list calls_Bound_var).
  Qed.

  Lemma keeps_define (v : VS.t) (rh : RH.t) :
    call_keeps St (v, rh) (RH.define_variable v rh).
  Proof.
    keeps_by (mk_call _ _ (fun p => RH.define_variable (F p) (S p))) (v, rh)
      using (in_list calls_Replay_history).
  Qed.

  Lemma keeps_mem (v : VS.t) (set : VS.Set_.t) :
    call_keeps St (v, set) (VS.Set_.mem v set).
  Proof.
    keeps_by (mk_call _ _ (fun p => VS.Set_.mem (F p) (S p))) (v, set)
      using (in_list calls_Variable_).
  Qed.

  Lemma keeps_set_add (v : VS.t) (set : VS.Set_.t) :
    call_keeps St (v, set) (VS.Set_.add v set).
  Proof.
    keeps_by (mk_call _ _ (fun p => VS.Set_.add (F p) (S p))) (v, set)
      using (in_list calls_Variable_).
  Qed.

  Lemma keeps_anything (k : K.t) :
    call_keeps St k (K.With_subkind.anything k).
  Proof.
    keeps_by (mk_call _ _ (fun p => K.With_subkind.anything p)) k
      using (in_list calls_Flambda_kind).
  Qed.

  Lemma keeps_bp_create (v : VS.t) (kind : K.With_subkind.t)
      (uid : SimplifyPort.decl.Flambda_debug_uid.t) :
    call_keeps St (v, kind, uid) (BP.create v kind uid).
  Proof.
    keeps_by (mk_call _ _ (fun p => BP.create (F (F p)) (S (F p)) (S p)))
      (v, kind, uid) using (in_list calls_Bound_parameter).
  Qed.

  Lemma keeps_new_param (vars : LCP.t) (rh : RH.t) (bp : BP.t) :
    call_keeps St (vars, rh, bp) (LCP.new_param vars rh bp).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => LCP.new_param (F (F p)) (S (F p)) (S p)))
      (vars, rh, bp) using (in_list calls_Lifted_cont_params).
  Qed.

  Lemma keeps_create_var (x : BV.t) :
    call_keeps St x (SimplifyPort.decl.Bound_name.create_var x).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Bound_name.create_var p))
      x using (in_list calls_Bound_name).
  Qed.

  Lemma keeps_add_definition (te : T.Typing_env.t)
      (bn : SimplifyPort.decl.Bound_name.t) (k : K.t) :
    call_keeps St (te, bn, k) (T.Typing_env.add_definition te bn k).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => T.Typing_env.add_definition (F (F p)) (S (F p)) (S p)))
      (te, bn, k) using (in_list calls_Flambda2_types).
  Qed.

  Lemma keeps_name_var (v : VS.t) :
    call_keeps St v (SimplifyPort.decl.Name.var v).
  Proof.
    keeps_by (mk_call _ _ (fun p => SimplifyPort.decl.Name.var p)) v
      using (in_list calls_Name).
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
  (* THE FIELDS OF THE TEXT THAT THE WALK TAKES ARE HELD where the
     accumulator is: the two records by the two laws of the texts,
     each field by its projection, which is in the list. *)
  (* [DA.add_variable] itself is a call of the list. *)
  Lemma keeps_da_add_variable (dacc : DA.t) (x : BV.t) (ty : T.t) :
    call_keeps St (dacc, x, ty) (DA.add_variable dacc x ty).
  Proof.
    keeps_by
      (mk_call _ _ (fun p => DA.add_variable (F (F p)) (S (F p)) (S p)))
      (dacc, x, ty) using (in_list calls_Downwards_acc).
  Qed.

  Lemma held_text_fields (Xs : ocaml_state -> expr_readings) (dacc : DA.t)
      (s : ocaml_state) :
    reading_held St (fun s => da_text (Xs s)) ->
    reading_held St (fun s => de_text (Xs s)) -> ok St s ->
    held St s dacc ->
    let t := de_text (Xs s) (DAt.denv (da_text (Xs s) dacc)) in
    held St s (DEt.typing_env t)
    /\ held St s (DEt.replay_history t)
    /\ held St s (DEt.lifted t)
    /\ held St s (DEt.defined_variables_by_scope t)
    /\ held St s (DEt.variables_defined_at_toplevel t).
  Proof.
    intros HHa HHe Hok Hd. cbv zeta.
    pose (c_dat := dcode_of DAt.t).
    pose (c_de := dcode_of DE.t).
    pose (c_det := dcode_of DEt.t).
    pose (c_te := dcode_of T.Typing_env.t).
    pose (c_rh := dcode_of RH.t).
    pose (c_set := dcode_of VS.Set_.t).
    pose (c_scope := dcode_of (list LCP.t)).
    pose proof (HHa s dacc Hok Hd) as Hda.
    cbv beta in Hda.
    assert (Hdenv : held St s (DAt.denv (da_text (Xs s) dacc))).
    { exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_dat c_de DAt.denv _ s
           ltac:(in_tvalues tvalues_env_Downwards_acc) Hok Hda). }
    pose proof (HHe s _ Hok Hdenv) as Hde.
    cbv beta in Hde.
    repeat split.
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_det c_te DEt.typing_env _ s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_det c_rh DEt.replay_history _ s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_det c_set DEt.lifted _ s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_det c_scope
           DEt.defined_variables_by_scope _ s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) c_det c_set
           DEt.variables_defined_at_toplevel _ s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Hde).
  Qed.

  (* THE VARIABLES DEFINED BY SCOPE: the calls of that part of the text
     keep the states, from a state that holds what they take. Nothing
     is read of what they answer. *)
  Lemma scope_block_quiet (t : DEt.t) (x : BV.t) (k : K.t) (rh : RH.t)
      (n : nat) (s : ocaml_state) :
    ok St s -> held St s x -> held St s k -> held St s rh ->
    held St s (DEt.lifted t) ->
    held St s (DEt.defined_variables_by_scope t) ->
    wp
      (let! tmp0 :=
         (let! tmp2 := BV.var x in VS.Set_.mem tmp2 (DEt.lifted t))
       in
       if tmp0
       then ret (DEt.defined_variables_by_scope t)
       else
         match DEt.defined_variables_by_scope t with
         | [] =>
           fatal_errorf0 "Empty stack of defined variables in denv."%string
         | vars :: r =>
           let! kind := K.With_subkind.anything k in
           let! vars' :=
             (let! tmp2 := BV.debug_uid x in
              let! tmp3 := BV.var x in
              let! tmp4 := BP.create tmp3 kind tmp2 in
              LCP.new_param vars rh tmp4)
           in
           ret (vars' :: r)
         end)
      (fun _ s' => ok St s' /\ grows St s s' /\ stays St s s') any_exn n s.
  Proof.
    intros Hok Hx Hk Hrh Hl Hd. pose proof Lb as L.
    walk L (keeps_bv_var x) as v s1.
    walk L (keeps_mem v (DEt.lifted t)) as b s2.
    destruct b; cbv beta iota.
    - apply wp_ret. split; [assumption | split; [grows_chain | stays_chain L]].
    - destruct (DEt.defined_variables_by_scope t) as [ | vars r] eqn:Ed.
      + apply wp_never. intros a s'. unfold fatal_errorf0.
        apply fatal_errorf_args_never_returns.
      + pose (c_lcp := dcode_of LCP.t).
        apply (proj1 (held_cons_at St c_lcp s vars r)) in Hd.
        destruct Hd as [Hvars Hr].
        walk L (keeps_anything k) as kind s3.
        walk L (keeps_debug_uid x) as uid s4.
        walk L (keeps_bv_var x) as v3 s5.
        walk L (keeps_bp_create v3 kind uid) as bp s6.
        walk L (keeps_new_param vars rh bp) as vars' s7.
        apply wp_ret.
        split; [assumption | split; [grows_chain | stays_chain L]].
  Qed.

  (* THE VARIABLES DEFINED AT TOPLEVEL: the same. *)
  Lemma toplevel_block_quiet (t : DEt.t) (x : BV.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s x ->
    held St s (DEt.variables_defined_at_toplevel t) ->
    wp
      (if DEt.at_unit_toplevel t
       then
         let! tmp0 := BV.var x in
         VS.Set_.add tmp0 (DEt.variables_defined_at_toplevel t)
       else ret (DEt.variables_defined_at_toplevel t))
      (fun _ s' => ok St s' /\ grows St s s' /\ stays St s s') any_exn n s.
  Proof.
    intros Hok Hx Hv. pose proof Lb as L.
    destruct (DEt.at_unit_toplevel t).
    - walk L (keeps_bv_var x) as v s1.
      eapply (wp_end St _ _ _ _ n s1
                (keeps_set_add v (DEt.variables_defined_at_toplevel t)));
        [walk_side L | walk_side L | apply wp_true | ].
      intros a s' _ ? ? ? ?.
      split; [assumption | split; [grows_chain | stays_chain L]].
    - apply wp_ret.
      split; [assumption | split; [grows_chain | stays_chain L]].
  Qed.

End The_calls.

(* ======================================================================== *)
(* 3. The claims of text                                                    *)
(* ======================================================================== *)

Theorem texts_give_binding_claims : texts_give_binding_text_claims_statement.
Proof.
  intros X HBT. constructor.
  - exact (text_da_add_variable X HBT).
  - exact (text_de_add_variable X HBT).
Qed.

Theorem port_binding_text_claims_iff : port_binding_text_claims_iff_statement.
Proof.
  intro Xs. unfold port_binding_text_claims. split.
  - intros [H1 H2] s. constructor.
    + intros dacc x ty. apply (proj2 (port_runs_as_text _ _ _ _ _)).
      exact (H1 s dacc x ty).
    + intros denv x ty. apply (proj2 (port_runs_as_text _ _ _ _ _)).
      exact (H2 s denv x ty).
  - intro H. constructor.
    + intros sx dacc x ty. apply (proj1 (port_runs_as_text _ _ _ _ _)).
      exact (bind_text_da_add_variable _ (H sx) dacc x ty).
    + intros sx denv x ty. apply (proj1 (port_runs_as_text _ _ _ _ _)).
      exact (bind_text_de_add_variable _ (H sx) denv x ty).
Qed.

Theorem text_held_laws_give_two : text_held_laws_give_two_statement.
Proof.
  intros St Xs Ws H. split.
  - exact (da_text_held _ _ _ H).
  - exact (de_text_held _ _ _ H).
Qed.

(* The instance of the joined field of the definition is the field in
   the form of the states; and the group of the definitions gives the
   field. *)
Theorem port_definition_joined_iff : port_definition_joined_iff_statement.
Proof.
  intros St Rs Vs kind_of. symmetry.
  exact (port_definition_nest_iff St Rs Vs kind_of _).
Qed.

Theorem definitions_give_joined : definitions_give_joined_statement.
Proof.
  intros St Rs Vs kind_of H. exact (def_joined_ok St Rs Vs kind_of H).
Qed.

(* A reading of a type, and of an environment, AT AN EARLIER STATE,
   CARRIED to a later one by the two laws that the statement takes. *)
Lemma te_type_reads_later (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (t : T.t)
    (m : flambda_type) :
  type_reads (Rs s) t m -> stays St s s' -> held St s t ->
  type_reads (Rs s') t m.
Proof.
  intros H Hst Hv. unfold type_reads.
  rewrite (te_type_follows St Rs F s s' t Hst Hv). exact H.
Qed.

Lemma te_env_reads_later (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (te : T.Typing_env.t)
    (tenv : Typing_env.t) :
  env_reads (Rs s) te tenv -> stays St s s' -> held St s te ->
  env_reads (Rs s') te tenv.
Proof.
  intros H Hst Hv.
  exact (proj2 (te_env_follows St Rs F s s' te tenv Hst Hv) H).
Qed.

Ltac carry_te F L H :=
  first
    [ apply (te_type_reads_later _ _ F _ _ _ _ H)
    | apply (te_env_reads_later _ _ F _ _ _ _ H) ];
  [ stays_chain L | held_solve L ].

(* ======================================================================== *)
(* 4. The theorem                                                           *)
(* ======================================================================== *)

(* THE WALK: the premises of the theorem; of the environment that the
   accumulator returned reads as at the state after, that the variable
   is in scope in terms under it, and that the [Let] starts. *)
Lemma add_variable_walk :
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns_okp (record_states starts)
        (fun s =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
           /\ type_reads (Rs s) ty ty_m
           /\ bound_variable_reads_after (record_states starts) Vs s x x_m)
        (dacc, x, ty)
        (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun _ dacc' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (accumulator_typing_env (Xs s') dacc') tenv'
             /\ in_scope_in_terms tenv' x_m
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE good
    good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv
    Htags Hgk.
  intros n s Hok (Henv & Hty & Hx) Hheld.
  pose proof (Lb starts) as L.
  pose proof (HTs s) as HT.
  pose proof (HVs s) as HVX.
  held_split L.
  destruct
    (held_text_fields starts Xs dacc s HHa HHe Hok ltac:(assumption))
    as (Hte0 & Hrh0 & Hlifted0 & Hscope0 & Htop0).
  remember (Xs s) as X eqn:EX. clear EX HTs HHa HHe.
  change
    (env_reads (Rs s)
       (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) tenv)
    in Henv.
  (* The two functions run as their texts. *)
  eapply wp_weaken;
    [ apply
        (via_text_wp _ _ _
           (fun (t' : DAt.t) (s' : ocaml_state) =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (denv_typing_env X (DAt.denv t')) tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv')
           n s (bind_text_da_add_variable X HT dacc x ty))
    | intros dacc' s' (tenv' & Hreads & Hscope & Hstarts); exists tenv';
      exact
        (conj
           (accumulator_gives_text_env (Rs s') (Xs s') (HVs s') dacc' tenv'
              s'
              (text_env_gives_accumulator (Rs s') X HVX dacc' tenv' Hreads))
           (conj Hscope Hstarts))
    | intros e s' He; exact He ].
  unfold DAt.add_variable.
  eapply wp_then;
    [ | intros denv' s' Hdenv'; unfold DAt.with_denv; apply wp_ret;
        exact Hdenv' ].
  eapply wp_weaken;
    [ apply
        (via_text_wp _ (de_text X) _
           (fun (t' : DEt.t) (s' : ocaml_state) =>
              exists tenv' : Typing_env.t,
                env_reads (Rs s') (DEt.typing_env t') tenv'
                /\ in_scope_in_terms tenv' x_m
                /\ let_starts good good' tenv x_m
                     (FlambdaTypeGrammar.kind ty_m) d tenv')
           n s
           (bind_text_de_add_variable X HT (DAt.denv (da_text X dacc)) x ty))
    | intros denv' s' Hq; exact Hq
    | intros e s' He; exact He ].
  unfold DEt.add_variable, DEt.add_variable0, DEt.define_variable0.
  cbn [or_else].
  (* The kind of the type. *)
  walk L (keeps_kind starts ty)
    with (kind_of_type_ok _ Rs tnm nmr Vs kind_of HNK ty ty_m)
    as k s1 Hk.
  specialize (Hk Hty).
  (* The replay history. *)
  walk L (keeps_bv_var starts x) as v1 s2.
  walk L (keeps_define starts v1 _) as rh s3.
  (* The variables defined by scope. *)
  cbv beta. apply wp_bind_assoc.
  eapply wp_then;
    [apply (scope_block_quiet starts _ x k rh n s3); walk_side L | ].
  intros dvbs s4 (Hok4 & Hg4 & Hst4). cbv beta.
  (* The definition: the one field, its two calls one after another. *)
  walk L (keeps_create_var starts x)
    with (HD (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) x k
            tenv x_m s Hx)
    as the_name s5 Hdef.
  walk L (keeps_add_definition starts _ the_name k) with Hdef
    as te1 s6 Hdef1.
  assert (Henv5 :
            env_reads (Rs s5)
              (DEt.typing_env (de_text X (DAt.denv (da_text X dacc)))) tenv)
    by carry_te F L Henv.
  destruct (Hdef1 Henv5 Hfresh)
    as (tenv1 & Hreads1 & Hok1 & Hterms1 & Hnames1 & Hkept1).
  rewrite Hk in Hok1, Hterms1, Hnames1.
  destruct (Hkept1 Hfits) as (Hfits1 & Htyfits1 & _ & _).
  (* The variables defined at toplevel. *)
  cbv beta. apply wp_bind_assoc.
  eapply wp_then;
    [apply (toplevel_block_quiet starts _ x n s6); walk_side L | ].
  intros vdat s7 (Hok7 & Hg7 & Hst7). cbv beta.
  apply wp_ret_then. cbv beta.
  (* The name of the variable, and the equation. *)
  walk L (keeps_bv_var starts x) with (proj1 Hx) as v s8 Hv.
  walk L (keeps_name_var starts v)
    with (variable_name_ok _ Rs tnm nmr Vs kind_of HNK v) as nm s9 Hnm.
  rewrite Hv in Hnm.
  walk L (keeps_add_equation starts te1 nm ty)
    with (equation_ok _ Rs tnm nmr HE te1 nm ty tenv1 (Name_var x_m) ty_m)
    as te2 s10 Heq.
  apply wp_ret.
  assert (Hreads9 : env_reads (Rs s9) te1 tenv1) by carry_te F L Hreads1.
  assert (Hty9 : type_reads (Rs s9) ty ty_m) by carry_te F L Hty.
  destruct
    (Heq
       (conj Hreads9
          (conj Hnm (conj Hty9 (conj Hfits1 (Htyfits1 ty_m Htyfits))))))
    as (tenv2 & Hreads2 & Hok2 & Hterms2).
  exists tenv2. split; [exact Hreads2 | ].
  split.
  { (* The variable may occur in terms: the two steps keep which
       simples may, and the definition is at the normal name mode. *)
    unfold in_scope_in_terms.
    pose proof (Hterms2 (Var x_m)) as Hin2.
    pose proof (Hterms1 (Var x_m)) as Hin1.
    cbn [Typing_env.mem_simple] in Hin2, Hin1. rewrite Hin2, Hin1.
    apply
      (proj2
         (add_variable_definition_in_scope tenv x_m
            (FlambdaTypeGrammar.kind ty_m) x_m Hwf)).
    left. reflexivity. }
  (* The start, by the model's rule. *)
  apply (let_starts_extended good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
           (FlambdaTypeGrammar.kind ty_m) d tenv2 Hwf).
  - intros sm. rewrite (Hterms2 sm). exact (Hterms1 sm).
  - intros statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun Hkind.
    destruct (proj1 (starts_parts good tenv statics vars valuation) Hstart)
      as (_ & Hsat & Hagrees & Hgood).
    destruct (Hgv tenv statics valuation Hgood) as (Hvalid & Htagsenv).
    destruct (Hok1 statics valuation v' Hsat Hkind) as (Hsat1 & Htags1).
    pose proof
      (Hruns statics hp hp' rd rd' vars v'
         (starts_satisfies good tenv statics vars valuation Hstart) Hrun)
      as Hhas.
    pose proof
      (proj1
         (type_satisfied_in_valuation tenv statics vars valuation x_m v' v'
            ty_m Hfresh Hfv Hagrees)
         Hhas)
      as Hhas'.
    assert (Hvalue :
              value_of_name ((x_m, v') :: valuation) (Name_var x_m) = Some v').
    { unfold value_of_name. cbn. rewrite Pos.eqb_refl. reflexivity. }
    destruct
      (Hok2 statics ((x_m, v') :: valuation) v' Hvalid Hsat1
         (Htags1 Htagsenv)
         (Htags statics hp hp' rd rd' vars valuation v' Hstart Hrange Hrun)
         Hvalue
         Hhas')
      as (valuation' & Hext & Hsat2 & Htags2).
    assert (Hext' :
              extended_from
                (variable_defined tenv x_m (FlambdaTypeGrammar.kind ty_m))
                ((x_m, v') :: valuation) valuation').
    { intros y Hy. apply Hext. rewrite (Hnames1 (Name_var y)). exact Hy. }
    exists valuation'.
    exact
      (conj Hext'
         (conj Hsat2
            (Hgk tenv2 statics hp hp' rd rd' vars valuation valuation' v'
               Hstart Hrange Hrun Hkind Hext' Hsat2 Htags2))).
Qed.

(* THE READING OF THE TEXT'S ENVIRONMENT, CARRIED TO A LATER STATE. *)
Theorem text_env_carried : text_env_carried_statement.
Proof.
  intros starts Rs Xs F HHa HHe HVs dacc tenv s s1 Hok Hheld Hst Hreads.
  destruct (held_text_fields starts Xs dacc s HHa HHe Hok Hheld)
    as (Hte & _).
  cbv zeta in Hte.
  (* The text read at the earlier state: its typing environment is held
     there, and reads at the later state as it read. *)
  assert
    (Hlater : env_reads (Rs s1) (accumulator_typing_env (Xs s) dacc) tenv)
    by exact (te_env_reads_later _ Rs F s s1 _ tenv Hreads Hst Hte).
  (* The text read at the later state: the two claims of text of a
     value, at the two readings of expressions. *)
  exact
    (accumulator_gives_text_env (Rs s1) (Xs s1) (HVs s1) dacc tenv s1
       (text_env_gives_accumulator (Rs s1) (Xs s) (HVs s) dacc tenv Hlater)).
Qed.

(* THE THEOREM: the walk, and the reading carried from the state after,
   which has [ok] and holds the accumulator returned. *)
Theorem add_variable_starts_carried : add_variable_starts_carried_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE good
    good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv
    Htags Hgk n s Hok Hstart Hheld.
  apply
    (wp_end (record_states starts) (dacc, x, ty) _ _ _ n s
       (keeps_da_add_variable starts dacc x ty) Hok Hheld
       (add_variable_walk starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs
          HTs HNK HD HE good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits
          Htyfits Hfv Hruns Hgv Htags Hgk n s Hok Hstart Hheld)).
  intros dacc' s' (tenv' & Hreads & Hscope & Hstarts) Hok' Hheld' _ _.
  exists tenv'. split; [exact Hreads | ]. split; [exact Hscope | ].
  split; [ | exact Hstarts].
  intros s1 Hst1.
  exact
    (text_env_carried starts Rs Xs F HHa HHe HVs dacc' tenv' s' s1 Hok'
       Hheld' Hst1 Hreads).
Qed.

(* THE STATEMENT THAT CONCLUDES LESS: a corollary. *)
Theorem add_variable_starts_states : add_variable_starts_states_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of F HHa HHe HVs HTs HNK HD HE good
    good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv
    Htags Hgk n s Hok Hstart Hheld.
  eapply wp_weaken;
    [ exact
        (add_variable_starts_carried starts Rs Xs Dn tnm nmr Vs kind_of F HHa
           HHe HVs HTs HNK HD HE good good' dacc x ty tenv x_m ty_m d Hwf
           Hfresh Hfits Htyfits Hfv Hruns Hgv Htags Hgk n s Hok Hstart Hheld)
    | intros dacc' s' (tenv' & Hreads & _ & _ & Hstarts); exists tenv';
      exact (conj Hreads Hstarts)
    | intros e s' He; exact He ].
Qed.

(* ======================================================================== *)
(* 5. The statement with the whole premise over a machine                   *)
(* ======================================================================== *)

Theorem binding_machine_statement_iff : binding_machine_statement_iff_statement.
Proof.
  split.
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of HL HHa HHe HVs HTs HNK HD HE
      good good' dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns
      Hgv Htags Hgk n s Hok (Henv & Hty & Hx) Hheld.
    apply
      (H starts Rs Xs Dn tnm nmr Vs kind_of good good' dacc x ty tenv x_m
         ty_m d n s).
    unfold port_binding_premise, gbinding_premise.
    split; [exact (proj1 (type_env_follow_iff _ Rs) HL) | ].
    split; [exact HHa | ].
    split; [exact HHe | ].
    split; [exact (proj2 (port_value_text_claims_iff Xs) HVs) | ].
    split; [exact (proj2 (port_binding_text_claims_iff Xs) HTs) | ].
    split.
    { exact
        (proj2 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK). }
    split; [exact (proj2 (port_definition_joined_iff _ Rs Vs kind_of) HD) | ].
    split; [exact (proj2 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) | ].
    split.
    { repeat (split; [assumption | ]). assumption. }
    split; [exact Hok | ].
    split; [exact Hheld | ].
    split; [exact Henv | ].
    split; [exact Hty | ].
    exact (proj2 (var_reads_after_iff _ Vs s x x_m) Hx).
  - intros H starts Rs Xs Dn tnm nmr Vs kind_of good good' dacc x ty tenv
      x_m ty_m d n s Hprem.
    unfold port_binding_premise, gbinding_premise in Hprem.
    destruct Hprem
      as (HL & HHa & HHe & HVs & HTs & HNK & HD & HE & Hm & Hok & Hheld
          & Henv & Hty & Hx).
    destruct Hm
      as (Hwf & Hfresh & Hfits & Htyfits & Hfv & Hruns & Hgv & Htags & Hgk).
    exact
      (H starts Rs Xs Dn tnm nmr Vs kind_of
         (proj2 (type_env_follow_iff _ Rs) HL) HHa HHe
         (proj1 (port_value_text_claims_iff Xs) HVs)
         (proj1 (port_binding_text_claims_iff Xs) HTs)
         (proj1 (port_name_kind_claims_iff _ Rs Dn tnm nmr Vs kind_of) HNK)
         (proj1 (port_definition_joined_iff _ Rs Vs kind_of) HD)
         (proj1 (port_equation_claims_iff _ Rs Dn tnm nmr) HE) good good'
         dacc x ty tenv x_m ty_m d Hwf Hfresh Hfits Htyfits Hfv Hruns Hgv
         Htags Hgk n s Hok
         (conj Henv
            (conj Hty
               (proj1 (var_reads_after_iff _ Vs s x x_m) Hx)))
         Hheld).
Qed.

(* ======================================================================== *)
(* 6. The statement of a caller that has the wider premises                 *)
(* ======================================================================== *)

Theorem state_laws_give_type_env : state_laws_give_type_env_statement.
Proof.
  intros St Rs tc cr N tn nr alias_of HL.
  exact (readings_follow_type_env St Rs (follows _ _ _ _ _ _ _ HL)).
Qed.

Theorem add_variable_starts_fifteen : add_variable_starts_fifteen_statement.
Proof.
  intros starts Rs Xs Dn tnm nmr Vs kind_of tc cr N tn nr HL HHa HHe HVs HTs
    HNK HD HE.
  exact
    (add_variable_starts_states starts Rs Xs Dn tnm nmr Vs kind_of
       (state_laws_give_type_env _ Rs tc cr N tn nr _ HL) HHa HHe HVs HTs HNK
       (definitions_give_joined _ Rs Vs kind_of HD) HE).
Qed.
