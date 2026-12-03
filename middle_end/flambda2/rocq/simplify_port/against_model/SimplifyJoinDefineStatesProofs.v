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

(* CR mshinwell: the lemmas [history_block] (from line 519 at 9e0849ea41),
   [scope_block] (from line 544, with the assertion of its proof) and
   [toplevel_block] (from line 625) write out the blocks of the replay
   history, of the scope and of the toplevel of [define_variable0] of
   env/Downwards_env.v, lines 439 to 483 (env/downwards_env.ml, lines 197
   to 217 and 222 to 225). That text is env/Downwards_env.v of the Rocq
   text, which follows middle_end/flambda2/simplify/env/downwards_env.ml
   (Git blob fe73117d4c5332850e055ad644d58f98927424f7), a file under the
   compiler's licence. The words of its head that this file follows no file
   of the compiler, or writes out no function of it, are of the file as a
   whole, and not of these parts. It is written for these proofs, and is
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more credits
   owed? *)



(* THE THREE STATEMENTS OF SECTIONS
   3 AND 4 OF SimplifyJoinDefineStatesSpec.v, PROVED: the statement of
   the definition of the parameters at the machine of the text with
   its whole premise as one premise ([define_params_machine]); the
   same in the form that the environment of a use asks
   ([define_params_gives]); and that the two claims of text asked at
   every state give the two guarded ones ([define_text_gives]).
   Nothing here needs review but that each theorem has the statement
   of its name. NOTHING IS ASSUMED IN THIS FILE: the readings, the
   laws, the groups of claims and the premises of a statement are
   premises of its theorem.

   THE WALK OF [define_params_machine].
   - The declared call returns as its text (the first guarded claim
     of text): what holds of every return of the text, from the
     state of the call, holds of the reading of every return of the
     call.
   - The text is the list of the parameters and then the fold of the
     text over it ([define_text_is_fold]); the fold returns as the
     fold from the first element (the second guarded claim of text),
     from a state that holds the record of the text and the list.
   - THE FOLD, by induction on the list ([fold_walk]): each step is
     the function of the text ([define_step]), WALKED CALL BY CALL
     ([define_step_walk], [define_variable0_walk]). NOTHING IS ASSUMED
     OF A STEP: that it keeps the states is shown, from its calls.
   - EACH DECLARED CALL OF THE WALK IS SHOWN IN THE LIST OF RECORD, so
     it keeps the states of record: fifteen lemmas [keeps_...], each
     by the tactic over the list of the declared calls (and one more,
     of the declared [DE.define_parameters] itself, for the third
     theorem only). Nothing is assumed of a call beside the claims
     of the groups.
   - WHAT IS HELD. The record of the text of the environment, by the
     law that it is held where the environment is; five of its
     fields by the projections of the list ([fields_held]): the
     typing environment, the replay history, the lifted variables,
     the variables defined by scope and the variables defined at
     toplevel. After a definition each of the five is an answer of a
     call of the walk or the field that was held. The normal name
     mode is a declared constant of the list.
   - WHAT IS USED OF THE GROUPS: of the group of a definition
     (SimplifyDefinitionsMachineSpec.v), BOTH fields (the bound
     variable is made by the walk,
     so its reading from the states after its making is the first
     field; the definition is the second, with its one reading); of
     the group of the parameters, three of five (the list, the kind
     with a subkind of a parameter, the kind of a kind with a
     subkind); of the variable of a parameter, its one field; the
     two guarded claims of text; of the law of the readings, that
     the readings of an environment held follow the states; the law
     that the record of the text of an environment held is held; that
     the view of the variables follows the states; that the reading
     of a variable is the reading through the view.

   THE ORDER. 1. Steps. 2. The calls of the text are in the list of
   record; the three blocks of the definition of a variable that the
   statement does not read. 3. The walk of the definition of a
   variable and of the function of the text. 4. The fold. 5. The
   statements.

   This file follows no file of the compiler. *)

(* THE FIRST PART OF THIS FILE, FROM HERE TO THE LINE OF EQUALS SIGNS
   AFTER THE PROOF OF [port_define_groups_parts], WAS WRITTEN AS A FILE
   OF ITS OWN: it has its head comment, the files that it requires, and
   its text. Where its head comment says "this file", it speaks of this
   part. *)

(* FOUR SMALL STATEMENTS OF THE
   UNIT OF THE DEFINITION OF THE PARAMETERS, PROVED. Nothing here
   needs review but that each theorem has the statement of its name.
   NOTHING IS ASSUMED IN THIS FILE, and nothing here is of the
   compiler.
   - [define_text_is_fold]: the text of [DE.define_parameters] is the
     list of the parameters and then the fold of the text over it
     ([define_fold]: the declared fold of [define_step]). By
     computation: [define_step] is the function that the text gives
     the fold.
   - [port_returns_as_text_iff]: the form of a return as text over a
     machine, at the machine of the text, is the form over the
     monad.
   - [port_define_text_claims_iff]: so the instance of the two
     claims of text is the group in the form of the states.
   - [port_define_groups_parts]: the laws and the claims at the
     machine of the text are the eight parts by their names. By
     unfolding: nothing is added and nothing is left out.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Downwards_env List.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyStateLawsMachineSpec SimplifyJoinParametersPortSpec
  SimplifyDefinitionsStatesSpec SimplifyJoinUseEnvTextsProofs
  SimplifyReturnsAsTextSpec SimplifyJoinDefineMachineSpec
  SimplifyJoinDefineStatesSpec.
Import ListNotations.

Module DEd := SimplifyPort.decl.Downwards_env.
Module DEt := SimplifyPort.env.Downwards_env.
Module BP := SimplifyPort.decl.Bound_parameter.
Module BPs := SimplifyPort.decl.Bound_parameters.

Theorem define_text_is_fold : define_text_is_fold_statement.
Proof. intros extra t params. reflexivity. Qed.

Lemma port_returns_as_text_iff : port_returns_as_text_iff_statement.
Proof.
  intros St cx A C x m read text. split.
  - intros H n s a s' Hok Hheld Hr.
    apply port_run_of_returned.
    exact (H n s a s' Hok Hheld (port_run_returned _ _ _ _ _ Hr)).
  - intros H n s a s' Hok Hheld Hr.
    apply port_run_returned.
    exact (H n s a s' Hok Hheld (port_run_of_returned _ _ _ _ _ Hr)).
Qed.

Theorem port_define_text_claims_iff : port_define_text_claims_iff_statement.
Proof.
  intros St Xs. split.
  - intros [H1 H2]. constructor.
    + intros extra denv params.
      exact (proj2
               (port_returns_as_text_iff St (dcode_of (DEd.t * BPs.t)) _ _
                  (denv, params) _ _ _)
               (H1 extra denv params)).
    + intros extra t l.
      exact (proj2
               (port_returns_as_text_iff St (dcode_of (DEt.t * list BP.t)) _
                  _ (t, l) _ _ _)
               (H2 extra t l)).
  - intros [H1 H2]. constructor.
    + intros extra denv params.
      exact (proj1
               (port_returns_as_text_iff St (dcode_of (DEd.t * BPs.t)) _ _
                  (denv, params) _ _ _)
               (H1 extra denv params)).
    + intros extra t l.
      exact (proj1
               (port_returns_as_text_iff St (dcode_of (DEt.t * list BP.t)) _
                  _ (t, l) _ _ _)
               (H2 extra t l)).
Qed.

Theorem port_define_groups_parts : port_define_groups_parts_statement.
Proof.
  intros St Rs X Xs J Dv Dn tv vr tnm nmr Vs.
  split; intro H; exact H.
Qed.

(* ====================================================================== *)
(* THE PART FROM HERE TO THE END IS THIS FILE AS IT WAS BEFORE THE PART
   ABOVE WAS PUT IN IT. *)

From Stdlib Require Import ZArith Bool List String.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_parameter Bound_parameters
  Bound_var Downwards_env Flambda2_types Flambda_debug_uid Flambda_kind
  Lifted_cont_params List Name_mode Replay_history Variable_.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs SimplifyTactics SimplifyContractsSpec
  SimplifyExprContractsSpec SimplifyJoinDefineProofs SimplifyMachineSpec
  SimplifyMachineProofs SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyStatesProofs SimplifyReachedSpec
  SimplifyReachedProofs SimplifyDeclCallsSpec SimplifyTextValuesSpec
  SimplifyTextCallsSpec SimplifyListTactics SimplifyHeldLawsSpec
  SimplifyHeldLawsProofs SimplifyStateLawsMachineSpec
  SimplifyStateLawsMachineProofs SimplifyExprStateLawsSpec
  SimplifyMachineReadingsSpec SimplifyDefinitionsMachineSpec
  SimplifyDefinitionsStatesSpec SimplifyDefinitionsStatesProofs
  SimplifyJoinParametersMachineSpec SimplifyJoinParametersPortSpec
  SimplifyJoinParametersPortProofs SimplifyJoinEquationsPremiseSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvTextsSpec
  SimplifyJoinUseEnvTextsProofs SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec SimplifyJoinDefineStatesSpec.
Import ListNotations.

Module BV := SimplifyPort.decl.Bound_var.
Module BN := SimplifyPort.decl.Bound_name.
Module RH := SimplifyPort.decl.Replay_history.
Module VS := SimplifyPort.decl.Variable_.
Module LCP := SimplifyPort.decl.Lifted_cont_params.
Module NMd := SimplifyPort.decl.Name_mode.
Module Uid := SimplifyPort.decl.Flambda_debug_uid.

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

(* A call that returns as its text: what holds of every return of the
   text, from the state of the call, holds of the reading of every
   return of the call. *)
Lemma wp_of_text (St : states) (cy : dcode) {A C : Type} (y : dEl cy)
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

(* A claim in the form over a machine, at the machine of the text, in
   the form over the monad. *)
Lemma of_port (St : states) (cx : dcode) {A : Type} (x : dEl cx) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) :
  gif_returns_ok St x m Q -> if_returns_ok St x m Q.
Proof.
  exact
    (proj2 (port_if_returns_ok_iff St cx A x m Q Q (fun _ _ _ => iff_refl _))).
Qed.

(* A list read through a view reads the same at a later state. *)
Lemma ids_read_later (St : states) {Id D Mo B : Type} (t : table_view Id D)
    (rd : D -> Mo -> Prop) (id_of : B -> Id) (s s' : ocaml_state)
    (l : list B) (xs : list Mo) :
  view_follows St t -> stays St s s' ->
  Forall2 (fun p x => reads_at t rd s (id_of p) x) l xs ->
  Forall2 (fun p x => reads_at t rd s' (id_of p) x) l xs.
Proof.
  intros FV Hst H. induction H as [ | p x l xs Hp _ IH]; constructor.
  - exact (reads_at_stays St Id D Mo t rd s s' (id_of p) x FV Hst Hp).
  - exact IH.
Qed.

(* The reading of an environment held, at a later state. *)
Lemma env_later (St : states) (Rs : ocaml_state -> readings)
    (F : type_env_follow St Rs) (s s' : ocaml_state) (te : T.Typing_env.t)
    (tenv : Typing_env.t) :
  env_reads (Rs s) te tenv -> stays St s s' -> held St s te ->
  env_reads (Rs s') te tenv.
Proof.
  intros H Hst Hv.
  exact (proj2 (te_env_follows St Rs F s s' te tenv Hst Hv) H).
Qed.

(* The reading of a bound variable from the states after a state is
   its reading from the states after a later one. *)
Lemma bound_variable_reads_later (St : states) (L : stays_laws St)
    (Vs : ocaml_state -> VS.t -> variable) (s0 s1 : ocaml_state) (x : BV.t)
    (x_m : variable) :
  stays St s0 s1 -> bound_variable_reads_after St Vs s0 x x_m ->
  bound_variable_reads_after St Vs s1 x x_m.
Proof.
  intros Hst [H1 H2]. split.
  - intros n s Hok Hs Hheld.
    exact (H1 n s Hok (stays_trans St L s0 s1 s Hst Hs) Hheld).
  - intros n s Hok Hs Hheld.
    exact (H2 n s Hok (stays_trans St L s0 s1 s Hst Hs) Hheld).
Qed.

(* The fold from the first element, of the empty list and of a list
   with a first element. *)
Lemma define_fold_text_nil (extra : bool) (t : DEt.t) :
  define_fold_text extra t [] = ret t.
Proof. reflexivity. Qed.

Lemma define_fold_text_cons (extra : bool) (t : DEt.t) (p : BP.t)
    (rest : list BP.t) :
  define_fold_text extra t (p :: rest)
  = bind (define_step extra t p)
      (fun t' => define_fold_text extra t' rest).
Proof. reflexivity. Qed.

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

  Lemma keeps_to_list (params' : BPs.t) :
    call_keeps St params' (BPs.to_list params').
  Proof.
    keeps_by (mk_call _ _ (fun p => BPs.to_list p)) params'
      using (in_list calls_Bound_parameters).
  Qed.

  Lemma keeps_var_and_uid (p : BP.t) : call_keeps St p (BP.var_and_uid p).
  Proof.
    keeps_by (mk_call _ _ (fun p => BP.var_and_uid p)) p
      using (in_list calls_Bound_parameter).
  Qed.

  Lemma keeps_bp_kind (p : BP.t) : call_keeps St p (BP.kind p).
  Proof.
    keeps_by (mk_call _ _ (fun p => BP.kind p)) p
      using (in_list calls_Bound_parameter).
  Qed.

  Lemma keeps_ws_kind (ks : K.With_subkind.t) :
    call_keeps St ks (K.With_subkind.kind ks).
  Proof.
    keeps_by (mk_call _ _ (fun p => K.With_subkind.kind p)) ks
      using (in_list calls_Flambda_kind).
  Qed.

  Lemma keeps_bv_create (v : VS.t) (uid : Uid.t) (mode : NMd.t) :
    call_keeps St (v, uid, mode) (BV.create v uid mode).
  Proof.
    keeps_by (mk_call _ _ (fun p => BV.create (F (F p)) (S (F p)) (S p)))
      (v, uid, mode) using (in_list calls_Bound_var).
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

  Lemma keeps_bp_create (v : VS.t) (kind : K.With_subkind.t) (uid : Uid.t) :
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

  Lemma keeps_create_var (x : BV.t) : call_keeps St x (BN.create_var x).
  Proof.
    keeps_by (mk_call _ _ (fun p => BN.create_var p)) x
      using (in_list calls_Bound_name).
  Qed.

  Lemma keeps_add_definition (te : T.Typing_env.t) (bn : BN.t) (k : K.t) :
    call_keeps St (te, bn, k) (T.Typing_env.add_definition te bn k).
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => T.Typing_env.add_definition (F (F p)) (S (F p)) (S p)))
      (te, bn, k) using (in_list calls_Flambda2_types).
  Qed.

  (* The declared call itself is a call of the list. Used only where
     the claim of text asked at every state gives the guarded one. *)
  Lemma keeps_define_params (extra : bool) (denv : DEd.t) (params' : BPs.t) :
    call_keeps St (extra, denv, params')
      (DEd.define_parameters extra denv params').
  Proof.
    keeps_by
      (mk_call _ _
         (fun p => DEd.define_parameters (F (F p)) (S (F p)) (S p)))
      (extra, denv, params') using (in_list calls_Downwards_env).
  Qed.

  (* The normal name mode, a declared constant, is held. *)
  Lemma held_normal (s : ocaml_state) : ok St s -> held St s NMd.normal.
  Proof.
    intro Hok.
    exact
      (held_of_constant list_of_record (simplify_start starts)
         (simplify_seed starts) (dcode_of NMd.t) NMd.normal s
         ltac:(in_values values_Name_mode) Hok).
  Qed.

  (* THE FIVE FIELDS of the text of an environment that the walk takes. *)
  Definition fields_held (s : ocaml_state) (t : DEt.t) : Prop :=
    held St s (DEt.typing_env t)
    /\ held St s (DEt.replay_history t)
    /\ held St s (DEt.lifted t)
    /\ held St s (DEt.defined_variables_by_scope t)
    /\ held St s (DEt.variables_defined_at_toplevel t).

  (* They are held where the text is: each by its projection, which is
     in the list. *)
  Lemma held_text_fields (s : ocaml_state) (t : DEt.t) :
    ok St s -> held St s t -> fields_held s t.
  Proof.
    intros Hok Ht. repeat split.
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of DEt.t) (dcode_of T.Typing_env.t)
           DEt.typing_env t s ltac:(in_tvalues tvalues_env_Downwards_env)
           Hok Ht).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of DEt.t) (dcode_of RH.t)
           DEt.replay_history t s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Ht).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of DEt.t) (dcode_of VS.Set_.t)
           DEt.lifted t s ltac:(in_tvalues tvalues_env_Downwards_env) Hok
           Ht).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of DEt.t) (dcode_of (list LCP.t))
           DEt.defined_variables_by_scope t s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Ht).
    - exact
        (held_of_ret_call list_of_record (simplify_start starts)
           (simplify_seed starts) (dcode_of DEt.t) (dcode_of VS.Set_.t)
           DEt.variables_defined_at_toplevel t s
           ltac:(in_tvalues tvalues_env_Downwards_env) Hok Ht).
  Qed.

  (* What a block of the text leaves: the state after has [ok], comes
     after the state before, and holds the answer. *)
  Definition kept_with (ca : dcode) (s : ocaml_state) (a : dEl ca)
      (s' : ocaml_state) : Prop :=
    ok St s' /\ grows St s s' /\ stays St s s' /\ held St s' a.

  (* THE REPLAY HISTORY: nothing is read of what the calls answer. *)
  Lemma history_block (extra : bool) (t : DEt.t) (x : BV.t) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s x -> held St s (DEt.replay_history t) ->
    wp
      (if extra
       then ret (DEt.replay_history t)
       else
         let! tmp1 := BV.var x in
         RH.define_variable tmp1 (DEt.replay_history t))
      (kept_with (dcode_of RH.t) s) any_exn n s.
  Proof.
    intros Hok Hx Hrh. pose proof Lb as L. destruct extra.
    - apply wp_ret.
      split; [assumption | split; [grows_chain | split; [ | assumption]]].
      stays_chain L.
    - walk L (keeps_bv_var x) as v s1.
      eapply (wp_end St _ _ _ _ n s1
                (keeps_define v (DEt.replay_history t)));
        [walk_side L | walk_side L | apply wp_true | ].
      intros rh s' _ ? ? ? ?.
      split; [assumption | split; [grows_chain | split; [ | assumption]]].
      stays_chain L.
  Qed.

  (* THE VARIABLES DEFINED BY SCOPE: the same. *)
  Lemma scope_block (extra : bool) (t : DEt.t) (x : BV.t) (k : K.t)
      (rh : RH.t) (n : nat) (s : ocaml_state) :
    ok St s -> held St s x -> held St s k -> held St s rh ->
    held St s (DEt.lifted t) ->
    held St s (DEt.defined_variables_by_scope t) ->
    wp
      (let! tmp1 :=
         or_else extra
           (let! tmp2 := BV.var x in VS.Set_.mem tmp2 (DEt.lifted t))
       in
       if tmp1
       then ret (DEt.defined_variables_by_scope t)
       else
         match DEt.defined_variables_by_scope t with
         | [] =>
           fatal_errorf0 "Empty stack of defined variables in denv."%string
         | vars :: r =>
           let* kind := K.With_subkind.anything k in
           let* vars' :=
             let! tmp1 := BV.debug_uid x in
             let! tmp2 := BV.var x in
             let! tmp3 := BP.create tmp2 kind tmp1 in
             LCP.new_param vars rh tmp3
           in
           ret (vars' :: r)
         end)
      (kept_with (dcode_of (list LCP.t)) s) any_exn n s.
  Proof.
    intros Hok Hx Hk Hrh Hl Hd. pose proof Lb as L.
    assert
      (Hrest :
         forall (b : bool) (s2 : ocaml_state),
           ok St s2 -> grows St s s2 -> stays St s s2 ->
           wp
             (if b
              then ret (DEt.defined_variables_by_scope t)
              else
                match DEt.defined_variables_by_scope t with
                | [] =>
                  fatal_errorf0
                    "Empty stack of defined variables in denv."%string
                | vars :: r =>
                  let* kind := K.With_subkind.anything k in
                  let* vars' :=
                    let! tmp1 := BV.debug_uid x in
                    let! tmp2 := BV.var x in
                    let! tmp3 := BP.create tmp2 kind tmp1 in
                    LCP.new_param vars rh tmp3
                  in
                  ret (vars' :: r)
                end)
             (kept_with (dcode_of (list LCP.t)) s) any_exn n s2).
    { intros b s2 Hok2 Hg2 Hs2. destruct b.
      - apply wp_ret.
        split; [assumption | split; [assumption | split; [assumption | ]]].
        held_solve L.
      - revert Hd.
        destruct (DEt.defined_variables_by_scope t) as [ | vars r];
          intro Hd.
        + apply wp_never. intros a s'. unfold fatal_errorf0.
          apply fatal_errorf_args_never_returns.
        + destruct Hd as [Hvars0 Hr0].
          assert (Hvars : held St s vars) by exact Hvars0.
          assert (Hr : held St s r) by exact Hr0.
          walk L (keeps_anything k) as kind s3.
          walk L (keeps_debug_uid x) as uid s4.
          walk L (keeps_bv_var x) as v3 s5.
          walk L (keeps_bp_create v3 kind uid) as bp s6.
          walk L (keeps_new_param vars rh bp) as vars' s7.
          apply wp_ret.
          split; [assumption | split; [grows_chain | split]].
          * stays_chain L.
          * held_solve L. }
    destruct extra; cbv beta iota delta [or_else].
    - exact (Hrest true s Hok (grows_refl St s) (stays_refl St L s)).
    - walk L (keeps_bv_var x) as v s1.
      walk L (keeps_mem v (DEt.lifted t)) as b s2.
      apply Hrest; [assumption | grows_chain | stays_chain L].
  Qed.

  (* THE VARIABLES DEFINED AT TOPLEVEL: the same. *)
  Lemma toplevel_block (t : DEt.t) (x : BV.t) (n : nat) (s : ocaml_state) :
    ok St s -> held St s x ->
    held St s (DEt.variables_defined_at_toplevel t) ->
    wp
      (if DEt.at_unit_toplevel t
       then
         let! tmp1 := BV.var x in
         VS.Set_.add tmp1 (DEt.variables_defined_at_toplevel t)
       else ret (DEt.variables_defined_at_toplevel t))
      (kept_with (dcode_of VS.Set_.t) s) any_exn n s.
  Proof.
    intros Hok Hx Hv. pose proof Lb as L.
    destruct (DEt.at_unit_toplevel t).
    - walk L (keeps_bv_var x) as v s1.
      eapply (wp_end St _ _ _ _ n s1
                (keeps_set_add v (DEt.variables_defined_at_toplevel t)));
        [walk_side L | walk_side L | apply wp_true | ].
      intros a s' _ ? ? ? ?.
      split; [assumption | split; [grows_chain | split; [ | assumption]]].
      stays_chain L.
    - apply wp_ret.
      split; [assumption | split; [grows_chain | split; [ | assumption]]].
      stays_chain L.
  Qed.

  (* The five fields held at a state are held at a later one. *)
  Lemma fields_later (s s' : ocaml_state) (t : DEt.t) :
    fields_held s t -> grows St s s' -> fields_held s' t.
  Proof.
    intros (Ha & Hb & Hc & Hd & He) Hg.
    split; [exact (held_later St s s' _ Ha Hg) | ].
    split; [exact (held_later St s s' _ Hb Hg) | ].
    split; [exact (held_later St s s' _ Hc Hg) | ].
    split; [exact (held_later St s s' _ Hd Hg) | ].
    exact (held_later St s s' _ He Hg).
  Qed.

End The_calls.

(* ======================================================================== *)
(* 3. One definition                                                        *)
(* ======================================================================== *)

Section The_walk.

  Context (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> VS.t -> variable).

  Local Abbreviation St := (record_states starts).

  Context (TF : type_env_follow St Rs)
    (HD : definitions_claims St Rs Vs kind_of).

  (* THE DEFINITION OF A VARIABLE, walked: from a state that holds the
     bound variable, the kind and the five fields of the text, where
     the bound variable reads from the states after that state and
     the typing environment of the text reads as [tenv], which has not
     the variable and fits. *)
  Lemma define_variable0_walk (extra : bool) (t : DEt.t) (x : BV.t)
      (k : K.t) (tenv : Typing_env.t) (x_m : variable) (n : nat)
      (s : ocaml_state) :
    ok St s -> held St s x -> held St s k -> fields_held starts s t ->
    bound_variable_reads_after St Vs s x x_m ->
    env_reads (Rs s) (DEt.typing_env t) tenv ->
    Typing_env.mem None tenv (Name_var x_m) = false ->
    typing_env_fits tenv ->
    wp (DEt.define_variable0 extra t x k)
      (fun t' s' =>
         ok St s' /\ grows St s s' /\ stays St s s'
         /\ fields_held starts s' t'
         /\ exists tenv' : Typing_env.t,
              env_reads (Rs s') (DEt.typing_env t') tenv'
              /\ one_defined tenv x_m (kind_of k) tenv')
      any_exn n s.
  Proof.
    intros Hok Hx Hk (Hte & Hrh & Hl & Hd & Hv) Hbv Henv Hmem Hfits.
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
    walk L (keeps_create_var starts x)
      with (Djoined (DEt.typing_env t) x k tenv x_m s Hbv n s2 Hok2 Hst2 Hx2)
      as the_name s3 Hdef.
    assert (Hok3 : ok St s3) by assumption.
    assert
      (Hin3 : held St s3 (DEt.typing_env t, the_name, k)) by held_solve L.
    walk L (keeps_add_definition starts (DEt.typing_env t) the_name k)
      with (Hdef n s3 Hok3 (stays_refl St L s3) Hin3) as te' s4 Hte'.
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
    - exists tenv'. split; [ | exact Hone].
      change (env_reads (Rs s5) te' tenv').
      apply (env_later St Rs TF s4 s5 te' tenv' Hreads');
        [stays_chain L | held_solve L].
  Qed.

  (* ====================================================================== *)
  (* 4. The fold over the parameters                                        *)
  (* ====================================================================== *)

  Context (X : expr_readings) (J : join_readings) {Dv Dn : Type}
    (tv : table_view VS.t Dv) (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop) (FV : view_follows St tv)
    (VV : port_variables_by_view St Vs tv vr)
    (HP : parameter_claims St Rs X J tv vr tnm nmr)
    (HPV : port_param_variable_claims St J).

  (* ONE PARAMETER, by the function of the text: from a state that
     holds it and the five fields, where its variable reads through
     the view as [x] and its kind with a subkind as [km] and [sk]. *)
  Lemma define_step_walk (extra : bool) (t1 : DEt.t) (p : BP.t)
      (x : variable) (km : flambda_kind) (sk : param_subkind)
      (tenv1 : Typing_env.t) (n : nat) (s1 : ocaml_state) :
    ok St s1 -> held St s1 p -> fields_held starts s1 t1 ->
    reads_at tv vr s1 (fst (param_parts J p)) x ->
    subkind_of X (snd (param_parts J p)) = Some (km, sk) ->
    env_reads (Rs s1) (DEt.typing_env t1) tenv1 ->
    Typing_env.mem None tenv1 (Name_var x) = false ->
    typing_env_fits tenv1 ->
    wp (define_step extra t1 p)
      (fun t' s' =>
         ok St s' /\ grows St s1 s' /\ stays St s1 s'
         /\ fields_held starts s' t'
         /\ exists tenv2 : Typing_env.t,
              env_reads (Rs s') (DEt.typing_env t') tenv2
              /\ one_defined tenv1 x km tenv2)
      any_exn n s1.
  Proof.
    intros Hok Hp Hf Hx Hk Henv Hmem Hfits. pose proof (Lb starts) as L.
    pose proof HP as [Gto_list Gname Gkind Gsubkind Gbottom].
    pose proof HPV as [Gvar].
    pose proof HD as [Dbound _].
    unfold define_step. pose (c_bp := dcode_of BP.t).
    walk L (keeps_var_and_uid starts p)
      with (of_port St c_bp p _ _ (Gvar p)) as vu s2 Hvu.
    destruct vu as [v uid]. cbn [fst r_param_id port_param_readings] in Hvu.
    subst v. cbv beta iota. held_split L.
    pose proof (held_normal starts s2 ltac:(assumption)) as Hnormal.
    walk L (keeps_bv_create starts (fst (param_parts J p)) uid NMd.normal)
      with (Dbound (fst (param_parts J p)) uid) as bv s3 Hbv.
    assert (Hv2 : Vs s2 (fst (param_parts J p)) = x).
    { apply VV; [assumption | ].
      change (reads_at tv vr s2 (fst (param_parts J p)) x).
      apply (reads_at_stays St _ _ _ tv vr s1 s2 _ x FV); [ | exact Hx].
      stays_chain L. }
    rewrite Hv2 in Hbv.
    walk L (keeps_bp_kind starts p) with (Gkind p) as ks s4 Hks.
    subst ks.
    walk L (keeps_ws_kind starts (snd (param_parts J p)))
      with (Gsubkind (snd (param_parts J p)) km sk Hk) as k s5 Hkk.
    assert (Hf5 : fields_held starts s5 t1).
    { apply (fields_later starts s1 s5 t1 Hf). grows_chain. }
    assert (Hst35 : stays St s3 s5) by stays_chain L.
    pose proof (bound_variable_reads_later St L Vs s3 s5 bv x Hst35 Hbv)
      as Hbv5.
    destruct Hf as (Hte & _).
    eapply wp_weaken;
      [apply (define_variable0_walk extra t1 bv k tenv1 x n s5)
      | | intros e s' He; exact He].
    - assumption.
    - held_solve L.
    - assumption.
    - exact Hf5.
    - exact Hbv5.
    - apply (env_later St Rs TF s1 s5 _ tenv1 Henv);
        [stays_chain L | exact Hte].
    - exact Hmem.
    - exact Hfits.
    - intros t' s' (Hok' & Hg' & Hs' & Hf' & tenv2 & Hr2 & Hone).
      rewrite Hkk in Hone.
      split; [exact Hok' | split; [grows_chain | split; [stays_chain L | ]]].
      split; [exact Hf' | ].
      exists tenv2. split; [exact Hr2 | exact Hone].
  Qed.

  (* THE FOLD: [xs_pre] and [ks_pre] are the variables and the kinds of
     the parameters gone through, [tenv1] what the typing environment
     reached reads as. *)
  Lemma fold_walk (extra : bool) (tenv : Typing_env.t) :
    forall (rest : list BP.t) (xs_pre xs_rest : list variable)
      (ks_pre ks_rest : list (flambda_kind * param_subkind)) (t1 : DEt.t)
      (tenv1 : Typing_env.t) (n : nat) (s1 : ocaml_state),
      ok St s1 -> held St s1 rest -> fields_held starts s1 t1 ->
      Forall2 (fun p x => reads_at tv vr s1 (fst (param_parts J p)) x) rest
        xs_rest ->
      Forall2 (fun p k => subkind_of X (snd (param_parts J p)) = Some k)
        rest ks_rest ->
      NoDup (xs_pre ++ xs_rest) ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
        (xs_pre ++ xs_rest) ->
      env_reads (Rs s1) (DEt.typing_env t1) tenv1 ->
      params_defined tenv xs_pre (map fst ks_pre) tenv1 ->
      wp (define_fold_text extra t1 rest)
        (fun t' s' =>
           exists tenv' : Typing_env.t,
             env_reads (Rs s') (DEt.typing_env t') tenv'
             /\ params_defined tenv (xs_pre ++ xs_rest)
                  (map fst (ks_pre ++ ks_rest)) tenv')
        any_exn n s1.
  Proof.
    induction rest as [ | p rest IH];
      intros xs_pre xs_rest ks_pre ks_rest t1 tenv1 n s1 Hok Hrest Hf Hxs
        Hks Hnodup Hfresh Henv Hdef.
    - inversion Hxs; subst. inversion Hks; subst.
      rewrite define_fold_text_nil.
      apply wp_ret. exists tenv1. rewrite !app_nil_r.
      split; assumption.
    - inversion Hxs as [ | p0 x rest0 xs' Hx Hxs']; subst.
      inversion Hks as [ | p1 ksk rest1 ks' Hk Hks']; subst.
      destruct ksk as [km sk]. pose proof (Lb starts) as L.
      destruct Hrest as [Hp0 Hrest0].
      assert (Hp : held St s1 p) by exact Hp0.
      assert (Hrest' : held St s1 rest) by exact Hrest0.
      assert (Hfits1 : typing_env_fits tenv1) by exact (proj1 (proj1 Hdef)).
      assert (Hfresh1 : Typing_env.mem None tenv1 (Name_var x) = false).
      { destruct (Typing_env.mem None tenv1 (Name_var x)) eqn:E;
          [exfalso | reflexivity].
        destruct Hdef as (_ & Hnames & _).
        apply (proj1 (Hnames _)) in E. destruct E as [(y & Hy & Heq) | E].
        - injection Heq as Heq. rewrite <- Heq in Hy.
          apply NoDup_remove_2 in Hnodup. apply Hnodup.
          apply in_or_app. left. exact Hy.
        - apply Forall_app in Hfresh. destruct Hfresh as [_ Hfresh].
          inversion Hfresh as [ | x0 xs0 Hx0 _]; subst.
          rewrite Hx0 in E. discriminate E. }
      rewrite define_fold_text_cons.
      eapply wp_then;
        [exact
           (define_step_walk extra t1 p x km sk tenv1 n s1 Hok Hp Hf Hx Hk
              Henv Hfresh1 Hfits1)
        | ].
      intros t2 s2 (Hok2 & Hg2 & Hs2 & Hf2 & tenv2 & Henv2 & Hone).
      cbv beta.
      replace (xs_pre ++ x :: xs') with ((xs_pre ++ [x]) ++ xs')
        by (rewrite <- app_assoc; reflexivity).
      replace (ks_pre ++ (km, sk) :: ks')
        with ((ks_pre ++ [(km, sk)]) ++ ks')
        by (rewrite <- app_assoc; reflexivity).
      apply (IH (xs_pre ++ [x]) xs' (ks_pre ++ [(km, sk)]) ks' t2 tenv2 n s2).
      + exact Hok2.
      + held_solve L.
      + exact Hf2.
      + exact
          (ids_read_later St tv vr (fun p => fst (param_parts J p)) s1 s2
             rest xs' FV Hs2 Hxs').
      + exact Hks'.
      + rewrite <- app_assoc. exact Hnodup.
      + rewrite <- app_assoc. exact Hfresh.
      + exact Henv2.
      + rewrite map_app. cbn [map fst].
        exact
          (params_defined_snoc tenv tenv1 tenv2 xs_pre (map fst ks_pre) x km
             (proj1 (proj1 Hfits1)) Hdef Hone).
  Qed.

End The_walk.

(* ======================================================================== *)
(* 5. The statements                                                        *)
(* ======================================================================== *)

Theorem define_params_machine : define_params_machine_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs extra denv params' tenv
    params kinds n s (G & Hok & Hheld & Hstart).
  pose proof (Lb starts) as L.
  destruct
    (proj1
       (port_define_groups_parts (record_states starts) Rs X Xs J Dv Dn tv
          vr tnm nmr Vs)
       G)
    as (TEF & TH & FV & VV & HDp & HPp & HPV & HTp).
  pose proof (proj2 (type_env_follow_iff (record_states starts) Rs) TEF)
    as TF.
  pose proof
    (proj1 (port_definitions_claims_iff (record_states starts) Rs Vs kind_of)
       HDp) as HD.
  pose proof
    (proj1
       (port_parameter_claims_iff (record_states starts) Rs X J Dv Dn tv vr
          tnm nmr)
       HPp) as HP.
  pose proof
    (proj1 (port_define_text_claims_iff (record_states starts) Xs) HTp)
    as HT.
  destruct Hstart as (Hread & [Hparams Hkinds] & Hfits & Hnodup & Hfresh).
  destruct Hheld as [Hdenv Hparams'].
  pose (c_in := dcode_of (DEd.t * BPs.t)).
  pose (c_fold := dcode_of (DEt.t * list BP.t)).
  apply
    (wp_of_text (record_states starts) c_in (denv, params') _ _ _ _
       (fun t' s' =>
          exists tenv' : Typing_env.t,
            env_reads (Rs s') (DEt.typing_env t') tenv'
            /\ params_defined tenv params (map fst kinds) tenv')
       n s (define_parameters_as_text _ _ HT extra denv params') Hok);
    [exact (conj Hdenv Hparams') | | intros a s' Hq; exact Hq].
  cbv beta. rewrite define_text_is_fold.
  assert (Ht : held (record_states starts) s (port_de_text Xs s denv))
    by exact (TH s denv Hok Hdenv).
  pose proof (held_text_fields starts s _ Hok Ht) as Hf.
  pose proof HP as [Gto_list Gname Gkind Gsubkind Gbottom].
  walk L (keeps_to_list starts params') with (Gto_list params')
    as bps s1 Hbps.
  subst bps.
  assert (Hok1 : ok (record_states starts) s1) by assumption.
  apply
    (wp_of_text (record_states starts) c_fold
       (port_de_text Xs s denv,
        SimplifyJoinReadingsSpec.params_of J params')
       _ _ _ _
       (fun t' s' =>
          exists tenv' : Typing_env.t,
            env_reads (Rs s') (DEt.typing_env t') tenv'
            /\ params_defined tenv params (map fst kinds) tenv')
       n s1 (define_fold_as_text _ _ HT extra _ _) Hok1);
    [held_solve L | | intros a s' Hq; exact Hq].
  cbv beta.
  eapply wp_weaken; [ | | intros e s' He; exact He].
  - eapply
      (fold_walk starts Rs Vs TF HD X J tv vr tnm nmr FV VV HP HPV extra
         tenv (SimplifyJoinReadingsSpec.params_of J params') [] params []
         kinds _ tenv n s1).
    + assumption.
    + held_solve L.
    + apply (fields_later starts s s1 _ Hf). grows_chain.
    + apply
        (ids_read_later (record_states starts) tv vr
           (fun p => fst (param_parts J p)) s s1 _ params FV);
        [stays_chain L | exact Hparams].
    + exact Hkinds.
    + exact Hnodup.
    + exact Hfresh.
    + destruct Hf as (Hte & _).
      apply (env_later (record_states starts) Rs TF s s1 _ tenv Hread);
        [stays_chain L | exact Hte].
    + exact (params_defined_nil tenv Hfits).
  - intros t' s' Hpost. exact Hpost.
Qed.

Theorem define_params_gives : define_params_gives_statement.
Proof.
  intros starts Rs X Xs J Dv Dn tv vr tnm nmr Vs G denv params' tenv params
    kinds Hfits Hnodup Hfresh n s Hok [Hread Hparams] Hheld.
  apply (proj1 (port_wp _ _ _ _ n s)).
  exact
    (define_params_machine starts Rs X Xs J Dv Dn tv vr tnm nmr Vs false
       denv params' tenv params kinds n s
       (conj G
          (conj Hok
             (conj Hheld
                (conj Hread
                   (conj Hparams (conj Hfits (conj Hnodup Hfresh)))))))).
Qed.

(* THE TWO CLAIMS OF TEXT ASKED AT EVERY STATE GIVE THE TWO GUARDED
   ONES. The first: the claim at the reading of the state after, at
   the fuel and the state of the call; the text of the environment
   given is the same at the two states, because the call keeps the
   states of record (it is in the list) and the text of an
   environment held follows the states. The second: at once. *)
Theorem define_text_gives : define_text_gives_statement.
Proof.
  intros starts Xs Us Ws EL Hdef Hfold. constructor.
  - intros extra denv params n s a s' Hok Hheld Hr.
    pose proof
      (text_of_returned _ _ _ n s a s' (Hdef s' extra denv params n s) Hr)
      as Ht.
    pose proof
      (wp_returned _ _ _ _ _ _ _
         (keeps_define_params starts extra denv params n s Hok
            (conj (conj I (proj1 Hheld)) (proj2 Hheld)))
         Hr) as (_ & _ & _ & Hst).
    unfold port_de_text.
    rewrite <- (de_text_follows _ _ _ _ EL s s' denv Hst (proj1 Hheld)).
    exact Ht.
  - intros extra t l n s a s' Hok Hheld Hr.
    pose proof (text_of_returned _ _ _ n s a s' (Hfold extra t l n s) Hr)
      as Ht.
    exact Ht.
Qed.
