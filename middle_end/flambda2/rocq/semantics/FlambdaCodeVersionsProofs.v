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

(* Proofs of the statements of FlambdaCodeVersionsSpec.v. Nothing here
   needs review. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaWellFormedSpec FlambdaWellFormedProofs FlambdaClosuresProofs
  FlambdaCodeAgeCallsSpec FlambdaCodeAgeCallsProofs FlambdaCodeVersionsSpec.
From OxCamlFlambda2Types Require Import FlambdaCodeAgeRelation
  FlambdaCodeAgeRelationSpec FlambdaCodeAgeRelationProofs.
Import ListNotations.

(* ======================================================================== *)
(* The relation that code states                                            *)
(* ======================================================================== *)

Theorem code_age_of_lookup : code_age_of_lookup_statement.
Proof.
  intros statics id.
  unfold code_age_of, Code_age_relation.get_older_version_of.
  rewrite lookup_tabulate, among_domain.
  unfold older_version_stated, is_bound.
  destruct (lookup id (static_code statics)); reflexivity.
Qed.

Lemma tabulate_none {A : Type} (f : positive -> option A)
    (names : list positive) :
  (∀ name : positive, f name = None) -> tabulate f names = [].
Proof.
  intros Hf. unfold tabulate.
  induction names as [ | name names IH]; simpl; [ reflexivity | ].
  rewrite Hf. exact IH.
Qed.

Theorem code_age_of_no_links : code_age_of_no_links_statement.
Proof.
  intros statics Hnone. unfold code_age_of, Code_age_relation.empty.
  apply tabulate_none. intros id. unfold older_version_stated.
  destruct (lookup id (static_code statics)) as [c | ] eqn:Hlookup;
    [ exact (Hnone id c Hlookup) | reflexivity ].
Qed.

(* The machine reads the relation at the static environment of the
   state, and nowhere else. *)
Lemma step_aged_at (age_of age_of' : static_env -> Code_age_relation.t)
    (s : state) :
  age_of (state_statics s) = age_of' (state_statics s) ->
  step_aged age_of s = step_aged age_of' s.
Proof.
  destruct s as [e vars conts statics hp rd]. simpl_state. intros H.
  destruct e as [ | | | | | ap | | | ]; try reflexivity.
  destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee_simple;
    [ | unfold step_aged; rewrite Hcallee_simple; reflexivity ].
  destruct (ap_call_kind ap) as [named | | code_ids] eqn:Hkind;
    [ | unfold step_aged; rewrite Hcallee_simple, Hkind; reflexivity .. ].
  rewrite
    !(step_aged_apply_direct _ ap callee_simple named vars conts statics hp
        rd Hcallee_simple Hkind),
    H.
  reflexivity.
Qed.

Theorem step_versions_no_links : step_versions_no_links_statement.
Proof.
  intros s Hnone. unfold step_versions.
  rewrite
    (step_aged_at code_age_of (fun _ => Code_age_relation.empty) s
       (code_age_of_no_links _ Hnone)).
  apply step_aged_empty.
Qed.

Theorem code_age_of_statics_extend : code_age_of_statics_extend_statement.
Proof.
  intros statics statics' id id' [Hcode _] Hnewer.
  induction Hnewer as [id | id older id' Hlink _ IH].
  - apply Same_version.
  - apply (Newer_version _ id older id'); [ | exact IH ].
    rewrite (code_age_of_lookup statics id) in Hlink.
    rewrite (code_age_of_lookup statics' id).
    unfold older_version_stated in Hlink |- *.
    destruct (lookup id (static_code statics)) as [c | ] eqn:Hlookup;
      [ | discriminate ].
    rewrite (Hcode id c Hlookup). exact Hlink.
Qed.

(* ======================================================================== *)
(* The links of a run are links of the term                                 *)
(* ======================================================================== *)

(* The machine changes the static environment at a [Let_static], and
   nowhere else. *)
Lemma step_static_env (s s' : state) :
  step s = Step s' ->
  state_statics s' = state_statics s
  ∨ ∃ (bindings : list static_binding) (body : expr),
      state_expr s = Let_static bindings body
      ∧ eval_static_bindings (state_vars s) bindings (state_statics s)
        = Some (state_statics s').
Proof.
  intros Hstep. rewrite (state_eta s) in Hstep.
  destruct (state_expr s)
    as [ x kind d body | xs decls vslots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    autorewrite with step in Hstep.
  - destruct (exec_named _ _ rd_ _ d) as [[[v hp'] rd'] | ]; [ | discriminate ].
    destruct (kind_eqb (kind_of_value v) kind); [ | discriminate ].
    injection Hstep as <-. left. reflexivity.
  - destruct decls as [ | decl decls]; [ discriminate | ].
    destruct (eval_value_slots (state_vars s) vslots) as [vs | ];
      [ | discriminate ].
    destruct (bind_params xs _ (state_vars s)) as [vars' | ];
      [ | discriminate ].
    injection Hstep as <-. left. reflexivity.
  - destruct (eval_static_bindings (state_vars s) bindings (state_statics s))
      as [statics' | ] eqn:Heval; [ | discriminate ].
    injection Hstep as <-. right. exists bindings, body.
    split; [ reflexivity | exact Heval ].
  - injection Hstep as <-. left. reflexivity.
  - destruct (handlers_bind_statics handlers); [ discriminate | ].
    injection Hstep as <-. left. reflexivity.
  - destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee_simple.
    2: {
      destruct (eval_simples (state_vars s) (ap_args ap)) as [vs | ];
        [ | discriminate ].
      destruct (eval_simples (state_vars s) (exn_extra_simples ap))
        as [extra | ]; [ | discriminate ].
      left. exact (call_no_callee_statics _ _ _ _ _ _ _ _ _ s' Hstep).
    }
    destruct (eval_simple (state_vars s) callee_simple) as [callee | ];
      [ | discriminate ].
    destruct (eval_simples (state_vars s) (ap_args ap)) as [vs | ];
      [ | discriminate ].
    destruct (eval_simples (state_vars s) (exn_extra_simples ap))
      as [extra | ]; [ | discriminate ].
    left. exact (call_function_statics _ _ _ _ _ _ _ _ _ _ s' Hstep).
  - destruct (eval_simples (state_vars s) (ac_args ac)) as [vs | ];
      [ | discriminate ].
    left. unfold apply_continuation in Hstep.
    exact (apply_cont_value_statics _ _ _ _ _ s' Hstep).
  - destruct (eval_simple (state_vars s) scrutinee) as [v | ];
      [ | discriminate ].
    destruct (naked_immediate_of_value v) as [i | ]; [ | discriminate ].
    destruct (find_arm i arms) as [ac | ]; [ | discriminate ].
    injection Hstep as <-. left. reflexivity.
  - discriminate.
Qed.

(* The code that a group of static bindings leaves bound was bound
   before it, or is bound by the group. *)
Lemma eval_static_bindings_code (vars : env)
    (bindings : list static_binding) :
  ∀ (statics statics' : static_env) (id : code_id) (c : code),
    eval_static_bindings vars bindings statics = Some statics' ->
    lookup id (static_code statics') = Some c ->
    lookup id (static_code statics) = Some c ∨ Bind_code id c ∈ bindings.
Proof.
  induction bindings as [ | [id0 c0 | id0 | sym const] bindings IH];
    intros statics statics' id c; simpl.
  - intros [= <-] H. left. exact H.
  - destruct (lookup id0 (static_code statics)); [ discriminate | ].
    intros Heval Hlookup.
    destruct (IH _ statics' id c Heval Hlookup) as [H | H];
      [ | right; right; exact H ].
    simpl in H. destruct (Pos.eqb_spec id id0) as [-> | Hne].
    + injection H as <-. right. left. reflexivity.
    + left. exact H.
  - intros Heval Hlookup.
    destruct (IH _ statics' id c Heval Hlookup) as [H | H];
      [ left; exact H | right; right; exact H ].
  - destruct (lookup sym (static_values statics)); [ discriminate | ].
    destruct (eval_static_const vars const); simpl; [ | discriminate ].
    intros Heval Hlookup.
    destruct (IH _ statics' id c Heval Hlookup) as [H | H];
      [ left; exact H | right; right; exact H ].
Qed.

(* Whether a link is one of a list, and whether each link of a list
   is. *)
Definition link_among (links : list (code_id * code_id))
    (link : code_id * code_id) : bool :=
  existsb
    (fun link' =>
       Pos.eqb (fst link) (fst link') && Pos.eqb (snd link) (snd link'))
    links.

Definition links_within (links some : list (code_id * code_id)) : bool :=
  forallb (link_among links) some.

Lemma link_among_in (links : list (code_id * code_id))
    (link : code_id * code_id) :
  link_among links link = true <-> link ∈ links.
Proof.
  unfold link_among. rewrite existsb_exists. split.
  - intros [[newer older] [Hin H]]. destruct link as [newer' older'].
    simpl in H. apply andb_true_iff in H as [Hnewer Holder].
    apply Pos.eqb_eq in Hnewer. apply Pos.eqb_eq in Holder. subst.
    exact Hin.
  - intros Hin. exists link. split; [ exact Hin | ].
    rewrite !Pos.eqb_refl. reflexivity.
Qed.

Lemma links_within_refl (links : list (code_id * code_id)) :
  links_within links links = true.
Proof.
  unfold links_within. apply forallb_forall. intros link Hin.
  apply link_among_in. exact Hin.
Qed.

Lemma links_within_app (links some some' : list (code_id * code_id)) :
  links_within links (some ++ some') = true ->
  links_within links some = true ∧ links_within links some' = true.
Proof.
  unfold links_within. rewrite forallb_app. apply andb_true_iff.
Qed.

Section Links_kept.

Variable links : list (code_id * code_id).

(* The test of FlambdaClosuresProofs.terms_inv: the links that an
   expression, a handler or code states are among [links]. *)
Let Pe (e : expr) : bool := links_within links (links_of_expr e).
Let Ph (h : continuation_handler) : bool :=
  links_within links (links_of_handler h).
Let Pc (c : code) : bool := links_within links (links_of_code c).

Lemma links_let_static (bindings : list static_binding) (body : expr) :
  Pe (Let_static bindings body) = true ->
  Pe body = true
  ∧ ∀ (id : code_id) (c : code), Bind_code id c ∈ bindings -> Pc c = true.
Proof.
  unfold Pe, Pc. cbn [links_of_expr]. intros H.
  apply links_within_app in H as [Hbindings Hbody].
  split; [ exact Hbody | ]. intros id c Hin.
  unfold links_within in Hbindings |- *.
  rewrite forallb_forall in Hbindings |- *. intros link Hlink.
  apply Hbindings, in_flat_map. exists (Bind_code id c).
  split; [ exact Hin | ]. cbn [links_of_binding].
  destruct (code_newer_version_of c); [ right | ]; exact Hlink.
Qed.

Lemma links_let_cont (k : continuation) (h : continuation_handler)
    (body : expr) :
  Pe (Let_cont_non_recursive k h body) = true -> Ph h = true ∧ Pe body = true.
Proof.
  unfold Pe, Ph. cbn [links_of_expr]. apply links_within_app.
Qed.

Lemma links_let_cont_rec
    (handlers : list (continuation * continuation_handler)) (body : expr) :
  Pe (Let_cont_recursive handlers body) = true ->
  forallb (fun '(_, h) => Ph h) handlers = true ∧ Pe body = true.
Proof.
  unfold Pe, Ph. cbn [links_of_expr]. intros H.
  apply links_within_app in H as [Hhandlers Hbody].
  split; [ | exact Hbody ]. clear Hbody.
  induction handlers as [ | [k h] handlers IH]; [ reflexivity | ].
  cbn [flat_map] in Hhandlers.
  apply links_within_app in Hhandlers as [Hh Hrest].
  cbn [forallb]. rewrite Hh. exact (IH Hrest).
Qed.

Lemma links_code_body (c : code) : Pc c = true -> Pe (code_body c) = true.
Proof. destruct c. exact (fun H => H). Qed.

(* Every link that the code of the static environment states is among
   [links]. *)
Definition links_ok (s : state) : Prop :=
  ∀ (id older : code_id) (c : code),
    lookup id (static_code (state_statics s)) = Some c ->
    code_newer_version_of c = Some older ->
    (id, older) ∈ links.

Lemma links_ok_step (s s' : state) :
  Pe (state_expr s) = true -> links_ok s -> step s = Step s' -> links_ok s'.
Proof.
  intros Hexpr Hok Hstep id older c Hlookup Hstates.
  destruct (step_static_env s s' Hstep)
    as [Hsame | (bindings & body & He & Heval)].
  - rewrite Hsame in Hlookup. exact (Hok id older c Hlookup Hstates).
  - destruct (eval_static_bindings_code _ _ _ _ id c Heval Hlookup)
      as [H | Hin]; [ exact (Hok id older c H Hstates) | ].
    rewrite He in Hexpr. unfold Pe in Hexpr. cbn [links_of_expr] in Hexpr.
    apply links_within_app in Hexpr as [Hbindings _].
    unfold links_within in Hbindings. rewrite forallb_forall in Hbindings.
    apply link_among_in, Hbindings, in_flat_map. exists (Bind_code id c).
    split; [ exact Hin | ]. cbn [links_of_binding]. rewrite Hstates.
    apply in_eq.
Qed.

Lemma links_ok_run (n : nat) :
  ∀ s s' : state,
    terms_inv Pe Ph Pc s -> links_ok s -> run n s = Step s' -> links_ok s'.
Proof.
  induction n as [ | n IH]; intros s s' Hinv Hok; simpl.
  - intros [= <-]. exact Hok.
  - destruct (step s) as [next | k vs hp rd | ] eqn:Hstep; try discriminate.
    apply (IH next s').
    + exact
        (terms_inv_step Pe Ph Pc (fun x kind d body H => H)
           (fun xs decls slots body H => H) links_let_static links_let_cont
           links_let_cont_rec (fun ac => eq_refl)
           (fun params metadata handler H => H) links_code_body s next Hinv
           Hstep).
    + exact (links_ok_step s next (proj1 Hinv) Hok Hstep).
Qed.

Lemma links_ok_unit_run (e : expr) (n : nat) (s : state) :
  Pe e = true ->
  run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
  links_ok s.
Proof.
  intros He. apply links_ok_run.
  - exact (terms_inv_initial Pe Ph Pc e He).
  - intros id older c Hlookup. discriminate Hlookup.
Qed.

End Links_kept.

Theorem code_age_of_run : code_age_of_run_statement.
Proof.
  intros e n s id older Hrun Hlink. unfold unit_age.
  rewrite (code_age_of_lookup (state_statics s) id) in Hlink.
  unfold older_version_stated in Hlink.
  destruct (lookup id (static_code (state_statics s))) as [c | ] eqn:Hlookup;
    [ | discriminate ].
  exact
    (links_ok_unit_run (links_of_expr e) e n s (links_within_refl _) Hrun id
       older c Hlookup Hlink).
Qed.

(* ======================================================================== *)
(* More links                                                               *)
(* ======================================================================== *)

Theorem step_aged_more_links : step_aged_more_links_statement.
Proof.
  intros age_of age_of' [e vars conts statics hp rd] Hwithin Hdefined.
  simpl_state.
  destruct e as [ | | | | | ap | | | ]; try reflexivity.
  destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee_simple;
    [ | unfold step_aged; rewrite Hcallee_simple; reflexivity ].
  destruct (ap_call_kind ap) as [named | | code_ids] eqn:Hkind;
    [ | unfold step_aged; rewrite Hcallee_simple, Hkind; reflexivity .. ].
  rewrite
    (step_aged_apply_direct _ ap callee_simple named vars conts statics hp rd
       Hcallee_simple Hkind)
    in Hdefined.
  rewrite
    !(step_aged_apply_direct _ ap callee_simple named vars conts statics hp
        rd Hcallee_simple Hkind).
  destruct (eval_simple vars callee_simple) as [callee | ]; [ | reflexivity ].
  destruct (eval_simples vars (ap_args ap)) as [vs | ]; [ | reflexivity ].
  destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
    [ | reflexivity ].
  unfold shape_of_aged_direct_call in Hdefined |- *.
  destruct (closure_of statics callee) as [[called slots] | ];
    [ | reflexivity ].
  destruct (same_or_newer_b (age_of statics) called named) eqn:Hnewer.
  - apply same_or_newer_b_decides in Hnewer. apply Hwithin in Hnewer.
    apply same_or_newer_b_decides in Hnewer. rewrite Hnewer. reflexivity.
  - contradiction Hdefined. reflexivity.
Qed.

Theorem run_aged_more_links : run_aged_more_links_statement.
Proof.
  intros age_of age_of' n. unfold run_aged.
  induction n as [ | n IH]; intros s Hwithin Hdefined; [ reflexivity | ].
  cbn [run_by] in Hdefined |- *.
  assert (Hstep : step_aged age_of s <> Undefined).
  { intros H. rewrite H in Hdefined. apply Hdefined. reflexivity. }
  rewrite
    (step_aged_more_links age_of age_of' s
       (fun id id' => Hwithin (state_statics s) id id') Hstep).
  destruct (step_aged age_of s) as [next | k vs hp rd | ];
    [ | reflexivity | reflexivity ].
  exact (IH next Hwithin Hdefined).
Qed.

(* ======================================================================== *)
(* Versions that agree                                                      *)
(* ======================================================================== *)

Theorem versions_agree_b_decides : versions_agree_b_decides_statement.
Proof.
  intros bound. unfold versions_agree_b. rewrite forallb_forall. split.
  - intros H id older c c' Hin Hstates Hlookup.
    specialize (H (id, c) Hin). cbv beta iota in H.
    rewrite Hstates, Hlookup in H.
    apply andb_true_iff in H as [H Htupled].
    apply andb_true_iff in H as [Hparams Hresult].
    apply arity_eqb_eq in Hparams. apply arity_eqb_eq in Hresult.
    apply Bool.eqb_prop in Htupled. repeat split; assumption.
  - intros H [id c] Hin. cbv beta iota.
    destruct (code_newer_version_of c) as [older | ] eqn:Hstates;
      [ | reflexivity ].
    destruct (lookup older bound) as [c' | ] eqn:Hlookup; [ | reflexivity ].
    destruct (H id older c c' Hin Hstates Hlookup)
      as (Hparams & Hresult & Htupled).
    rewrite Hparams, Hresult, Htupled, Bool.eqb_reflx,
      !(proj2 (arity_eqb_eq _ _) eq_refl).
    reflexivity.
Qed.
