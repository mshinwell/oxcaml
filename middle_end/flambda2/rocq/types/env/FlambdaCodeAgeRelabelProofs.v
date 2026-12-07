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


(* Proofs of the statements of FlambdaCodeAgeRelabelSpec.v. Nothing here
   needs review.

   A machine given by its step is treated as FlambdaStaticNamesMachineProofs.v
   treats [step]: the equation of a step gives that of a run, and each
   equivalence holds one way at the renaming and the other way at its
   inverse, at which the premise holds too. The step of [step_aged] is
   [step] but at a direct call with a callee, where each part of the call
   commutes with the renaming as in the proof of [step_relabelled]. A
   relation relabelled is the relation with each pair relabelled, so its
   lookups, its order and the relation of a static environment follow by
   induction on lists. *)

From Stdlib Require Import PArith ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsStateSpec FlambdaSemanticsSpec
  FlambdaSemanticsLawsProofs FlambdaNominalSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesProofs FlambdaStaticNamesPrimitiveSpec
  FlambdaStaticNamesPrimitiveProofs FlambdaStaticNamesMachineSpec
  FlambdaStaticNamesMachineProofs FlambdaCodeAgeCallsSpec
  FlambdaCodeVersionsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaCodeAgeRelation FlambdaCodeAgeRelationSpec
  FlambdaCodeAgeRelationProofs FlambdaEnvRelabelSpec
  FlambdaCodeAgeRelabelSpec.
Import ListNotations.

(* ======================================================================== *)
(* A machine given by its step                                              *)
(* ======================================================================== *)

Section Machine.

Variable machine_step : state -> step_result.
Variable r : static_renaming.

Local Abbreviation inverse := (inverse_static_renaming r).

Hypothesis Hstep :
  ∀ s : state,
    machine_step (relabel_state r s)
    = relabel_step_result r (machine_step s).

Lemma run_by_relabel (fuel : nat) (s : state) :
  run_by machine_step fuel (relabel_state r s)
  = relabel_step_result r (run_by machine_step fuel s).
Proof.
  revert s. induction fuel as [ | fuel IH]; intros s; cbn [run_by];
    [ reflexivity | ].
  rewrite Hstep.
  destruct (machine_step s) as [s' | k vs hp rd | ];
    cbn [relabel_step_result]; [ apply IH | reflexivity | reflexivity ].
Qed.

(* The premise holds at the inverse renaming too. *)
Lemma machine_step_relabel_inverse (s : state) :
  machine_step (relabel_state inverse s)
  = relabel_step_result inverse (machine_step s).
Proof.
  pose proof (Hstep (relabel_state inverse s)) as Hback.
  rewrite (proj2 (relabel_state_inverse r s)) in Hback.
  rewrite Hback, relabel_step_result_inverse. reflexivity.
Qed.

Lemma behaves_by_relabel (s : state) (b : behaviour) :
  behaves_by machine_step s b ->
  behaves_by machine_step (relabel_state r s) (relabel_behaviour r b).
Proof.
  destruct b as [k vs hp | | ]; cbn [behaves_by relabel_behaviour].
  - intros (fuel & rd & Hrun). exists fuel, rd.
    rewrite run_by_relabel, Hrun. reflexivity.
  - intros (fuel & Hrun). exists fuel.
    rewrite run_by_relabel, Hrun. reflexivity.
  - intros Hdiverges fuel. destruct (Hdiverges fuel) as (s' & Hrun).
    exists (relabel_state r s'). rewrite run_by_relabel, Hrun.
    reflexivity.
Qed.

End Machine.

Theorem run_by_relabelled : run_by_relabelled_statement.
Proof. intros machine_step r Hstep. apply run_by_relabel. exact Hstep. Qed.

Theorem behaves_by_relabelled : behaves_by_relabelled_statement.
Proof.
  intros machine_step r Hstep s b.
  split; [ | apply behaves_by_relabel; exact Hstep ].
  intros Hbehaves.
  apply (behaves_by_relabel machine_step (inverse_static_renaming r)
           (machine_step_relabel_inverse machine_step r Hstep))
    in Hbehaves.
  rewrite (proj1 (relabel_state_inverse r s)),
    (proj1 (relabel_behaviour_inverse r b)) in Hbehaves.
  exact Hbehaves.
Qed.

(* A behaviour of a renamed state is the renaming of one of the
   state. *)
Lemma behaves_by_of_relabelled (machine_step : state -> step_result)
    (r : static_renaming)
    (Hstep :
      ∀ s : state,
        machine_step (relabel_state r s)
        = relabel_step_result r (machine_step s))
    (s : state) (b : behaviour) :
  behaves_by machine_step (relabel_state r s) b
  <-> behaves_by machine_step s
        (relabel_behaviour (inverse_static_renaming r) b).
Proof.
  rewrite <- (proj2 (relabel_behaviour_inverse r b)) at 1.
  apply behaves_by_relabelled. exact Hstep.
Qed.

Lemma refines_by_relabel (machine_step : state -> step_result)
    (r : static_renaming)
    (Hstep :
      ∀ s : state,
        machine_step (relabel_state r s)
        = relabel_step_result r (machine_step s))
    (source target : state) :
  refines_by machine_step source target ->
  refines_by machine_step (relabel_state r source) (relabel_state r target).
Proof.
  intros [Hexits Hends]. split.
  - intros k vs hp. rewrite !(behaves_by_of_relabelled _ _ Hstep).
    apply Hexits.
  - intros b Hb. rewrite !(behaves_by_of_relabelled _ _ Hstep).
    change (relabel_behaviour (inverse_static_renaming r) Goes_wrong)
      with Goes_wrong.
    apply Hends. destruct b; [ discriminate | discriminate | exact Hb ].
Qed.

Theorem refines_by_relabelled : refines_by_relabelled_statement.
Proof.
  intros machine_step r Hstep source target.
  split; [ | apply refines_by_relabel; exact Hstep ].
  intros Hrefines.
  apply (refines_by_relabel machine_step (inverse_static_renaming r)
           (machine_step_relabel_inverse machine_step r Hstep))
    in Hrefines.
  rewrite !(proj1 (relabel_state_inverse r _)) in Hrefines.
  exact Hrefines.
Qed.

(* ======================================================================== *)
(* The test of the ages of code                                             *)
(* ======================================================================== *)

Theorem get_older_version_of_relabelled :
  get_older_version_of_relabelled_statement.
Proof.
  intros r rel id.
  unfold Code_age_relation.get_older_version_of, relabel_code_age_relation.
  induction rel as [ | [newer older] rel IH]; cbn [map lookup fst snd];
    [ reflexivity | ].
  rewrite relabel_code_id_eqb.
  destruct (Pos.eqb id newer); [ reflexivity | exact IH ].
Qed.

(* The test in a bounded number of steps answers the same of the
   relation relabelled and the two code ids relabelled. *)
Lemma same_or_newer_within_relabel (r : static_renaming) (steps : nat) :
  ∀ (rel : Code_age_relation.t) (id id' : code_id),
    same_or_newer_within steps (relabel_code_age_relation r rel)
      (relabel_code_id r id) (relabel_code_id r id')
    = same_or_newer_within steps rel id id'.
Proof.
  induction steps as [ | steps IH]; intros rel id id';
    cbn [same_or_newer_within]; [ reflexivity | ].
  rewrite relabel_code_id_eqb, get_older_version_of_relabelled.
  destruct (Code_age_relation.get_older_version_of rel id) as [older | ];
    cbn [option_map]; [ rewrite IH | ]; reflexivity.
Qed.

Lemma length_relabel_code_age_relation (r : static_renaming)
    (rel : Code_age_relation.t) :
  length (relabel_code_age_relation r rel) = length rel.
Proof. apply length_map. Qed.

Theorem same_or_newer_b_relabelled : same_or_newer_b_relabelled_statement.
Proof.
  intros r rel id id'. unfold same_or_newer_b.
  rewrite length_relabel_code_age_relation.
  apply same_or_newer_within_relabel.
Qed.

Theorem same_or_newer_relabelled : same_or_newer_relabelled_statement.
Proof.
  intros r rel id id'. split; intros Hsame.
  - apply same_or_newer_b_decides.
    rewrite <- (same_or_newer_b_relabelled r).
    apply same_or_newer_b_decides. exact Hsame.
  - apply same_or_newer_b_decides.
    rewrite same_or_newer_b_relabelled.
    apply same_or_newer_b_decides. exact Hsame.
Qed.

(* ======================================================================== *)
(* The machine that is given a code age relation                            *)
(* ======================================================================== *)

(* Whether a state is a direct call that has a callee: the one case in
   which [step_aged] is not [step]. *)
Definition aged_call (s : state) : bool :=
  match state_expr s with
  | Apply ap =>
    match ap_callee ap, ap_call_kind ap with
    | Some _, Direct _ => true
    | _, _ => false
    end
  | _ => false
  end.

Lemma step_aged_not_aged_call (age_of : static_env -> Code_age_relation.t)
    (s : state) :
  aged_call s = false -> step_aged age_of s = step s.
Proof.
  destruct s as [e vars conts statics hp rd]. unfold aged_call.
  cbn [state_expr]. intros Hnot.
  destruct e; try reflexivity. cbn [step_aged].
  destruct (ap_callee ap), (ap_call_kind ap);
    first [ reflexivity | discriminate ].
Qed.

Lemma aged_call_relabel (r : static_renaming) (s : state) :
  aged_call (relabel_state r s) = aged_call s.
Proof.
  destruct s as [e vars conts statics hp rd].
  unfold aged_call, relabel_state. cbn [state_expr].
  destruct e; try reflexivity. cbn [relabel_expr relabel_apply ap_callee
    ap_call_kind].
  destruct (ap_callee ap), (ap_call_kind ap); reflexivity.
Qed.

(* The shape of a direct call of the machine, renamed: the test of the
   code ids is kept where the premise on the relation holds. *)
Lemma shape_of_aged_direct_call_relabel (r : static_renaming)
    (rel rel' : Code_age_relation.t) (statics : static_env)
    (closure : value) (named : code_id) (vs : list value)
    (args_arity return_arity : arity) :
  (∀ id id' : code_id,
    same_or_newer_b rel' (relabel_code_id r id) (relabel_code_id r id')
    = same_or_newer_b rel id id') ->
  shape_of_aged_direct_call rel' (relabel_static_env r statics)
    (relabel_value r closure) (relabel_code_id r named)
    (map (relabel_value r) vs) args_arity return_arity
  = option_map (relabel_shape r)
      (shape_of_aged_direct_call rel statics closure named vs args_arity
         return_arity).
Proof.
  intros Hage. unfold shape_of_aged_direct_call.
  rewrite closure_of_relabel.
  destruct (closure_of statics closure) as [[called slots] | ];
    cbn [option_map fst snd]; [ | reflexivity ].
  rewrite Hage. destruct (same_or_newer_b rel called named);
    [ | reflexivity ].
  rewrite lookup_relabel_code.
  destruct (lookup named (static_code statics)) as [c | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite arguments_for_code_relabel.
  destruct (arguments_for_code statics c vs args_arity)
    as [[vs' args_arity'] | ];
    cbn [option_map relabel_arguments fst snd]; [ | reflexivity ].
  apply shape_of_code_call_relabel.
Qed.

Theorem step_aged_relabelled : step_aged_relabelled_statement.
Proof.
  intros age_of r s Hage.
  destruct (aged_call s) eqn:Haged.
  2: {
    rewrite (step_aged_not_aged_call age_of s Haged),
      (step_aged_not_aged_call age_of (relabel_state r s))
      by (rewrite aged_call_relabel; exact Haged).
    apply step_relabelled. }
  destruct s as [e vars conts statics hp rd].
  cbn [state_statics] in Hage. unfold aged_call in Haged.
  cbn [state_expr] in Haged.
  destruct e; try discriminate Haged.
  destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee;
    [ | discriminate Haged ].
  destruct (ap_call_kind ap) as [named | | code_ids] eqn:Hkind;
    try discriminate Haged.
  unfold relabel_state. simpl_state. cbn [relabel_expr step_aged].
  rewrite exn_extra_simples_relabel.
  cbn [relabel_apply ap_callee ap_call_kind ap_args ap_continuation
       ap_exn_continuation ap_args_arity ap_return_arity].
  rewrite Hcallee, Hkind. cbn [option_map relabel_call_kind].
  rewrite eval_simple_relabelled, !eval_simples_relabel.
  destruct (eval_simple vars callee_simple) as [callee | ];
    cbn [option_map]; [ | reflexivity ].
  destruct (eval_simples vars (ap_args ap)) as [vs | ];
    cbn [option_map]; [ | reflexivity ].
  destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite !resolve_relabel, with_extra_args_relabel.
  rewrite (shape_of_aged_direct_call_relabel r (age_of statics)
             (age_of (relabel_static_env r statics)))
    by exact Hage.
  apply run_call_relabel. intros partial.
  exact
    (apply_cont_value_relabelled r (resolve (ap_continuation ap) conts)
       [partial] statics hp rd).
Qed.

(* The premise of [step_aged_relabelled], at every state, from the
   premise at every static environment. *)
Lemma step_aged_relabel (age_of : static_env -> Code_age_relation.t)
    (r : static_renaming) :
  (∀ (statics : static_env) (id id' : code_id),
    same_or_newer_b (age_of (relabel_static_env r statics))
      (relabel_code_id r id) (relabel_code_id r id')
    = same_or_newer_b (age_of statics) id id') ->
  ∀ s : state,
    step_aged age_of (relabel_state r s)
    = relabel_step_result r (step_aged age_of s).
Proof.
  intros Hage s. apply step_aged_relabelled. intros id id'. apply Hage.
Qed.

Theorem run_aged_relabelled : run_aged_relabelled_statement.
Proof.
  intros age_of r Hage. unfold run_aged. apply run_by_relabelled.
  apply step_aged_relabel. exact Hage.
Qed.

Theorem behaves_aged_relabelled : behaves_aged_relabelled_statement.
Proof.
  intros age_of r Hage. unfold behaves_aged. apply behaves_by_relabelled.
  apply step_aged_relabel. exact Hage.
Qed.

Theorem refines_aged_relabelled : refines_aged_relabelled_statement.
Proof.
  intros age_of r Hage. unfold refines_aged. apply refines_by_relabelled.
  apply step_aged_relabel. exact Hage.
Qed.

Theorem step_aged_relabelled_fails : step_aged_relabelled_fails_statement.
Proof. split; [ vm_compute; discriminate | vm_compute; reflexivity ]. Qed.

(* ======================================================================== *)
(* The machine given the versions that code states                          *)
(* ======================================================================== *)

Section Versions.

Variable r : static_renaming.

(* A code id relabelled is taken out of a list relabelled where the code
   id is taken out of the list. *)
Lemma without_relabel (id : code_id) (ids : list code_id) :
  without [relabel_code_id r id] (map (relabel_code_id r) ids)
  = map (relabel_code_id r) (without [id] ids).
Proof.
  unfold without, among.
  induction ids as [ | id' ids IH]; cbn [map filter]; [ reflexivity | ].
  rewrite IH. cbn [existsb]. rewrite relabel_code_id_eqb.
  destruct (Pos.eqb id' id); reflexivity.
Qed.

(* [dedup] commutes with the renaming of code ids, which is
   injective. *)
Lemma dedup_relabel (ids : list code_id) :
  dedup (map (relabel_code_id r) ids)
  = map (relabel_code_id r) (dedup ids).
Proof.
  induction ids as [ | id ids IH]; cbn [map dedup]; [ reflexivity | ].
  rewrite IH, without_relabel. reflexivity.
Qed.

Lemma domain_relabel (statics : static_env) :
  domain (static_code (relabel_static_env r statics))
  = map (relabel_code_id r) (domain (static_code statics)).
Proof.
  unfold domain. rewrite <- dedup_relabel. f_equal.
  destruct statics as [code values]. cbn [relabel_static_env static_code].
  rewrite !map_map. reflexivity.
Qed.

Lemma code_newer_version_of_relabel (c : code) :
  code_newer_version_of (relabel_code r c)
  = option_map (relabel_code_id r) (code_newer_version_of c).
Proof. destruct c; reflexivity. Qed.

Lemma older_version_stated_relabel (statics : static_env) (id : code_id) :
  older_version_stated (static_code (relabel_static_env r statics))
    (relabel_code_id r id)
  = option_map (relabel_code_id r)
      (older_version_stated (static_code statics) id).
Proof.
  unfold older_version_stated. rewrite lookup_relabel_code.
  destruct (lookup id (static_code statics)) as [c | ];
    cbn [option_map]; [ | reflexivity ].
  apply code_newer_version_of_relabel.
Qed.

(* A map tabulated over code ids relabelled, by a function that commutes
   with the renaming, is the map tabulated, relabelled. *)
Lemma tabulate_relabel (older older' : code_id -> option code_id)
    (ids : list code_id) :
  (∀ id : code_id,
    older' (relabel_code_id r id)
    = option_map (relabel_code_id r) (older id)) ->
  tabulate older' (map (relabel_code_id r) ids)
  = relabel_code_age_relation r (tabulate older ids).
Proof.
  intros Holder. unfold tabulate, relabel_code_age_relation.
  induction ids as [ | id ids IH]; cbn [map flat_map]; [ reflexivity | ].
  rewrite Holder. destruct (older id); cbn [option_map map app];
    rewrite IH; reflexivity.
Qed.

Lemma relabel_code_age_relation_app (rel rel' : Code_age_relation.t) :
  relabel_code_age_relation r (rel ++ rel')
  = relabel_code_age_relation r rel ++ relabel_code_age_relation r rel'.
Proof. apply map_app. Qed.

(* The links of a term relabelled, by the mutual recursion on terms,
   handlers, static bindings and code. *)
Fixpoint links_of_expr_relabel (e : expr) :
  links_of_expr (relabel_expr r e)
  = relabel_code_age_relation r (links_of_expr e)
with links_of_handler_relabel (h : continuation_handler) :
  links_of_handler (relabel_handler r h)
  = relabel_code_age_relation r (links_of_handler h)
with links_of_binding_relabel (binding : static_binding) :
  links_of_binding (relabel_static_binding r binding)
  = relabel_code_age_relation r (links_of_binding binding)
with links_of_code_relabel (c : code) :
  links_of_code (relabel_code r c)
  = relabel_code_age_relation r (links_of_code c).
Proof.
  - destruct e
      as [ x kind d body | bound_vars decls slots body | bindings body
         | k h body | handlers body | ap | ac | scrutinee arms | ];
      cbn [relabel_expr links_of_expr]; try reflexivity.
    + apply links_of_expr_relabel.
    + apply links_of_expr_relabel.
    + rewrite relabel_code_age_relation_app, links_of_expr_relabel.
      f_equal.
      induction bindings as [ | binding bindings IH];
        cbn [map flat_map]; [ reflexivity | ].
      rewrite relabel_code_age_relation_app, links_of_binding_relabel, IH.
      reflexivity.
    + rewrite relabel_code_age_relation_app, links_of_handler_relabel,
        links_of_expr_relabel.
      reflexivity.
    + rewrite relabel_code_age_relation_app, links_of_expr_relabel.
      f_equal.
      induction handlers as [ | [k h] handlers IH]; cbn [map flat_map];
        [ reflexivity | ].
      rewrite relabel_code_age_relation_app, links_of_handler_relabel, IH.
      reflexivity.
  - destruct h as [params metadata handler].
    cbn [relabel_handler links_of_handler].
    apply links_of_expr_relabel.
  - destruct binding as [id c | id | s const];
      cbn [relabel_static_binding links_of_binding]; try reflexivity.
    rewrite code_newer_version_of_relabel, links_of_code_relabel.
    destruct (code_newer_version_of c); reflexivity.
  - destruct c as [params my_closure ret exn metadata body].
    cbn [relabel_code links_of_code].
    apply links_of_expr_relabel.
Qed.

End Versions.

Theorem code_age_of_relabelled : code_age_of_relabelled_statement.
Proof.
  intros r statics. unfold code_age_of.
  rewrite domain_relabel. apply tabulate_relabel.
  apply older_version_stated_relabel.
Qed.

(* [code_age_of] meets the premise of the statements of [step_aged]. *)
Lemma code_age_of_same_or_newer_b (r : static_renaming)
    (statics : static_env) (id id' : code_id) :
  same_or_newer_b (code_age_of (relabel_static_env r statics))
    (relabel_code_id r id) (relabel_code_id r id')
  = same_or_newer_b (code_age_of statics) id id'.
Proof.
  rewrite code_age_of_relabelled. apply same_or_newer_b_relabelled.
Qed.

Theorem step_versions_relabelled : step_versions_relabelled_statement.
Proof.
  intros r s. apply step_aged_relabelled. intros id id'.
  apply code_age_of_same_or_newer_b.
Qed.

Theorem run_versions_relabelled : run_versions_relabelled_statement.
Proof.
  intros r. apply run_aged_relabelled. apply code_age_of_same_or_newer_b.
Qed.

Theorem behaves_versions_relabelled : behaves_versions_relabelled_statement.
Proof.
  intros r. apply behaves_aged_relabelled.
  apply code_age_of_same_or_newer_b.
Qed.

Theorem refines_versions_relabelled : refines_versions_relabelled_statement.
Proof.
  intros r. apply refines_aged_relabelled.
  apply code_age_of_same_or_newer_b.
Qed.

Theorem unit_age_relabelled : unit_age_relabelled_statement.
Proof. intros r e. apply links_of_expr_relabel. Qed.
