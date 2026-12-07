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


(* Proofs of the statements of FlambdaDistinctBindersSpec.v. Nothing here
   needs review.

   The statements from a term to its parts unfold [binders_distinct] at
   one constructor and read the conjunctions back. The invariant of the
   machine goes through the section [Lands] of
   FlambdaSemanticsLawsProofs.v: a call and the application of a
   continuation land on the body of code that the static environment
   binds or on the handler of a closure, and each of those has distinct
   binders. The machine builds no term and no handler: what it builds
   are continuation values that hold those that the state holds. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaBindersSpec FlambdaImportsSpec FlambdaDistinctBindersSpec.
Import ListNotations.

(* ======================================================================== *)
(* The checks at one constructor                                            *)
(* ======================================================================== *)

Lemma binders_distinct_let_static_eq (bindings : list static_binding)
    (body : expr) :
  binders_distinct (Let_static bindings body)
  = forallb binding_binders_distinct bindings && binders_distinct body.
Proof. reflexivity. Qed.

Lemma binders_distinct_let_cont_eq (k : continuation)
    (h : continuation_handler) (body : expr) :
  binders_distinct (Let_cont_non_recursive k h body)
  = handler_binders_distinct h && binders_distinct body.
Proof. reflexivity. Qed.

Lemma binders_distinct_let_cont_recursive_eq
    (handlers : list (continuation * continuation_handler)) (body : expr) :
  binders_distinct (Let_cont_recursive handlers body)
  = negb (Keyed.is_empty handlers)
    && distinct (map fst handlers)
    && forallb (fun '(_, h) => handler_binders_distinct h) handlers
    && binders_distinct body.
Proof. reflexivity. Qed.

Lemma handler_binders_distinct_eq (params : list variable)
    (metadata : handler_metadata) (handler : expr) :
  handler_binders_distinct (Handler params metadata handler)
  = distinct params && binders_distinct handler.
Proof. reflexivity. Qed.

Lemma code_binders_distinct_eq (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (body : expr) :
  code_binders_distinct (Code params my_closure ret exn metadata body)
  = distinct (my_closure :: params) && negb (Pos.eqb ret exn)
    && binders_distinct body.
Proof. reflexivity. Qed.

Lemma cont_binders_distinct_closure (h : continuation_handler) (vars : env)
    (conts : list (continuation * cont_value))
    (recursive : list (continuation * continuation_handler)) :
  cont_binders_distinct (Closure h vars conts recursive)
  = handler_binders_distinct h
    && forallb (fun '(_, c) => cont_binders_distinct c) conts
    && forallb (fun '(_, h) => handler_binders_distinct h) recursive.
Proof. reflexivity. Qed.

(* A list is not empty exactly when [Keyed.is_empty] says so. *)
Lemma negb_is_empty_iff {A : Type} (l : list A) :
  negb (Keyed.is_empty l) = true <-> l <> [].
Proof.
  destruct l as [ | a l]; cbn; split.
  - intros Hfalse. discriminate Hfalse.
  - intros Hne. exfalso. exact (Hne eq_refl).
  - intros _. discriminate.
  - intros _. reflexivity.
Qed.

(* The check of the handlers of a recursive [Let_cont], read on each. *)
Lemma handlers_binders_distinct_iff
    (handlers : list (continuation * continuation_handler)) :
  forallb (fun '(_, h) => handler_binders_distinct h) handlers = true
  <-> (∀ (k : continuation) (params : list variable)
         (metadata : handler_metadata) (handler : expr),
         (k, Handler params metadata handler) ∈ handlers ->
         distinct params = true ∧ binders_distinct handler = true).
Proof.
  split.
  - intros Hall k params metadata handler Hin.
    apply andb_true_iff. exact (proj1 (forallb_forall _ handlers) Hall _ Hin).
  - intros Hall. apply forallb_forall.
    intros [k [params metadata handler]] Hin.
    exact
      (proj2 (andb_true_iff _ _) (Hall k params metadata handler Hin)).
Qed.

(* The check of one piece of code, read on its parts. *)
Lemma code_binders_distinct_iff (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (body : expr) :
  code_binders_distinct (Code params my_closure ret exn metadata body) = true
  <-> distinct (my_closure :: params) = true
      ∧ ret <> exn
      ∧ binders_distinct body = true.
Proof.
  rewrite code_binders_distinct_eq. split.
  - intros Hcode. apply andb_true_iff in Hcode as [Hcode Hbody].
    apply andb_true_iff in Hcode as [Hdistinct Hne].
    apply negb_true_iff, Pos.eqb_neq in Hne.
    exact (conj Hdistinct (conj Hne Hbody)).
  - intros (Hdistinct & Hne & Hbody). apply Pos.eqb_neq in Hne.
    rewrite Hdistinct, Hne, Hbody. reflexivity.
Qed.

(* ======================================================================== *)
(* From a term to its parts                                                 *)
(* ======================================================================== *)

Theorem binders_distinct_let_set : binders_distinct_let_set_statement.
Proof.
  intros bound_vars function_decls value_slots body.
  exact (andb_true_iff (distinct bound_vars) (binders_distinct body)).
Qed.

Theorem binders_distinct_let_cont : binders_distinct_let_cont_statement.
Proof.
  intros k params metadata handler body.
  rewrite binders_distinct_let_cont_eq, handler_binders_distinct_eq. split.
  - intros Hall. apply andb_true_iff in Hall as [Hh Hbody].
    apply andb_true_iff in Hh as [Hparams Hhandler].
    exact (conj Hparams (conj Hhandler Hbody)).
  - intros (Hparams & Hhandler & Hbody).
    rewrite Hparams, Hhandler, Hbody. reflexivity.
Qed.

Theorem binders_distinct_let_cont_recursive :
  binders_distinct_let_cont_recursive_statement.
Proof.
  intros handlers body. rewrite binders_distinct_let_cont_recursive_eq.
  split.
  - intros Hall. apply andb_true_iff in Hall as [Hall Hbody].
    apply andb_true_iff in Hall as [Hall Hhandlers].
    apply andb_true_iff in Hall as [Hne Hdistinct].
    refine (conj (proj1 (negb_is_empty_iff handlers) Hne) _).
    refine (conj Hdistinct (conj _ Hbody)).
    exact (proj1 (handlers_binders_distinct_iff handlers) Hhandlers).
  - intros (Hne & Hdistinct & Hhandlers & Hbody).
    rewrite (proj2 (negb_is_empty_iff handlers) Hne), Hdistinct,
      (proj2 (handlers_binders_distinct_iff handlers) Hhandlers), Hbody.
    reflexivity.
Qed.

Theorem binders_distinct_let_static : binders_distinct_let_static_statement.
Proof.
  intros bindings body. rewrite binders_distinct_let_static_eq. split.
  - intros Hall. apply andb_true_iff in Hall as [Hbindings Hbody].
    split; [ | exact Hbody ].
    intros id params my_closure ret exn metadata cbody Hin.
    apply (code_binders_distinct_iff params my_closure ret exn metadata).
    exact (proj1 (forallb_forall _ bindings) Hbindings _ Hin).
  - intros [Hcodes Hbody]. apply andb_true_iff. split; [ | exact Hbody ].
    apply forallb_forall.
    intros [id [params my_closure ret exn metadata cbody] | id
           | sym const] Hin;
      [ | reflexivity | reflexivity ].
    exact
      (proj2 (code_binders_distinct_iff params my_closure ret exn metadata
                cbody)
         (Hcodes id params my_closure ret exn metadata cbody Hin)).
Qed.

(* ======================================================================== *)
(* The first state                                                          *)
(* ======================================================================== *)

Theorem unit_starts_binders_distinct :
  unit_starts_binders_distinct_statement.
Proof.
  intros imports e He. unfold state_binders_distinct. simpl_state.
  split; [ exact He | split; reflexivity ].
Qed.

(* ======================================================================== *)
(* What a step is made of                                                   *)
(* ======================================================================== *)

Lemma closure_binders_distinct (h : continuation_handler) (vars : env)
    (conts : list (continuation * cont_value))
    (recursive : list (continuation * continuation_handler)) :
  handler_binders_distinct h = true ->
  forallb (fun '(_, c) => cont_binders_distinct c) conts = true ->
  forallb (fun '(_, h) => handler_binders_distinct h) recursive = true ->
  cont_binders_distinct (Closure h vars conts recursive) = true.
Proof.
  intros Hh Hconts Hrecursive.
  rewrite cont_binders_distinct_closure, Hh, Hconts, Hrecursive.
  reflexivity.
Qed.

(* The closures of handlers that have distinct binders, under a
   continuation environment whose entries have them, with a group of
   handlers that have them. *)
Lemma closures_binders_distinct (vars : env) (conts : cont_env)
    (all handlers : list (continuation * continuation_handler)) :
  forallb (fun '(_, h) => handler_binders_distinct h) all = true ->
  forallb (fun '(_, c) => cont_binders_distinct c) conts = true ->
  forallb (fun '(_, h) => handler_binders_distinct h) handlers = true ->
  forallb (fun '(_, c) => cont_binders_distinct c)
    (map (fun '(k, h) => (k, Closure h vars conts all)) handlers)
  = true.
Proof.
  intros Hall Hconts.
  induction handlers as [ | [k h] handlers IH]; [ intros _; reflexivity | ].
  intros Hhandlers. cbn [map forallb] in Hhandlers |- *.
  apply andb_true_iff in Hhandlers as [Hh Hrest].
  apply andb_true_iff.
  exact (conj (closure_binders_distinct h vars conts all Hh Hconts Hall)
           (IH Hrest)).
Qed.

(* What a continuation name stands for has distinct binders. *)
Lemma resolve_binders_distinct (k : continuation) (conts : cont_env) :
  forallb (fun '(_, c) => cont_binders_distinct c) conts = true ->
  cont_binders_distinct (resolve k conts) = true.
Proof.
  intros Hconts. unfold resolve.
  destruct (lookup k conts) as [c | ] eqn:Hlookup; [ | reflexivity ].
  exact (lookup_forallb cont_binders_distinct k c conts Hconts Hlookup).
Qed.

Lemma with_extra_args_binders_distinct (c : cont_value)
    (extra : list value) :
  cont_binders_distinct c = true ->
  cont_binders_distinct (with_extra_args c extra) = true.
Proof. destruct extra; intros Hc; exact Hc. Qed.

(* A group of static bindings whose code has distinct binders adds only
   such code to the static environment. *)
Lemma eval_static_bindings_binders_distinct (vars : env)
    (bindings : list static_binding) :
  ∀ statics statics' : static_env,
    forallb binding_binders_distinct bindings = true ->
    forallb (fun '(_, c) => code_binders_distinct c) (static_code statics)
    = true ->
    eval_static_bindings vars bindings statics = Some statics' ->
    forallb (fun '(_, c) => code_binders_distinct c) (static_code statics')
    = true.
Proof.
  induction bindings as [ | [id c | id | sym const] bindings IH];
    intros statics statics' Hbindings Hcode;
    cbn [eval_static_bindings forallb] in Hbindings |- *.
  - intros [= <-]. exact Hcode.
  - apply andb_true_iff in Hbindings as [Hc Hrest].
    destruct (lookup id (static_code statics)); [ discriminate | ].
    apply (IH _ statics' Hrest). cbn [static_code forallb].
    apply andb_true_iff. exact (conj Hc Hcode).
  - apply andb_true_iff in Hbindings as [_ Hrest].
    exact (IH statics statics' Hrest Hcode).
  - apply andb_true_iff in Hbindings as [_ Hrest].
    destruct (lookup sym (static_values statics)); [ discriminate | ].
    destruct (eval_static_const vars const); simpl; [ | discriminate ].
    apply (IH _ statics' Hrest). exact Hcode.
Qed.

Lemma code_body_binders_distinct (c : code) :
  code_binders_distinct c = true -> binders_distinct (code_body c) = true.
Proof.
  destruct c as [params my_closure ret exn metadata body].
  rewrite code_binders_distinct_eq. intros Hcode.
  apply andb_true_iff in Hcode as [_ Hbody]. exact Hbody.
Qed.

(* A call lands on a state of distinct binders: the body of code that the
   static environment binds, with two continuations that have distinct
   binders. *)
Lemma code_state_binders_distinct (statics : static_env) (hp : heap)
    (rd : read_record) :
  forallb (fun '(_, c) => code_binders_distinct c) (static_code statics)
  = true ->
  ∀ (called : code_id) (c : code) (callee_vars : env)
    (return_to exn_to : cont_value),
    lookup called (static_code statics) = Some c ->
    cont_binders_distinct return_to = true ->
    cont_binders_distinct exn_to = true ->
    state_binders_distinct
      (State (code_body c) callee_vars
         [(code_return_continuation c, return_to);
          (code_exn_continuation c, exn_to)]
         statics hp rd).
Proof.
  intros Hcode called c callee_vars return_to exn_to Hlookup Hreturn Hexn.
  pose proof
    (lookup_forallb code_binders_distinct called c (static_code statics)
       Hcode Hlookup)
    as Hc.
  unfold state_binders_distinct. simpl_state.
  split; [ exact (code_body_binders_distinct c Hc) | ].
  split; [ | exact Hcode ].
  cbn [forallb]. rewrite Hreturn, Hexn. reflexivity.
Qed.

(* The application of a continuation lands on a state of distinct
   binders: the handler of a closure that has them, under the
   environment that the closure holds and the closures of its group. *)
Lemma handler_state_binders_distinct (statics : static_env) (hp : heap)
    (rd : read_record) :
  forallb (fun '(_, c) => code_binders_distinct c) (static_code statics)
  = true ->
  ∀ (params : list variable) (metadata : handler_metadata) (handler : expr)
    (def_vars : env) (def_conts : cont_env)
    (recursive : list (continuation * continuation_handler))
    (handler_vars : env),
    cont_binders_distinct
      (Closure (Handler params metadata handler) def_vars def_conts
         recursive)
    = true ->
    state_binders_distinct
      (State handler handler_vars
         (rec_closures recursive def_vars def_conts ++ def_conts) statics hp
           rd).
Proof.
  intros Hcode params metadata handler def_vars def_conts recursive
    handler_vars Hclosure.
  rewrite cont_binders_distinct_closure, handler_binders_distinct_eq
    in Hclosure.
  apply andb_true_iff in Hclosure as [Hclosure Hrecursive].
  apply andb_true_iff in Hclosure as [Hh Hdef].
  apply andb_true_iff in Hh as [_ Hhandler].
  unfold state_binders_distinct. simpl_state.
  split; [ exact Hhandler | ]. split; [ | exact Hcode ].
  rewrite forallb_app. apply andb_true_iff. split; [ | exact Hdef ].
  exact (closures_binders_distinct def_vars def_conts recursive recursive
           Hrecursive Hdef Hrecursive).
Qed.

(* ======================================================================== *)
(* A step and a run                                                         *)
(* ======================================================================== *)

Theorem step_keeps_binders_distinct : step_keeps_binders_distinct_statement.
Proof.
  intros s s' (Hexpr & Hconts & Hcode) Hstep.
  rewrite (state_eta s) in Hstep.
  set (vars := state_vars s) in *. set (conts := state_conts s) in *.
  set (statics := state_statics s) in *.
  set (hp := state_heap s) in *. set (rd := state_reads s) in *.
  pose proof (code_state_binders_distinct statics hp rd Hcode) as Hlands_code.
  pose proof (handler_state_binders_distinct statics hp rd Hcode)
    as Hlands_handler.
  destruct (state_expr s)
    as [ x kind d body | xs decls slots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    autorewrite with step in Hstep.
  - (* Let *)
    destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
      [ | discriminate ].
    destruct (kind_eqb (kind_of_value v) kind); [ | discriminate ].
    injection Hstep as <-. exact (conj Hexpr (conj Hconts Hcode)).
  - (* Let_set_of_closures *)
    destruct decls as [ | decl decls]; [ discriminate | ].
    destruct (eval_value_slots vars slots) as [vs | ]; [ | discriminate ].
    destruct (bind_params xs _ vars) as [vars' | ]; [ | discriminate ].
    injection Hstep as <-.
    destruct (proj1 (binders_distinct_let_set _ _ _ _) Hexpr)
      as [_ Hbody].
    exact (conj Hbody (conj Hconts Hcode)).
  - (* Let_static *)
    destruct (eval_static_bindings vars bindings statics) as [statics' | ]
      eqn:Heval; [ | discriminate ].
    injection Hstep as <-. unfold state_binders_distinct. simpl_state.
    rewrite binders_distinct_let_static_eq in Hexpr.
    apply andb_true_iff in Hexpr as [Hbindings Hbody].
    refine (conj Hbody (conj Hconts _)).
    exact (eval_static_bindings_binders_distinct vars bindings statics
             statics' Hbindings Hcode Heval).
  - (* Let_cont_non_recursive *)
    injection Hstep as <-. unfold state_binders_distinct. simpl_state.
    rewrite binders_distinct_let_cont_eq in Hexpr.
    apply andb_true_iff in Hexpr as [Hh Hbody].
    refine (conj Hbody (conj _ Hcode)).
    cbn [forallb]. apply andb_true_iff. split; [ | exact Hconts ].
    exact (closure_binders_distinct h vars conts [] Hh Hconts eq_refl).
  - (* Let_cont_recursive *)
    destruct (handlers_bind_statics handlers); [ discriminate | ].
    injection Hstep as <-. unfold state_binders_distinct. simpl_state.
    rewrite binders_distinct_let_cont_recursive_eq in Hexpr.
    apply andb_true_iff in Hexpr as [Hexpr Hbody].
    apply andb_true_iff in Hexpr as [_ Hhandlers].
    refine (conj Hbody (conj _ Hcode)).
    rewrite forallb_app. apply andb_true_iff. split; [ | exact Hconts ].
    exact (closures_binders_distinct vars conts handlers handlers Hhandlers
             Hconts Hhandlers).
  - (* Apply *)
    pose proof (resolve_binders_distinct (ap_continuation ap) conts Hconts)
      as Hreturn.
    pose proof
      (resolve_binders_distinct (ap_exn_continuation ap) conts Hconts)
      as Hexn.
    destruct (ap_callee ap) as [callee_simple | ] eqn:Hcallee_simple.
    2: {
      destruct (eval_simples vars (ap_args ap)) as [vs | ];
        [ | discriminate ].
      destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
        [ | discriminate ].
      exact
        (call_no_callee_lands statics hp rd
           (fun c => cont_binders_distinct c = true) state_binders_distinct
           (fun kinds return_to => iff_refl _) Hlands_code _ _ _ _ _ _ s'
           Hreturn (with_extra_args_binders_distinct _ extra Hexn) Hstep). }
    destruct (eval_simple vars callee_simple) as [callee | ];
      [ | discriminate ].
    destruct (eval_simples vars (ap_args ap)) as [vs | ]; [ | discriminate ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      [ | discriminate ].
    exact
      (call_function_lands statics hp rd
         (fun c => cont_binders_distinct c = true) state_binders_distinct
         (fun c extra Hc => Hc)
         (fun remaining remaining_arity return_arity return_to exn_to =>
            andb_true_iff (cont_binders_distinct return_to)
              (cont_binders_distinct exn_to))
         (fun kinds return_to => iff_refl _) Hlands_code Hlands_handler
         _ _ _ _ _ _ _ s' Hreturn
         (with_extra_args_binders_distinct _ extra Hexn) Hstep).
  - (* Apply_cont *)
    destruct (eval_simples vars (ac_args ac)) as [vs | ]; [ | discriminate ].
    unfold apply_continuation in Hstep.
    exact
      (apply_cont_value_lands statics hp rd
         (fun c => cont_binders_distinct c = true) state_binders_distinct
         (fun c extra Hc => Hc)
         (fun remaining remaining_arity return_arity return_to exn_to =>
            andb_true_iff (cont_binders_distinct return_to)
              (cont_binders_distinct exn_to))
         (fun kinds return_to => iff_refl _) Hlands_code Hlands_handler
         _ vs s' (resolve_binders_distinct _ conts Hconts) Hstep).
  - (* Switch *)
    destruct (eval_simple vars scrutinee) as [v | ]; [ | discriminate ].
    destruct (naked_immediate_of_value v) as [i | ]; [ | discriminate ].
    destruct (find_arm i arms) as [ac | ]; [ | discriminate ].
    injection Hstep as <-. exact (conj eq_refl (conj Hconts Hcode)).
  - (* Invalid *)
    discriminate.
Qed.

Theorem run_keeps_binders_distinct : run_keeps_binders_distinct_statement.
Proof.
  intros n. induction n as [ | n IH]; intros s s' Hinv; simpl.
  - intros [= <-]. exact Hinv.
  - destruct (step s) as [next | k vs hp rd | ] eqn:Hstep; try discriminate.
    exact (IH next s' (step_keeps_binders_distinct s next Hinv Hstep)).
Qed.
