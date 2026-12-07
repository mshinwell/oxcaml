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

(* CR mshinwell: this file applies and follows lemmas of the model's
   FlambdaSemanticsLawsProofs.v. FOLLOWED: [call_code_statics],
   [run_call_statics] and [apply_cont_value_statics], which say that
   a call and the application of a continuation keep the static
   environment. The lemmas [call_code_binds_none],
   [run_call_binds_none] and [apply_cont_value_binds_none] here are
   their proofs with a property of the next state for the equation:
   the same induction, the same cases, and tactic lines of that file.
   The nine lemmas of the step of each construct are applied,
   [step_let_exec], [step_let_set_of_closures], [step_let_static],
   [step_let_cont_non_recursive], [step_let_cont_recursive],
   [step_apply], [step_apply_cont], [step_switch] and [step_invalid],
   and the proofs of [step_binds_none] and of [apply_step_cases] go
   by the cases that their statements name, with lines of that file.
   It applies twenty-one more lemmas of that file by name:
   [apply_cont_value_over_application], [apply_cont_value_statics],
   [call_code_cases], [call_code_step], [call_function_statics],
   [call_no_callee_eq], [call_no_callee_statics],
   [closure_not_partial], [cont_value_over_ind], [kinds_eqb_eq],
   [resolve_head], [resolve_other], [run_add], [run_succ],
   [shape_calls_code_bound], [shape_of_call_arities],
   [shape_of_call_calls], [shape_of_call_closure],
   [shape_of_no_callee_call_code_bound],
   [shape_of_no_callee_call_some] and [step_undefined_wrong]. One of
   the twenty-one is named above, where a proof here goes as its
   proof ([apply_cont_value_statics]); the twenty others are applied
   and not followed. It names two definitions of that file,
   [shape_arities] and [shape_code_bound]. That
   file has the head of the compiler's licence (LGPL-2.1
   with the special exception on linking, the file LICENSE at the
   root of this repository): its head says that parts of it are
   written after parts of two files of the compiler, and lists them
   (lemmas of the load of a field of a tuple, and the statement of
   [detuple_cases]). None of the lemmas named here is among those
   parts. The head above is the MIT head of this folder. Which notice
   should this file carry? *)

(* The proofs of the statements of FlambdaModelCallsSpec.v. This file
   names the model only; it moves to the model's folder later.
   Nothing here needs review.

   A state that binds nothing static, in its term and in what its
   continuations stand for ([state_binds_none]), steps to such a
   state with the same static environment ([step_binds_none]). The
   invariant has the form of FlambdaSemanticsLawsSpec.cont_values_all;
   [cont_known] of the model's FlambdaHoistStaticsProofs.v and
   FlambdaHoistCodeProofs.v is a recursion of the same form, for
   other properties. The model has that a step changes the static
   environment at a [Let_static] only ([step_statics] of its
   FlambdaSharedReadsProofs.v, [step_static_env] of its
   FlambdaCodeVersionsProofs.v); [step_binds_none] keeps the
   invariant of the continuations too. So a term that binds nothing
   static leaves the static environment of its start. A call leaves
   by one of its two continuations: it is [leaves_by_free] of
   FlambdaModelExitsProofs.v at a call. What a call returns: a run
   from a continuation environment that comes to an exit is the run
   of the term alone and then, in the steps that are left, what the
   environment binds the continuation of the exit to, applied to the
   world of that exit ([exit_from_base], which applies [run_under],
   [exit_under] and [wrong_under] of the model's
   FlambdaRunUnderProofs.v, and says the steps that are left with
   [run_on] of its FlambdaForwardProofs.v); the body of closed code
   leaves by the two continuations of the code only
   ([code_exit_cont]), and the code that a closed static environment
   binds is closed ([lookup_code_closed] of the model's
   FlambdaScopeProofs.v, whose premise is that condition under
   another name); and an induction on the number of steps follows a
   return through what is left of an over-application, which is a
   call again ([call_returns_kinds]). The way down: an
   exit of a call has the static environment of the start and values
   in range, and the premise gives the start of the use. Parameters
   defined give a start one variable at a time ([starts_params],
   which follows add_definitions_of_params_env_satisfies_strictly of
   the model's FlambdaTypingEnvRefinementProofs.v, with the valuation
   kept, and applies [starts_defined]); and a name that the
   environment knows is known as each variable is defined
   ([defined_keeps_known]). The way up: two calls with the same first
   step end alike ([ends_step]).

   THE SECOND PART. A call with two other continuations, run alone,
   has the first step of the call under an environment that sends
   its two continuations to the others ([renamed_step]); so it ends
   as the call does, with the two continuations renamed in the world
   of the exit ([renamed_ends], by [under_ends], [under_ended] and
   [under_wrong_alone] of FlambdaModelExitsProofs.v). The call under
   a new continuation ends as the call does where the new handler
   accepts what the call returns, and goes wrong where it does not
   ([call_under_new_ends], by [let_cont_alone] and [apply_cont_alone]
   of that file; the handler gives back the values that the machine
   bound its parameters to: [eval_params_bound] of the model's
   FlambdaWrapReturnsProofs.v, [bind_params_some] of its
   FlambdaInlineProofs.v). The environment of parameters: a parameter
   given a type is [starts_typed] of FlambdaModelExitsProofs.v at the
   value that the machine bound it to ([eval_simples_nth] of the
   model's FlambdaUnboxParamsProofs.v); the parameters that are
   defined may occur in terms ([add_variable_definition_in_scope] of
   the model's FlambdaTypingEnvRefinementProofs.v and
   [not_bound_not_in_scope] of its FlambdaTypingEnvOperationsProofs.v,
   one variable at a time). The variables that an environment does
   not know are those above every variable of its list of names
   ([mem_var_is_bound] of the model's
   FlambdaTypingEnvInvariantProofs.v). A call made direct: a call
   that has a shape, of a closure of the code named, has the shape
   of the direct call of that code ([shape_of_call_made_direct], by
   [closure_not_partial] and [shape_of_call_closure] of the model's
   FlambdaSemanticsLawsProofs.v and the cases of
   FlambdaSemanticsCallSpec.shape_of_closure_call). The exits shown for
   a handler that states less: the premise gives that the other
   handler accepts the exit, and the uses show it
   ([exits_shown_accepted]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode FlambdaKind
  FlambdaContainerTypesSpec FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsSpec FlambdaSemanticsLawsProofs FlambdaSubkindSpec
  FlambdaExitWorldSpec FlambdaExitWorldProofs FlambdaBindersSpec
  FlambdaBindersProofs FlambdaRunUnderSpec FlambdaRunUnderProofs
  FlambdaNominalSpec FlambdaFreeNamesSpec FlambdaFreeNamesProofs
  FlambdaWellFormedSpec FlambdaRangeSpec FlambdaRangeProofs.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs.
From OxCamlFlambda2Types Require Import FlambdaTypingEnvOperationsProofs
  FlambdaTypingEnvRefinementProofs.
From OxCamlFlambda2 Require FlambdaInlineProofs FlambdaForwardProofs
  FlambdaScopeProofs FlambdaWrapReturnsProofs FlambdaUnboxParamsProofs.
From OxCamlFlambda2Types Require FlambdaSimplifyApplySpec.
From SimplifyAgainstModel Require Import FlambdaModelParamsDroppedSpec
  FlambdaModelTagsSpec FlambdaModelExitsSpec FlambdaModelExitsProofs
  FlambdaModelCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* A state that binds nothing static                                        *)
(* ======================================================================== *)

(* What a continuation stands for binds nothing static: the handler of
   a closure, the handlers defined with it and the continuations that
   it keeps do not. *)
Fixpoint cont_binds_none (c : cont_value) : Prop :=
  match c with
  | Outer _ => True
  | Closure h _ conts recursive =>
    handler_binds_statics h = false
    ∧ handlers_bind_statics recursive = false
    ∧ fold_right (fun binding rest => cont_binds_none (snd binding) ∧ rest) True
        conts
  | Extra_args c _ => cont_binds_none c
  | Over_application _ _ _ return_to exn_to =>
    cont_binds_none return_to ∧ cont_binds_none exn_to
  | Return_at _ return_to => cont_binds_none return_to
  end.

Definition conts_bind_none (conts : cont_env) : Prop :=
  fold_right (fun binding rest => cont_binds_none (snd binding) ∧ rest) True
    conts.

Definition state_binds_none (s : state) : Prop :=
  binds_statics (state_expr s) = false ∧ conts_bind_none (state_conts s).

Lemma conts_bind_none_resolve (k : continuation) (conts : cont_env) :
  conts_bind_none conts -> cont_binds_none (resolve k conts).
Proof.
  induction conts as [ | [k' c] conts IH]; intros Hnone.
  - exact I.
  - destruct Hnone as [Hc Hrest]. unfold resolve.
    destruct (Pos.eq_dec k k') as [-> | Hne].
    + rewrite lookup_head. exact Hc.
    + rewrite lookup_other by exact Hne. exact (IH Hrest).
Qed.

Lemma conts_bind_none_app (conts conts' : cont_env) :
  conts_bind_none conts ->
  conts_bind_none conts' ->
  conts_bind_none (conts ++ conts').
Proof.
  intros Hnone Hnone'. induction conts as [ | binding conts IH]; simpl.
  - exact Hnone'.
  - destruct Hnone as [Hc Hrest]. split; [ exact Hc | exact (IH Hrest) ].
Qed.

Lemma handlers_bind_none_each
    (handlers : list (continuation * continuation_handler))
    (k : continuation) (h : continuation_handler) :
  handlers_bind_statics handlers = false ->
  (k, h) ∈ handlers ->
  handler_binds_statics h = false.
Proof.
  intros Hnone Hin.
  destruct (handler_binds_statics h) eqn:Hbinds; [ exfalso | reflexivity ].
  unfold handlers_bind_statics in Hnone.
  assert (Hsome :
    existsb (fun '(_, h0) => handler_binds_statics h0) handlers = true).
  { apply existsb_exists. exists (k, h). split; [ exact Hin | exact Hbinds ]. }
  rewrite Hsome in Hnone. discriminate Hnone.
Qed.

Lemma rec_closures_bind_none
    (recursive : list (continuation * continuation_handler)) (vars : env)
    (conts : cont_env) :
  handlers_bind_statics recursive = false ->
  conts_bind_none conts ->
  conts_bind_none (rec_closures recursive vars conts).
Proof.
  intros Hrecursive Hconts. unfold rec_closures.
  assert (Hpart :
    ∀ handlers : list (continuation * continuation_handler),
      (∀ (k : continuation) (h : continuation_handler),
        (k, h) ∈ handlers -> handler_binds_statics h = false) ->
      conts_bind_none
        (map (fun '(k, h) => (k, Closure h vars conts recursive)) handlers)).
  { induction handlers as [ | [k h] handlers IH]; intros Heach; simpl.
    - exact I.
    - split.
      + split; [ exact (Heach k h (or_introl eq_refl)) | ].
        split; [ exact Hrecursive | exact Hconts ].
      + apply IH. intros k' h' Hin. exact (Heach k' h' (or_intror Hin)). }
  apply Hpart. intros k h Hin.
  exact (handlers_bind_none_each recursive k h Hrecursive Hin).
Qed.

Lemma call_code_binds_none (closure : value) (c : code) (vs : list value)
    (args_arity return_arity : arity) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (s' : state) :
  cont_binds_none return_to ->
  cont_binds_none exn_to ->
  call_code closure c vs args_arity return_arity return_to exn_to statics hp rd
  = Step s' ->
  state_binds_none s'.
Proof.
  intros Hreturn Hexn Hstep.
  apply call_code_step in Hstep
    as (callee_vars & Hnone & _ & _ & _ & _ & ->).
  split; [ exact Hnone | ].
  split; [ exact Hreturn | split; [ exact Hexn | exact I ] ].
Qed.

Lemma run_call_binds_none (return_partial : value -> step_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record) (s' : state) :
  (∀ partial : value,
    return_partial partial = Step s' -> state_binds_none s') ->
  cont_binds_none return_to ->
  cont_binds_none exn_to ->
  run_call return_partial shape return_arity return_to exn_to statics hp rd
  = Step s' ->
  state_binds_none s'.
Proof.
  intros Hpartial Hreturn Hexn.
  destruct shape
    as [[closure c vs args_arity
        | closure c vs remaining args_arity remaining_arity | partial] | ];
    simpl.
  - exact (call_code_binds_none _ _ _ _ _ _ _ _ _ _ _ Hreturn Hexn).
  - apply call_code_binds_none; [ split; assumption | exact Hexn ].
  - apply Hpartial.
  - discriminate.
Qed.

Lemma apply_cont_value_binds_none (c : cont_value) :
  cont_binds_none c ->
  ∀ (vs : list value) (statics : static_env) (hp : heap) (rd : read_record)
    (s' : state),
    apply_cont_value c vs statics hp rd = Step s' -> state_binds_none s'.
Proof.
  induction c
    as [[params metadata handler] def_vars def_conts recursive | k
       | c IH extra
       | remaining remaining_arity return_arity return_to exn_to IHreturn _
       | kinds return_to IHreturn]
    using cont_value_over_ind;
    intros Hnone vs statics hp rd s' Hstep.
  - simpl in Hstep.
    destruct (kinds_eqb (map kind_of_value vs) (hm_params_kinds metadata));
      [ | discriminate ].
    destruct (values_of_subkinds _ vs (hm_params_subkinds metadata));
      [ | discriminate ].
    destruct (bind_params params vs def_vars); [ | discriminate ].
    injection Hstep as <-. destruct Hnone as (Hhandler & Hrecursive & Hconts).
    split; [ exact Hhandler | ].
    apply conts_bind_none_app; [ | exact Hconts ].
    exact
      (rec_closures_bind_none recursive def_vars def_conts Hrecursive Hconts).
  - discriminate.
  - exact (IH Hnone _ _ _ _ _ Hstep).
  - rewrite apply_cont_value_over_application in Hstep.
    destruct vs as [ | v [ | v' vs]]; [ discriminate | | discriminate ].
    unfold call_function in Hstep. destruct Hnone as [Hreturn Hexn].
    apply run_call_binds_none in Hstep;
      [ exact Hstep | | exact Hreturn | exact Hexn ].
    intros partial. apply (IHreturn Hreturn).
  - simpl in Hstep.
    destruct (kinds_eqb (map kind_of_value vs) kinds); [ | discriminate ].
    exact (IHreturn Hnone _ _ _ _ _ Hstep).
Qed.

(* A group of static bindings none of which binds leaves the static
   environment as it is. *)
Lemma eval_static_bindings_none (vars : env)
    (bindings : list static_binding) (statics : static_env) :
  existsb binding_binds bindings = false ->
  eval_static_bindings vars bindings statics = Some statics.
Proof.
  induction bindings as [ | [id c | id | s const] bindings IH]; simpl;
    intros Hnone; try discriminate Hnone.
  - reflexivity.
  - exact (IH Hnone).
Qed.

Lemma with_extra_args_binds_none (c : cont_value) (extra : list value) :
  cont_binds_none c -> cont_binds_none (with_extra_args c extra).
Proof. intros Hnone. destruct extra; exact Hnone. Qed.

(* A step of a state that binds nothing static: the next state binds
   nothing static, and has the same static environment. *)
Lemma step_binds_none (s s' : state) :
  state_binds_none s ->
  step s = Step s' ->
  state_binds_none s' ∧ state_statics s' = state_statics s.
Proof.
  destruct s as [e vars conts statics hp rd]. intros [Hbinds Hconts] Hstep.
  simpl in Hbinds, Hconts.
  destruct e
    as [x kind d body | bound_vars function_decls value_slots body
       | bindings body | k h body | handlers body | ap | ac
       | scrutinee arms | ].
  - rewrite step_let_exec in Hstep. simpl in Hbinds.
    destruct (exec_named statics hp rd vars d) as [[[v hp'] rd'] | ];
      [ | discriminate Hstep ].
    destruct (kind_eqb (kind_of_value v) kind); [ | discriminate Hstep ].
    injection Hstep as <-. split; [ split; assumption | reflexivity ].
  - rewrite step_let_set_of_closures in Hstep. simpl in Hbinds.
    destruct function_decls as [ | decl function_decls];
      [ discriminate Hstep | ].
    destruct (eval_value_slots vars value_slots) as [vs | ];
      [ | discriminate Hstep ].
    destruct (bind_params bound_vars _ vars) as [vars' | ];
      [ | discriminate Hstep ].
    injection Hstep as <-. split; [ split; assumption | reflexivity ].
  - rewrite step_let_static in Hstep. simpl in Hbinds.
    apply orb_false_iff in Hbinds as [Hnone Hbody].
    rewrite (eval_static_bindings_none vars bindings statics Hnone) in Hstep.
    injection Hstep as <-. split; [ split; assumption | reflexivity ].
  - rewrite step_let_cont_non_recursive in Hstep. simpl in Hbinds.
    apply orb_false_iff in Hbinds as [Hhandler Hbody].
    injection Hstep as <-. split; [ | reflexivity ].
    split; [ exact Hbody | ].
    split; [ | exact Hconts ].
    split; [ exact Hhandler | split; [ reflexivity | exact Hconts ] ].
  - rewrite step_let_cont_recursive in Hstep. simpl in Hbinds.
    apply orb_false_iff in Hbinds as [Hhandlers Hbody].
    change (handlers_bind_statics handlers = false) in Hhandlers.
    rewrite Hhandlers in Hstep. injection Hstep as <-.
    split; [ | reflexivity ]. split; [ exact Hbody | ].
    apply conts_bind_none_app; [ | exact Hconts ].
    exact (rec_closures_bind_none handlers vars conts Hhandlers Hconts).
  - rewrite step_apply in Hstep.
    destruct (ap_callee ap) as [callee_simple | ].
    + destruct (eval_simple vars callee_simple) as [callee | ];
        [ | discriminate Hstep ].
      destruct (eval_simples vars (ap_args ap)) as [vs | ];
        [ | discriminate Hstep ].
      destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
        [ | discriminate Hstep ].
      split; [ | exact (call_function_statics _ _ _ _ _ _ _ _ _ _ _ Hstep) ].
      unfold call_function in Hstep.
      apply run_call_binds_none in Hstep; [ exact Hstep | | | ].
      * intros partial.
        exact
          (apply_cont_value_binds_none _
             (conts_bind_none_resolve _ conts Hconts) _ _ _ _ _).
      * exact (conts_bind_none_resolve _ conts Hconts).
      * exact
          (with_extra_args_binds_none _ _
             (conts_bind_none_resolve _ conts Hconts)).
    + destruct (eval_simples vars (ap_args ap)) as [vs | ];
        [ | discriminate Hstep ].
      destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
        [ | discriminate Hstep ].
      split; [ | exact (call_no_callee_statics _ _ _ _ _ _ _ _ _ _ Hstep) ].
      rewrite call_no_callee_eq in Hstep.
      apply run_call_binds_none in Hstep; [ exact Hstep | | | ].
      * intros partial Hpartial. discriminate Hpartial.
      * exact (conts_bind_none_resolve _ conts Hconts).
      * exact
          (with_extra_args_binds_none _ _
             (conts_bind_none_resolve _ conts Hconts)).
  - rewrite step_apply_cont in Hstep.
    destruct (eval_simples vars (ac_args ac)) as [vs | ];
      [ | discriminate Hstep ].
    unfold apply_continuation in Hstep.
    split; [ | exact (apply_cont_value_statics _ _ _ _ _ _ Hstep) ].
    exact
      (apply_cont_value_binds_none _ (conts_bind_none_resolve _ conts Hconts)
         _ _ _ _ _ Hstep).
  - rewrite step_switch in Hstep.
    destruct (eval_simple vars scrutinee) as [v | ]; [ | discriminate Hstep ].
    destruct (naked_immediate_of_value v) as [i | ]; [ | discriminate Hstep ].
    destruct (find_arm i arms) as [ac | ]; [ | discriminate Hstep ].
    injection Hstep as <-.
    split; [ split; [ reflexivity | exact Hconts ] | reflexivity ].
  - rewrite step_invalid in Hstep. discriminate Hstep.
Qed.

Lemma run_binds_none (n : nat) :
  ∀ s last : state,
    state_binds_none s ->
    run n s = Step last ->
    state_binds_none last ∧ state_statics last = state_statics s.
Proof.
  induction n as [ | n IH]; intros s last Hnone Hrun.
  - injection Hrun as <-. split; [ exact Hnone | reflexivity ].
  - rewrite run_succ in Hrun.
    destruct (step s) as [s' | k vs hp rd | ] eqn:Hstep;
      [ | discriminate Hrun | discriminate Hrun ].
    destruct (step_binds_none s s' Hnone Hstep) as [Hnone' Hstatics].
    destruct (IH s' last Hnone' Hrun) as [Hlast Hstatics'].
    split; [ exact Hlast | exact (eq_trans Hstatics' Hstatics) ].
Qed.

Theorem quiet_keeps_statics : quiet_keeps_statics_statement.
Proof.
  intros e vars statics hp rd w Hbinds (n & last & Hrun & _ & Hlast).
  destruct
    (run_binds_none n (alone e vars statics hp rd) last (conj Hbinds I) Hrun)
    as [_ Hstatics].
  rewrite <- Hlast. exact Hstatics.
Qed.

(* ======================================================================== *)
(* A call leaves by its two continuations                                   *)
(* ======================================================================== *)

Theorem apply_leaves_by : apply_leaves_by_statement.
Proof.
  intros ap vars statics hp rd w Hstatics Hw.
  destruct (Pos.eq_dec (exit_cont w) (ap_continuation ap)) as [Heq | Hne];
    [ left; exact Heq | right ].
  destruct (Pos.eq_dec (exit_cont w) (ap_exn_continuation ap))
    as [Heq | Hne']; [ exact Heq | exfalso ].
  apply
    (leaves_by_free (Apply ap) vars statics hp rd w (exit_cont w) eq_refl
       Hstatics);
    [ | exact Hw | reflexivity ].
  intros [Hfree | Hfree]; [ exact (Hne Hfree) | exact (Hne' Hfree) ].
Qed.

(* ======================================================================== *)
(* What a call returns                                                      *)
(* ======================================================================== *)

(* A run from a continuation environment that comes to an exit: the
   term run alone exits, in fewer steps, and what the environment
   binds the continuation of that exit to, applied to its world and
   run on (FlambdaForwardProofs.run_on of the model), comes to the
   exit in the steps that are left. *)
Lemma exit_from_base (base : cont_env) (e : expr) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (n : nat)
    (k : continuation) (vs : list value) (hp' : heap) (rd' : read_record) :
  code_closed e = true ->
  static_code_closed statics ->
  run n (State e vars base statics hp rd) = Exit k vs hp' rd' ->
  ∃ (w : exit_world) (m : nat),
    exits_world (alone e vars statics hp rd) w
    ∧ m < n
    ∧ FlambdaForwardProofs.run_on m
        (apply_cont_value (resolve (exit_cont w) base) (exit_values w)
           (exit_statics w) (exit_heap w) (exit_reads w))
      = Exit k vs hp' rd'.
Proof.
  intros Hcode Hstatics Hrun.
  destruct (run n (State e vars [] statics hp rd))
    as [s | k1 vs1 hp1 rd1 | ] eqn:Halone.
  - destruct (run_under base e vars statics hp rd n s Hcode Hstatics Halone)
      as (s' & Hrun' & _).
    rewrite Hrun' in Hrun. discriminate Hrun.
  - destruct (run_exit_last n _ k1 vs1 hp1 rd1 Halone)
      as (m & last & Hm & Hlast).
    assert (Hlt : m < n).
    { destruct (Nat.le_gt_cases n m) as [Hle | Hgt]; [ exfalso | exact Hgt ].
      replace m with (n + (m - n)) in Hm by lia.
      rewrite run_add, Halone in Hm. discriminate Hm. }
    destruct
      (exit_under base e vars statics hp rd m last k1 vs1 hp1 rd1 Hcode
         Hstatics Hm Hlast)
      as (last' & Hrun' & _ & Hstep').
    exists (Exit_world k1 vs1 (state_statics last) hp1 rd1), (n - m - 1).
    split; [ exists m, last; split; [ exact Hm | split; [ exact Hlast | ] ] | ].
    { reflexivity. }
    split; [ lia | ].
    simpl. rewrite <- Hstep', <- FlambdaForwardProofs.run_succ_on.
    replace n with (m + S (n - m - 1)) in Hrun by lia.
    rewrite run_add, Hrun' in Hrun. exact Hrun.
  - rewrite (wrong_under base e vars statics hp rd n Hcode Hstatics Halone)
      in Hrun.
    discriminate Hrun.
Qed.

(* What a continuation stands for leaves by [k], whatever it is
   applied to. *)
Definition leaves_to (k : continuation) (c : cont_value) : Prop :=
  ∀ (vs : list value) (statics : static_env) (hp : heap) (rd : read_record),
    ∃ vs' : list value, apply_cont_value c vs statics hp rd = Exit k vs' hp rd.

Lemma with_extra_args_leaves (k : continuation) (extra : list value) :
  leaves_to k (with_extra_args (Outer k) extra).
Proof.
  intros vs statics hp rd.
  destruct extra as [ | v extra]; simpl; eexists; reflexivity.
Qed.

Lemma apply_cont_value_return_at (kinds : list flambda_kind)
    (return_to : cont_value) (vs : list value) (statics : static_env)
    (hp : heap) (rd : read_record) :
  apply_cont_value (Return_at kinds return_to) vs statics hp rd
  = if kinds_eqb (map kind_of_value vs) kinds
    then apply_cont_value return_to vs statics hp rd
    else Undefined.
Proof. reflexivity. Qed.

(* The body of closed code, run alone, leaves by the return
   continuation of the code or by its exception continuation. *)
Lemma code_exit_cont (c : code) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) (w : exit_world) :
  code_is_closed c = true ->
  static_code_closed statics ->
  exits_world (alone (code_body c) vars statics hp rd) w ->
  exit_cont w = code_return_continuation c
  ∨ (exit_cont w <> code_return_continuation c
     ∧ exit_cont w = code_exn_continuation c).
Proof.
  intros Hclosed Hstatics Hw.
  apply closed_code in Hclosed as [Hnames Hcode].
  unfold names_among in Hnames. apply andb_true_iff in Hnames as [_ Hconts].
  destruct (Pos.eq_dec (exit_cont w) (code_return_continuation c))
    as [Heq | Hne]; [ left; exact Heq | right ].
  split; [ exact Hne | ].
  destruct (Pos.eq_dec (exit_cont w) (code_exn_continuation c))
    as [Heq | Hne']; [ exact Heq | exfalso ].
  apply
    (leaves_by_free (code_body c) vars statics hp rd w (exit_cont w) Hcode
       Hstatics);
    [ | exact Hw | reflexivity ].
  intros Hfree. apply cont_free_among in Hfree.
  pose proof (all_among_among _ _ _ Hconts Hfree) as Hamong.
  apply among_In in Hamong.
  destruct Hamong as [Heq | [Heq | []]]; congruence.
Qed.

(* What the body of code that a call runs does where it leaves: an
   exit by [k] in [n] steps has come through the return continuation
   of the code, with values of the kinds that it tests, in fewer
   steps than [n] that are left. *)
Lemma called_code_exit (k exn_k : continuation) (c : code) (callee_vars : env)
    (kinds : list flambda_kind) (return_to exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (n : nat)
    (vs : list value) (hp' : heap) (rd' : read_record) :
  k <> exn_k ->
  code_is_closed c = true ->
  static_code_closed statics ->
  binds_statics (code_body c) = false ->
  leaves_to exn_k exn_to ->
  run n
    (State (code_body c) callee_vars
       [(code_return_continuation c, Return_at kinds return_to);
        (code_exn_continuation c, exn_to)]
       statics hp rd)
  = Exit k vs hp' rd' ->
  ∃ (returned : list value) (hp1 : heap) (rd1 : read_record) (m : nat),
    m < n
    ∧ map kind_of_value returned = kinds
    ∧ FlambdaForwardProofs.run_on m
        (apply_cont_value return_to returned statics hp1 rd1)
      = Exit k vs hp' rd'.
Proof.
  intros Hne Hclosed Hstatics Hnone Hexn Hrun.
  pose proof (proj1 (closed_code c) Hclosed) as [_ Hcode].
  destruct (exit_from_base _ _ _ _ _ _ _ _ _ _ _ Hcode Hstatics Hrun)
    as (w & m & Hw & Hlt & Hafter).
  pose proof (quiet_keeps_statics _ _ _ _ _ w Hnone Hw) as Hsame.
  rewrite Hsame in Hafter.
  destruct (code_exit_cont c _ _ _ _ w Hclosed Hstatics Hw)
    as [Hret | [Hnot Hexn_c]].
  - rewrite Hret in Hafter. unfold resolve in Hafter.
    rewrite lookup_head, apply_cont_value_return_at in Hafter.
    destruct (kinds_eqb (map kind_of_value (exit_values w)) kinds) eqn:Hkinds;
      [ | discriminate Hafter ].
    exists (exit_values w), (exit_heap w), (exit_reads w), m.
    split; [ exact Hlt | ].
    split; [ exact (proj1 (kinds_eqb_eq _ _) Hkinds) | exact Hafter ].
  - exfalso. rewrite Hexn_c in Hafter, Hnot. unfold resolve in Hafter.
    rewrite lookup_other, lookup_head in Hafter by exact Hnot.
    destruct (Hexn (exit_values w) statics (exit_heap w) (exit_reads w))
      as [vs' Hleaves].
    rewrite Hleaves in Hafter. injection Hafter as Hk _ _ _.
    exact (Hne (eq_sym Hk)).
Qed.

(* A call that returns to a way out [k], and whose exception
   continuation leaves by another, comes to an exit by [k] only with
   values of the kinds of its return arity. By induction on the
   number of steps: the call that what is left of an over-application
   makes is such a call again. *)
Lemma call_returns_kinds (k exn_k : continuation) :
  k <> exn_k ->
  ∀ (n : nat) (return_partial : value -> step_result)
    (shape : option call_shape) (return_arity : arity) (exn_to : cont_value)
    (statics : static_env) (hp : heap) (rd : read_record) (vs : list value)
    (hp' : heap) (rd' : read_record),
    static_code_closed statics ->
    leaves_to exn_k exn_to ->
    shape_arities return_arity shape ->
    shape_code_bound statics shape ->
    (∀ partial : value,
      return_partial partial = Exit k [partial] hp rd
      ∨ return_partial partial = Undefined) ->
    FlambdaForwardProofs.run_on n
      (run_call return_partial shape return_arity (Outer k) exn_to statics hp
         rd)
    = Exit k vs hp' rd' ->
    map kind_of_value vs = unarize return_arity.
Proof.
  intros Hne n. induction n as [n IH] using lt_wf_ind.
  intros return_partial shape return_arity exn_to statics hp rd vs hp' rd'
    Hstatics Hexn Harities Hbound Hpartial Hrun.
  destruct shape
    as [[closure c args args_arity
        | closure c args remaining args_arity remaining_arity | partial] | ];
    simpl in Hrun, Harities, Hbound.
  - destruct Hbound as [called Hcalled].
    destruct
      (call_code_cases closure c args args_arity return_arity statics hp rd)
      as [Hcall | [callee_vars Hcall]];
      [ rewrite Hcall in Hrun; discriminate Hrun | ].
    pose proof (Hcall (Outer k) exn_to) as Hstep. rewrite Hstep in Hrun.
    apply call_code_step in Hstep as (callee_vars' & Hnone & _).
    destruct
      (called_code_exit k exn_k c callee_vars _ _ _ statics hp rd n vs hp' rd'
         Hne
         (FlambdaScopeProofs.lookup_code_closed statics called c Hstatics
            Hcalled)
         Hstatics Hnone Hexn Hrun)
      as (returned & hp1 & rd1 & m & _ & Hkinds & Hafter).
    injection Hafter as <- _ _. exact Hkinds.
  - destruct Hbound as [called Hcalled].
    destruct
      (call_code_cases closure c args args_arity (code_result_arity c) statics
         hp rd)
      as [Hcall | [callee_vars Hcall]];
      [ rewrite Hcall in Hrun; discriminate Hrun | ].
    pose proof
      (Hcall
         (Over_application remaining remaining_arity return_arity (Outer k)
            exn_to)
         exn_to)
      as Hstep.
    rewrite Hstep in Hrun.
    apply call_code_step in Hstep as (callee_vars' & Hnone & _).
    destruct
      (called_code_exit k exn_k c callee_vars _ _ _ statics hp rd n vs hp' rd'
         Hne
         (FlambdaScopeProofs.lookup_code_closed statics called c Hstatics
            Hcalled)
         Hstatics Hnone Hexn Hrun)
      as (returned & hp1 & rd1 & m & Hlt & _ & Hafter).
    rewrite apply_cont_value_over_application in Hafter.
    destruct returned as [ | v [ | v' returned]];
      [ discriminate Hafter | | discriminate Hafter ].
    unfold call_function in Hafter.
    apply
      (IH m Hlt
         (fun partial => apply_cont_value (Outer k) [partial] statics hp1 rd1)
         (shape_of_call statics v Indirect_unknown_arity remaining
            remaining_arity return_arity)
         return_arity exn_to statics hp1 rd1 vs hp' rd' Hstatics Hexn
         (shape_of_call_arities _ _ _ _ _ _)
         (shape_calls_code_bound _ _ _ (shape_of_call_calls _ _ _ _ _ _)));
      [ | exact Hafter ].
    intros partial. left. reflexivity.
  - destruct Harities as [-> Hkind].
    destruct (Hpartial partial) as [Hgiven | Hgiven]; rewrite Hgiven in Hrun;
      [ | discriminate Hrun ].
    injection Hrun as <- _ _. simpl. rewrite Hkind. reflexivity.
  - discriminate Hrun.
Qed.

(* The step of a call, where it is not undefined for an argument that
   has no value: what a shape of call runs to, with the two
   continuations of the call. *)
Lemma apply_step_cases (ap : apply_expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  step (State (Apply ap) vars conts statics hp rd) = Undefined
  ∨ ∃ (return_partial : value -> step_result) (shape : option call_shape)
      (extra : list value),
      step (State (Apply ap) vars conts statics hp rd)
      = run_call return_partial shape (ap_return_arity ap)
          (resolve (ap_continuation ap) conts)
          (with_extra_args (resolve (ap_exn_continuation ap) conts) extra)
          statics hp rd
      ∧ shape_arities (ap_return_arity ap) shape
      ∧ shape_code_bound statics shape
      ∧ ∀ partial : value,
          return_partial partial
          = apply_cont_value (resolve (ap_continuation ap) conts) [partial]
              statics hp rd
          ∨ return_partial partial = Undefined.
Proof.
  rewrite step_apply.
  destruct (ap_callee ap) as [callee_simple | ].
  - destruct (eval_simple vars callee_simple) as [callee | ];
      [ | left; reflexivity ].
    destruct (eval_simples vars (ap_args ap)) as [vs | ];
      [ | left; reflexivity ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      [ | left; reflexivity ].
    right. eexists _, _, extra. split; [ reflexivity | ].
    split; [ apply shape_of_call_arities | ].
    split;
      [ exact (shape_calls_code_bound _ _ _ (shape_of_call_calls _ _ _ _ _ _))
      | ].
    intros partial. left. reflexivity.
  - destruct (eval_simples vars (ap_args ap)) as [vs | ];
      [ | left; reflexivity ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      [ | left; reflexivity ].
    right.
    exists (fun _ => Undefined),
      (shape_of_no_callee_call statics (ap_call_kind ap) vs (ap_args_arity ap)),
      extra.
    split; [ reflexivity | ].
    split.
    { destruct
        (shape_of_no_callee_call statics (ap_call_kind ap) vs
           (ap_args_arity ap))
        as [shape | ] eqn:Hshape; [ | exact I ].
      destruct (shape_of_no_callee_call_some _ _ _ _ _ Hshape)
        as (named & c & _ & _ & _ & _ & ->).
      exact I. }
    split; [ apply shape_of_no_callee_call_code_bound | ].
    intros partial. right. reflexivity.
Qed.

Theorem apply_returns_kinds : apply_returns_kinds_statement.
Proof.
  intros ap vars statics hp rd w Hstatics Hne (n & last & Hrun & Hstep & _) Hk.
  pose proof (last_run_exit n _ last _ _ _ _ Hrun Hstep) as Hexit.
  replace (n + 1) with (S n) in Hexit by lia.
  rewrite FlambdaForwardProofs.run_succ_on, Hk in Hexit.
  unfold alone in Hexit.
  destruct (apply_step_cases ap vars [] statics hp rd)
    as [Hwrong
       | (return_partial & shape & extra & Hcall & Harities & Hbound
          & Hpartial)].
  - rewrite Hwrong in Hexit. discriminate Hexit.
  - rewrite Hcall in Hexit.
    apply
      (call_returns_kinds (ap_continuation ap) (ap_exn_continuation ap) Hne n
         return_partial shape (ap_return_arity ap)
         (with_extra_args (Outer (ap_exn_continuation ap)) extra) statics hp
         rd (exit_values w) (exit_heap w) (exit_reads w) Hstatics
         (with_extra_args_leaves _ _) Harities Hbound);
      [ | exact Hexit ].
    intros partial.
    destruct (Hpartial partial) as [Hgiven | Hgiven];
      [ left; exact Hgiven | right; exact Hgiven ].
Qed.

(* ======================================================================== *)
(* The way down                                                             *)
(* ======================================================================== *)

Theorem apply_exits_shown : apply_exits_shown_statement.
Proof.
  intros good tenv ap k metadata tenv' results Hfollows vars statics hp rd w
    valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  pose proof (quiet_keeps_statics (Apply ap) vars statics hp rd w eq_refl Hw)
    as Hsame.
  rewrite Hsame in Hsubkinds. rewrite Hsame.
  destruct (exit_in_range (Apply ap) vars statics hp rd w Hrange Hw)
    as [Hvalues _].
  apply start_in_range_parts in Hrange as (_ & Hvars & _).
  destruct
    (Hfollows statics vars valuation (exit_values w) Hstart Hvars Hkinds
       Hsubkinds Hvalues)
    as (vars' & valuation' & Hstart' & Hresults & Hvars').
  exists (tenv', results), vars', valuation'.
  split; [ left; reflexivity | ].
  split; [ exact Hstart' | split; [ exact Hresults | exact Hvars' ] ].
Qed.

Theorem apply_exits_shown_other : apply_exits_shown_other_statement.
Proof.
  intros good tenv ap k metadata Hreturn Hexn vars statics hp rd w valuation
    Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  exfalso.
  destruct (apply_leaves_by ap vars statics hp rd w Hstatics Hw)
    as [Heq | Heq]; rewrite Heq in Hk;
    [ exact (Hreturn (eq_sym Hk)) | exact (Hexn (eq_sym Hk)) ].
Qed.

(* Parameters are defined, and the machine and the valuation bind
   them, each to a value of its kind: a run starts, if the property
   holds of the valuation at the end. One variable at a time
   ([starts_defined]), at the property that every valuation has until
   the last. *)
Lemma starts_params (good' : Typing_env.t -> static_env -> env -> Prop)
    (statics : static_env) (params : list (variable * flambda_kind)) :
  ∀ (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (vars valuation vars' valuation' : env) (vs : list value),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ x : variable,
      x ∈ map fst params -> Typing_env.mem None tenv (Name_var x) = false) ->
    map kind_of_value vs = map snd params ->
    bind_params (map fst params) vs vars = Some vars' ->
    bind_params (map fst params) vs valuation = Some valuation' ->
    starts good tenv statics vars valuation ->
    good' (Typing_env.add_definitions_of_params tenv params) statics
      valuation' ->
    starts good' (Typing_env.add_definitions_of_params tenv params) statics
      vars' valuation'.
Proof.
  induction params as [ | [x kind] params IH];
    intros good tenv vars valuation vars' valuation' vs Hinvariant Hdistinct
      Hfresh Hkinds Hvars Hvaluation Hstart Hgood.
  - destruct vs as [ | v vs]; [ | discriminate Hkinds ].
    simpl in Hvars, Hvaluation.
    injection Hvars as <-. injection Hvaluation as <-.
    exact
      (starts_weaker good good' tenv statics vars valuation (fun _ => Hgood)
         Hstart).
  - destruct vs as [ | v vs]; [ discriminate Hkinds | ].
    simpl in Hkinds. injection Hkinds as Hkind Hrest.
    simpl in Hvars, Hvaluation.
    change (negb (among x (map fst params)) && distinct (map fst params)
            = true) in Hdistinct.
    apply andb_true_iff in Hdistinct as [Hx Hdistinct].
    apply negb_true_iff in Hx.
    assert (Hfresh_x : Typing_env.mem None tenv (Name_var x) = false).
    { apply Hfresh. left. reflexivity. }
    apply
      (IH good_always
         (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
         ((x, v) :: vars) ((x, v) :: valuation) vars' valuation' vs).
    + apply add_variable_definition_invariant; assumption.
    + exact Hdistinct.
    + intros y Hin. rewrite mem_add_variable_definition.
      * apply Hfresh. right. exact Hin.
      * intros ->. apply among_In in Hin. congruence.
    + exact Hrest.
    + exact Hvars.
    + exact Hvaluation.
    + exact
        (starts_defined good good_always tenv statics vars valuation x kind v
           (proj1 Hinvariant) Hfresh_x Hkind Hstart I).
    + exact Hgood.
Qed.

Theorem results_start_declared : results_start_declared_statement.
Proof.
  intros good tenv metadata params Hinvariant Hdistinct Hfresh Hkinds
    Hdeclares statics vars valuation vs Hstart Hvars Hvs Hsubkinds Hrange.
  rewrite <- Hkinds in Hvs.
  assert (Hlength : length (map fst params) = length vs).
  { rewrite length_map, <- (length_map snd params), <- Hvs, length_map.
    reflexivity. }
  destruct
    (FlambdaInlineProofs.bind_params_some (map fst params) vs vars Hlength)
    as [vars' Hbind].
  destruct
    (FlambdaInlineProofs.bind_params_some (map fst params) vs valuation
       Hlength)
    as [valuation' Hbind'].
  exists vars', valuation'. split; [ | split ].
  - apply
      (starts_params good statics params good tenv vars valuation vars'
         valuation' vs Hinvariant Hdistinct Hfresh Hvs Hbind Hbind' Hstart).
    exact (Hdeclares statics vars valuation valuation' vs Hstart Hvs Hrange
             Hbind').
  - exact
      (FlambdaWrapReturnsProofs.eval_params_bound (map fst params) vs vars
         vars' Hdistinct Hbind).
  - exact
      (bind_params_in_range (map fst params) vs vars vars' Hrange Hvars
         Hbind).
Qed.

(* A name that the environment knows is known once a variable is
   defined. *)
Lemma defined_keeps_known (tenv : Typing_env.t) (x : variable)
    (kind : flambda_kind) (mode : Name_mode.t) (n : name) :
  Typing_env.mem None tenv n = true ->
  Typing_env.mem None (Typing_env.add_variable_definition tenv x kind mode) n
  = true.
Proof.
  intros Hn. destruct n as [y | sym]; [ | exact Hn ].
  destruct (Pos.eq_dec y x) as [-> | Hne].
  - apply defined_known.
  - rewrite (mem_add_variable_definition tenv x kind mode y Hne). exact Hn.
Qed.

Theorem declared_knows : declared_knows_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [x kind] params IH]; intros tenv n Hn.
  - exact Hn.
  - apply
      (IH (Typing_env.add_variable_definition tenv x kind Name_mode.normal)
         n).
    apply defined_keeps_known. exact Hn.
Qed.

Theorem good_declares_always : good_declares_always_statement.
Proof.
  intros tenv params statics vars valuation valuation' vs _ _ _ _. exact I.
Qed.

(* What a list of outer places knew is kept where variables that the
   environment does not know are bound: [within_all_defined], once
   for each variable. *)
Lemma within_all_bound (outers : list (Typing_env.t * env))
    (tenv : Typing_env.t) (statics : static_env) (xs : list variable) :
  ∀ (vs : list value) (valuation valuation' : env),
    outers_known tenv outers ->
    (∀ x : variable,
      x ∈ xs -> Typing_env.mem None tenv (Name_var x) = false) ->
    bind_params xs vs valuation = Some valuation' ->
    within_all good_always outers tenv statics valuation ->
    within_all good_always outers tenv statics valuation'.
Proof.
  induction xs as [ | x xs IH];
    intros [ | v vs] valuation valuation' Hknown Hfresh Hbind Hwithin;
    simpl in Hbind; try discriminate Hbind.
  - injection Hbind as <-. exact Hwithin.
  - apply (IH vs ((x, v) :: valuation) valuation' Hknown);
      [ | exact Hbind | ].
    + intros y Hin. apply Hfresh. right. exact Hin.
    + exact
        (within_all_defined good_always good_always outers tenv tenv statics
           valuation x v Hknown (Hfresh x (or_introl eq_refl)) Hwithin I).
Qed.

Theorem good_declares_within_all : good_declares_within_all_statement.
Proof.
  intros good outers tenv params Hknown Hfresh Hdeclares statics vars
    valuation valuation' vs Hstart Hkinds Hrange Hbind.
  apply starts_parts in Hstart as (Hbound & Hsatisfied & Hagrees & Hwithin).
  apply within_all_parts in Hwithin as [Hgood Houters].
  apply within_all_parts. split.
  - apply (Hdeclares statics vars valuation valuation' vs);
      [ | exact Hkinds | exact Hrange | exact Hbind ].
    apply starts_parts. auto.
  - assert (Hkept : within_all good_always outers tenv statics valuation').
    { apply
        (within_all_bound outers tenv statics (map fst params) vs valuation
           valuation' Hknown Hfresh Hbind).
      apply within_all_parts. split; [ exact I | exact Houters ]. }
    apply within_all_parts in Hkept as [_ Hkept]. exact Hkept.
Qed.

Theorem good_declares_tags : good_declares_tags_statement.
Proof.
  intros good tenv params Hinvariant Hdistinct Hfresh Hdeclares statics vars
    valuation valuation' vs Hstart Hkinds Hrange Hbind.
  apply starts_parts in Hstart as (Hbound & Hsatisfied & Hagrees & Hgood).
  apply with_tags_parts in Hgood as [Hgood Htags].
  apply with_tags_parts. split.
  - apply (Hdeclares statics vars valuation valuation' vs);
      [ | exact Hkinds | exact Hrange | exact Hbind ].
    apply starts_parts. auto.
  - exact
      (tags_params valuation valuation' tenv params vs Hinvariant Hdistinct
         Hfresh Hbind Htags).
Qed.

Theorem good_declares_range : good_declares_range_statement.
Proof.
  intros good tenv params Hdeclares statics vars valuation valuation' vs
    Hstart Hkinds Hrange Hbind.
  apply starts_parts in Hstart as (Hbound & Hsatisfied & Hagrees & Hgood).
  apply with_range_parts in Hgood as [Hgood Hknown].
  apply with_range_parts. split.
  - apply (Hdeclares statics vars valuation valuation' vs);
      [ | exact Hkinds | exact Hrange | exact Hbind ].
    apply starts_parts. auto.
  - exact
      (range_params tenv statics valuation valuation' params vs Hbind Hrange
         Hknown).
Qed.

(* ======================================================================== *)
(* The way up                                                               *)
(* ======================================================================== *)

Theorem call_as_same : call_as_same_statement.
Proof. intros good tenv ap statics vars valuation hp rd _ _. reflexivity. Qed.

Theorem call_as_trans : call_as_trans_statement.
Proof.
  intros good tenv ap ap' ap'' Hfirst Hsecond statics vars valuation hp rd
    Hstart Hstep.
  pose proof (Hfirst statics vars valuation hp rd Hstart Hstep) as Hsame.
  rewrite <- Hsame. apply (Hsecond statics vars valuation hp rd Hstart).
  rewrite Hsame. exact Hstep.
Qed.

Theorem call_as_simples : call_as_simples_statement.
Proof.
  intros good tenv ap callee callee' args Hcallee Hsame Hargs statics vars
    valuation hp rd Hstart _.
  unfold alone. rewrite !step_apply.
  change
    (ap_callee
       (FlambdaSimplifyApplySpec.with_callee_and_args ap callee' args))
    with (Some callee').
  change
    (ap_args (FlambdaSimplifyApplySpec.with_callee_and_args ap callee' args))
    with args.
  rewrite Hcallee. cbv beta iota.
  rewrite (Hsame statics vars valuation Hstart),
    (simples_as_eval good tenv (ap_args ap) args statics vars valuation Hargs
       Hstart).
  reflexivity.
Qed.

Theorem apply_rebuilt_as : apply_rebuilt_as_statement.
Proof.
  intros good tenv after ap ap' Has Hafter vars statics hp rd valuation
    Hstart Hstatics Hrange.
  assert (Hsame :
    step (alone (Apply ap) vars statics hp rd) <> Undefined ->
    ∀ o : ending,
      ends (alone (Apply ap') vars statics hp rd) o
      <-> ends (alone (Apply ap) vars statics hp rd) o).
  { intros Hdefined o.
    pose proof (ends_step (alone (Apply ap') vars statics hp rd) o) as Hleft.
    pose proof (ends_step (alone (Apply ap) vars statics hp rd) o) as Hright.
    rewrite (Has statics vars valuation hp rd Hstart Hdefined) in Hleft.
    exact (iff_trans Hleft (iff_sym Hright)). }
  split.
  - intros w Hw _ _.
    assert (Hdefined : step (alone (Apply ap) vars statics hp rd) <> Undefined).
    { intros Hwrong. apply step_undefined_wrong in Hwrong.
      pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
      discriminate Heq. }
    exists (Leaves w). exact (proj2 (Hsame Hdefined (Leaves w)) Hw).
  - intros o Ho.
    assert (Hcases :
      step (alone (Apply ap) vars statics hp rd) = Undefined
      ∨ step (alone (Apply ap) vars statics hp rd) <> Undefined).
    { destruct (step (alone (Apply ap) vars statics hp rd));
        [ right; discriminate | right; discriminate | left; reflexivity ]. }
    destruct Hcases as [Hwrong | Hdefined].
    + left. exact (step_undefined_wrong _ Hwrong).
    + pose proof (proj1 (Hsame Hdefined o) Ho) as Ho'.
      destruct o as [w | ]; [ right | left; exact Ho' ].
      exists w. split; [ exact Ho' | ].
      exact (Hafter vars statics hp rd valuation w Hstart Hstatics Hrange Ho').
Qed.

(* ======================================================================== *)
(* A call with other continuations                                          *)
(* ======================================================================== *)

Theorem with_continuations_same : with_continuations_same_statement.
Proof. intros ap. destruct ap. reflexivity. Qed.

Theorem world_renamed_parts : world_renamed_parts_statement.
Proof.
  intros ap k' exn' w. unfold world_renamed. split; [ | split ].
  - intros ->. rewrite Pos.eqb_refl. reflexivity.
  - intros Hne Heq.
    destruct (Pos.eqb_spec (exit_cont w) (ap_continuation ap)) as [He | _];
      [ contradiction (Hne He) | ].
    rewrite Heq, Pos.eqb_refl. reflexivity.
  - intros Hne Hne'.
    destruct (Pos.eqb_spec (exit_cont w) (ap_continuation ap)) as [He | _];
      [ contradiction (Hne He) | ].
    destruct (Pos.eqb_spec (exit_cont w) (ap_exn_continuation ap))
      as [He | _];
      [ contradiction (Hne' He) | ].
    reflexivity.
Qed.

Lemma world_by_same (w : exit_world) : world_by (exit_cont w) w = w.
Proof. destruct w. reflexivity. Qed.

(* The first step of the call with other continuations, run alone, is
   that of the call under an environment that sends its two
   continuations to the others. *)
Lemma renamed_step (ap : apply_expr) (k' exn' : continuation) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) :
  ap_continuation ap <> ap_exn_continuation ap ->
  step (alone (Apply (with_continuations ap k' exn')) vars statics hp rd)
  = step
      (State (Apply ap) vars
         [(ap_continuation ap, Outer k'); (ap_exn_continuation ap, Outer exn')]
         statics hp rd).
Proof.
  intros Hne. unfold alone. rewrite !step_apply.
  change (ap_callee (with_continuations ap k' exn')) with (ap_callee ap).
  change (ap_args (with_continuations ap k' exn')) with (ap_args ap).
  change (exn_extra_simples (with_continuations ap k' exn'))
    with (exn_extra_simples ap).
  change (ap_call_kind (with_continuations ap k' exn'))
    with (ap_call_kind ap).
  change (ap_args_arity (with_continuations ap k' exn'))
    with (ap_args_arity ap).
  change (ap_return_arity (with_continuations ap k' exn'))
    with (ap_return_arity ap).
  change (ap_continuation (with_continuations ap k' exn')) with k'.
  change (ap_exn_continuation (with_continuations ap k' exn')) with exn'.
  rewrite resolve_head,
    (resolve_other _ _ _ _ (fun Heq => Hne (eq_sym Heq))), resolve_head.
  reflexivity.
Qed.

(* The call with other continuations, run alone, ends as the call
   does, with the two continuations renamed in the world of the
   exit. *)
Lemma renamed_ends (ap : apply_expr) (k' exn' : continuation) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (o : ending) :
  static_code_closed statics ->
  ap_continuation ap <> ap_exn_continuation ap ->
  ends (alone (Apply (with_continuations ap k' exn')) vars statics hp rd) o
  <-> (o = Fails ∧ behaves (alone (Apply ap) vars statics hp rd) Goes_wrong)
      ∨ ∃ w : exit_world,
          exits_world (alone (Apply ap) vars statics hp rd) w
          ∧ o = Leaves (world_renamed ap k' exn' w).
Proof.
  intros Hstatics Hne.
  set (base :=
    [(ap_continuation ap, Outer k'); (ap_exn_continuation ap, Outer exn')]).
  assert (Hbase :
    ∀ o' : ending,
      ends (alone (Apply (with_continuations ap k' exn')) vars statics hp rd)
        o'
      <-> ends (State (Apply ap) vars base statics hp rd) o').
  { intros o'. rewrite !ends_step.
    rewrite (renamed_step ap k' exn' vars statics hp rd Hne). reflexivity. }
  assert (Hexit :
    ∀ (w : exit_world) (o' : ending),
      exits_world (alone (Apply ap) vars statics hp rd) w ->
      ends (State (Apply ap) vars base statics hp rd) o'
      <-> o' = Leaves (world_renamed ap k' exn' w)).
  { intros w o' Hw.
    rewrite
      (under_ends base (Apply ap) vars statics hp rd w o' eq_refl Hstatics Hw).
    unfold world_renamed, base.
    destruct (apply_leaves_by ap vars statics hp rd w Hstatics Hw)
      as [Hk | Hk]; rewrite Hk.
    - rewrite resolve_head, Pos.eqb_refl. reflexivity.
    - rewrite (resolve_other _ _ _ _ (fun Heq => Hne (eq_sym Heq))),
        resolve_head.
      destruct (Pos.eqb_spec (ap_exn_continuation ap) (ap_continuation ap))
        as [Heq | _]; [ contradiction (Hne (eq_sym Heq)) | ].
      rewrite Pos.eqb_refl. reflexivity. }
  rewrite (Hbase o). split.
  - intros Ho.
    destruct
      (under_ended base (Apply ap) vars statics hp rd o eq_refl Hstatics Ho)
      as [Hwrong | [w Hw]].
    + left. split; [ | exact Hwrong ].
      exact
        (ends_unique _ o Fails Ho
           (under_wrong_alone base (Apply ap) vars statics hp rd eq_refl
              Hstatics Hwrong)).
    + right. exists w. split; [ exact Hw | ].
      exact (proj1 (Hexit w o Hw) Ho).
  - intros [[-> Hwrong] | [w [Hw ->]]].
    + exact
        (under_wrong_alone base (Apply ap) vars statics hp rd eq_refl Hstatics
           Hwrong).
    + exact (proj2 (Hexit w _ Hw) eq_refl).
Qed.

(* A state either has an undefined step or not. *)
Lemma step_defined_or_not (s : state) :
  step s = Undefined ∨ step s <> Undefined.
Proof.
  destruct (step s);
    [ right; discriminate | right; discriminate | left; reflexivity ].
Qed.

Theorem apply_renamed_rebuilt : apply_renamed_rebuilt_statement.
Proof.
  intros good tenv after ap ap' k' exn' Hne Has Hafter vars statics hp rd
    valuation Hstart Hstatics Hrange.
  set (renamed := with_continuations ap k' exn').
  assert (Hsame :
    step (alone (Apply renamed) vars statics hp rd) <> Undefined ->
    ∀ o : ending,
      ends (alone (Apply ap') vars statics hp rd) o
      <-> ends (alone (Apply renamed) vars statics hp rd) o).
  { intros Hdefined o.
    pose proof (ends_step (alone (Apply ap') vars statics hp rd) o) as Hleft.
    pose proof (ends_step (alone (Apply renamed) vars statics hp rd) o)
      as Hright.
    rewrite (Has statics vars valuation hp rd Hstart Hdefined) in Hleft.
    exact (iff_trans Hleft (iff_sym Hright)). }
  pose proof
    (fun o => renamed_ends ap k' exn' vars statics hp rd o Hstatics Hne)
    as Hrenamed.
  split.
  - intros w Hw _ _.
    assert (Hleaves :
      ends (alone (Apply renamed) vars statics hp rd)
        (Leaves (world_renamed ap k' exn' w))).
    { apply (proj2 (Hrenamed _)). right. exists w.
      split; [ exact Hw | reflexivity ]. }
    assert (Hdefined :
      step (alone (Apply renamed) vars statics hp rd) <> Undefined).
    { intros Hwrong. apply step_undefined_wrong in Hwrong.
      pose proof (ends_unique _ _ Fails Hleaves Hwrong) as Heq.
      discriminate Heq. }
    exists (Leaves (world_renamed ap k' exn' w)).
    exact (proj2 (Hsame Hdefined _) Hleaves).
  - intros o Ho.
    destruct (step_defined_or_not (alone (Apply renamed) vars statics hp rd))
      as [Hwrong | Hdefined].
    + apply step_undefined_wrong in Hwrong.
      destruct (proj1 (Hrenamed Fails) Hwrong)
        as [[_ Hcall] | [w [_ Heq]]]; [ | discriminate Heq ].
      left. exact Hcall.
    + pose proof (proj1 (Hsame Hdefined o) Ho) as Ho'.
      destruct (proj1 (Hrenamed o) Ho') as [[_ Hcall] | [w [Hw ->]]].
      * left. exact Hcall.
      * right. exists w. split; [ exact Hw | ].
        exact (Hafter vars statics hp rd valuation w Hstart Hstatics Hrange
                 Hw).
Qed.

(* ======================================================================== *)
(* A call under a new continuation                                          *)
(* ======================================================================== *)

(* Whether a handler accepts the values of an exit can be told. *)
Lemma accepts_or_not (metadata : handler_metadata) (w : exit_world) :
  accepts metadata w ∨ ~ accepts metadata w.
Proof.
  unfold accepts.
  destruct
    (kinds_eqb (map kind_of_value (exit_values w)) (hm_params_kinds metadata))
    eqn:Hkinds.
  - apply kinds_eqb_eq in Hkinds.
    destruct
      (values_of_subkinds (exit_statics w) (exit_values w)
         (hm_params_subkinds metadata))
      eqn:Hsubkinds.
    + left. split; [ exact Hkinds | reflexivity ].
    + right. intros [_ Hfalse]. discriminate Hfalse.
  - right. intros [Hfalse _].
    apply (proj2 (kinds_eqb_eq _ _)) in Hfalse. congruence.
Qed.

(* The variables of a list are in range as [Simple]s. *)
Lemma vars_in_range (ys : list variable) :
  forallb simple_in_range (map Var ys) = true.
Proof. induction ys as [ | y ys IH]; [ reflexivity | exact IH ]. Qed.

(* The call under a new continuation starts in range where the call
   does. *)
Lemma call_under_new_in_range (ap : apply_expr) (k' : continuation)
    (ys : list variable) (metadata : handler_metadata) (vars : env)
    (statics : static_env) (hp : heap) :
  start_in_range (Apply ap) vars statics hp ->
  start_in_range (call_under_new ap k' ys metadata) vars statics hp.
Proof.
  intros Hrange.
  apply start_in_range_parts in Hrange as (Hnumbers & Hrest).
  apply start_in_range_parts. split; [ | exact Hrest ].
  cbn [call_under_new forwarding_handler numbers_in_range
       handler_numbers_in_range].
  unfold apply_cont_in_range. cbn [ac_args].
  rewrite vars_in_range. exact Hnumbers.
Qed.

(* The call under a new continuation, run alone: it goes wrong where
   the call does; where the call leaves by its return continuation,
   it leaves so if the new handler accepts the values, and goes wrong
   if not; and where the call leaves otherwise, it leaves so. *)
Lemma call_under_new_ends (ap : apply_expr) (k' : continuation)
    (ys : list variable) (metadata : handler_metadata) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) (o : ending) :
  static_code_closed statics ->
  ap_continuation ap <> ap_exn_continuation ap ->
  k' <> ap_exn_continuation ap ->
  distinct ys = true ->
  length ys = length (hm_params_kinds metadata) ->
  ends (alone (call_under_new ap k' ys metadata) vars statics hp rd) o
  <-> (o = Fails ∧ behaves (alone (Apply ap) vars statics hp rd) Goes_wrong)
      ∨ ∃ w : exit_world,
          exits_world (alone (Apply ap) vars statics hp rd) w
          ∧ ((exit_cont w = ap_continuation ap
              ∧ accepts metadata w
              ∧ o = Leaves w)
             ∨ (exit_cont w = ap_continuation ap
                ∧ ~ accepts metadata w
                ∧ o = Fails)
             ∨ (exit_cont w <> ap_continuation ap ∧ o = Leaves w)).
Proof.
  intros Hstatics Hne Hne' Hdistinct Hlength.
  unfold call_under_new, forwarding_handler.
  set (k := ap_continuation ap) in *.
  set (exn := ap_exn_continuation ap) in *.
  destruct
    (let_cont_alone k' ys metadata
       (Apply_cont (Apply_cont_expr k (map Var ys) None))
       (Apply (with_continuations ap k' exn)) vars statics hp rd eq_refl
       Hstatics)
    as (Hwrong & Hended & Hk & Hother).
  pose proof
    (fun o' => renamed_ends ap k' exn vars statics hp rd o' Hstatics Hne)
    as Hbody.
  set (whole :=
    alone
      (Let_cont_non_recursive k'
         (Handler ys metadata
            (Apply_cont (Apply_cont_expr k (map Var ys) None)))
         (Apply (with_continuations ap k' exn)))
      vars statics hp rd)
    in *.
  (* What the whole does where the call leaves by its return
     continuation. *)
  assert (Hreturn :
    ∀ (w : exit_world) (o' : ending),
      exits_world (alone (Apply ap) vars statics hp rd) w ->
      exit_cont w = k ->
      ends whole o'
      <-> (accepts metadata w ∧ o' = Leaves w)
          ∨ (~ accepts metadata w ∧ o' = Fails)).
  { intros w o' Hw Hcont.
    assert (Hw' :
      exits_world (alone (Apply (with_continuations ap k' exn)) vars statics
                     hp rd)
        (world_by k' w)).
    { apply (proj2 (Hbody (Leaves (world_by k' w)))). right. exists w.
      split; [ exact Hw | ].
      rewrite (proj1 (world_renamed_parts ap k' exn w) Hcont). reflexivity. }
    rewrite (Hk _ Hw' eq_refl o').
    destruct (handler_start ys metadata vars (world_by k' w))
      as [handler_vars | ] eqn:Hstart.
    - apply handler_start_parts in Hstart as (Hkinds & Hsubkinds & Hbind).
      cbn [world_by exit_values exit_statics exit_heap exit_reads]
        in Hkinds, Hsubkinds, Hbind |- *.
      rewrite apply_cont_alone. cbn [ac_args ac_continuation].
      rewrite
        (FlambdaWrapReturnsProofs.eval_params_bound ys (exit_values w) vars
           handler_vars Hdistinct Hbind).
      fold k. rewrite <- Hcont, world_eta. split.
      + intros ->. left. split; [ split; assumption | reflexivity ].
      + intros [[_ ->] | [Hnot _]]; [ reflexivity | ].
        contradiction Hnot. split; assumption.
    - split.
      + intros ->. right. split; [ | reflexivity ].
        intros [Hkinds Hsubkinds].
        assert (Hlen : length ys = length (exit_values w)).
        { rewrite Hlength, <- Hkinds, length_map. reflexivity. }
        destruct
          (FlambdaInlineProofs.bind_params_some ys (exit_values w) vars Hlen)
          as [handler_vars Hbind].
        assert (Hsome :
          handler_start ys metadata vars (world_by k' w) = Some handler_vars).
        { apply handler_start_parts. split; [ exact Hkinds | ].
          split; [ exact Hsubkinds | exact Hbind ]. }
        rewrite Hsome in Hstart. discriminate Hstart.
      + intros [[Haccepts _] | [_ ->]]; [ | reflexivity ].
        exfalso. destruct Haccepts as [Hkinds Hsubkinds].
        assert (Hlen : length ys = length (exit_values w)).
        { rewrite Hlength, <- Hkinds, length_map. reflexivity. }
        destruct
          (FlambdaInlineProofs.bind_params_some ys (exit_values w) vars Hlen)
          as [handler_vars Hbind].
        assert (Hsome :
          handler_start ys metadata vars (world_by k' w) = Some handler_vars).
        { apply handler_start_parts. split; [ exact Hkinds | ].
          split; [ exact Hsubkinds | exact Hbind ]. }
        rewrite Hsome in Hstart. discriminate Hstart. }
  (* And where it leaves by its exception continuation. *)
  assert (Hraise :
    ∀ (w : exit_world) (o' : ending),
      exits_world (alone (Apply ap) vars statics hp rd) w ->
      exit_cont w <> k ->
      ends whole o'
      <-> o' = Leaves w).
  { intros w o' Hw Hcont.
    assert (Hexn : exit_cont w = exn).
    { destruct (apply_leaves_by ap vars statics hp rd w Hstatics Hw)
        as [Heq | Heq]; [ contradiction (Hcont Heq) | exact Heq ]. }
    assert (Hw' :
      exits_world (alone (Apply (with_continuations ap k' exn)) vars statics
                     hp rd)
        w).
    { apply (proj2 (Hbody (Leaves w))). right. exists w.
      split; [ exact Hw | ].
      rewrite (proj1 (proj2 (world_renamed_parts ap k' exn w)) Hcont Hexn),
        <- Hexn, world_by_same.
      reflexivity. }
    apply (Hother w Hw'). rewrite Hexn. exact (fun Heq => Hne' (eq_sym Heq)). }
  split.
  - intros Ho. destruct (Hended o Ho) as [Hfails | [w' Hw']].
    + destruct (proj1 (Hbody Fails) Hfails)
        as [[_ Hcall] | [w [_ Heq]]]; [ | discriminate Heq ].
      left. split; [ | exact Hcall ].
      exact (ends_unique _ o Fails Ho (Hwrong Hfails)).
    + destruct (proj1 (Hbody (Leaves w')) Hw')
        as [[Heq _] | [w [Hw _]]]; [ discriminate Heq | ].
      right. exists w. split; [ exact Hw | ].
      destruct (Pos.eq_dec (exit_cont w) k) as [Hcont | Hcont].
      * destruct (proj1 (Hreturn w o Hw Hcont) Ho)
          as [[Haccepts ->] | [Hnot ->]].
        -- left. split; [ exact Hcont | split; [ exact Haccepts | ] ].
           reflexivity.
        -- right. left. split; [ exact Hcont | split; [ exact Hnot | ] ].
           reflexivity.
      * right. right. split; [ exact Hcont | ].
        exact (proj1 (Hraise w o Hw Hcont) Ho).
  - intros [[-> Hcall] | [w [Hw Hcases]]].
    + apply Hwrong. apply (proj2 (Hbody Fails)). left.
      split; [ reflexivity | exact Hcall ].
    + destruct Hcases
        as [(Hcont & Haccepts & ->) | [(Hcont & Hnot & ->) | [Hcont ->]]].
      * apply (proj2 (Hreturn w _ Hw Hcont)). left.
        split; [ exact Haccepts | reflexivity ].
      * apply (proj2 (Hreturn w _ Hw Hcont)). right.
        split; [ exact Hnot | reflexivity ].
      * exact (proj2 (Hraise w _ Hw Hcont) eq_refl).
Qed.

Theorem returns_accepted_kinds : returns_accepted_kinds_statement.
Proof.
  intros good tenv after ap metadata Hne Hkinds Hsubkinds vars statics hp rd
    valuation w _ Hstatics _ Hw Hcont.
  left. split.
  - rewrite Hkinds.
    exact (apply_returns_kinds ap vars statics hp rd w Hstatics Hne Hw Hcont).
  - rewrite Hsubkinds. reflexivity.
Qed.

Theorem returns_accepted_kept_at : returns_accepted_kept_at_statement.
Proof.
  intros good tenv after ap metadata metadata0 mask Hmore vars statics hp rd
    valuation w _ _ _ _ Hcont.
  destruct (accepts_or_not metadata0 w) as [Haccepts | Hnot].
  - left. exact (Hmore w Haccepts).
  - right. intros o.
    exact
      (proj1
         (proj2
            (answers_kept_at_parts (ap_continuation ap) metadata0 mask after
               vars w o))
         Hcont Hnot).
Qed.

Theorem apply_under_new_rebuilt : apply_under_new_rebuilt_statement.
Proof.
  intros good tenv after ap k' ys metadata e' Hne Hne' Hdistinct Hlength
    Haccepted Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange.
  destruct
    (Hrebuilt vars statics hp rd valuation Hstart Hstatics
       (call_under_new_in_range ap k' ys metadata vars statics hp Hrange))
    as [Hends Honly].
  pose proof
    (fun o =>
       call_under_new_ends ap k' ys metadata vars statics hp rd o Hstatics Hne
         Hne' Hdistinct Hlength)
    as Hnew.
  split.
  - intros w Hw Hanswer Hnot.
    apply (Hends w); [ | exact Hanswer | exact Hnot ].
    apply (proj2 (Hnew (Leaves w))). right. exists w.
    split; [ exact Hw | ].
    destruct (Pos.eq_dec (exit_cont w) (ap_continuation ap))
      as [Hcont | Hcont]; [ | right; right; split; [ exact Hcont | ] ].
    + destruct
        (Haccepted vars statics hp rd valuation w Hstart Hstatics Hrange Hw
           Hcont)
        as [Haccepts | Hany].
      * left. split; [ exact Hcont | split; [ exact Haccepts | ] ].
        reflexivity.
      * contradiction (Hnot (Hany Fails)).
    + reflexivity.
  - intros o Ho. destruct (Honly o Ho) as [Hwrong | [w' [Hw' Hafter]]].
    + destruct (proj1 (Hnew Fails) Hwrong)
        as [[_ Hcall] | [w [Hw Hcases]]]; [ left; exact Hcall | ].
      destruct Hcases
        as [(_ & _ & Heq) | [(Hcont & Hnot & _) | [_ Heq]]];
        [ discriminate Heq | | discriminate Heq ].
      right. exists w. split; [ exact Hw | ].
      destruct
        (Haccepted vars statics hp rd valuation w Hstart Hstatics Hrange Hw
           Hcont)
        as [Haccepts | Hany]; [ contradiction (Hnot Haccepts) | ].
      exact (Hany o).
    + destruct (proj1 (Hnew (Leaves w')) Hw')
        as [[Heq _] | [w [Hw Hcases]]]; [ discriminate Heq | ].
      right. exists w'. split; [ | exact Hafter ].
      destruct Hcases
        as [(_ & _ & Heq) | [(_ & _ & Heq) | [_ Heq]]];
        [ | discriminate Heq | ];
        injection Heq as ->; exact Hw.
Qed.

(* ======================================================================== *)
(* The environment of parameters bound to what a call gives                 *)
(* ======================================================================== *)

Theorem params_start_declared : params_start_declared_statement.
Proof.
  intros good tenv metadata params Hinvariant Hdistinct Hfresh Hkinds
    Hdeclares statics vars valuation vs handler_vars Hstart Hvs Hsubkinds
    Hrange Hbind.
  rewrite <- Hkinds in Hvs.
  assert (Hlength : length (map fst params) = length vs).
  { rewrite length_map, <- (length_map snd params), <- Hvs, length_map.
    reflexivity. }
  destruct
    (FlambdaInlineProofs.bind_params_some (map fst params) vs valuation
       Hlength)
    as [valuation' Hbind'].
  exists valuation'.
  apply
    (starts_params good statics params good tenv vars valuation handler_vars
       valuation' vs Hinvariant Hdistinct Hfresh Hvs Hbind Hbind' Hstart).
  exact (Hdeclares statics vars valuation valuation' vs Hstart Hvs Hrange
           Hbind').
Qed.

(* A variable that may occur in terms may still occur in terms once
   other variables, which the environment does not know, are
   defined. *)
Lemma declared_keeps_scope (params : list (variable * flambda_kind)) :
  ∀ (tenv : Typing_env.t) (x : variable),
    typing_env_invariant tenv ->
    distinct (map fst params) = true ->
    (∀ y : variable,
      y ∈ map fst params -> Typing_env.mem None tenv (Name_var y) = false) ->
    in_scope_in_terms tenv x ->
    in_scope_in_terms (Typing_env.add_definitions_of_params tenv params) x.
Proof.
  induction params as [ | [p kind] params IH];
    intros tenv x Hinvariant Hdistinct Hfresh Hscope; [ exact Hscope | ].
  change (negb (among p (map fst params)) && distinct (map fst params) = true)
    in Hdistinct.
  apply andb_true_iff in Hdistinct as [Hp Hdistinct].
  apply negb_true_iff in Hp.
  assert (Hfresh_p : Typing_env.mem None tenv (Name_var p) = false).
  { apply Hfresh. left. reflexivity. }
  apply
    (IH (Typing_env.add_variable_definition tenv p kind Name_mode.normal) x).
  - apply add_variable_definition_invariant; assumption.
  - exact Hdistinct.
  - intros y Hin. rewrite mem_add_variable_definition.
    + apply Hfresh. right. exact Hin.
    + intros ->. apply among_In in Hin. congruence.
  - apply (add_variable_definition_in_scope tenv p kind x (proj1 Hinvariant)).
    right. split; [ | exact Hscope ].
    exact (not_bound_not_in_scope tenv p x Hfresh_p Hscope).
Qed.

Theorem declared_in_scope : declared_in_scope_statement.
Proof.
  intros tenv params. revert tenv.
  induction params as [ | [p kind] params IH];
    intros tenv x Hinvariant Hdistinct Hfresh Hin; [ destruct Hin | ].
  change (negb (among p (map fst params)) && distinct (map fst params) = true)
    in Hdistinct.
  apply andb_true_iff in Hdistinct as [Hp Hdistinct].
  apply negb_true_iff in Hp.
  assert (Hfresh_p : Typing_env.mem None tenv (Name_var p) = false).
  { apply Hfresh. left. reflexivity. }
  assert (Hinvariant' :
    typing_env_invariant
      (Typing_env.add_variable_definition tenv p kind Name_mode.normal)).
  { apply add_variable_definition_invariant; assumption. }
  assert (Hfresh' :
    ∀ y : variable,
      y ∈ map fst params ->
      Typing_env.mem None
        (Typing_env.add_variable_definition tenv p kind Name_mode.normal)
        (Name_var y)
      = false).
  { intros y Hy. rewrite mem_add_variable_definition.
    - apply Hfresh. right. exact Hy.
    - intros ->. apply among_In in Hy. congruence. }
  destruct Hin as [<- | Hin].
  - apply
      (declared_keeps_scope params
         (Typing_env.add_variable_definition tenv p kind Name_mode.normal) p
         Hinvariant' Hdistinct Hfresh').
    apply (add_variable_definition_in_scope tenv p kind p (proj1 Hinvariant)).
    left. reflexivity.
  - exact
      (IH (Typing_env.add_variable_definition tenv p kind Name_mode.normal) x
         Hinvariant' Hdistinct Hfresh' Hin).
Qed.

(* The values that are of what binders state of them: the value at a
   position is of what is stated at that position. *)
Lemma values_of_subkinds_nth (statics : static_env)
    (sks : list param_subkind) :
  ∀ (vs : list value) (i : nat) (v : value) (sk : param_subkind),
    values_of_subkinds statics vs sks = true ->
    nth_error vs i = Some v ->
    nth_error sks i = Some sk ->
    value_at statics sk v = true.
Proof.
  induction sks as [ | first sks IH]; intros vs i v sk Hall Hv Hsk.
  - destruct i; discriminate Hsk.
  - destruct vs as [ | v0 vs]; [ destruct i; discriminate Hv | ].
    simpl in Hall. apply andb_true_iff in Hall as [Hfirst Hrest].
    destruct i as [ | i]; simpl in Hv, Hsk.
    + injection Hv as <-. injection Hsk as <-. exact Hfirst.
    + exact (IH vs i v sk Hrest Hv Hsk).
Qed.

Theorem good_typed_always : good_typed_always_statement.
Proof. intros good tenv x ty statics valuation v _ _ _. exact I. Qed.

Theorem good_typed_within_all : good_typed_within_all_statement.
Proof.
  intros good good' outers tenv x ty Htyped statics valuation v Hgood Hlookup
    Hty.
  apply within_all_parts in Hgood as [Hgood Houters].
  apply within_all_parts. split; [ | exact Houters ].
  exact (Htyped statics valuation v Hgood Hlookup Hty).
Qed.

Theorem good_typed_tags : good_typed_tags_statement.
Proof.
  intros good good' tenv x ty Htype Htyped statics valuation v Hgood Hlookup
    Hty.
  apply with_tags_parts in Hgood as [Hgood Htags].
  apply with_tags_parts. split.
  - exact (Htyped statics valuation v Hgood Hlookup Hty).
  - exact (tags_typed valuation tenv (Name_var x) ty Htags (Htype valuation)).
Qed.

Theorem good_typed_range : good_typed_range_statement.
Proof.
  intros good good' tenv x ty Htyped statics valuation v Hgood Hlookup Hty.
  apply with_range_parts in Hgood as [Hgood Hknown].
  apply with_range_parts. split.
  - exact (Htyped statics valuation v Hgood Hlookup Hty).
  - exact (range_typed tenv statics valuation (Name_var x) ty Hknown).
Qed.

Theorem params_start_equation : params_start_equation_statement.
Proof.
  intros good good' good'' tenv target metadata params i x k sk ty Hparams
    Hdistinct Hx Hk Hsk Hscope Hfree Htype Hgood statics vars valuation vs
    handler_vars Hstart Hkinds Hsubkinds Hrange Hbind.
  destruct
    (Hparams statics vars valuation vs handler_vars Hstart Hkinds Hsubkinds
       Hrange Hbind)
    as [valuation' Hstart'].
  exists valuation'.
  destruct
    (FlambdaUnboxParamsProofs.eval_simples_nth handler_vars (map Var params)
       vs i (Var x)
       (FlambdaWrapReturnsProofs.eval_params_bound params vs vars handler_vars
          Hdistinct Hbind)
       (map_nth_error Var i params Hx))
    as (v & Hv & Hlookup).
  simpl in Hlookup.
  assert (Hkind : kind_of_value v = k).
  { pose proof (map_nth_error kind_of_value i vs Hv) as Hnth.
    rewrite Hkinds, Hk in Hnth. injection Hnth as <-. reflexivity. }
  pose proof (values_of_subkinds_nth statics _ vs i v sk Hsubkinds Hv Hsk)
    as Hat.
  apply (starts_typed good' good'' target statics handler_vars valuation' x ty
           Hscope Hfree).
  - intros v' Hv'. rewrite Hlookup in Hv'. injection Hv' as <-.
    exact (Htype statics handler_vars v Hkind Hat).
  - exact Hstart'.
  - apply starts_parts in Hstart' as (_ & _ & Hagrees & Hgood').
    apply (Hgood statics valuation' v Hgood').
    + rewrite (Hagrees x Hscope). exact Hlookup.
    + exact (Htype statics valuation' v Hkind Hat).
Qed.

Theorem results_start_bound : results_start_bound_statement.
Proof.
  intros good tenv target metadata params Hdistinct Hlength Hparams statics
    vars valuation vs Hstart Hvars Hkinds Hsubkinds Hrange.
  assert (Hlen : length params = length vs).
  { rewrite Hlength, <- Hkinds, length_map. reflexivity. }
  destruct (FlambdaInlineProofs.bind_params_some params vs vars Hlen)
    as [handler_vars Hbind].
  destruct
    (Hparams statics vars valuation vs handler_vars Hstart Hkinds Hsubkinds
       Hrange Hbind)
    as [valuation' Hstart'].
  exists handler_vars, valuation'. split; [ exact Hstart' | split ].
  - exact
      (FlambdaWrapReturnsProofs.eval_params_bound params vs vars handler_vars
         Hdistinct Hbind).
  - exact (bind_params_in_range params vs vars handler_vars Hrange Hvars Hbind).
Qed.

Theorem apply_exits_admit : apply_exits_admit_statement.
Proof.
  intros good good' tenv target ap k params metadata Hparams vars statics hp
    rd w handler_vars valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds
    Hbind.
  pose proof (quiet_keeps_statics (Apply ap) vars statics hp rd w eq_refl Hw)
    as Hsame.
  rewrite Hsame in Hsubkinds. rewrite Hsame.
  destruct (exit_in_range (Apply ap) vars statics hp rd w Hrange Hw)
    as [Hvalues _].
  exact
    (Hparams statics vars valuation (exit_values w) handler_vars Hstart
       Hkinds Hsubkinds Hvalues Hbind).
Qed.

(* ======================================================================== *)
(* Variables that an environment does not know                              *)
(* ======================================================================== *)

(* A number above every variable that a list of bindings binds. *)
Fixpoint above_variables {A : Type} (bindings : list (name * A)) : positive :=
  match bindings with
  | [] => 1%positive
  | (Name_var x, _) :: bindings =>
    Pos.max (Pos.succ x) (above_variables bindings)
  | (Name_symbol _, _) :: bindings => above_variables bindings
  end.

Lemma lookup_above_variables {A : Type} (bindings : list (name * A))
    (x : variable) :
  (above_variables bindings <= x)%positive ->
  Keyed.lookup name_eqb (Name_var x) bindings = None.
Proof.
  induction bindings as [ | [[y | s] a] bindings IH]; intros Hx; simpl.
  - reflexivity.
  - simpl in Hx.
    destruct (Pos.eqb_spec x y) as [-> | _]; [ lia | ].
    apply IH. lia.
  - apply IH. exact Hx.
Qed.

(* Variables from a number on, one for each kind. *)
Fixpoint params_from (first : positive) (kinds : list flambda_kind)
    : list (variable * flambda_kind) :=
  match kinds with
  | [] => []
  | kind :: kinds => (first, kind) :: params_from (Pos.succ first) kinds
  end.

Lemma params_from_parts (kinds : list flambda_kind) :
  ∀ first : positive,
    map snd (params_from first kinds) = kinds
    ∧ distinct (map fst (params_from first kinds)) = true
    ∧ ∀ x : variable,
        x ∈ map fst (params_from first kinds) -> (first <= x)%positive.
Proof.
  induction kinds as [ | kind kinds IH]; intros first; simpl.
  - split; [ reflexivity | split; [ reflexivity | intros x [] ] ].
  - destruct (IH (Pos.succ first)) as (Hkinds & Hdistinct & Habove).
    split; [ rewrite Hkinds; reflexivity | split ].
    + change
        (negb (among first (map fst (params_from (Pos.succ first) kinds)))
         && distinct (map fst (params_from (Pos.succ first) kinds))
         = true).
      rewrite Hdistinct, andb_true_r. apply negb_true_iff.
      destruct (among first (map fst (params_from (Pos.succ first) kinds)))
        eqn:Hamong; [ | reflexivity ].
      apply among_In in Hamong. apply Habove in Hamong. lia.
    + intros x [<- | Hin]; [ lia | ].
      apply Habove in Hin. lia.
Qed.

Theorem fresh_params_exist : fresh_params_exist_statement.
Proof.
  intros tenv kinds.
  set (first := above_variables (Typing_env.names_to_types tenv)).
  destruct (params_from_parts kinds first) as (Hkinds & Hdistinct & Habove).
  exists (params_from first kinds).
  split; [ exact Hkinds | split; [ exact Hdistinct | ] ].
  intros x Hin. rewrite mem_var_is_bound. unfold Keyed.is_bound.
  rewrite (lookup_above_variables (Typing_env.names_to_types tenv) x
             (Habove x Hin)).
  reflexivity.
Qed.

(* ======================================================================== *)
(* A call made direct                                                       *)
(* ======================================================================== *)

(* A call of a closure of the code [c] that is something is what the
   direct call of [c] is. *)
Lemma shape_of_call_made_direct (statics : static_env) (v : value)
    (kind : call_kind) (vs : list value) (args_arity return_arity : arity)
    (c : code_id) (slots : list (value_slot * value)) :
  closure_of statics v = Some (c, slots) ->
  shape_of_call statics v kind vs args_arity return_arity <> None ->
  shape_of_call statics v (Direct c) vs args_arity return_arity
  = shape_of_call statics v kind vs args_arity return_arity.
Proof.
  intros Hclosure Hsome.
  pose proof (closure_not_partial statics v (c, slots) Hclosure) as Hpartial.
  rewrite (shape_of_call_closure statics v kind vs args_arity return_arity
             Hpartial)
    in *.
  rewrite (shape_of_call_closure statics v (Direct c) vs args_arity
             return_arity Hpartial).
  unfold shape_of_closure_call in *. rewrite Hclosure in *.
  rewrite Pos.eqb_refl.
  destruct kind as [named | | code_ids].
  - destruct (Pos.eqb c named); [ reflexivity | ].
    contradiction Hsome. reflexivity.
  - reflexivity.
  - destruct
      (code_ids_allow code_ids c
       && known_arity_full statics c args_arity)%bool;
      [ reflexivity | ].
    contradiction Hsome. reflexivity.
Qed.

Theorem call_as_direct : call_as_direct_statement.
Proof.
  intros good tenv ap callee c Hcallee Hclosure statics vars valuation hp rd
    Hstart Hdefined.
  destruct ap as [callee0 kind args k exn extra args_arity return_arity].
  cbn [ap_callee] in Hcallee. subst callee0.
  unfold FlambdaSimplifyApplySpec.with_call_kind, alone in *.
  rewrite !step_apply in *. unfold exn_extra_simples in *.
  cbn [ap_callee ap_call_kind ap_args ap_continuation ap_exn_continuation
       ap_exn_extra_args ap_args_arity ap_return_arity]
    in *.
  destruct (eval_simple vars callee) as [v | ] eqn:Hv; [ | reflexivity ].
  destruct (eval_simples vars args) as [vs | ]; [ | reflexivity ].
  destruct (eval_simples vars (map fst extra)) as [extras | ];
    [ | reflexivity ].
  destruct (Hclosure statics vars valuation v Hstart Hv) as [slots Hslots].
  unfold call_function in *.
  rewrite
    (shape_of_call_made_direct statics v kind vs args_arity return_arity c slots
       Hslots);
    [ reflexivity | ].
  intros Hnone. rewrite Hnone in Hdefined. contradiction Hdefined.
  reflexivity.
Qed.

(* ======================================================================== *)
(* A use whose types say more than the handler states                       *)
(* ======================================================================== *)

Theorem exits_shown_accepted : exits_shown_accepted_statement.
Proof.
  intros good tenv e k metadata metadata' uses Haccepted Hshown vars statics
    hp rd w valuation Hstart Hstatics Hrange Hw Hk Hkinds Hsubkinds.
  destruct
    (Haccepted vars statics hp rd valuation w Hstart Hstatics Hrange Hw Hk
       (conj Hkinds Hsubkinds))
    as [Hkinds' Hsubkinds'].
  exact
    (Hshown vars statics hp rd w valuation Hstart Hstatics Hrange Hw Hk
       Hkinds' Hsubkinds').
Qed.
