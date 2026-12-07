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


(* Proofs of the statements of FlambdaStaticNamesStackSpec.v. Nothing
   here needs review.

   Each part of the machine with the stack commutes with the renaming
   by an equation: a call by the equations of the calls of
   FlambdaStaticNamesMachineProofs.v, the unwinding of the stack by
   induction on a bound of its length, and the other constructs by
   [step_relabelled]. The run follows by induction on the fuel, and the
   behaviours from the run, where the renaming of values and of heaps is
   undone by the inverse renaming. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaContainerTypesProofs FlambdaValueSpec FlambdaHeapSpec
  FlambdaSemanticsStateSpec
  FlambdaSemanticsLetContSpec FlambdaSemanticsApplyContSpec
  FlambdaSemanticsSwitchSpec FlambdaSemanticsSpec FlambdaSemanticsLawsProofs
  FlambdaNominalSpec FlambdaStaticNamesSpec FlambdaStaticNamesProofs
  FlambdaStaticNamesPrimitiveSpec FlambdaStaticNamesPrimitiveProofs
  FlambdaStaticNamesMachineSpec FlambdaStaticNamesMachineProofs
  FlambdaTrapSpec FlambdaStaticNamesStackSpec.
Import ListNotations.

Section Parts.

Variable r : static_renaming.

(* A call of a shape renamed, under the stack renamed, comes to the
   result renamed, where what a partial application comes to commutes
   with the renaming. The two continuations of the code are kept. *)
Lemma stack_run_call_relabel
    (return_partial return_partial' : value -> stack_result)
    (shape : option call_shape) (return_arity : arity)
    (return_to : cont_value) (extra : list value) (statics : static_env)
    (hp : heap) (rd : read_record) (st : stack) :
  (∀ partial : value,
    return_partial' (relabel_value r partial)
    = relabel_stack_result r (return_partial partial)) ->
  stack_run_call return_partial' (option_map (relabel_shape r) shape)
    return_arity (relabel_cont_value r return_to)
    (map (relabel_value r) extra) (relabel_static_env r statics)
    (relabel_heap r hp) rd (relabel_stack r st)
  = relabel_stack_result r
      (stack_run_call return_partial shape return_arity return_to extra
         statics hp rd st).
Proof.
  intros Hpartial.
  destruct shape
    as [[closure c vs args_arity
        | closure c vs remaining args_arity remaining_arity | partial] | ];
    cbn [option_map relabel_shape stack_run_call];
    [ | | apply Hpartial | reflexivity ].
  - rewrite code_return_continuation_relabel,
      code_exn_continuation_relabel.
    pose proof
      (call_code_relabel r closure c vs args_arity return_arity
         (Outer (code_return_continuation c))
         (Outer (code_exn_continuation c)) statics hp rd)
      as Hcall.
    cbn [relabel_cont_value] in Hcall. rewrite Hcall.
    destruct
      (call_code closure c vs args_arity return_arity
         (Outer (code_return_continuation c))
         (Outer (code_exn_continuation c)) statics hp rd);
      reflexivity.
  - rewrite code_return_continuation_relabel,
      code_exn_continuation_relabel, code_result_arity_relabel.
    pose proof
      (call_code_relabel r closure c vs args_arity (code_result_arity c)
         (Outer (code_return_continuation c))
         (Outer (code_exn_continuation c)) statics hp rd)
      as Hcall.
    cbn [relabel_cont_value] in Hcall. rewrite Hcall.
    destruct
      (call_code closure c vs args_arity (code_result_arity c)
         (Outer (code_return_continuation c))
         (Outer (code_exn_continuation c)) statics hp rd);
      reflexivity.
Qed.

(* Leaving with values renamed, under the stack renamed, comes to the
   result renamed. [unwind] goes down the stack two entries at a time
   where a call returns, so the induction is on a bound of the
   length. *)
Lemma unwind_relabel (statics : static_env) :
  ∀ (n : nat) (st : stack) (how : leaving) (vs : list value) (hp : heap)
    (rd : read_record),
    length st <= n ->
    unwind (relabel_stack r st) how (map (relabel_value r) vs)
      (relabel_static_env r statics) (relabel_heap r hp) rd
    = relabel_stack_result r (unwind st how vs statics hp rd).
Proof.
  intros n.
  induction n as [ | n IH]; intros st how vs hp rd Hlen.
  - destruct st; [ | cbn [length] in Hlen; lia ].
    destruct how; reflexivity.
  - destruct how as [k | ].
    + destruct st
        as [ | [c | ret exn return_to extra
               | ret exn remaining remaining_arity return_arity return_to
                   extra] rest];
        [ reflexivity | | | ].
      * destruct rest
          as [ | [c' | ret exn return_to extra
                 | ret exn remaining remaining_arity return_arity return_to
                     extra] rest];
          [ reflexivity | reflexivity | | ].
        -- cbn [relabel_stack map relabel_stack_entry unwind].
           destruct (Pos.eqb k ret); [ | reflexivity ].
           rewrite apply_cont_value_relabelled.
           destruct (apply_cont_value return_to vs statics hp rd)
             as [s | k' vs' hp' rd' | ];
             cbn [relabel_step_result relabel_stack_result];
             [ reflexivity | | reflexivity ].
           apply IH. cbn [length] in Hlen. lia.
        -- cbn [relabel_stack map relabel_stack_entry unwind].
           destruct (Pos.eqb k ret); [ | reflexivity ].
           destruct vs as [ | v [ | v' vs]]; try reflexivity.
           cbn [map].
           pose proof
             (shape_of_call_relabel r statics v Indirect_unknown_arity
                remaining remaining_arity return_arity)
             as Hshape.
           cbn [relabel_call_kind map] in Hshape. rewrite Hshape.
           apply stack_run_call_relabel. intros partial.
           pose proof
             (apply_cont_value_relabelled r return_to [partial] statics hp
                rd)
             as Happly.
           cbn [map] in Happly. rewrite Happly.
           destruct (apply_cont_value return_to [partial] statics hp rd)
             as [s | k' vs' hp' rd' | ];
             cbn [relabel_step_result relabel_stack_result];
             [ reflexivity | | reflexivity ].
           apply IH. cbn [length] in Hlen. lia.
      * cbn [relabel_stack map relabel_stack_entry unwind].
        destruct (Pos.eqb k exn); [ | reflexivity ].
        rewrite <- map_app. apply IH. cbn [length] in Hlen. lia.
      * cbn [relabel_stack map relabel_stack_entry unwind].
        destruct (Pos.eqb k exn); [ | reflexivity ].
        rewrite <- map_app. apply IH. cbn [length] in Hlen. lia.
    + destruct st
        as [ | [c | ret exn return_to extra
               | ret exn remaining remaining_arity return_arity return_to
                   extra] rest];
        [ reflexivity | | reflexivity | reflexivity ].
      cbn [relabel_stack map relabel_stack_entry unwind].
      rewrite apply_cont_value_relabelled.
      destruct (apply_cont_value c vs statics hp rd)
        as [s | k' vs' hp' rd' | ];
        cbn [relabel_step_result relabel_stack_result];
        [ reflexivity | | reflexivity ].
      apply IH. cbn [length] in Hlen. lia.
Qed.

Lemma stack_enter_relabel (c : cont_value) (vs : list value)
    (statics : static_env) (hp : heap) (rd : read_record) (st : stack) :
  stack_enter (relabel_cont_value r c) (map (relabel_value r) vs)
    (relabel_static_env r statics) (relabel_heap r hp) rd
    (relabel_stack r st)
  = relabel_stack_result r (stack_enter c vs statics hp rd st).
Proof.
  unfold stack_enter. rewrite apply_cont_value_relabelled.
  destruct (apply_cont_value c vs statics hp rd) as [s | k vs' hp' rd' | ];
    cbn [relabel_step_result relabel_stack_result];
    [ reflexivity | | reflexivity ].
  exact
    (unwind_relabel statics (length st) st (Leaving_by k) vs' hp' rd'
       (le_n _)).
Qed.

Lemma is_raise_relabel (ac : apply_cont) :
  is_raise (relabel_apply_cont r ac) = is_raise ac.
Proof. reflexivity. Qed.

Lemma stack_call_relabel (ap : apply_expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record) (st : stack) :
  stack_call (relabel_apply r ap) (relabel_env r vars)
    (relabel_cont_env r conts) (relabel_static_env r statics)
    (relabel_heap r hp) rd (relabel_stack r st)
  = relabel_stack_result r (stack_call ap vars conts statics hp rd st).
Proof.
  unfold stack_call. rewrite exn_extra_simples_relabel.
  cbn [relabel_apply ap_callee ap_call_kind ap_args ap_continuation
       ap_exn_continuation ap_args_arity ap_return_arity].
  destruct (ap_callee ap) as [callee_simple | ]; cbn [option_map].
  - rewrite eval_simple_relabelled, !eval_simples_relabel.
    destruct (eval_simple vars callee_simple) as [callee | ];
      cbn [option_map]; [ | reflexivity ].
    destruct (eval_simples vars (ap_args ap)) as [vs | ];
      cbn [option_map]; [ | reflexivity ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      cbn [option_map]; [ | reflexivity ].
    rewrite resolve_relabel, shape_of_call_relabel.
    apply stack_run_call_relabel. intros partial.
    exact (stack_enter_relabel _ [partial] statics hp rd st).
  - rewrite !eval_simples_relabel.
    destruct (eval_simples vars (ap_args ap)) as [vs | ];
      cbn [option_map]; [ | reflexivity ].
    destruct (eval_simples vars (exn_extra_simples ap)) as [extra | ];
      cbn [option_map]; [ | reflexivity ].
    rewrite resolve_relabel, shape_of_no_callee_call_relabel.
    apply stack_run_call_relabel. intros partial. reflexivity.
Qed.

Lemma stack_apply_cont_relabel (ac : apply_cont) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record) (st : stack) :
  stack_apply_cont (relabel_apply_cont r ac) (relabel_env r vars)
    (relabel_cont_env r conts) (relabel_static_env r statics)
    (relabel_heap r hp) rd (relabel_stack r st)
  = relabel_stack_result r
      (stack_apply_cont ac vars conts statics hp rd st).
Proof.
  unfold stack_apply_cont. rewrite is_raise_relabel.
  cbn [relabel_apply_cont ac_args ac_continuation ac_trap_action].
  rewrite eval_simples_relabel.
  destruct (eval_simples vars (ac_args ac)) as [vs | ];
    cbn [option_map]; [ | reflexivity ].
  rewrite resolve_relabel.
  destruct (ac_trap_action ac) as [[k | k kind] | ].
  - rewrite resolve_relabel.
    exact
      (stack_enter_relabel _ vs statics hp rd
         (Trap (resolve k conts) :: st)).
  - destruct (is_raise ac).
    + exact (unwind_relabel statics (length st) st Raising vs hp rd
               (le_n _)).
    + destruct st
        as [ | [c | ret exn return_to extra
               | ret exn remaining remaining_arity return_arity return_to
                   extra] rest];
        [ reflexivity | | reflexivity | reflexivity ].
      apply stack_enter_relabel.
  - apply stack_enter_relabel.
Qed.

End Parts.

(* ======================================================================== *)
(* A step, a run and the behaviours                                         *)
(* ======================================================================== *)

Theorem stack_step_relabelled : stack_step_relabelled_statement.
Proof.
  intros r s st.
  pose proof (step_relabelled r s) as Hstep. revert Hstep.
  unfold stack_step. rewrite (state_eta s). unfold relabel_state.
  simpl_state.
  destruct (state_expr s)
    as [ x kind d body | xs decls slots body | bindings body | k h body
       | handlers body | ap | ac | scrutinee arms | ];
    intros Hstep;
    try (cbn [relabel_expr]; cbn [relabel_expr] in Hstep; rewrite Hstep;
         match goal with
         | |- context [step ?s'] => destruct (step s')
         end;
         reflexivity).
  - apply stack_call_relabel.
  - apply stack_apply_cont_relabel.
Qed.

Theorem stack_run_relabelled : stack_run_relabelled_statement.
Proof.
  intros r fuel. induction fuel as [ | fuel IH]; intros s st;
    cbn [stack_run]; [ reflexivity | ].
  rewrite stack_step_relabelled.
  destruct (stack_step s st) as [s' st' | k vs hp | ];
    cbn [relabel_stack_result]; [ apply IH | reflexivity | reflexivity ].
Qed.

Theorem stack_behaves_relabelled : stack_behaves_relabelled_statement.
Proof.
  intros r s st [k vs hp | | ]; cbn [relabel_behaviour stack_behaves].
  - split; intros [fuel Hrun]; exists fuel; revert Hrun;
      rewrite stack_run_relabelled.
    + destruct (stack_run fuel s st) as [s' st' | k' vs' hp' | ];
        cbn [relabel_stack_result]; try discriminate.
      intros [= -> Hvs Hhp].
      apply (f_equal (map (relabel_value (inverse_static_renaming r))))
        in Hvs.
      apply (f_equal (relabel_heap (inverse_static_renaming r))) in Hhp.
      rewrite !(proj1 (relabel_values_inverse r _)) in Hvs.
      rewrite !(proj1 (relabel_heap_inverse r _)) in Hhp.
      subst vs' hp'. reflexivity.
    + intros ->. reflexivity.
  - split; intros [fuel Hrun]; exists fuel; revert Hrun;
      rewrite stack_run_relabelled;
      destruct (stack_run fuel s st); cbn [relabel_stack_result];
      intros Hrun; try discriminate; reflexivity.
  - split; intros Hdiverges fuel; specialize (Hdiverges fuel);
      revert Hdiverges; rewrite stack_run_relabelled;
      destruct (stack_run fuel s st) as [s' st' | k vs hp | ];
      cbn [relabel_stack_result];
      intros (t & st'' & Ht); try discriminate; eauto.
Qed.

Theorem initial_stack_relabelled : initial_stack_relabelled_statement.
Proof. intros r unit_exn. reflexivity. Qed.
