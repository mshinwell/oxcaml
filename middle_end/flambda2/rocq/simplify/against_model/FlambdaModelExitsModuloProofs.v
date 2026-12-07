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


(* Proofs of the statements of FlambdaModelExitsModuloSpec.v. Nothing
   here needs review.

   The answers modulo a comparison permit only an exit, by the
   continuation of the exit of the term, whatever the variables: this
   gives their three properties. The rebuilding at [answers_same] is one
   at the answers modulo a reflexive comparison by
   FlambdaModelExitsProofs.rebuilt_answers_weaker. The refinement reads
   the two parts of [rebuilt_under]: where the term leaves a world, the
   rebuilt term ends, and since a state ends in one way only
   ([ends_unique], [exits_world_unique]) it leaves a world related to
   that one; and where the rebuilt term ends, the term goes wrong or
   exits. The witness that the refinement does not hold from every
   continuation environment is run on the machine: two terms that bind
   a symbol to blocks of different tags, and a handler that reads the
   tag. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaExitWorldSpec
  FlambdaExitWorldProofs FlambdaImportsSpec FlambdaRunUnderSpec
  FlambdaBindersSpec FlambdaWellFormedSpec FlambdaRangeSpec
  FlambdaLocationsSpec FlambdaRefinesModuloRenamingSpec
  FlambdaRefinesModuloSpec.
From OxCamlFlambda2Types Require Import FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvProofs.
From SimplifyAgainstModel Require Import FlambdaModelExitsSpec
  FlambdaModelExitsProofs FlambdaModelExitsModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* The answers modulo a comparison                                          *)
(* ======================================================================== *)

Theorem answers_modulo_avoid : answers_modulo_avoid_statement.
Proof.
  intros E k vars w w' Hcont (w'' & Hleaves & Hcont' & _) Hk.
  intros o. exfalso. apply Hcont.
  injection Hleaves as <-. rewrite Hcont'. exact Hk.
Qed.

Theorem answers_modulo_stable : answers_modulo_stable_statement.
Proof. intros E params vars handler_vars vs _ w o. reflexivity. Qed.

Theorem answers_modulo_fail_any : answers_modulo_fail_any_statement.
Proof. intros E vars w (w' & Hfails & _). discriminate Hfails. Qed.

Theorem answers_same_modulo : answers_same_modulo_statement.
Proof.
  intros E vars w o Hrefl Hsame. exists w.
  split; [ exact Hsame | split; [ reflexivity | apply Hrefl ] ].
Qed.

(* The answers modulo [E] permit what [answers_same] permits, and
   [answers_same] answers every exit. *)
Theorem rebuilt_same_modulo : rebuilt_same_modulo_statement.
Proof.
  intros good tenv E e e' Hrefl Hrebuilt.
  apply (rebuilt_answers_weaker good tenv answers_same (answers_modulo E));
    [ | exact Hrebuilt ].
  intros vars statics hp rd valuation w _ _ _ _. split.
  - intros o Hsame. exact (answers_same_modulo E vars w o Hrefl Hsame).
  - intros _ _. exists (Leaves w). reflexivity.
Qed.

(* ======================================================================== *)
(* At the answers modulo a comparison: a refinement                         *)
(* ======================================================================== *)

Theorem rebuilt_modulo_refines_alone : rebuilt_modulo_refines_alone_statement.
Proof.
  intros good tenv E e e' Hrefl Hrebuilt vars statics hp rd valuation
    Hstart Hstatics Hrange.
  destruct (Hrebuilt vars statics hp rd valuation Hstart Hstatics Hrange)
    as [Hprogress Hends].
  split.
  - (* The term leaves [w]: the rebuilt term ends, and leaves a world
       that the answers relate to [w]. *)
    intros w Hw.
    destruct (Hprogress w Hw) as [o Ho].
    { exists (Leaves w). exact (answers_same_modulo E vars w _ Hrefl eq_refl). }
    { intros (w' & Hfails & _). discriminate Hfails. }
    destruct (Hends o Ho) as [Hwrong | (w0 & Hw0 & Hafter)].
    + exfalso. pose proof (ends_unique _ (Leaves w) Fails Hw Hwrong) as Heq.
      discriminate Heq.
    + rewrite (exits_world_unique _ w0 w Hw0 Hw) in Hafter.
      destruct Hafter as (w' & -> & Hrelated).
      exists w'. split; [ exact Ho | exact Hrelated ].
  - (* The rebuilt term exits or goes wrong: so it ends, and the term goes
       wrong or exits. *)
    intros b Hnot Hb.
    destruct b as [k vs hp1 | | ]; [ | | contradiction Hnot; reflexivity ].
    + apply exits_world_behaves in Hb. destruct Hb as (st & rd1 & Hw').
      destruct (Hends (Leaves _) Hw') as [Hwrong | (w & Hw & _)];
        [ left; exact Hwrong | right; exists w; exact Hw ].
    + destruct (Hends Fails Hb) as [Hwrong | (w & Hw & _)];
        [ left; exact Hwrong | right; exists w; exact Hw ].
Qed.

(* ======================================================================== *)
(* Not from every continuation environment                                  *)
(* ======================================================================== *)

(* The two terms bind [tag_symbol] to a static block of the tag given
   and no field, then apply [tag_exit] to the symbol. The continuation
   environment [read_tag] binds [tag_exit] to a handler of one
   parameter, which reads the tag of the block by [Get_tag] and applies
   [tag_result], which is not bound, to it. *)
Definition tag_symbol : symbol := 1%positive.
Definition tag_exit : continuation := 1%positive.
Definition tag_result : continuation := 2%positive.
Definition tag_param : variable := 1%positive.
Definition tag_var : variable := 2%positive.

Definition bind_tag (tag : Z) : expr :=
  Let_static [Bind_symbol tag_symbol (Static_const_block tag [])]
    (Apply_cont (Apply_cont_expr tag_exit [Symbol tag_symbol] None)).

Definition read_tag : cont_env :=
  [(tag_exit,
    Closure
      (Handler [tag_param] (make_handler_metadata [Value])
         (Let tag_var (Naked_number Kind_naked_immediate)
            (Prim (Unary Get_tag) [Var tag_param])
            (Apply_cont (Apply_cont_expr tag_result [Var tag_var] None))))
      [] [] [])].

(* One step of the term: the static binding, up to the test whether the
   symbol is bound already. *)
Local Ltac unfold_bind_tag :=
  unfold alone, bind_tag; cbn [run step]; unfold rule_let_static;
  cbn [eval_static_bindings].

(* The term run alone goes wrong where the symbol is bound already, and
   otherwise leaves by [tag_exit] with the symbol, the heap as it was,
   and the block bound to the symbol. *)
Lemma bind_tag_alone (tag : Z) (vars : env) (statics : static_env)
    (hp : heap) (rd : read_record) :
  ((∃ a : statically_allocated_value,
      lookup tag_symbol (static_values statics) = Some a)
   ∧ behaves (alone (bind_tag tag) vars statics hp rd) Goes_wrong)
  ∨ (lookup tag_symbol (static_values statics) = None
     ∧ exits_world (alone (bind_tag tag) vars statics hp rd)
         (Exit_world tag_exit [Value_symbol tag_symbol]
            (Static_env (static_code statics)
               ((tag_symbol, Static_block tag []) :: static_values statics))
            hp rd)).
Proof.
  destruct (lookup tag_symbol (static_values statics)) as [a | ]
    eqn:Hlookup.
  - left. split; [ exists a; reflexivity | ].
    exists 1%nat. unfold_bind_tag.
    rewrite Hlookup. reflexivity.
  - right. split; [ reflexivity | ].
    exists 1%nat. eexists. split.
    { unfold_bind_tag.
      rewrite Hlookup. reflexivity. }
    split; reflexivity.
Qed.

(* Two such terms, whatever their tags, are a rebuilding of each other
   at the answers modulo a reflexive comparison: they go wrong at the
   same starts, and elsewhere leave by the same continuation with the
   same values and heap. *)
Lemma bind_tag_rebuilt (E : exit_comparison) (tag tag' : Z) :
  comparison_reflexive E ->
  rebuilt_under good_always Typing_env.create (answers_modulo E)
    (bind_tag tag) (bind_tag tag').
Proof.
  intros Hrefl vars statics hp rd valuation _ _ _.
  destruct (bind_tag_alone tag vars statics hp rd)
    as [((a & Hbound) & Hwrong) | (Hfree & Hw)];
    destruct (bind_tag_alone tag' vars statics hp rd)
      as [((a' & Hbound') & Hwrong') | (Hfree' & Hw')].
  - split.
    + intros w _ _ _. exists Fails. exact Hwrong'.
    + intros o _. left. exact Hwrong.
  - rewrite Hbound in Hfree'. discriminate Hfree'.
  - rewrite Hbound' in Hfree. discriminate Hfree.
  - split.
    + intros w _ _ _. exact (ex_intro _ (Leaves _) Hw').
    + intros o Ho. right. eexists. split; [ exact Hw | ].
      rewrite (ends_unique _ o (Leaves _) Ho Hw').
      eexists. split; [ reflexivity | ].
      split; [ reflexivity | apply Hrefl ].
Qed.

(* From the unit start with [read_tag], the term leaves by
   [tag_result] with the tag as a naked immediate. *)
Lemma read_tag_exits (tag : Z) :
  exits_world
    (State (bind_tag tag) [] read_tag (imports_statics []) empty_heap
       no_reads)
    (Exit_world tag_result [Value_const (Naked_immediate tag)]
       (Static_env [] [(tag_symbol, Static_block tag [])]) empty_heap
       no_reads).
Proof.
  exists 3%nat. eexists. split; [ reflexivity | ].
  split; reflexivity.
Qed.

(* So the term of tag 1 does not refine the term of tag 0 from
   [read_tag], at a relation between worlds that never relates a world
   of the value 0 to one of the value 1. *)
Lemma read_tag_distinct (R : exit_world -> exit_world -> Prop) :
  (∀ w w' : exit_world,
    exit_values w = [Value_const (Naked_immediate 0)] ->
    exit_values w' = [Value_const (Naked_immediate 1)] ->
    ~ R w w') ->
  ~ refines_world R
      (State (bind_tag 0) [] read_tag (imports_statics []) empty_heap
         no_reads)
      (State (bind_tag 1) [] read_tag (imports_statics []) empty_heap
         no_reads).
Proof.
  intros Hdistinct [Hexits _].
  destruct (Hexits _ (read_tag_exits 0)) as (w' & Hw' & Hrelated).
  rewrite (exits_world_unique _ _ _ Hw' (read_tag_exits 1)) in Hrelated.
  refine (Hdistinct _ _ _ _ Hrelated); reflexivity.
Qed.

(* The witness: the terms of tags 0 and 1, with [read_tag]. *)
Theorem rebuilt_modulo_not_from_conts : rebuilt_modulo_not_from_conts_statement.
Proof.
  destruct
    (proj2 (starts_always Typing_env.create (imports_statics []) [])
       (create_satisfied _ _))
    as [valuation Hstart].
  exists (bind_tag 0), (bind_tag 1), read_tag, valuation.
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ intros E Hrefl; exact (bind_tag_rebuilt E 0 1 Hrefl) | ].
  split; [ exact Hstart | ].
  split; [ unfold static_code_closed; simpl; constructor | ].
  split; [ exact (unit_start_in_range [] (bind_tag 0) eq_refl) | ].
  split; apply read_tag_distinct.
  - intros w w' Hvalues Hvalues' (_ & Hequal & _).
    rewrite Hvalues, Hvalues' in Hequal. discriminate Hequal.
  - intros w w' Hvalues Hvalues' (_ & p & Hpermuted & _).
    rewrite Hvalues, Hvalues' in Hpermuted. cbn in Hpermuted.
    discriminate Hpermuted.
Qed.

(* ======================================================================== *)
(* Two units                                                                *)
(* ======================================================================== *)

(* A unit is the term run alone from no variable, the static environment
   of its imports, the empty heap and no reads, which is a start whose
   static code is closed and, where the numbers of the unit are in
   range, a start in range. *)
Theorem rebuilt_modulo_unit : rebuilt_modulo_unit_statement.
Proof.
  intros good imports tenv E source target valuation Hrefl Hstart Hnumbers
    Hrebuilt.
  unfold unit_refines_modulo.
  apply (rebuilt_modulo_refines_alone good tenv E source target Hrefl
           Hrebuilt [] _ _ _ valuation Hstart).
  - unfold static_code_closed. simpl. constructor.
  - exact (unit_start_in_range imports source Hnumbers).
Qed.
