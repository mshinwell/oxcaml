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


(* The proof of the statement of SimplifyNamedBinaryBindsSpec.v.
   Nothing here needs review but that the theorem has the statement of
   its name. Nothing is assumed in this file: the readings, the groups
   of contracts and the premises of the statement are premises of the
   theorem, as the statement has them. This file follows no file of the
   compiler: it steps through the Rocq text of Simplify by the names of
   that text, and writes out no function of it.

   The way. [simplify_named] runs [simplify_named0] under a handler of
   the fatal error; the handler raises the error again, so it never
   returns (the group [library]). In [simplify_named0] the pattern is
   at the normal mode and is the one variable (the premise). The cost
   of specialization is noted: by the two texts, the accumulator
   returned has the typing environment of the one given, so it reads
   as the same environment of the model. The premise then gives the
   two nests of SimplifyPrimitiveBinaryBindsSpec.v of that accumulator
   and of the debugging information completed. The declared
   [simplify_primitive] runs as its text, and the theorem of
   SimplifyPrimitiveBinaryBindsProofs.v says what its result is: not
   Rewritten, and Invalid or with the flag [try_reify] false. An
   Invalid result gives the answer Invalid. For a result with a term,
   the check of the invariants returns nothing or is a fatal error,
   which never returns; the flag is false, so the one binding is made
   of the term of the result, and the two getters return what the
   group [named_results] says. [simplify_named] then counts the
   operations removed, of which nothing is needed. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.contracts.Printexc.
Require SimplifyPort.Simplify_named SimplifyPort.Simplify_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Downwards_env Flambda Flambda2_types Flambda_kind
  Flambda_primitive Name Name_mode Or_invalid Removed_operations
  Simple Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive Simplify_primitive_result Specialization_cost
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaSubkindSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  FlambdaPortIntArithInvalidProofs FlambdaPortIntArithInvalidTermProofs
  SimplifyTactics SimplifyApplyContProofs SimplifySimpleProofs
  SimplifyBindingProofs SimplifyPrimitiveBinaryBindsSpec
  SimplifyPrimitiveBinaryBindsProofs SimplifyNamedBinaryBindsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The cost of specialization is noted                                   *)
(* ======================================================================== *)

(* [DE.map_specialization_cost] keeps the typing environment. *)
Lemma map_cost_keeps (X : expr_readings) :
  named_texts X ->
  forall
    (f : SimplifyPort.decl.Specialization_cost.t ->
         M SimplifyPort.decl.Specialization_cost.t)
    (denv : SimplifyPort.decl.Downwards_env.t),
    if_returns
      (SimplifyPort.decl.Downwards_env.map_specialization_cost f denv)
      (fun denv' => denv_typing_env X denv' = denv_typing_env X denv).
Proof.
  intros HN f denv.
  apply
    (via_text _ _ _ _
       (fun t : DEt.t => DEt.typing_env t = DEt.typing_env (de_text X denv))
       (text_de_map_specialization_cost X HN f denv));
    [ | intros denv' H; exact H].
  unfold DEt.map_specialization_cost.
  m_any cost. m_ret. reflexivity.
Qed.

(* [DA.map_denv] with [DE.map_specialization_cost] keeps the typing
   environment of the accumulator. *)
Lemma map_denv_cost_keeps (X : expr_readings) :
  primitive_texts X -> named_texts X ->
  forall (dacc : DA.t)
    (f : SimplifyPort.decl.Specialization_cost.t ->
         M SimplifyPort.decl.Specialization_cost.t),
    if_returns
      (SimplifyPort.decl.Downwards_acc.map_denv dacc
         (SimplifyPort.decl.Downwards_env.map_specialization_cost f))
      (fun dacc' =>
         accumulator_typing_env X dacc' = accumulator_typing_env X dacc).
Proof.
  intros HP HN dacc f.
  apply
    (via_text _ _ _ _
       (fun t : DAt.t =>
          denv_typing_env X (DAt.denv t) = accumulator_typing_env X dacc)
       (text_da_map_denv X HP dacc _));
    [ | intros dacc' H; exact H].
  unfold DAt.map_denv.
  m_with (map_cost_keeps X HN f (DAt.denv (da_text X dacc))) as denv' Hdenv'.
  m_ret. exact Hdenv'.
Qed.

(* ======================================================================== *)
(* 2. The function under the handler                                        *)
(* ======================================================================== *)

(* [simplify_named0] at a binary primitive that reads: the answer is
   not Rewritten, and with whatever count of operations removed it is
   [named_binds]. *)
Lemma named0_binds :
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
    writes_no_reference -> named_texts X -> named_results ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : P.binary_primitive)
      (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1 o2 : Simple.t)
      (dbg : Debuginfo.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (x : Bound_var.t) (tenv : Typing_env.t) (o1_m o2_m : simple)
      (x_m : variable),
      binary_primitive_reads prim = Some prim_m ->
      accumulator_reads R dacc tenv ->
      simple_reads R o1 o1_m ->
      simple_reads R o2 o2_m ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true ->
      Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true ->
      types_well_formed tenv ->
      pattern_binds pattern x ->
      bound_variable_reads var_of x x_m ->
      primitive_premises R X var_of good good' dacc prim o1 o2 dbg x tenv
        x_m o1_m o2_m ->
      if_returns
        (SN.simplify_named0 dacc pattern
           (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
           simplify_function_body)
        (fun answer =>
           match answer with
           | SimplifyPort.decl.Simplified_named.Rewritten _ => False
           | SimplifyPort.decl.Simplified_named.Simplified outcome =>
             forall removed : SimplifyPort.decl.Removed_operations.t,
               named_binds R good good' x_m
                 (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive
                    prim_m)
                 tenv (binary_term prim_m o1_m o2_m) pattern
                 (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg)
                 (SimplifyPort.decl.Simplified_named.Simplified
                    (outcome, removed))
           end).
Proof.
  intros R Q X name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hnt Hnr
    good good' dacc pattern prim prim_m o1 o2 dbg simplify_function_body x
    tenv o1_m o2_m x_m Hreads Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hpattern Hx
    Hprem.
  apply if_returns_from_state. intros s0.
  pose proof (accumulator_text_env R X Ht dacc tenv s0 Hacc) as Henv.
  fold (accumulator_typing_env X dacc) in Henv.
  unfold primitive_premises in Hprem.
  unfold SN.simplify_named0. cbv zeta.
  (* The machine width: nothing is needed of it. *)
  m_assoc. m_any denv0. m_any machine_width. cbv beta iota.
  (* The pattern is at the normal mode, and is the one variable. *)
  m_with (proj1 Hpattern) as mode Hmode. cbv beta in Hmode.
  m_with Hmode as normal Hnormal. cbv beta in Hnormal. subst normal.
  cbv beta iota delta [negb].
  m_with (proj2 Hpattern) as v Hv. cbv beta in Hv. subst v.
  (* The cost of specialization: the accumulator reads as before. *)
  unfold papp1, papp2. m_assoc. m_pure. m_assoc. m_pure.
  m_with
    (if_returns_both _ _ _
       (map_denv_cost_keeps X Hpt Hnt dacc
          (SimplifyPort.decl.Specialization_cost.add_prim x
             (P.Binary prim o1 o2)))
       Hprem)
    as dacc1 Hdacc1.
  destruct Hdacc1 as [Hkeep Hprem1]. cbv beta in Hkeep, Hprem1.
  assert (Hacc1 : accumulator_reads R dacc1 tenv).
  { apply (text_env_accumulator R X Ht dacc1 tenv). rewrite Hkeep.
    exact Henv. }
  (* The debugging information. *)
  m_assoc. m_with Hprem1 as denv1 Hdenv1. cbv beta in Hdenv1.
  m_with Hdenv1 as dbg1 Hdbg1. cbv beta in Hdbg1.
  destruct Hdbg1 as [Hcse Hprem2].
  (* [simplify_primitive], by its text and its theorem. *)
  m_with
    (via_text _ _ _ _ _
       (text_simplify_primitive X Hnt dacc1 (P.Binary prim o1 o2) dbg1 x)
       (simplify_prim_binary_binds R Q X name_of var_of kind_of subkind_of
          Hn Hs Hl Hm Hp Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt
          Hpc Hmk Hset Hiter Hw good good' dacc1 prim o1 o2 dbg1 x tenv
          o1_m o2_m x_m Hacc1 Ho1 Ho2 Hmem1 Hmem2 Htwf Hx Hcse Hprem2)
       (fun r H => H))
    as r Hr.
  cbv beta in Hr.
  rewrite
    (answer_unfolded R good good' prim prim_m o1_m o2_m x_m tenv r Hreads)
    in Hr.
  destruct Hr as [Hbinds Hflag].
  destruct r as [simplified | f]; [ | exfalso; exact Hbinds].
  destruct simplified as [simplified_named try_reify dacc2].
  unfold result_binds in Hbinds. unfold does_not_reify in Hflag.
  cbn [SPR.simplified_named SPR.try_reify SPR.dacc] in Hbinds, Hflag.
  cbv beta iota.
  destruct simplified_named as [sn | ]; cbv beta iota.
  - (* A result with a term. The check of the invariants returns
       nothing, or is a fatal error. *)
    unfold seq, fatal_errorf4. m_assoc. m_any check. m_assoc.
    m_any missing. cbv beta. destruct missing; cbv beta iota.
    + apply (if_returns_bind _ _ (fun _ : unit => False));
        [apply if_returns_fatal | intros u Hu; contradiction].
    + m_pure.
      (* The flag is false: the binding is kept as the result has
         it. *)
      rewrite Hflag. cbv beta iota delta [negb].
      destruct Hbinds as (d' & tenv' & Hterm & Hruns & Hacc2 & Hstarts).
      m_with
        (if_returns_both _ _ _
           (created_bindings Hnr dacc2
              (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                 (Some
                    (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2)
                       dbg))))
           (created_dacc Hnr dacc2
              (SimplifyPort.decl.Simplified_named.Keep_binding pattern sn
                 (Some
                    (SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2)
                       dbg)))))
        as result Hresult.
      destruct Hresult as [Hlist Hdacc]. cbv beta in Hlist, Hdacc.
      m_ret. intros removed. cbn [named_binds]. split.
      * m_weaken Hlist as bindings Hbindings. cbv beta in Hbindings.
        exists sn, d'. exact (conj Hbindings (conj Hterm Hruns)).
      * m_weaken Hdacc as dacc' Hdacc'. cbv beta in Hdacc'. subst dacc'.
        exists tenv'. exact (conj Hacc2 Hstarts).
  - (* An Invalid result: the answer is Invalid, and the primitive has
       no value. *)
    m_ret. intros removed. exact Hbinds.
Qed.

(* ======================================================================== *)
(* 3. The theorem                                                           *)
(* ======================================================================== *)

Theorem simplify_named_binary_binds : simplify_named_binary_binds_statement.
Proof.
  intros R Q X name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp Hc Hrs Hrm
    Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset Hiter Hw Hlib Hnt
    Hnr good good' dacc pattern prim o1 o2 dbg simplify_function_body x tenv
    o1_m o2_m x_m Hacc Ho1 Ho2 Hmem1 Hmem2 Htwf Hpattern Hx Hprem.
  unfold named_binary_answer.
  destruct (binary_primitive_reads prim) as [prim_m | ] eqn:Hreads;
    [ | apply if_returns_any; intros answer; exact I].
  unfold SN.simplify_named.
  apply
    (SimplifySimpleProofs.if_returns_match_exn _ _ _ _ _ _
       (named0_binds R Q X name_of var_of kind_of subkind_of Hn Hs Hl Hm Hp
          Hc Hrs Hrm Hac Hpe Hum Ht Hb Hd He Hf Hal Hsi Hpt Hpc Hmk Hset
          Hiter Hw Hnt Hnr good good' dacc pattern prim prim_m o1 o2 dbg
          simplify_function_body x tenv o1_m o2_m x_m Hreads Hacc Ho1 Ho2
          Hmem1 Hmem2 Htwf Hpattern Hx Hprem)).
  - (* What is returned: the operations removed are counted. *)
    intros answer Hanswer.
    destruct answer as [result | f]; [ | exfalso; exact Hanswer].
    m_any mode. m_any removed. m_ret. exact (Hanswer removed).
  - (* The handler raises the fatal error again: it never returns. *)
    intros p. m_any bt. m_any u. apply if_returns_of_none.
    intros n s a s'.
    exact
      (SimplifyPort.contracts.Printexc.raise_with_backtrace_never_returns
         (raise_again Hlib) _ _ bt n s a s').
Qed.
