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

(* The proof of the one statement of
   SimplifyNamedReifyBindsMachineSpec.v, OVER EVERY MACHINE:
   [gjoin_gives_unit_premise]: the whole premise of the join
   ([gjoin_premise]) gives the whole premise of the unit
   ([greify_binds_premise], SimplifyReifyBindsMachineSpec.v) at the
   state of the call, and the run of the text from that state.

   HOW. The premise of the join is taken apart into its four parts.
   - The eight groups are the first eight conjuncts of the premise
     of the unit, each as it is.
   - The call gives that its state has [ok] and holds the six
     arguments. WHAT IS HELD OF THE SIX GIVES WHAT IS HELD OF THE
     THREE (the accumulator, the bound variable, the kind): what is
     held of a pair is what is held of its two parts, by computation
     on the code of the pair, over every machine and every record of
     states.
   - The caller's condition has the two conditions on the model's
     values, and, USED AT THE ONE STATE OF THE CALL with the run of
     [result_kind] that the call has as its witness, the start
     condition of the unit there.
   - The claim of text, at the arguments, the fuel and the state of
     the call, says that the run of the declared function, read by
     the identity, ends as the run of the text ends; the run of the
     declared function returned, so the run of the text returned the
     same at the same state.
   NO LAW BESIDE THE PREMISE IS USED: not that [stays] is reflexive
   or transitive, nothing of the list of calls, and no law of the
   groups to make a new fact of a state. THE PREMISE REMAINS THE
   HYPOTHESIS OF THE STATEMENT, WHOLE: its eight groups (31 named
   fields), the claim of text, the call and the caller's condition.
   The groups are passed on as they are.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyReifyBindsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyNameKindMachineSpec SimplifyEquationClaimsSpec
  SimplifyValueTextsMachineSpec SimplifyReifyBindsMachineSpec
  SimplifyNamedReifyBindsMachineSpec.

Theorem gjoin_gives_unit_premise : gjoin_gives_unit_premise_statement.
Proof.
  intros O El_o O1 El_o1 MC St dacc_c te_c ty_c smp_c bvar_c nm_c vr_c kd_c
    denv_c answer_c named_c mw_c sn_c mode_c num_c nset_c pset_c dat_c det_c
    dbg_c CD VD ND Prim Out El Rs Ns tc cr tn nr tnm nmr Vs kind_of da_text
    de_text text_denv de_te answer_case answer_simple answer_invalid
    named_simple created_is bv_mode bv_var da_denv name_var de_typing_env
    find_type reify is_normal simple_var simple_equal type_kind alias_of
    add_equation create_simple create_term elements pair_elements add_eq_var
    add_eq_var_text with_denv with_denv_text result_kind try_reify
    try_reify_text.
  intros prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out
    [Groups [Htext [Hcalled [Hscope [Hfits Hstart]]]]].
  destruct Groups as (Laws & HH & HV & HVT & HT & G & GN & GE).
  destruct Hcalled as (Hok & Hheld & Hst & Hk & Hrun).
  (* what is held of the six gives what is held of the three *)
  assert (Hheld3 : gheld St s1 (dacc1, x, kind_c)).
  { destruct Hheld as [[[[[Hd _] _] Hx] Hkd] _].
    exact (conj (conj Hd Hx) Hkd). }
  split.
  - unfold greify_binds_premise.
    split; [exact Laws | ].
    split; [exact HH | ].
    split; [exact HV | ].
    split; [exact HVT | ].
    split; [exact HT | ].
    split; [exact G | ].
    split; [exact GN | ].
    split; [exact GE | ].
    split; [exact Hscope | ].
    split; [exact Hfits | ].
    split; [exact Hok | ].
    split; [exact Hheld3 | ].
    exact (Hstart s1 kind_c Hok Hst Hheld3 (ex_intro _ n (ex_intro _ s0 Hk))).
  - pose proof (Htext dacc1 dbg1 term x kind_c allow n s1) as E.
    rewrite Hrun in E. cbn in E. symmetry. exact E.
Qed.
