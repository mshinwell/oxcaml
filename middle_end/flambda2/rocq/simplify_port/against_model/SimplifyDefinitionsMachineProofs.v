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


(* THE PROOF THAT THE FIVE FIELDS OF THE FORM BEFORE GIVE THE ONE FIELD
   OF THE DEFINITION ([gfive_give_joined_statement] of
   SimplifyDefinitionsMachineSpec.v), over every machine. The five are
   asked of the same two calls from the same states; on a run of the
   two calls that returns, the first gives a reading of the
   environment answered, and each of the four others says its property
   of every reading, so of that one. NOTHING HERE IS PROVED OF THE
   COMPILER, and no converse is proved.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyDefinitionsMachineSpec.

Theorem gfive_give_joined : gfive_give_joined_statement.
Proof.
  intros O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Dacc Ty Smp Var Mode
    Rs Vs kind_of normal bv_var bv_name_mode create_var add_definition
    Hr H1 H2 H3 H4 te x k tenv x_m s0 Hbv.
  specialize (Hr te x k tenv x_m s0 Hbv).
  specialize (H1 te x k tenv x_m s0 Hbv).
  specialize (H2 te x k tenv x_m s0 Hbv).
  specialize (H3 te x k tenv x_m s0 Hbv).
  specialize (H4 te x k tenv x_m s0 Hbv).
  (* The first call. *)
  intros n s Hok Hst Hheld.
  specialize (Hr n s Hok Hst Hheld).
  specialize (H1 n s Hok Hst Hheld).
  specialize (H2 n s Hok Hst Hheld).
  specialize (H3 n s Hok Hst Hheld).
  specialize (H4 n s Hok Hst Hheld).
  unfold gwp in *.
  destruct (m_run MC _ (create_var x) n s) as [the_name s1 | e s1 | ];
    [ | exact I | exact I].
  cbv beta in *.
  (* The second call. *)
  intros n' s' Hok' Hst' Hheld'.
  specialize (Hr n' s' Hok' Hst' Hheld').
  specialize (H1 n' s' Hok' Hst' Hheld').
  specialize (H2 n' s' Hok' Hst' Hheld').
  specialize (H3 n' s' Hok' Hst' Hheld').
  specialize (H4 n' s' Hok' Hst' Hheld').
  unfold gwp in *.
  destruct (m_run MC _ (add_definition te the_name k) n' s')
    as [te' s2 | e s2 | ]; [ | exact I | exact I].
  cbv beta in *.
  intros Henv Hmem.
  destruct (Hr Henv Hmem) as [tenv' Hre].
  exists tenv'. split; [exact Hre | ].
  split; [exact (H1 Henv Hmem tenv' Hre) | ].
  split; [exact (H2 Henv Hmem tenv' Hre) | ].
  split; [exact (H3 Henv Hmem tenv' Hre) | exact (H4 Henv Hmem tenv' Hre)].
Qed.
