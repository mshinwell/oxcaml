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


(* The function that rewrites terms from the types commutes with renaming.

   This file is to be reviewed: the action of a renaming on what the
   function decides of a defining expression and of a [Let]
   ([rename_outcome], [rename_let_step]), and the statements.

   [simplify_expr] (FlambdaSimplifyPassSpec.v) takes a typing environment
   and a term. A renaming acts on terms ([rename_expr]), on types
   ([rename_type], FlambdaTypeRenameSpec.v) and on typing environments
   ([rename_typing_env], FlambdaEnvRenameSpec.v). The main statement,
   [simplify_expr_equivariant_statement], says that the result of the
   function on the renamed environment and term is its result on the
   originals, renamed. [simplify_by_types_equivariant_statement] says
   that from the environment that knows nothing the function is a rewrite
   that commutes with renaming. The README.md of middle_end/flambda2/rocq/
   explains the terms renaming and commutes with renaming.

   The other statements give the same equation for the parts of the
   function: [simplify_named], [simplify_let], [resolve_value_slot],
   [declare_variable], [simplify_apply_cont], [simplify_switch], some
   functions of the section "Where a continuation is applied" of
   FlambdaSimplifyPassSpec.v, and [rewrite_handler_at_use]. Those for
   [simplify_simple] and [simplify_simples] are in
   FlambdaSimplifyPrimitivesRenamingSpec.v.

   The statements are equations and have no premise. Nothing is trusted
   here. The proofs are in FlambdaSimplifyPassRenamingProofs.v, which
   needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaValidatorEquivarianceSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypeRenameSpec FlambdaEnvRenameSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPrimitivesRenamingSpec FlambdaSimplifyPassSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the function decides, renamed                                       *)
(* ======================================================================== *)

(* An outcome: the [Simple] or the type that it holds is renamed. *)
Definition rename_outcome (r : renaming) (o : outcome) : outcome :=
  match o with
  | Becomes_invalid => Becomes_invalid
  | Becomes_simple s => Becomes_simple (rename_simple r s)
  | Stays_with_type ty => Stays_with_type (rename_type r ty)
  | Stays_with_kind kind => Stays_with_kind kind
  | Not_known => Not_known
  end.

(* What becomes of a [Let]: the defining expression and the
   environment are renamed. *)
Definition rename_let_step (r : renaming) (step : let_step) : let_step :=
  match step with
  | Step_invalid => Step_invalid
  | Step_let defining_expr tenv =>
    Step_let (rename_named r defining_expr) (rename_typing_env r tenv)
  | Step_stop => Step_stop
  end.

(* ======================================================================== *)
(* The parts of the function                                                *)
(* ======================================================================== *)

Definition simplify_named_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (defining_expr : named),
    simplify_named (rename_typing_env r tenv) (rename_named r defining_expr)
    = rename_outcome r (simplify_named tenv defining_expr).

Definition simplify_let_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable)
    (defining_expr : named),
    simplify_let (rename_typing_env r tenv) (rename_variable r x)
      (rename_named r defining_expr)
    = rename_let_step r (simplify_let tenv x defining_expr).

(* The kind that the [Let] declares holds no name, so it is not renamed. *)
Definition resolve_value_slot_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (declared : flambda_kind)
    (defining_expr : named),
    resolve_value_slot (rename_typing_env r tenv) declared
      (rename_named r defining_expr)
    = rename_named r (resolve_value_slot tenv declared defining_expr).

Definition declare_variable_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable)
    (declared : flambda_kind),
    declare_variable (rename_typing_env r tenv) (rename_variable r x)
      declared
    = option_map (rename_typing_env r) (declare_variable tenv x declared).

Definition simplify_apply_cont_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ac : apply_cont),
    simplify_apply_cont (rename_typing_env r tenv) (rename_apply_cont r ac)
    = rename_apply_cont r (simplify_apply_cont tenv ac).

(* The arms are renamed as [rename_expr] renames those of a
   [Switch]. *)
Definition simplify_switch_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)),
    simplify_switch (rename_typing_env r tenv) (rename_simple r scrutinee)
      (map (fun arm => (fst arm, rename_apply_cont r (snd arm))) arms)
    = rename_expr r (simplify_switch tenv scrutinee arms).

(* ======================================================================== *)
(* Where a continuation is applied                                          *)
(* ======================================================================== *)

(* The discriminant [d] of an arm holds no name, so it is not renamed. *)
Definition arm_env_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (scrutinee : simple) (d : Z),
    arm_env (rename_typing_env r tenv) (rename_simple r scrutinee) d
    = rename_typing_env r (arm_env tenv scrutinee d).

(* The metadata of a handler holds no name, so it is not renamed. *)
Definition use_env_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope tenv : Typing_env.t) (params : list variable)
    (metadata : handler_metadata) (args : list simple),
    use_env (rename_typing_env r scope) (rename_typing_env r tenv)
      (map (rename_variable r) params) metadata (map (rename_simple r) args)
    = option_map (rename_typing_env r)
        (use_env scope tenv params metadata args).

(* An application of a continuation, with the environment where it
   stands: the environment and the arguments are renamed. *)
Definition rename_application (r : renaming)
    (application : Typing_env.t * list simple) : Typing_env.t * list simple :=
  (rename_typing_env r (fst application),
   map (rename_simple r) (snd application)).

Definition leaf_uses_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation) (e : expr),
    leaf_uses (rename_typing_env r tenv) (rename_continuation r k)
      (rename_expr r e)
    = option_map (map (rename_application r)) (leaf_uses tenv k e).

Definition let_env_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (x : variable)
    (declared : flambda_kind) (defining_expr : named),
    let_env (rename_typing_env r tenv) (rename_variable r x) declared
      (rename_named r defining_expr)
    = option_map (rename_typing_env r)
        (let_env tenv x declared defining_expr).

(* What [find_use] answers: the environment and the binders passed on
   the way are renamed. *)
Definition rename_use (r : renaming)
    (use : Typing_env.t * list variable * list continuation)
    : Typing_env.t * list variable * list continuation :=
  (rename_typing_env r (fst (fst use)),
   map (rename_variable r) (snd (fst use)),
   map (rename_continuation r) (snd use)).

Definition find_use_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    find_use (rename_typing_env r scope) (rename_typing_env r tenv)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = option_map (rename_use r) (find_use scope tenv k h body).

Definition binders_not_free_equivariant_statement : Prop :=
  ∀ (r : renaming) (xs : list variable) (ks : list continuation)
    (h : continuation_handler),
    binders_not_free (map (rename_variable r) xs)
      (map (rename_continuation r) ks) (rename_handler r h)
    = binders_not_free xs ks h.

(* What [gather_uses] answers: each application is renamed with its
   environment, and the binders passed are renamed. *)
Definition rename_gathered (r : renaming)
    (gathered :
       list (Typing_env.t * list simple) * list variable * list continuation)
    : list (Typing_env.t * list simple) * list variable * list continuation :=
  (map (rename_application r) (fst (fst gathered)),
   map (rename_variable r) (snd (fst gathered)),
   map (rename_continuation r) (snd gathered)).

Definition gather_uses_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    gather_uses (rename_typing_env r tenv) (rename_continuation r k)
      (rename_handler r h) (rename_expr r body)
    = option_map (rename_gathered r) (gather_uses tenv k h body).

Definition find_one_use_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    find_one_use (rename_typing_env r tenv) (rename_continuation r k)
      (rename_handler r h) (rename_expr r body)
    = option_map (rename_use r) (find_one_use tenv k h body).

(* ======================================================================== *)
(* The function                                                             *)
(* ======================================================================== *)

Definition simplify_expr_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (e : expr),
    simplify_expr (rename_typing_env r tenv) (rename_expr r e)
    = rename_expr r (simplify_expr tenv e).

(* From the environment that knows nothing, the function is a rewrite
   that commutes with renaming. *)
Definition simplify_by_types_equivariant_statement : Prop :=
  rewrite_equivariant simplify_by_types.

(* Renaming the inputs preserves [None]. If the original call returns a
   handler, the call on the renamed inputs returns that handler renamed. *)
Definition rewrite_handler_at_use_equivariant_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (k : continuation)
    (h : continuation_handler) (body : expr),
    rewrite_handler_at_use (rename_typing_env r tenv)
      (rename_continuation r k) (rename_handler r h) (rename_expr r body)
    = option_map (rename_handler r) (rewrite_handler_at_use tenv k h body).
