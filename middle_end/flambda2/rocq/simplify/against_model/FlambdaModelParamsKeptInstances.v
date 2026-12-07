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

(* A CLOSED INSTANCE of the three statements of
   FlambdaModelParamsKeptSpec.v: an environment, two parameters and two
   types written out, of which every premise holds, so that the
   statements are not empty. THE FIRST TYPE IS OBVIOUSLY UNKNOWN: it is
   the case that the third statement admits and that
   FlambdaModelFitsKeptSpec.replaced_equation_fits_statement
   excludes. AND A CLOSED ENVIRONMENT THAT SHOWS THAT THE LAST PREMISE
   OF THE SECOND STATEMENT IS NEEDED: every other premise holds of it,
   and the environment with the equation does not fit
   ([drop_needs_the_last_premise], at the end). Nothing here is about
   Simplify: the environments are made from the one that knows nothing
   ([Typing_env.create]) by the functions of the model, and the types
   are two types of the model. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaMeetImmediateProofs
  FlambdaMeetScopesProofs FlambdaJoinUsesProofs.
From SimplifyAgainstModel Require Import FlambdaModelParamsKeptSpec
  FlambdaModelParamsKeptProofs.
Import ListNotations.

(* Two parameters of the kind of values. The first is given the
   unknown type of that kind, and the second the type of the tagged
   immediates. *)
Definition use_p : variable := 1%positive.
Definition use_q : variable := 2%positive.
Definition use_params : list (variable * flambda_kind) :=
  [(use_p, Value); (use_q, Value)].
Definition use_types : list flambda_type :=
  [unknown Value; any_tagged_immediate].

Definition use_declared_env : Typing_env.t :=
  Typing_env.add_definitions_of_params Typing_env.create use_params.
Definition use_env : Typing_env.t :=
  with_equations use_declared_env (map fst use_params) use_types.

(* The first type is obviously unknown, and the second is not. *)
Lemma use_types_unknown :
  map is_obviously_unknown use_types = [true; false].
Proof. reflexivity. Qed.

(* The premises. *)
Lemma use_fresh :
  ∀ x : variable,
    x ∈ map fst use_params ->
    Typing_env.mem None Typing_env.create (Name_var x) = false.
Proof. intros x _. reflexivity. Qed.

Lemma use_types_fit :
  Forall
    (fun ty : flambda_type =>
       type_fits Typing_env.create ty
       ∧ get_alias_opt ty = None
       ∧ is_obviously_bottom ty = false)
    use_types.
Proof.
  constructor; [ | constructor; [ | constructor ] ].
  - split; [ | split; reflexivity ].
    apply FlambdaMeetImmediateProofs.closed_type_fits; reflexivity.
  - split; [ | split; reflexivity ].
    apply FlambdaMeetImmediateProofs.closed_type_fits; reflexivity.
Qed.

(* The third statement, with its premises: the environment of the use
   keeps the one that knows nothing. *)
Lemma use_env_is_kept :
  typing_env_kept Typing_env.create use_env
  ∧ simples_in_terms_kept Typing_env.create use_env.
Proof.
  exact (use_env_kept Typing_env.create use_params use_types
           FlambdaJoinUsesProofs.create_fits eq_refl use_fresh eq_refl
           use_types_fit).
Qed.

(* What that environment has for the two parameters, computed: each
   has its type, and each may occur in terms. *)
Lemma use_env_types :
  Typing_env.find use_env (Name_var use_p) (Some Value)
  = Some (unknown Value)
  ∧ Typing_env.find use_env (Name_var use_q) (Some Value)
    = Some any_tagged_immediate.
Proof. split; vm_compute; reflexivity. Qed.

Lemma use_env_in_terms :
  Typing_env.mem_simple (Some Name_mode.normal) use_env (Var use_p) = true
  ∧ Typing_env.mem_simple (Some Name_mode.normal) use_env (Var use_q) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The first statement, with its premises. *)
Lemma use_declared_is_kept :
  typing_env_kept Typing_env.create use_declared_env
  ∧ simples_in_terms_kept Typing_env.create use_declared_env
  ∧ ∀ (x : variable) (k : flambda_kind),
      (x, k) ∈ use_params ->
      simple_of_kind use_declared_env (Var x) k
      ∧ no_earlier_equation use_declared_env x.
Proof.
  exact (declared_kept Typing_env.create use_params
           FlambdaJoinUsesProofs.create_fits eq_refl use_fresh).
Qed.

(* The second statement, with its premises: the second parameter is
   given its type in the environment with the two defined. The type
   is not obviously unknown. *)
Lemma use_equation_is_kept :
  typing_env_kept use_declared_env
    (Typing_env.replace_equation use_declared_env (Name_var use_q)
       any_tagged_immediate)
  ∧ simples_in_terms_kept use_declared_env
      (Typing_env.replace_equation use_declared_env (Name_var use_q)
         any_tagged_immediate).
Proof.
  destruct use_declared_is_kept as (Hkept & _ & Hparams).
  assert (Hq : (use_q, Value) ∈ use_params) by (right; left; reflexivity).
  assert (Halias :
    ∀ alias : simple,
      get_alias_opt any_tagged_immediate = Some alias ->
      ~ is_canonical (Typing_env.aliases use_declared_env) (Var use_q)).
  { intros alias Hsome. discriminate Hsome. }
  destruct (equation_kept use_declared_env use_q any_tagged_immediate
              (proj1 Hkept)
              (FlambdaMeetImmediateProofs.closed_type_fits use_declared_env
                 any_tagged_immediate eq_refl eq_refl eq_refl eq_refl)
              (proj1 (Hparams use_q Value Hq)) Halias eq_refl
              (or_introl eq_refl))
    as (Hkept' & Hsimples' & _).
  split; assumption.
Qed.

(* THE LAST PREMISE OF THE SECOND STATEMENT IS NEEDED: a closed
   environment and a type of which every other premise holds, and of
   which the conclusion fails. A variable is defined and given the
   type of the tagged immediates; the scope is incremented; and in
   the new level the variable is given the unknown type of its kind.
   The new level has no equation on the variable (a level drops an
   equation whose type is obviously unknown), the earlier level has
   the equation of the tagged immediates, and the environment has the
   unknown type for the variable: the invariant of typing environments
   fails ([levels_agree]), so the environment does not fit. *)
Definition drop_x : variable := 1%positive.
Definition drop_env : Typing_env.t :=
  Typing_env.increment_scope
    (Typing_env.replace_equation
       (Typing_env.add_definitions_of_params Typing_env.create
          [(drop_x, Value)])
       (Name_var drop_x) any_tagged_immediate).
Definition drop_after : Typing_env.t :=
  Typing_env.replace_equation drop_env (Name_var drop_x) (unknown Value).

Lemma drop_env_fits : typing_env_fits drop_env.
Proof.
  apply FlambdaMeetScopesProofs.increment_scope_fits.
  assert (Hfresh :
    ∀ x : variable,
      x ∈ map fst [(drop_x, Value)] ->
      Typing_env.mem None Typing_env.create (Name_var x) = false).
  { intros x _. reflexivity. }
  destruct (declared_kept Typing_env.create [(drop_x, Value)]
              FlambdaJoinUsesProofs.create_fits eq_refl Hfresh)
    as (Hkept & _ & Hparams).
  assert (Halias :
    ∀ alias : simple,
      get_alias_opt any_tagged_immediate = Some alias ->
      ~ is_canonical
          (Typing_env.aliases
             (Typing_env.add_definitions_of_params Typing_env.create
                [(drop_x, Value)]))
          (Var drop_x)).
  { intros alias Hsome. discriminate Hsome. }
  destruct (equation_kept _ drop_x any_tagged_immediate (proj1 Hkept)
              (FlambdaMeetImmediateProofs.closed_type_fits _
                 any_tagged_immediate eq_refl eq_refl eq_refl eq_refl)
              (proj1 (Hparams drop_x Value (or_introl eq_refl))) Halias
              eq_refl (or_introl eq_refl))
    as (Hkept' & _).
  exact (proj1 Hkept').
Qed.

Lemma drop_needs_the_last_premise :
  typing_env_fits drop_env
  ∧ type_fits drop_env (unknown Value)
  ∧ simple_of_kind drop_env (Var drop_x) (kind (unknown Value))
  ∧ get_alias_opt (unknown Value) = None
  ∧ is_obviously_bottom (unknown Value) = false
  ∧ is_obviously_unknown (unknown Value) = true
  ∧ ~ no_earlier_equation drop_env drop_x
  ∧ ~ typing_env_fits drop_after.
Proof.
  split; [ exact drop_env_fits | ].
  split.
  { apply FlambdaMeetImmediateProofs.closed_type_fits; reflexivity. }
  split; [ eexists; vm_compute; reflexivity | ].
  split; [ reflexivity | ]. split; [ reflexivity | ].
  split; [ reflexivity | ]. split.
  - intros Hnone. vm_compute in Hnone. discriminate Hnone.
  - intros [[_ Hagree] _].
    destruct (Hagree (Name_var drop_x) any_tagged_immediate)
      as [binding_time_and_mode Hlookup].
    + vm_compute. reflexivity.
    + vm_compute in Hlookup. discriminate Hlookup.
Qed.
