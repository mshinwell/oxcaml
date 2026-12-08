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



(* Proofs of the statements of FlambdaMeetEnvEquationOfNewSymbolSpec.v.
   Nothing here needs review.

   The function is unfolded along the path that the premises fix: the
   type is not an alias, the canonical element of the symbol is the
   symbol, and its type after the definition is [any_non_null_value].
   The meet of a head that is not null with that type is a disjunction
   whose part that is not null answers the left input and whose part on
   null is bottom; the level that the scope of the disjunction adds is
   empty, so the meet answers the left input with the environment that
   it is given, and calls neither the join, nor the choices, nor the
   meet of less fuel. The type then replaces that of the symbol. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetEnvEquationOfNewSymbolSpec.
Import ListNotations.

(* ======================================================================== *)
(* The meet of a head that is not null with the unknown one                 *)
(* ======================================================================== *)

(* The environment one scope further, cut after the scope that it
   enters, has a level with nothing in it. *)
Lemma cut_after_enter_scope (tenv : Typing_env.t) :
  Typing_env.cut (Typing_env.increment_scope tenv)
    (Typing_env.current_scope tenv)
  = Some Typing_env_level.empty.
Proof.
  unfold Typing_env.cut.
  assert (Hlater :
    (Typing_env.current_scope (Typing_env.increment_scope tenv)
     <=? Typing_env.current_scope tenv)%Z = false).
  { apply Z.leb_gt. cbn. unfold Scope.next. lia. }
  rewrite Hlater.
  cbn [Typing_env.cut_loop Typing_env.prev_levels Typing_env.increment_scope].
  unfold Typing_env.current_scope.
  rewrite Z.ltb_irrefl. reflexivity.
Qed.

(* The empty level defines no variable, so the environment comes back
   as it is given. *)
Lemma add_defined_vars_empty (choices : meet_choices) (env : Meet_env.t) :
  add_defined_vars choices env Typing_env_level.empty = Some env.
Proof. reflexivity. Qed.

(* The meet of an expanded type of values whose head is not null and
   has a head for its part that is not null, with an expanded type of
   values that is not null and whose part that is not null is unknown,
   answers the left input with the environment that it is given, if the
   fuel is not zero and the environment is not bottom. *)
Lemma meet_non_null_head_with_unknown_non_null (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t)
    (e1 e2 : Expanded_type.t) (head : head_of_kind_value_non_null) :
  fuel <> 0%nat ->
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  Expanded_type.descr e1
  = Ok (Expanded_type.Head_value (Head_of_kind_value (Ok head) Not_null)) ->
  Expanded_type.descr e2
  = Ok (Expanded_type.Head_value (Head_of_kind_value Unknown Not_null)) ->
  Meet.meet_expanded_head join choices fuel env e1 e2
  = Some (Meet_result.Ok Left_input env).
Proof.
  intros Hfuel Hbottom Hdescr1 Hdescr2.
  destruct fuel as [ | fuel ]; [ contradiction | ].
  destruct env as [tenv adding avoid].
  cbn [Meet_env.typing_env] in Hbottom.
  cbn [Meet.meet_expanded_head].
  unfold meet_expanded_head_step.
  rewrite Hdescr1, Hdescr2.
  cbv beta iota zeta delta [meet_or_unknown_or_bottom meet_expanded_head0
    meet_head_of_kind_value meet_disjunction Meet_env.enter_scope
    Meet_env.final_typing_env_strict Meet_env.with_names_to_avoid
    combine_meet_return_values].
  cbn [Meet_env.typing_env Meet_env.names_to_avoid
    Meet_env.adding_equations_for_names].
  rewrite cut_after_enter_scope, add_defined_vars_empty.
  unfold Meet_env.add_env_extension_strict.
  cbn [Meet_env.typing_env].
  rewrite Hbottom.
  reflexivity.
Qed.

(* The same, of the expansions of [non_null_value head] and of
   [any_non_null_value]. *)
Lemma meet_non_null_head_with_any_non_null_value (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t)
    (head : head_of_kind_value_non_null) (e e_existing : Expanded_type.t) :
  fuel <> 0%nat ->
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  Expanded_type.of_non_alias_type (non_null_value head) = Some e ->
  Expanded_type.of_non_alias_type any_non_null_value = Some e_existing ->
  Meet.meet_expanded_head join choices fuel env e e_existing
  = Some (Meet_result.Ok Left_input env).
Proof.
  intros Hfuel Hbottom Hexpand Hexpand_existing.
  injection Hexpand as <-. injection Hexpand_existing as <-.
  apply (meet_non_null_head_with_unknown_non_null join choices fuel env _ _
           head);
    [ exact Hfuel | exact Hbottom | reflexivity | reflexivity ].
Qed.

(* ======================================================================== *)
(* The symbol after its definition                                          *)
(* ======================================================================== *)

(* The definition of a symbol keeps the canonical elements. *)
Lemma add_symbol_definition_canonical (tenv : Typing_env.t) (m : symbol)
    (s : simple) :
  Typing_env.get_canonical_simple_ignoring_name_mode
    (Typing_env.add_symbol_definition tenv m) s
  = Typing_env.get_canonical_simple_ignoring_name_mode tenv s.
Proof. destruct s; reflexivity. Qed.

(* After the definition of [m], which has no entry in the map from names
   to types, [m] has the type of the values that are not null. *)
Lemma find_defined_symbol (tenv : Typing_env.t) (m : symbol) :
  Keyed.lookup name_eqb (Name_symbol m) (Typing_env.names_to_types tenv)
  = None ->
  Typing_env.find (Typing_env.add_symbol_definition tenv m)
    (Name_symbol m) (Some Value)
  = Some any_non_null_value.
Proof.
  intros Hunbound.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  change (Typing_env.names_to_types (Typing_env.add_symbol_definition tenv m))
    with (Typing_env.names_to_types tenv).
  rewrite Hunbound.
  cbn [Typing_env.defined_symbols Typing_env.add_symbol_definition among
    existsb].
  rewrite Pos.eqb_refl.
  reflexivity.
Qed.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Theorem add_equation_non_null_head_of_new_symbol :
  add_equation_non_null_head_of_new_symbol_statement.
Proof.
  intros join choices fuel tenv m head defined ty Hfuel Hbottom Hunbound
    Hcanonical Hsingleton.
  unfold defined, ty in *. clear defined ty.
  unfold Meet_env.add_equation, Meet_env.add_equation0,
    Meet_env.add_equation_on_simple0.
  cbn [simple_of_name get_alias_opt non_null_value
    Expanded_type.of_non_alias_type].
  unfold Meet_env.add_concrete_equation_on_simple.
  cbn [Meet_env.typing_env Meet_env.create].
  rewrite add_symbol_definition_canonical, Hcanonical.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with,
    Meet_env.adding_equation_for_name,
    Meet_env.add_concrete_equation_on_canonical_name_with.
  cbn [Meet_env.adding_equations_for_names Meet_env.create Keyed.among
    existsb Meet_env.typing_env Expanded_type.kind].
  rewrite (find_defined_symbol tenv m Hunbound).
  cbv iota.
  cbn [Expanded_type.of_non_alias_type any_non_null_value
    Meet_env.names_to_avoid Meet_env.create].
  cbv iota.
  rewrite (meet_non_null_head_with_unknown_non_null join choices fuel _ _ _
    head);
    [ | exact Hfuel | exact Hbottom | reflexivity | reflexivity ].
  cbv iota.
  unfold Meet_env.record_result. cbv zeta.
  cbn [Meet_env.typing_env simple_of_name].
  rewrite add_symbol_definition_canonical, Hcanonical.
  cbn [simple_equal]. rewrite Pos.eqb_refl. cbv iota.
  unfold Meet_env.replace_concrete_equation.
  cbn [Meet_env.typing_env Expanded_type.to_type Expanded_type.descr].
  change (Type_value (Ok (No_alias (Head_of_kind_value (Ok head) Not_null))))
    with (non_null_value head).
  rewrite Hsingleton.
  reflexivity.
Qed.

Theorem types_add_equation_non_null_head_of_new_symbol :
  types_add_equation_non_null_head_of_new_symbol_statement.
Proof.
  intros join choices fuel tenv m head defined ty Hfuel Hbottom Hunbound
    Hcanonical Hsingleton.
  unfold defined, ty in *. clear defined ty.
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env.
  cbv beta.
  rewrite (add_equation_non_null_head_of_new_symbol join choices fuel tenv m
             head Hfuel Hbottom Hunbound Hcanonical Hsingleton).
  reflexivity.
Qed.

Theorem add_equation_immutable_block_of_new_symbol :
  add_equation_immutable_block_of_new_symbol_statement.
Proof.
  intros join choices fuel tenv m is_unique tag shape alloc_mode fields
    defined ty Hfuel Hbottom Hunbound Hcanonical.
  unfold defined, ty in *. clear defined ty.
  apply types_add_equation_non_null_head_of_new_symbol;
    [ exact Hfuel | exact Hbottom | exact Hunbound | exact Hcanonical
    | reflexivity ].
Qed.
