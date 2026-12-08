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


(* Proofs of the statements of FlambdaMeetEnvAliasOfBlockSpec.v.
   Nothing here needs review.

   The first part is the meet of the expanded type of a block of
   symbols with itself, at any fuel that is not zero, unfolded along its
   path: the null parts and the immediates are bottom on both sides, the
   fields are aliases whose meet adds nothing, and the row of the one
   tag calls the join once; with a join that has [join_of_nothing] the
   meet answers [Both_inputs] with the typing environment it is given.
   The second part follows [Meet_env.add_equation] on the alias type:
   [Typing_env.add_alias] changes only the aliases, the type found for
   the symbol is the block type, and the meet of the block type with
   itself leaves the typing environment as it is. The bottom flag is
   read from the type found for the variable, which is not the bottom
   type. *)

From Stdlib Require Import ZArith List Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaEnvAliases FlambdaEnvAliasesSpec
  FlambdaEnvAliasesProofs FlambdaTypingEnv FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetDepthSpec FlambdaTypingEnvFindReplacedProofs
  FlambdaMeetEnvAliasStepProofs FlambdaMeetEnvAliasToSymbolProofs
  FlambdaMeetEnvEquationOfNewSymbolProofs FlambdaMeetEnvAliasOfBlockSpec.
Import ListNotations.

(* ======================================================================== *)
(* The meet of a field with itself                                          *)
(* ======================================================================== *)

(* The canonical element of a symbol at the name mode [In_types] is its
   canonical element with the name mode ignored: every name mode is at
   least [In_types]. *)
Lemma symbol_alias_canonical (tenv : Typing_env.t) (s : symbol) :
  Typing_env.get_alias_then_canonical_simple_exn tenv
    (Some Name_mode.in_types) None (alias_type_of Value (Symbol s))
  = Some (Some (Typing_env.get_canonical_simple_ignoring_name_mode tenv
                  (Symbol s))).
Proof.
  cbn.
  unfold Aliases.get_canonical_element_exn,
    Aliases.get_canonical_ignoring_name_mode, Aliases.canonical.
  cbn.
  destruct (Keyed.lookup name_eqb (Name_symbol s)
              (Aliases.canonical_elements (Typing_env.aliases tenv)))
    as [c | ]; [ | reflexivity ].
  cbn. destruct (Aliases.compute_name_mode _ c _); reflexivity.
Qed.

Lemma simple_equal_same (c : simple) : simple_equal c c = true.
Proof. apply simple_equal_eq. reflexivity. Qed.

(* The alias type of a symbol met with itself: both inputs, with the
   environment given. Neither the meet of less fuel nor the join is
   called. *)
Lemma symbol_alias_meet (env : Meet_env.t) (s : symbol)
    (m : meet_expanded_head) :
  Meet_env.meet_type env (alias_type_of Value (Symbol s))
    (alias_type_of Value (Symbol s)) m
  = Some (Meet_result.Ok Both_inputs env).
Proof.
  unfold Meet_env.meet_type, Meet_env.meet.
  rewrite alias_step_kind_alias_type_of, alias_step_kind_eqb_refl.
  cbn [negb].
  rewrite symbol_alias_canonical.
  unfold Meet_env.add_alias_between_canonicals.
  rewrite simple_equal_same. reflexivity.
Qed.

(* The type of a field of the block: the alias type of a symbol. A
   name of its own keeps it folded under [map]. *)
Definition symbol_field (s : symbol) : flambda_type :=
  alias_type_of Value (Symbol s).

(* The fields of a block, each the alias type of a symbol, met with
   themselves: both inputs, with the environment given. *)
Lemma fields_meet (m : meet_expanded_head) (env : Meet_env.t)
    (syms : list symbol) :
  meet_int_indexed_product m env (map symbol_field syms)
    (map symbol_field syms)
  = Some (Meet_result.Ok Both_inputs env).
Proof.
  unfold meet_int_indexed_product, meet_array_of_types, meet_mapping.
  rewrite Nat.max_id.
  cbv beta zeta.
  match goal with
  | |- context [List.fold_left ?F (List.seq 0 ?n) _] =>
    assert (Hfold :
      ∀ (idx : list nat) (mp : list (nat * flambda_type)),
        (∀ i : nat, In i idx -> (i < n)%nat) ->
        ∃ mp' : list (nat * flambda_type),
          List.fold_left F idx
            (Some
               (Or_bottom.Ok
                  {| all_left := true; all_right := true; mapping := mp;
                     mapping_env := env |}))
          = Some
              (Or_bottom.Ok
                 {| all_left := true; all_right := true; mapping := mp';
                    mapping_env := env |}))
  end.
  { induction idx as [ | i idx IH ]; intros mp Hidx;
      [ eexists; reflexivity | ].
    assert (Hi : (i < length (map symbol_field syms))%nat)
      by (apply Hidx; left; reflexivity).
    rewrite length_map in Hi.
    cbn [List.fold_left].
    rewrite nth_error_map.
    destruct (nth_error syms i) as [sym | ] eqn:Hsym;
      [ | apply nth_error_None in Hsym; lia ].
    cbn [option_map].
    unfold FlambdaMeet.meet. unfold symbol_field.
    rewrite symbol_alias_meet.
    apply IH. intros j Hj. apply Hidx. right. exact Hj. }
  destruct (Hfold (List.seq 0 (length (map symbol_field syms))) [])
    as [mp' Hmp']; [ intros i Hin; apply in_seq in Hin; lia | ].
  rewrite Hmp'. reflexivity.
Qed.

(* ======================================================================== *)
(* The pieces of the meet of a row and of a disjunction                     *)
(* ======================================================================== *)

(* An environment one scope further, cut after the scope it had, has
   an empty level. *)
Lemma cut_increment_scope (tenv : Typing_env.t) :
  Typing_env.cut (Typing_env.increment_scope tenv)
    (Typing_env.current_scope tenv)
  = Some Typing_env_level.empty.
Proof.
  unfold Typing_env.cut, Typing_env.increment_scope,
    Typing_env.current_scope.
  cbn. unfold Scope.next.
  destruct
    (Z.leb_spec
       (Typing_env.One_level.scope (Typing_env.current_level tenv) + 1)
       (Typing_env.One_level.scope (Typing_env.current_level tenv)));
    [ lia | ].
  cbn. rewrite Z.ltb_irrefl. reflexivity.
Qed.

(* The empty extension, added to an environment that is not bottom,
   leaves it as it is. *)
Lemma add_empty_extension_strict (env : Meet_env.t)
    (m : meet_expanded_head) :
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  Meet_env.add_env_extension_strict env (Env_extension []) m
  = Some (Or_bottom.Ok env).
Proof.
  intros Hbottom. unfold Meet_env.add_env_extension_strict.
  rewrite Hbottom. reflexivity.
Qed.

(* The merge of two maps of one tag, which bind it to one case. *)
Lemma merge_fold_failing_one_key {A C S : Type} (tag : Z) (x : A)
    (f : Z -> option A -> option A -> S -> option (option C * S))
    (init : S) :
  merge_fold_failing Z.eqb [tag] f [(tag, x)] [(tag, x)] init
  = match f tag (Some x) (Some x) init with
    | None => None
    | Some (c, state) =>
      Some (match c with Some c => [(tag, c)] | None => [] end, state)
    end.
Proof.
  unfold merge_fold_failing, Keyed.merge_fold_on. cbn.
  rewrite Z.eqb_refl.
  destruct (f tag (Some x) (Some x) init) as [[[c | ] state] | ];
    reflexivity.
Qed.

Lemma get_singleton_binding_one_key {A : Type} (tag : Z) (x : A) :
  Keyed.get_singleton_binding Z.eqb [(tag, x)] = Some (tag, x).
Proof.
  unfold Keyed.get_singleton_binding, Keyed.compact, Keyed.tabulate,
    Keyed.domain.
  cbn. rewrite Z.eqb_refl. reflexivity.
Qed.

(* The environment one scope further, as [Meet_env.enter_scope] makes
   it. *)
Definition entered (env : Meet_env.t) : Meet_env.t :=
  {| Meet_env.typing_env :=
       Typing_env.increment_scope (Meet_env.typing_env env);
     Meet_env.adding_equations_for_names :=
       Meet_env.adding_equations_for_names env;
     Meet_env.names_to_avoid := Meet_env.names_to_avoid env |}.

(* The one call of the join on the path of the meet of a row of blocks
   of one case with itself: [meet_row_like] calls the join with the
   environment one scope further as its only scoped environment. *)
Definition row_join (join : join_scoped_envs) (m : meet_expanded_head)
    (env : Meet_env.t) : option Meet_env.t :=
  join m (Typing_env.current_scope (Meet_env.typing_env env))
    (Meet_env.with_names_to_avoid env (Meet_env.names_to_avoid env))
    (Meet_env.typing_env env)
    [Typing_env.increment_scope (Meet_env.typing_env env)].

(* ======================================================================== *)
(* The meet of a block of symbols with itself                               *)
(* ======================================================================== *)

Section Block.

Variable join : join_scoped_envs.
Variable choices : meet_choices.
Variable m : meet_expanded_head.

Opaque Typing_env.increment_scope Typing_env.cut Typing_env.current_scope
  Meet_env.add_env_extension_strict meet_int_indexed_product.

(* The row of one tag whose fields are aliases of symbols, met with
   itself, answers what the join answers. *)
Lemma row_of_symbols (env : Meet_env.t) (tag : Z) (syms : list symbol)
    (answer : option Meet_env.t) :
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  row_join join m env = answer ->
  meet_row_like_for_blocks join choices m env
    (row_like_for_blocks_create_exactly tag
       (length (map symbol_field syms)) (Scannable Value_only)
       (map symbol_field syms) Alloc_mode.Heap)
    (row_like_for_blocks_create_exactly tag
       (length (map symbol_field syms)) (Scannable Value_only)
       (map symbol_field syms) Alloc_mode.Heap)
  = match answer with
    | None => None
    | Some result => Some (Meet_result.Ok Both_inputs result)
    end.
Proof.
  intros Hbottom Hjoin. unfold row_join in Hjoin.
  destruct choices as [get_tag_type define_again lift].
  unfold meet_row_like_for_blocks, row_like_for_blocks_create_exactly,
    combine_results2.
  cbn.
  rewrite ?Z.eqb_refl.
  cbn.
  rewrite merge_fold_failing_one_key.
  cbn.
  rewrite ?get_singleton_binding_one_key, ?Nat.eqb_refl.
  cbn.
  rewrite fields_meet. cbn.
  rewrite !add_empty_extension_strict by exact Hbottom.
  cbn.
  (* Whether the variables of the one case are lifted or not, the level
     of the case is empty. *)
  destruct lift; cbn; [ rewrite cut_increment_scope; cbn | ];
    match goal with
    | |- context [join m ?a ?b ?c ?d] =>
      replace (join m a b c d) with answer by (symmetry; exact Hjoin)
    end;
    destruct answer; reflexivity.
Qed.

Opaque meet_row_like_for_blocks.

(* One step of the meet, on the expanded type of a block of symbols met
   with itself: what the join answers, with the environment given but
   for the names to avoid, which are those of the answer of the join. *)
Lemma step_block_of_symbols (env : Meet_env.t) (tag : Z)
    (syms : list symbol) (e : Expanded_type.t) (answer : option Meet_env.t) :
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  Expanded_type.of_non_alias_type (block_of_symbols tag syms) = Some e ->
  row_join join m (entered (entered env)) = answer ->
  (∀ result : Meet_env.t,
     answer = Some result ->
     Meet_env.typing_env result
     = Meet_env.typing_env (entered (entered env))) ->
  meet_expanded_head_step join choices m env e e
  = match answer with
    | None => None
    | Some result =>
      Some
        (Meet_result.Ok Both_inputs
           (Meet_env.with_names_to_avoid env
              (Meet_env.names_to_avoid result)))
    end.
Proof.
  intros Hbottom He Hjoin Hkept. cbn in He. injection He as <-.
  unfold meet_expanded_head_step, meet_or_unknown_or_bottom.
  cbn.
  match goal with
  | |- context [meet_row_like_for_blocks join choices m ?E ?r1 ?r2] =>
    replace (meet_row_like_for_blocks join choices m E r1 r2)
      with (match answer with
            | None => None
            | Some result =>
              Some (@Meet_result.Ok row_like_for_blocks Both_inputs result)
            end)
      by (symmetry; exact (row_of_symbols E tag syms answer Hbottom Hjoin))
  end.
  destruct answer as [J | ]; [ | reflexivity ].
  specialize (Hkept J eq_refl). cbn in Hkept.
  cbn. rewrite Hkept.
  rewrite ?cut_increment_scope. cbn.
  rewrite ?add_empty_extension_strict by exact Hbottom. cbn.
  rewrite ?cut_increment_scope. cbn.
  rewrite ?add_empty_extension_strict by exact Hbottom. cbn.
  reflexivity.
Qed.

Transparent Typing_env.increment_scope Typing_env.cut
  Typing_env.current_scope Meet_env.add_env_extension_strict
  meet_int_indexed_product meet_row_like_for_blocks.

End Block.

(* With a join that has [join_of_nothing] and fuel that is not zero, the
   meet of the expanded type of a block of symbols with itself answers
   both inputs, with the environment given but for its names to avoid,
   which are those of the environment that the join answers. *)
Lemma meet_block_of_symbols_with_itself (join : join_scoped_envs)
    (choices : meet_choices) (fuel : nat) (env : Meet_env.t) (tag : Z)
    (syms : list symbol) (e : Expanded_type.t) :
  join_of_nothing join ->
  fuel <> 0%nat ->
  Typing_env.is_bottom (Meet_env.typing_env env) = false ->
  Expanded_type.of_non_alias_type (block_of_symbols tag syms) = Some e ->
  ∃ result : Meet_env.t,
    Meet.meet_expanded_head join choices fuel env e e
    = Some
        (Meet_result.Ok Both_inputs
           (Meet_env.with_names_to_avoid env
              (Meet_env.names_to_avoid result))).
Proof.
  intros Hnothing Hfuel Hbottom He.
  destruct fuel as [ | fuel ]; [ contradiction | ].
  destruct (Hnothing
              (Meet_env.with_names_to_avoid (entered (entered env))
                 (Meet_env.names_to_avoid (entered (entered env))))
              [Typing_env.increment_scope
                 (Meet_env.typing_env (entered (entered env)))])
    as (result & Hresult & Hjoin);
    [ discriminate | intros scoped [<- | []]; reflexivity | ].
  assert (Hrow :
    row_join join (Meet.meet_expanded_head join choices fuel)
      (entered (entered env))
    = Some result)
    by exact (Hjoin (Meet.meet_expanded_head join choices fuel)).
  exists result.
  refine (step_block_of_symbols join choices
            (Meet.meet_expanded_head join choices fuel) env tag syms e _
            Hbottom He Hrow _).
  intros result' Hresult'. injection Hresult' as <-. exact Hresult.
Qed.

(* ======================================================================== *)
(* The type of a variable and the bottom flag                               *)
(* ======================================================================== *)

(* In a bottom environment the type found for a variable is the bottom
   type of its kind, which is not a block type: so an environment in
   which a variable has a block type is not bottom. *)
Lemma not_bottom_of_block_found (tenv : Typing_env.t) (x : variable)
    (kind_opt : option flambda_kind) (tag : Z) (symbols : list symbol) :
  Typing_env.find tenv (Name_var x) kind_opt
  = Some (block_of_symbols tag symbols) ->
  Typing_env.is_bottom tenv = false.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode'.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Typing_env.names_to_types tenv))
    as [[ty0 binding] | ]; [ | discriminate ].
  destruct (Typing_env.check_optional_kind_matches ty0 kind_opt);
    [ | discriminate ].
  destruct (Typing_env.is_bottom tenv); [ | reflexivity ].
  cbn. intros [= Hblock].
  destruct (kind ty0) as [ | [] | | ]; discriminate Hblock.
Qed.

(* A change of the aliases does not change the types found. *)
Lemma find_with_aliases (tenv : Typing_env.t) (aliases : Aliases.t)
    (n : name) (kind_opt : option flambda_kind) :
  Typing_env.find (Typing_env.with_aliases tenv aliases) n kind_opt
  = Typing_env.find tenv n kind_opt.
Proof. reflexivity. Qed.

(* The replacement of the type of a variable does not change the type
   found for a symbol. *)
Lemma find_symbol_after_replace_variable (tenv : Typing_env.t)
    (x : variable) (ty : flambda_type) (sym : symbol)
    (kind_opt : option flambda_kind) :
  Typing_env.find (Typing_env.replace_equation tenv (Name_var x) ty)
    (Name_symbol sym) kind_opt
  = Typing_env.find tenv (Name_symbol sym) kind_opt.
Proof.
  unfold Typing_env.find, Typing_env.find_with_binding_time_and_mode',
    Typing_env.replace_equation, Cached_level.replace_variable_binding,
    Typing_env.names_to_types.
  cbn.
  destruct (Keyed.lookup name_eqb (Name_var x)
              (Cached_level.names_to_types (Typing_env.just_after_level tenv)))
    as [[ty0 binding] | ]; reflexivity.
Qed.

(* The replacement of the type of a symbol does not change the type
   found for a variable. *)
Lemma find_variable_after_replace_symbol (tenv : Typing_env.t)
    (sym : symbol) (ty : flambda_type) (x : variable)
    (kind_opt : option flambda_kind) :
  Typing_env.find (Typing_env.replace_equation tenv (Name_symbol sym) ty)
    (Name_var x) kind_opt
  = Typing_env.find tenv (Name_var x) kind_opt.
Proof. reflexivity. Qed.

(* The expanded type of a type that is not an alias has its kind. *)
Lemma kind_of_non_alias_type (ty : flambda_type) (e : Expanded_type.t) :
  Expanded_type.of_non_alias_type ty = Some e ->
  Expanded_type.kind e = kind ty.
Proof.
  destruct ty as [d | d | nk d | d | d];
    destruct d as [ | [s | h] | ]; cbn; try discriminate;
    intros [= <-]; reflexivity.
Qed.

(* ======================================================================== *)
(* The equation that makes the variable an alias of the symbol              *)
(* ======================================================================== *)

Theorem add_equation_alias_of_block : add_equation_alias_of_block_statement.
Proof.
  intros join choices fuel tenv x m tag symbols result Hnothing Hfuel
    Hcanonical_x Hcanonical_m Hadd Hdemoted Hcanonical_element Hfound_x
    Hfound_m.
  pose proof (not_bottom_of_block_found _ _ _ _ _ Hfound_x) as Hbottom.
  destruct (add_alias_changes_aliases tenv (Var x) (Symbol m) result Hadd)
    as [aliases Hresult].
  unfold Flambda2_types.add_equation, Meet_env.use_meet_env. cbv beta.
  unfold Meet_env.add_equation, Meet_env.add_equation0,
    Meet_env.add_equation_on_simple0.
  cbn [simple_of_name Meet_env.typing_env Meet_env.create].
  rewrite alias_step_get_alias_opt_alias_type_of, Hcanonical_x,
    Hcanonical_m, alias_step_kind_alias_type_of.
  unfold Meet_env.add_alias_between_canonicals.
  cbn [simple_equal Meet_env.typing_env Meet_env.create].
  rewrite Hadd. cbv iota.
  rewrite Hdemoted, Hcanonical_element, Hresult.
  (* The demotion of [x]: its type is the block type. *)
  unfold Meet_env.record_demotion.
  cbn [Meet_env.typing_env Meet_env.with_typing_env Meet_env.create].
  rewrite find_with_aliases, Hfound_x. cbv iota.
  unfold expand_head0.
  replace (get_alias_opt (block_of_symbols tag symbols)) with
    (@None simple) by reflexivity.
  destruct (Expanded_type.of_non_alias_type (block_of_symbols tag symbols))
    as [e | ] eqn:Hexpand; [ | discriminate Hexpand ].
  cbv iota.
  (* The block type goes to [m], whose type is the block type. *)
  unfold Meet_env.map_typing_env, Meet_env.with_typing_env.
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical.
  cbn [Meet_env.typing_env Meet_env.adding_equations_for_names
    Meet_env.names_to_avoid Meet_env.create
    Meet_env.add_or_delay_concrete_equation_on_canonical_fuel].
  unfold Meet_env.add_or_delay_concrete_equation_on_canonical_name_with,
    Meet_env.adding_equation_for_name,
    Meet_env.add_concrete_equation_on_canonical_name_with.
  cbn [Meet_env.adding_equations_for_names Keyed.among existsb
    Meet_env.typing_env].
  rewrite (kind_of_non_alias_type _ _ Hexpand).
  change (kind (block_of_symbols tag symbols)) with Value.
  rewrite find_symbol_after_replace_variable, find_with_aliases, Hfound_m.
  cbv iota. rewrite Hexpand. cbv iota.
  (* The meet of the block type with itself. *)
  match goal with
  | |- context [Meet.meet_expanded_head join choices fuel ?E e e] =>
    destruct (meet_block_of_symbols_with_itself join choices fuel E tag
                symbols e Hnothing Hfuel Hbottom Hexpand)
      as [joined Hmeet];
    rewrite Hmeet
  end.
  reflexivity.
Qed.

Theorem add_equation_alias_of_unmentioned_block :
  add_equation_alias_of_unmentioned_block_statement.
Proof.
  intros join choices fuel tenv x m tag symbols Hnothing Hfuel Hunmentioned
    Hcanonical_m Hfound_x Hfound_m.
  (* A variable that the aliases do not mention is not listed among the
     aliases of itself or of [m], and it is its own canonical element. *)
  assert (Hlisted_x :
    ~ listed_alias (Typing_env.aliases tenv) (Var x) (Name_var x)).
  { intros Hlisted. apply Hunmentioned.
    right. right. right. exists (Name_var x). exact Hlisted. }
  assert (Hlisted_m :
    ~ listed_alias (Typing_env.aliases tenv) (Symbol m) (Name_var x)).
  { intros Hlisted. apply Hunmentioned.
    right. right. left. exists (Symbol m). exact Hlisted. }
  assert (Hcanonical_x :
    Typing_env.get_canonical_simple_ignoring_name_mode tenv (Var x)
    = Var x)
    by exact (canonical_element_unmentioned _ (Name_var x) Hunmentioned).
  destruct (add_alias_of_variable_and_symbol tenv x m Hlisted_x Hlisted_m)
    as (result & Hadd & Hdemoted & Hcanonical_element).
  exists result.
  split; [ exact Hadd | split; [ exact Hdemoted | ] ].
  split; [ exact Hcanonical_element | ].
  exact (add_equation_alias_of_block join choices fuel tenv x m tag symbols
           result Hnothing Hfuel Hcanonical_x Hcanonical_m Hadd Hdemoted
           Hcanonical_element Hfound_x Hfound_m).
Qed.

(* ======================================================================== *)
(* The symbol defined, given the block type, and the variable its alias     *)
(* ======================================================================== *)

Theorem block_to_new_symbol_then_alias :
  block_to_new_symbol_then_alias_statement.
Proof.
  intros join choices fuel tenv x m tag symbols defined ty typed Hnothing
    Hfuel Hunbound_m Hcanonical_m Hunmentioned Hfound_x.
  pose proof (not_bottom_of_block_found _ _ _ _ _ Hfound_x) as Hbottom.
  split.
  - exact (add_equation_immutable_block_of_new_symbol join choices fuel
             tenv m false tag (Scannable Value_only) Alloc_mode.Heap
             (map (fun s : symbol => alias_type_of Value (Symbol s))
                symbols)
             Hfuel Hbottom Hunbound_m Hcanonical_m).
  - (* In [typed], the aliases are those of [tenv], the variable has the
       type it has in [tenv], and the symbol has the block type. *)
    apply (add_equation_alias_of_unmentioned_block join choices fuel typed
             x m tag symbols Hnothing Hfuel).
    + exact Hunmentioned.
    + exact Hcanonical_m.
    + unfold typed. rewrite find_variable_after_replace_symbol.
      exact Hfound_x.
    + unfold typed. change (Some Value) with (Some (kind ty)).
      apply find_after_replace_equation;
        [ exact Hbottom | intros x' Hname; discriminate Hname ].
Qed.
