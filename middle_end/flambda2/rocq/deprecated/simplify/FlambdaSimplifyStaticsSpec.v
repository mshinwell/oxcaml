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

(* The types that Simplify gives the symbols of a [Let_static].

   This file is to be reviewed: the definitions and the statements,
   against middle_end/flambda2/simplify/simplify_static_const.ml
   ([simplify_static_consts], [simplify_static_const_of_kind_value],
   [simplify_field_of_block], [simplify_or_variable],
   [simplify_static_const_block_type]) and, for the closures,
   middle_end/flambda2/simplify/simplify_set_of_closures.ml
   ([simplify_lifted_sets_of_closures]).

   [add_static_bindings] is the typing environment of the body of a
   [Let_static], made in the compiler's order ([simplify_static_consts]).
   The symbols that the group binds to closures are defined first, with no
   type. Each other symbol, in the order of the group, is then defined and
   given the type of its constant where that has one. Last, the symbols
   bound to closures are given the types of their constants where these
   have one ([simplify_lifted_sets_of_closures]).

   The statements say that a symbol bound to the value of its constant has
   the type of the constant, which names only variables in scope, and that
   [add_static_bindings] keeps strict satisfaction, with the static
   environment that the group makes; so the body of a [Let_static] may be
   rewritten under [add_static_bindings]. Others give the symbols that
   [add_static_bindings] defines, and say that it commutes with renaming,
   has [typing_env_invariant] and passes [typing_env_well_formed]. These
   last two assume that the environment given has the invariant, which is
   stricter than what the compiler keeps (decision D32; discrepancies T2-1
   and T2-4), and does not define the symbols of the group, which holds of
   a unit that binds each symbol once (C0-4).

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, the static environment and satisfies. The proofs are in
   FlambdaSimplifyStaticsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaSemanticsSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaTypeRenameSpec FlambdaEnvRenameSpec
  FlambdaSimplifyPrimitivesSpec FlambdaSimplifyProjectionsSpec
  FlambdaSimplifyApplySpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The type of a static constant                                            *)
(* ======================================================================== *)

(* The [Simple]s of a static constant: the fields of a block, the elements
   of an array, the contents of a boxed number, the [Simple]s of the value
   slots of a closure. A string has none. *)
Definition static_const_simples (const : static_const) : list simple :=
  match const with
  | Static_const_block _ fields => fields
  | Static_const_immutable_value_array elements => elements
  | Static_const_boxed_number contents => [contents]
  | Static_const_immutable_string _ => []
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    map snd value_slots
  end.

(* The type that Simplify gives the symbol of a static constant, from the
   types [tys] of its [Simple]s. *)
Definition static_const_type (const : static_const)
    (tys : list flambda_type) : option flambda_type :=
  match const with
  (* The model's static block is the compiler's immutable block of shape
     [Value_only], and its type is [make_block_type], as for a [Make_block].
     The compiler's tag is scannable by its type, and the compiler stops
     with a fatal error on a field not of kind [Value]
     ([simplify_field_of_block]): the answer is [None] there. *)
  | Static_const_block tag _ =>
    if
      (tag <? no_scan_tag)
      && forallb (fun ty => kind_eqb (FlambdaTypeGrammar.kind ty) Value) tys
    then Some (make_block_type tag tys)
    else None
  (* The kind of the type of the contents says which boxed number it is.
     Where the contents are a variable, the compiler stops with a fatal
     error instead (discrepancy T3-10). *)
  | Static_const_boxed_number _ =>
    match tys with
    | [ty] =>
      let* k := boxable_number_of_kind (FlambdaTypeGrammar.kind ty) in
      Some (box_number k ty Alloc_mode.Heap)
    | [] | _ :: _ :: _ => None
    end
  | Static_const_immutable_string bytes => Some (this_immutable_string bytes)
  (* CR-someday mshinwell: Immutable arrays get no type here. The compiler
     gives the symbol of one the type of an immutable array of the types of
     its elements ([T.immutable_array] in
     [simplify_static_const_of_kind_value]). *)
  | Static_const_immutable_value_array _ => None
  (* Simplify also gives the types of the other closures of the set, as
     aliases of their symbols, and the heap as the mode of allocation. A
     closure whose function slot is not among the functions of its set gets
     a type that nothing has; such a constant has no value
     ([eval_static_const]). *)
  | Static_const_set_of_closures code value_slots =>
    Some (set_of_closures_type code (map fst value_slots) tys)
  | Static_const_closure_of_set slot _ function_decls value_slots =>
    Some (closure_of_set_type slot function_decls (map fst value_slots) tys)
  end.

(* The same, with the types of the [Simple]s taken in [tenv] by
   [simplify_simples], that is [Simplify_simple.simplify_simple] at the
   normal name mode. [None] also where [tenv] does not know one of the
   [Simple]s, which is a fatal error of the compiler. *)
Definition static_const_type_in (tenv : Typing_env.t) (const : static_const)
    : option flambda_type :=
  let* answers := simplify_simples tenv (static_const_simples const) in
  static_const_type const (map fst answers).

(* A symbol that the static environment binds to the value of its
   constant has the type of the constant, in a state that satisfies the
   environment in which the type was taken. *)
Definition static_const_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (s : symbol)
    (const : static_const) (ty : flambda_type)
    (allocated : statically_allocated_value),
    env_satisfies tenv statics vars ->
    static_const_type_in tenv const = Some ty ->
    eval_static_const vars const = Some allocated ->
    lookup s (static_values statics) = Some allocated ->
    type_satisfied statics vars (Value_symbol s) ty.

(* The type names only variables that are in scope. *)
Definition static_const_type_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (const : static_const) (ty : flambda_type)
    (y : variable),
    static_const_type_in tenv const = Some ty ->
    y ∈ free_variables ty ->
    in_scope_in_terms tenv y.

(* ======================================================================== *)
(* The environment of the body of a Let_static                              *)
(* ======================================================================== *)

(* The symbol is defined and given the type, as in [bind_result_sym]
   ([DE.define_symbol], then [DE.add_equation_on_symbol]). *)
Definition define_symbol_with_type (tenv : Typing_env.t) (s : symbol)
    (ty : flambda_type) : Typing_env.t :=
  Typing_env.replace_equation (Typing_env.add_symbol_definition tenv s)
    (Name_symbol s) ty.

(* [define_symbol_with_type] keeps strict satisfaction where the static
   environment binds the symbol to the value of its constant. *)
Definition symbol_typed_env_satisfies_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (s : symbol)
    (const : static_const) (ty : flambda_type)
    (allocated : statically_allocated_value),
    static_const_type_in tenv const = Some ty ->
    eval_static_const vars const = Some allocated ->
    lookup s (static_values statics) = Some allocated ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (define_symbol_with_type tenv s ty) statics vars.

Definition is_closure_const (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures _ _ | Static_const_closure_of_set _ _ _ _ =>
    true
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    false
  end.

(* The symbols that a group binds to closures. *)
Fixpoint closure_symbols_of (bindings : list static_binding) : list symbol :=
  match bindings with
  | [] => []
  | Bind_symbol s const :: bindings =>
    if is_closure_const const
    then s :: closure_symbols_of bindings
    else closure_symbols_of bindings
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    closure_symbols_of bindings
  end.

(* The symbols that a group binds to constants other than closures, in
   the order of the group: each is defined and given the type of its
   constant, if it has one, taken in the environment before the symbol is
   defined. A constant that names a symbol not yet defined gets no type;
   the compiler stops there with a fatal error (discrepancy T3-11). *)
Fixpoint add_block_like_bindings (tenv : Typing_env.t)
    (bindings : list static_binding) : Typing_env.t :=
  match bindings with
  | [] => tenv
  | Bind_symbol s const :: bindings =>
    let tenv :=
      if is_closure_const const
      then tenv
      else
        match static_const_type_in tenv const with
        | Some ty => define_symbol_with_type tenv s ty
        | None => Typing_env.add_symbol_definition tenv s
        end
    in
    add_block_like_bindings tenv bindings
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    add_block_like_bindings tenv bindings
  end.

(* The symbols that a group binds to closures, which are defined
   already, are given the types of their constants where these have one,
   all taken in [prior], the environment that [add_block_like_bindings]
   makes. *)
Fixpoint add_closure_bindings (prior tenv : Typing_env.t)
    (bindings : list static_binding) : Typing_env.t :=
  match bindings with
  | [] => tenv
  | Bind_symbol s const :: bindings =>
    let tenv :=
      if is_closure_const const
      then
        match static_const_type_in prior const with
        | Some ty => Typing_env.replace_equation tenv (Name_symbol s) ty
        | None => tenv
        end
      else tenv
    in
    add_closure_bindings prior tenv bindings
  | (Bind_code _ _ | Bind_deleted_code _) :: bindings =>
    add_closure_bindings prior tenv bindings
  end.

(* The environment in the body of a [Let_static]
   ([Simplify_static_const.simplify_static_consts]). *)
Definition add_static_bindings (tenv : Typing_env.t)
    (bindings : list static_binding) : Typing_env.t :=
  let prior :=
    add_block_like_bindings
      (Typing_env.add_symbol_definitions tenv (closure_symbols_of bindings))
      bindings
  in
  add_closure_bindings prior prior bindings.

(* If the static environment and the variables satisfy [tenv] strictly,
   the static environment that the group makes and the same variables
   satisfy the environment made strictly. *)
Definition add_static_bindings_env_satisfies_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics extended : static_env) (vars : env)
    (bindings : list static_binding),
    eval_static_bindings vars bindings statics = Some extended ->
    env_satisfies_strictly tenv statics vars ->
    env_satisfies_strictly (add_static_bindings tenv bindings) extended vars.

(* So the body of a [Let_static] may be rewritten under the environment
   made. *)
Definition let_static_typed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (bindings : list static_binding)
    (body body' : expr),
    expr_refines_under (add_static_bindings tenv bindings) body body' ->
    expr_refines_under tenv (Let_static bindings body)
      (Let_static bindings body').

(* ======================================================================== *)
(* The symbols defined, and renaming                                        *)
(* ======================================================================== *)

(* The symbols that the environment made defines are those that [tenv]
   defines and those that the group binds. *)
Definition add_static_bindings_defined_symbols_statement : Prop :=
  ∀ (tenv : Typing_env.t) (bindings : list static_binding) (s : symbol),
    s ∈ Typing_env.defined_symbols (add_static_bindings tenv bindings)
    <-> s ∈ Typing_env.defined_symbols tenv
        ∨ ∃ const : static_const, Bind_symbol s const ∈ bindings.

(* The type of a constant and the environment made commute with
   renaming. Symbols, tags and the bytes of a string contain no variable
   and no continuation, and are not renamed. *)
Definition static_const_type_in_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (const : static_const),
    static_const_type_in (rename_typing_env r tenv)
      (rename_static_const r const)
    = option_map (rename_type r) (static_const_type_in tenv const).

Definition add_static_bindings_rename_statement : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (bindings : list static_binding),
    add_static_bindings (rename_typing_env r tenv)
      (map (rename_static_binding r) bindings)
    = rename_typing_env r (add_static_bindings tenv bindings).

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* [let_static s = Block 0 (x, y) in let q = Block_load s 0 in
   apply_cont k q]: [s] has the type of the blocks of tag 0 whose fields
   are [x] and [y], so the prover answers that field 0 is [x], and [q] is
   bound to [x] and replaced by it. The names are those of
   FlambdaTypingEnvExamplesSpec.v, and [example_pair_env], in which [x]
   and [y] are defined at kind [Value], is from
   FlambdaSimplifyProjectionsSpec.v. *)
Definition example_load_of_static_block_statement : Prop :=
  ∀ k : continuation,
    let bindings :=
      [Bind_symbol example_s
         (Static_const_block 0 [Var example_x; Var example_y])]
    in
    expr_refines_under example_pair_env
      (Let_static bindings
         (Let example_q Value
            (Prim
               (Unary
                  (Block_load (Block_access_values (Some 0) (Some 2) Any_value)
                     Immutable 0))
               [Symbol example_s])
            (Apply_cont (Apply_cont_expr k [Var example_q] None))))
      (Let_static bindings
         (Let example_q Value (Simple (Var example_x))
            (Apply_cont (Apply_cont_expr k [Var example_x] None)))).

(* ======================================================================== *)
(* The environment made is well formed                                      *)
(* ======================================================================== *)

(* The environment made has the invariant of typing environments if
   [tenv] has it and defines none of the symbols that the group binds. *)
Definition add_static_bindings_invariant_statement : Prop :=
  ∀ (tenv : Typing_env.t) (bindings : list static_binding),
    typing_env_invariant tenv ->
    (* CR-someday mshinwell: The premise that [tenv] defines none of the
       symbols of the group leaves out a symbol that is defined already.
       The compiler allows one where it adds lifted constants, with
       [maybe_already_defined] in [add_lifted_constant_state]
       (simplify/env/downwards_env.ml). *)
    (∀ (s : symbol) (const : static_const),
      Bind_symbol s const ∈ bindings ->
      among s (Typing_env.defined_symbols tenv) = false) ->
    typing_env_invariant (add_static_bindings tenv bindings).

(* So the environment made passes [typing_env_well_formed], and so does
   [Typing_env.closure_env] of it, the environment with its variables out
   of scope, which [code_env_in] (FlambdaSimplifyCodeEnvSpec.v) checks
   with the number of parameters. *)
Definition add_static_bindings_well_formed_statement : Prop :=
  ∀ (tenv : Typing_env.t) (bindings : list static_binding),
    (* CR-someday mshinwell: The premise [typing_env_invariant tenv] leaves
       out environments that pass [typing_env_well_formed] but whose levels
       do not agree ([levels_agree]). *)
    typing_env_invariant tenv ->
    (∀ (s : symbol) (const : static_const),
      Bind_symbol s const ∈ bindings ->
      among s (Typing_env.defined_symbols tenv) = false) ->
    typing_env_well_formed (add_static_bindings tenv bindings) = true
    ∧ typing_env_well_formed
        (Typing_env.closure_env (add_static_bindings tenv bindings))
      = true.

(* A group of six symbol bindings, under [example_pair_env], with the
   symbols 1 to 6: a block of [x] and [y]; a boxed constant; a closure
   whose value slot holds [x]; a block of that closure, the first block and
   a constant; a string; and a closure of a set that names itself for its
   slot and whose value slot holds the second block. *)
Definition example_group : list static_binding :=
  [Bind_symbol 1%positive
     (Static_const_block 0 [Var example_x; Var example_y]);
   Bind_symbol 2%positive
     (Static_const_boxed_number (Const (Naked_int64 5)));
   Bind_symbol 3%positive
     (Static_const_set_of_closures example_f [(example_w, Var example_x)]);
   Bind_symbol 4%positive
     (Static_const_block 1
        [Symbol 3%positive; Symbol 1%positive; Const (Tagged_immediate 3)]);
   Bind_symbol 5%positive (Static_const_immutable_string [104; 105]);
   Bind_symbol 6%positive
     (Static_const_closure_of_set 1%positive [(1%positive, 6%positive)]
        [(1%positive, example_f)] [(example_w, Symbol 4%positive)])].

(* The environment made passes [typing_env_well_formed], with its
   variables in scope and out of scope, and every symbol of the group has
   a type in it. *)
Definition example_group_well_formed_statement : Prop :=
  let after := add_static_bindings example_pair_env example_group in
  typing_env_well_formed after = true
  ∧ typing_env_well_formed (Typing_env.closure_env after) = true
  ∧ forallb
      (fun s =>
         match
           Keyed.lookup name_eqb (Name_symbol s)
             (Typing_env.names_to_types after)
         with
         | Some _ => true
         | None => false
         end)
      [1%positive; 2%positive; 3%positive; 4%positive; 5%positive;
       6%positive]
    = true.
