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


(* What the n-way join of types guarantees inside a join of environments.

   To be reviewed: every definition and statement of this file, with
   the section "The join of types, inside a join of environments" of
   FlambdaJoinSpec.v, which is the interface that this file is written
   against and does not change. The functions are FlambdaJoinTypes.v,
   a transcription of the join functions of
   middle_end/flambda2/types/meet_and_n_way_join.ml.

   Each type given to the join comes with the index of the environment
   joined in which it holds (its input), and the type answered is a type
   of the target, the environment that the join builds. The join expands
   aliases, so it is not a recursion on a type: it takes fuel, and answers
   [None] only when the fuel runs out or at a fatal error of the compiler.

   - [n_way_join_sound_statement]: for any fuel, the join of types meets
     [n_way_join_type_sound], the contract that the join of environments
     assumes of it; [n_way_join_bounded_sound_statement] says the same of
     [n_way_join_bounded], for any bound.
   - [n_way_join_bound_is_met_statement]: where the join answers a type, a
     value of a type given, under a valuation that strictly satisfies its
     input, has the type answered under some valuation of the target that
     extends that one.
   - [n_way_join_equations_kinded_statement] and
     [n_way_join_well_formed_statement]: the join of types meets
     [n_way_join_type_equations_kinded] and [n_way_join_type_well_formed].
   - [flat_heads_sound_statement]: the functions that join heads with no
     types inside them meet [join_step_sound].

   Nothing here is an axiom: what a statement needs of the functions of
   other files is a premise. FlambdaJoinTypes.v says where
   its functions differ from the compiler (T5b-1 and after, R1-16, X3-5).
   The README.md of middle_end/flambda2/rocq/ explains the terms
   valuation, satisfies, contract and fuel. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeWellFormedSpec FlambdaTypeMeaningSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvKindedSpec FlambdaJoinEnv
  FlambdaJoinTypes FlambdaJoinSpec.
Import ListNotations.

(* ======================================================================== *)
(* What an upper bound is                                                   *)
(* ======================================================================== *)

(* The answer bounds the thing given: whatever has the thing under a
   valuation of an input has the answer under one of the target. For
   example, [w] can be a value, or a block tag and its fields. *)
Definition all_kept {W X Y : Type}
    (holds : static_env -> env -> W -> X -> Prop)
    (holds' : static_env -> env -> W -> Y -> Prop)
    : static_env -> env -> X -> env -> Y -> Prop :=
  fun statics valuation x valuation' y =>
    ∀ w : W, holds statics valuation w x -> holds' statics valuation' w y.

(* [bound] for an answer that may be unknown; the unknown answer bounds
   every thing given. *)
Definition known_bound {X Y : Type}
    (bound : static_env -> env -> X -> env -> Y -> Prop)
    : static_env -> env -> X -> env -> Or_unknown.t Y -> Prop :=
  fun statics valuation x valuation' y =>
    match y with
    | Or_unknown.Known y => bound statics valuation x valuation' y
    | Or_unknown.Unknown => True
    end.

(* The same where the thing given may be unknown too: only the unknown
   answer bounds an unknown thing. *)
Definition or_unknown_bound {X Y : Type}
    (bound : static_env -> env -> X -> env -> Y -> Prop)
    : static_env -> env -> Or_unknown.t X -> env -> Or_unknown.t Y -> Prop :=
  fun statics valuation x valuation' y =>
    match x, y with
    | _, Or_unknown.Unknown => True
    | Or_unknown.Known x, Or_unknown.Known y =>
      bound statics valuation x valuation' y
    | Or_unknown.Unknown, Or_unknown.Known _ => False
    end.

(* The variables, or the aliases, of something that may be unknown. *)
Definition of_known {X A : Type} (of_x : X -> list A) (x : Or_unknown.t X)
    : list A :=
  match x with
  | Or_unknown.Known x => of_x x
  | Or_unknown.Unknown => []
  end.

(* [is_null_says vars is_null null] is what [is_null], in a head of kind
   value, asks of a value that is null if [null] is true, and of one that
   is not otherwise, as in [head_of_kind_value_satisfied]. *)
Definition is_null_says (vars : env) (is_null : is_null) (null : bool)
    : Prop :=
  match is_null with
  | Not_null => null = false
  | Maybe_null is_null => variable_is vars is_null (if null then 1%Z else 0%Z)
  end.

Definition is_null_of_head (head : head_of_kind_value) : is_null :=
  match head with
  | Head_of_kind_value _ is_null => is_null
  end.

Definition variables_of_is_null (is_null : is_null) : list variable :=
  match is_null with
  | Not_null => []
  | Maybe_null is_null => free_variables_of_option is_null
  end.

Definition aliases_of_is_null (is_null : is_null)
    : list (simple * flambda_kind) :=
  match is_null with
  | Not_null => []
  | Maybe_null is_null => aliases_of_relation is_null
  end.

(* ======================================================================== *)
(* A function of the traversal that is sound                                *)
(* ======================================================================== *)

Section Traversal.

(* The parameters of the interface (FlambdaJoinSpec.v). *)
Context (typing_env_well_formed : Typing_env.t -> Prop).

Context {state : Type}
  (joined_env : state -> Index.t -> option Typing_env.t)
  (definitions_of_existentials :
     state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
  (kind_in_target_env : state -> variable -> option flambda_kind)
  (state_valid : state -> Prop)
  (state_kinded : state -> Prop).

(* The functions of the environment side, and those of other files,
   that the traversal is given (FlambdaJoinTypes.v). *)
Context
  (n_way_join_simples :
     state -> flambda_kind -> list (Index.t * simple)
     -> option (Or_bottom.t simple * state))
  (import_type : state -> flambda_type -> option state)
  (join_env_n_way_join_env_extension :
     state -> list (Index.t * env_extension)
     -> option (Or_bottom.t (env_extension * state)))
  (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
  (reduce_head_of_kind_naked_immediate :
     Typing_env.t -> head_of_kind_naked_immediate
     -> Or_bottom.t head_of_kind_naked_immediate)
  (type_eqb : flambda_type -> flambda_type -> bool)
  (block_shape_eqb : block_shape -> block_shape -> bool).

(* Assumed of the environment side: at a valid state, every valuation that
   strictly satisfies an input extends to one of the target, and its three
   functions meet their contracts (FlambdaJoinSpec.v). *)
Definition environment_side_sound : Prop :=
  valid_states_have_witnesses joined_env definitions_of_existentials
    state_valid
  ∧ n_way_join_simples_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples
  ∧ import_type_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      import_type
  ∧ n_way_join_env_extension_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      join_env_n_way_join_env_extension.

(* Assumed of the reduction of a head of naked immediates: under a
   valuation that strictly satisfies the environment, a number that has
   the head has the reduced head, which is then not bottom. It holds as
   [Is_int] and [Get_tag] are never true of poison (decision D26). *)
Definition reduce_head_of_kind_naked_immediate_sound : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (valuation : env)
    (v : value) (head : head_of_kind_naked_immediate),
    typing_env_satisfied_strictly statics valuation tenv ->
    head_of_kind_naked_immediate_satisfied statics valuation v head ->
    ∃ head' : head_of_kind_naked_immediate,
      reduce_head_of_kind_naked_immediate tenv head = Or_bottom.Ok head'
      ∧ head_of_kind_naked_immediate_satisfied statics valuation v head'.

(* Assumed of [Expand_head.expand_head]: under a valuation that strictly
   satisfies the environment, the expanded type has the values of the type.
   Expansion keeps a type in scope in a well-formed environment and kinded
   ([type_kinded]) in a kinded one, and keeps the kind of a kinded type in
   an environment that has [constants_of_kind]. *)
Definition expand_head_sound : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    expand_head tenv ty = Some expanded ->
    (∀ (statics : static_env) (valuation : env) (v : value),
       typing_env_satisfied_strictly statics valuation tenv ->
       type_satisfied statics valuation v ty ->
       type_satisfied statics valuation v (Expanded_type.to_type expanded))
    ∧ (typing_env_well_formed tenv ->
       type_in_scope tenv ty ->
       type_in_scope tenv (Expanded_type.to_type expanded))
    ∧ (typing_env_kinded tenv ->
       type_kinded tenv ty ->
       type_kinded tenv (Expanded_type.to_type expanded))
    ∧ (constants_of_kind tenv ->
       type_kinded tenv ty ->
       Expanded_type.kind expanded = kind ty
       ∧ kind (Expanded_type.to_type expanded) = kind ty).

(* Assumed of [Expand_head.expand_head] for the names that have equations
   inside a type: where [types_equations_kinded] holds, the expansion of a
   type that has [type_equations_kinded] has it too. *)
Definition expand_head_equations_kinded : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    expand_head tenv ty = Some expanded ->
    types_equations_kinded tenv ->
    type_equations_kinded tenv ty ->
    type_equations_kinded tenv (Expanded_type.to_type expanded).

(* Assumed of [Expand_head.expand_head]: in an environment whose types
   are well formed, a well-formed type expands to a well-formed type. *)
Definition expand_head_well_formed : Prop :=
  ∀ (tenv : Typing_env.t) (ty : flambda_type) (expanded : Expanded_type.t),
    expand_head tenv ty = Some expanded ->
    types_well_formed tenv ->
    type_well_formed ty = true ->
    type_well_formed (Expanded_type.to_type expanded) = true.

(* Assumed of the join of extensions: at a valid state, an extension that
   it answers for well-formed ones is well formed. That of FlambdaJoinEnv.v
   answers one that it was given or the empty one
   ([n_way_join_env_extension_answers_given_statement]). *)
Definition n_way_join_env_extension_well_formed : Prop :=
  ∀ (s s' : state) (extensions : list (Index.t * env_extension))
    (joined : env_extension),
    state_valid s ->
    (∀ (index : Index.t) (extension : env_extension),
       In (index, extension) extensions ->
       env_extension_well_formed extension = true) ->
    join_env_n_way_join_env_extension s extensions
    = Some (Or_bottom.Ok (joined, s')) ->
    env_extension_well_formed joined = true.

(* Assumed of the environments joined, beside [joined_envs_kinded]: in
   each, a constant that is the canonical element of a [Simple] of a kind
   is of that kind ([constants_of_kind]). It would follow if the type of
   each name that is not canonical were the alias type of its canonical
   element, which the compiler does not always give (discrepancy T4-10). *)
(* CR mshinwell: this is a premise about kinds, and the compiler does
   not check it: [Expand_head] answers the type of a constant that is
   the canonical element of an alias, whatever the kind of the alias
   (discrepancy T4-7), and [Aliases.add] does not look at kinds. It
   follows from the kinds premise of the contract,
   [joined_envs_kinded], which asks that the aliases of each
   environment joined are of one kind, where the well-formedness of
   environments has the aliases consistent
   (FlambdaJoinTypesWithEnvSpec.v); it is a premise here because this
   file is for any well-formedness. Whether ill-kinded code that the
   compiler accepts can make a name of one kind an alias of a constant
   of another is not known (discrepancy T5b-3). Decisions D10 and
   D12. *)
Definition joined_envs_constants_of_kind : Prop :=
  ∀ (s : state) (index : Index.t) (use : Typing_env.t),
    state_valid s ->
    joined_envs_well_formed typing_env_well_formed joined_env s ->
    joined_envs_kinded joined_env s ->
    joined_env s index = Some use -> constants_of_kind use.

(* Assumed of the two tests of equality: types that [type_eqb] identifies
   have the same values, and shapes that [block_shape_eqb] identifies are
   equal. The tests of FlambdaTypeEqualSpec.v have these properties. *)
Definition type_eqb_sound : Prop :=
  ∀ t t' : flambda_type,
    type_eqb t t' = true ->
    ∀ (statics : static_env) (vars : env) (v : value),
      type_satisfied statics vars v t <-> type_satisfied statics vars v t'.

Definition block_shape_eqb_sound : Prop :=
  ∀ shape shape' : block_shape,
    block_shape_eqb shape shape' = true -> shape = shape'.

(* A thing given is in the scope of an environment and kinded there:
   the environment knows its variables, and has its aliases at their
   kinds. For a type these are [type_in_scope] and [type_kinded]. *)
Definition arg_in_scope_and_kinded {X : Type}
    (variables_of : X -> list variable)
    (aliases_of : X -> list (simple * flambda_kind)) (tenv : Typing_env.t)
    (x : X) : Prop :=
  (∀ y : variable, y ∈ variables_of x -> knows tenv y)
  ∧ ∀ (simple : simple) (kind : flambda_kind),
      (simple, kind) ∈ aliases_of x -> simple_of_kind tenv simple kind.

(* An answer mentions only variables of the target, and its aliases are
   at their kinds there. For a type these are [type_in_target] and
   [type_kinded_in_target]. *)
Definition answer_in_target {Y : Type} (variables_of : Y -> list variable)
    (s : state) (y : Y) : Prop :=
  ∀ x : variable,
    x ∈ variables_of y -> exists_in_target_env kind_in_target_env s x = true.

Definition answer_kinded_in_target {Y : Type}
    (aliases_of : Y -> list (simple * flambda_kind)) (s : state) (y : Y)
    : Prop :=
  ∀ (simple : simple) (kind : flambda_kind),
    (simple, kind) ∈ aliases_of y ->
    simple_of_kind_in_target joined_env kind_in_target_env s simple kind.

(* A function of the traversal is sound: it meets what
   [n_way_join_type_sound] asks of the join of types, with [bound] as the
   upper bound, except that the answer need not have the kind of each
   thing given. *)
Definition join_step_sound {X Y : Type}
    (variables_of_arg : X -> list variable)
    (aliases_of_arg : X -> list (simple * flambda_kind))
    (variables_of_answer : Y -> list variable)
    (aliases_of_answer : Y -> list (simple * flambda_kind))
    (bound : static_env -> env -> X -> env -> Y -> Prop)
    (step : state -> list (Index.t * X) -> option (Y * state)) : Prop :=
  ∀ (s s' : state) (args : list (Index.t * X)) (answer : Y),
    state_valid s ->
    joined_envs_well_formed typing_env_well_formed joined_env s ->
    joined_envs_kinded joined_env s ->
    join_args_distinct args ->
    join_args_in_scope joined_env
      (arg_in_scope_and_kinded variables_of_arg aliases_of_arg) s args ->
    step s args = Some (answer, s') ->
    state_valid s'
    ∧ state_grows joined_env definitions_of_existentials kind_in_target_env s
        s'
    ∧ answer_in_target variables_of_answer s' answer
    ∧ (∀ (index : Index.t) (x : X) (use : Typing_env.t)
         (statics : static_env) (valuation valuation' : env),
         In (index, x) args ->
         joined_env s' index = Some use ->
         typing_env_satisfied_strictly statics valuation use ->
         extends_input joined_env definitions_of_existentials s' index
           valuation valuation' ->
         bound statics valuation x valuation' answer)
    ∧ (state_kinded s ->
       state_kinded s' ∧ answer_kinded_in_target aliases_of_answer s' answer).

(* ======================================================================== *)
(* The functions that join heads with no types inside them                  *)
(* ======================================================================== *)

(* [n_way_join_unknown] of a function that is sound is sound. *)
Definition n_way_join_unknown_sound : Prop :=
  ∀ (A B : Type) (variables_of_arg : A -> list variable)
    (aliases_of_arg : A -> list (simple * flambda_kind))
    (variables_of_answer : B -> list variable)
    (aliases_of_answer : B -> list (simple * flambda_kind))
    (bound : static_env -> env -> A -> env -> B -> Prop)
    (n_way_join_contents :
       state -> list (Index.t * A) -> option (Or_unknown.t B * state)),
    join_step_sound variables_of_arg aliases_of_arg
      (of_known variables_of_answer) (of_known aliases_of_answer)
      (known_bound bound) n_way_join_contents ->
    join_step_sound (of_known variables_of_arg) (of_known aliases_of_arg)
      (of_known variables_of_answer) (of_known aliases_of_answer)
      (or_unknown_bound bound) (n_way_join_unknown n_way_join_contents).

(* [n_way_join_relation_simples]: the variable answered, if there is
   one, holds in the target the number that each [Simple] given holds
   in its input. The [Simple]s are naked immediates. *)
Definition n_way_join_relation_simples_sound : Prop :=
  join_step_sound (fun _ : simple => [])
    (fun simple => [(simple, Naked_number Kind_naked_immediate)])
    free_variables_of_option aliases_of_relation
    (fun _ valuation simple valuation' x =>
       ∀ n : Z,
         eval_simple valuation simple
         = Some (Value_const (Naked_immediate n)) ->
         variable_is valuation' x n)
    (fun s simples =>
       n_way_join_relation_simples n_way_join_simples s (Some simples)).

(* [n_way_join_is_null]: a value that meets what a head given says of
   whether it is null meets what the answer says. *)
Definition n_way_join_is_null_sound : Prop :=
  join_step_sound free_variables_of_head_of_kind_value
    aliases_of_head_of_kind_value variables_of_is_null aliases_of_is_null
    (fun _ valuation head valuation' is_null =>
       ∀ null : bool,
         is_null_says valuation (is_null_of_head head) null ->
         is_null_says valuation' is_null null)
    (n_way_join_is_null n_way_join_simples).

(* [n_way_join_head_of_kind_naked_immediate]: a number that has a head
   given has the head answered. *)
Definition n_way_join_head_of_kind_naked_immediate_sound : Prop :=
  join_step_sound free_variables_of_naked_immediate (fun _ => [])
    (of_known free_variables_of_naked_immediate) (fun _ => [])
    (known_bound
       (all_kept head_of_kind_naked_immediate_satisfied
          head_of_kind_naked_immediate_satisfied))
    (n_way_join_head_of_kind_naked_immediate joined_env
       reduce_head_of_kind_naked_immediate).

(* [n_way_join_head_of_kind_naked_float32] and the other joins of heads
   of naked numbers of kind [k]: a number in a head given is in the head
   answered. The first head is given apart, as [n_way_join_expanded_head]
   gives it. *)
Definition n_way_join_head_of_kind_naked_numbers_sound : Prop :=
  ∀ k : naked_number_kind,
    join_step_sound (fun _ : list Z => []) (fun _ => [])
      (fun _ : Or_unknown.t (list Z) => []) (fun _ => [])
      (known_bound
         (all_kept (fun _ _ v numbers => naked_numbers_satisfied k v numbers)
            (fun _ _ v numbers => naked_numbers_satisfied k v numbers)))
      (fun s heads =>
         match heads with
         | [] => None
         | (id1, head1) :: heads =>
           n_way_join_head_of_kind_naked_numbers s (head1, id1) heads
         end).

(* [n_way_join_env_extension]: where an extension given holds in its
   input, the one answered holds in the target. *)
Definition n_way_join_env_extension_sound_here : Prop :=
  join_step_sound free_variables_of_env_extension aliases_of_env_extension
    free_variables_of_env_extension aliases_of_env_extension
    (fun statics valuation extension valuation' joined =>
       env_extension_satisfied statics valuation extension ->
       env_extension_satisfied statics valuation' joined)
    (n_way_join_env_extension join_env_n_way_join_env_extension).

(* What [deduce_is_int_simple] and [deduce_get_tag_simple] answer for a
   variant is true of its values: the [Simple] holds 1 for an immediate
   and 0 for a block, or the tag of a block. A variant for which
   [deduce_get_tag_simple] answers bottom has no block. *)
Definition deduce_is_int_simple_sound : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value)
    (is_int : option variable) (immediates : Or_unknown.t flambda_type)
    (get_tag : option variable) (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) (simple : simple),
    head_of_kind_value_non_null_satisfied statics vars v
      (Variant is_int immediates get_tag blocks extensions is_unique) ->
    deduce_is_int_simple blocks immediates is_int = Some simple ->
    (is_immediate v
     ∧ eval_simple vars simple = Some (Value_const (Naked_immediate 1)))
    ∨ (is_block statics v
       ∧ eval_simple vars simple = Some (Value_const (Naked_immediate 0))).

Definition deduce_get_tag_simple_sound : Prop :=
  ∀ (statics : static_env) (vars : env) (v : value)
    (is_int : option variable) (immediates : Or_unknown.t flambda_type)
    (get_tag : option variable) (blocks : Or_unknown.t row_like_for_blocks)
    (extensions : variant_extensions) (is_unique : bool) (tag : Z)
    (fields : list value),
    head_of_kind_value_non_null_satisfied statics vars v
      (Variant is_int immediates get_tag blocks extensions is_unique) ->
    block_of statics v = Some (tag, fields) ->
    match deduce_get_tag_simple blocks get_tag with
    | Bottom => False
    | Ok simple =>
      eval_simple vars simple = Some (Value_const (Naked_immediate tag))
    | Unknown => True
    end.

(* ======================================================================== *)
(* The type answered is well formed                                         *)
(* ======================================================================== *)

(* The environments joined have well-formed types. The join of types
   needs it of the types that it expands in them. *)
Definition joined_envs_types_well_formed (s : state) : Prop :=
  ∀ (index : Index.t) (use : Typing_env.t),
    joined_env s index = Some use -> types_well_formed use.

(* The join of types, under the premises of [n_way_join_type_sound] and
   at a kinded state: if the types given and the types of the environments
   joined are well formed, so is the type answered. *)
(* CR mshinwell: that the state is kinded is asked because the proof
   goes by the kinds clause of the contract of the join of types,
   which is under that premise. It is not known to be needed for
   well-formedness; a proof without it would go through every
   function of the traversal again. *)
Definition n_way_join_type_well_formed
    (n_way_join :
       state -> list (Index.t * flambda_type)
       -> option (Or_unknown.t flambda_type * state)) : Prop :=
  ∀ (s s' : state) (ts : list (Index.t * flambda_type)) (ty : flambda_type),
    state_valid s ->
    joined_envs_well_formed typing_env_well_formed joined_env s ->
    joined_envs_kinded joined_env s ->
    joined_envs_types_well_formed s ->
    join_args_distinct ts ->
    join_args_in_scope joined_env type_in_scope s ts ->
    join_args_in_scope joined_env type_kinded s ts ->
    (∀ (index : Index.t) (t : flambda_type),
       In (index, t) ts -> type_well_formed t = true) ->
    state_kinded s ->
    n_way_join s ts = Some (Or_unknown.Known ty, s') ->
    type_well_formed ty = true.

End Traversal.

(* The functions that join heads with no types inside them are sound,
   and what is deduced of [Is_int] and [Get_tag] is true. *)
Definition flat_heads_sound_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    n_way_join_unknown_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
    ∧ n_way_join_relation_simples_sound typing_env_well_formed joined_env
        definitions_of_existentials kind_in_target_env state_valid
        state_kinded n_way_join_simples
    ∧ n_way_join_is_null_sound typing_env_well_formed joined_env
        definitions_of_existentials kind_in_target_env state_valid
        state_kinded n_way_join_simples
    ∧ n_way_join_head_of_kind_naked_immediate_sound typing_env_well_formed
        joined_env definitions_of_existentials kind_in_target_env state_valid
        state_kinded reduce_head_of_kind_naked_immediate
    ∧ n_way_join_head_of_kind_naked_numbers_sound typing_env_well_formed
        joined_env definitions_of_existentials kind_in_target_env state_valid
        state_kinded
    ∧ n_way_join_env_extension_sound_here typing_env_well_formed joined_env
        definitions_of_existentials kind_in_target_env state_valid
        state_kinded join_env_n_way_join_env_extension
    ∧ deduce_is_int_simple_sound
    ∧ deduce_get_tag_simple_sound.

(* The join of types meets the contract that the join of environments
   assumes of it, whatever its fuel. *)
Definition n_way_join_sound_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool) (fuel : nat),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    joined_envs_constants_of_kind typing_env_well_formed joined_env
      state_valid ->
    expand_head_sound typing_env_well_formed expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    type_eqb_sound type_eqb ->
    block_shape_eqb_sound block_shape_eqb ->
    n_way_join_type_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      (n_way_join joined_env n_way_join_simples import_type
         join_env_n_way_join_env_extension expand_head
         reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel).

(* The same of [n_way_join_bounded] (FlambdaJoinTypes.v), the join of
   types with a bound on its expansions of aliases, whatever the bound:
   answering the unknown type at the bound keeps the contract. *)
Definition n_way_join_bounded_sound_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool)
    (fuel depth : nat),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    joined_envs_constants_of_kind typing_env_well_formed joined_env
      state_valid ->
    expand_head_sound typing_env_well_formed expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    type_eqb_sound type_eqb ->
    block_shape_eqb_sound block_shape_eqb ->
    n_way_join_type_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      (n_way_join_bounded joined_env n_way_join_simples import_type
         join_env_n_way_join_env_extension expand_head
         reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel
         depth).

(* The upper bound is met: where the join answers a type, a value of a
   type given, under a valuation that strictly satisfies its input, has
   the type answered under some valuation of the target that extends that
   one. *)
Definition n_way_join_bound_is_met_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool) (fuel : nat),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    joined_envs_constants_of_kind typing_env_well_formed joined_env
      state_valid ->
    expand_head_sound typing_env_well_formed expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    type_eqb_sound type_eqb ->
    block_shape_eqb_sound block_shape_eqb ->
    ∀ (s s' : state) (ts : list (Index.t * flambda_type)) (ty : flambda_type),
      state_valid s ->
      joined_envs_well_formed typing_env_well_formed joined_env s ->
      joined_envs_kinded joined_env s ->
      join_args_distinct ts ->
      join_args_in_scope joined_env type_in_scope s ts ->
      join_args_in_scope joined_env type_kinded s ts ->
      n_way_join joined_env n_way_join_simples import_type
        join_env_n_way_join_env_extension expand_head
        reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel s
        ts
      = Some (Or_unknown.Known ty, s') ->
      ∀ (index : Index.t) (t_index : flambda_type) (use : Typing_env.t)
        (statics : static_env) (valuation : env) (v : value),
        In (index, t_index) ts ->
        joined_env s' index = Some use ->
        typing_env_satisfied_strictly statics valuation use ->
        type_satisfied statics valuation v t_index ->
        ∃ valuation' : env,
          extends_input joined_env definitions_of_existentials s' index
            valuation valuation'
          ∧ type_satisfied statics valuation' v ty.

(* The join of types meets [n_way_join_type_equations_kinded], whatever
   its fuel, if the expansion of a head, the import of a type and the join
   of extensions meet their contracts for the names of equations. *)
Definition n_way_join_equations_kinded_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool) (fuel : nat),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    import_type_equations_kinded typing_env_well_formed joined_env
      kind_in_target_env state_valid state_kinded import_type ->
    n_way_join_env_extension_equations_kinded typing_env_well_formed
      joined_env kind_in_target_env state_valid state_kinded
      join_env_n_way_join_env_extension ->
    joined_envs_constants_of_kind typing_env_well_formed joined_env
      state_valid ->
    expand_head_sound typing_env_well_formed expand_head ->
    expand_head_equations_kinded expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    type_eqb_sound type_eqb ->
    block_shape_eqb_sound block_shape_eqb ->
    n_way_join_type_equations_kinded typing_env_well_formed joined_env
      kind_in_target_env state_valid state_kinded
      (n_way_join joined_env n_way_join_simples import_type
         join_env_n_way_join_env_extension expand_head
         reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel).

(* The join of types meets [n_way_join_type_well_formed], whatever its
   fuel. *)
Definition n_way_join_well_formed_statement : Prop :=
  ∀ (typing_env_well_formed : Typing_env.t -> Prop) (state : Type)
    (joined_env : state -> Index.t -> option Typing_env.t)
    (definitions_of_existentials :
       state -> finite_map (Simples_in_joined_envs.t * flambda_kind))
    (kind_in_target_env : state -> variable -> option flambda_kind)
    (state_valid state_kinded : state -> Prop)
    (n_way_join_simples :
       state -> flambda_kind -> list (Index.t * simple)
       -> option (Or_bottom.t simple * state))
    (import_type : state -> flambda_type -> option state)
    (join_env_n_way_join_env_extension :
       state -> list (Index.t * env_extension)
       -> option (Or_bottom.t (env_extension * state)))
    (expand_head : Typing_env.t -> flambda_type -> option Expanded_type.t)
    (reduce_head_of_kind_naked_immediate :
       Typing_env.t -> head_of_kind_naked_immediate
       -> Or_bottom.t head_of_kind_naked_immediate)
    (type_eqb : flambda_type -> flambda_type -> bool)
    (block_shape_eqb : block_shape -> block_shape -> bool) (fuel : nat),
    environment_side_sound typing_env_well_formed joined_env
      definitions_of_existentials kind_in_target_env state_valid state_kinded
      n_way_join_simples import_type join_env_n_way_join_env_extension ->
    n_way_join_env_extension_well_formed state_valid
      join_env_n_way_join_env_extension ->
    joined_envs_constants_of_kind typing_env_well_formed joined_env
      state_valid ->
    expand_head_sound typing_env_well_formed expand_head ->
    expand_head_well_formed expand_head ->
    reduce_head_of_kind_naked_immediate_sound
      reduce_head_of_kind_naked_immediate ->
    type_eqb_sound type_eqb ->
    block_shape_eqb_sound block_shape_eqb ->
    n_way_join_type_well_formed typing_env_well_formed joined_env state_valid
      state_kinded
      (n_way_join joined_env n_way_join_simples import_type
         join_env_n_way_join_env_extension expand_head
         reduce_head_of_kind_naked_immediate type_eqb block_shape_eqb fuel).
