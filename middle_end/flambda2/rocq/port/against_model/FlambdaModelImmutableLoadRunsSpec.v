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

(* Three statements about the model's load of an immutable field of a block
   of values, proved in FlambdaModelImmutableLoadRunsProofs.v. The shape of a
   load ([load_shape]) is the type that the load says of the block. The
   statements are about the model alone, not about Simplify or the compiler,
   and follow no file of the compiler. README.md explains the term model.

   - [load_shape_no_names_statement]: the shape has no name in a relation.
   - [load_known_statement]: where [Provers.meet_block_field_simple] answers
     a simple for the field, the load runs as that simple.
   - [load_has_shape_statement]: a load from a block of values leaves the
     heap and the record unchanged, and the argument has the type of the
     shape under every valuation that binds [x] to the value loaded. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyProjectionsSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelBlockLoadRunsSpec FlambdaModelTagsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The shape of a load, and the block that is loaded from                *)
(* ======================================================================== *)

(* The tag of an access kind, known or unknown, in the form that
   [immutable_block_with_size_at_least] takes. *)
Definition access_tag (kind : block_access_kind) : Or_unknown.t Z :=
  match kind with
  | Block_access_values (Some tag) _ _ => Or_unknown.Known tag
  | Block_access_values None _ _ => Or_unknown.Unknown
  end.

(* The shape of a load of [field]: the type of the blocks of values, of the
   access kind's tag where it is known, whose field at index [Z.to_nat field]
   has the value of [x]. It is [None] for a tag that no such block can have. *)
Definition load_shape (kind : block_access_kind) (field : Z) (x : variable)
    : option flambda_type :=
  immutable_block_with_size_at_least (access_tag kind) (S (Z.to_nat field))
    (Scannable Value_only) x.

(* [names_in] (FlambdaModelTagsSpec.v) gives no name of the shape, whichever
   names [of_relations] takes from a list of relations. In particular the
   shape has no name under a [Get_tag] relation ([tag_names]). *)
Definition load_shape_no_names_statement : Prop :=
  ∀ (of_relations : list (Relation.t * name) -> list name)
    (kind : block_access_kind) (field : Z) (x : variable)
    (shape : flambda_type),
    load_shape kind field x = Some shape ->
    names_in of_relations shape = [].

(* If [arg] has a value in the given state, the value is not a location, and
   if it is a block, directly or behind a symbol ([block_of]), the block's tag
   is below [no_scan_tag] and all its fields have kind [Value]. No statement
   of this folder says under which typing environments this holds in every
   state that satisfies them. *)
Definition holds_a_block_of_values (statics : static_env) (vars : env)
    (arg : simple) : Prop :=
  ∀ v : value,
    eval_simple vars arg = Some v ->
    (* CR-someday mshinwell: These conditions leave out loads from a location,
       which the model allows for a load marked [Immutable] or
       [Immutable_unique] on a cell made [Immutable_unique] ([load_allowed]).
       They also leave out blocks with a tag at or above [no_scan_tag] or with
       a field of another kind, from which the model's load can still return
       the field ([eval_block_load]). *)
    (∀ l : location, v <> Value_location l)
    ∧ ∀ (tag : Z) (fields : list value),
        block_of statics v = Some (tag, fields) ->
        block_has_shape (Scannable Value_only) tag fields.

(* ======================================================================== *)
(* 2. Where the prover answers a [Simple]                                   *)
(* ======================================================================== *)

(* If [ty] is a type of the argument ([argument_typed]) and
   [Provers.meet_block_field_simple] answers a simple [s] for the field, then
   [s] may occur in terms, and in the states that strictly satisfy [tenv] the
   load runs as [Simple s] ([runs_as]) and its values have the alias type of
   [s] at kind [Value] ([runs_typed]). *)
Definition load_known_statement : Prop :=
  ∀ (tenv : Typing_env.t) (kind : block_access_kind) (mut : mutability)
    (field : Z) (arg : simple) (ty : flambda_type) (s : simple),
    argument_typed tenv arg ty ->
    Provers.meet_block_field_simple tenv Name_mode.normal Value ty
      (Z.to_nat field)
    = Some (Meet_shortcut.Known_result s) ->
    runs_as tenv (block_load kind mut field arg) (Simple s)
    ∧ simple_in_terms tenv s
    ∧ runs_typed tenv (block_load kind mut field arg)
        (alias_type_of Value s).

(* ======================================================================== *)
(* 3. The block after a load                                                *)
(* ======================================================================== *)

(* If a load from a state in which [holds_a_block_of_values] holds returns,
   the heap and the record are unchanged, and the value of the argument has
   the type of the shape under every valuation that binds [x] to the value
   loaded. The load may have any mark [mut]. *)
Definition load_has_shape_statement : Prop :=
  ∀ (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars : env) (kind : block_access_kind) (mut : mutability) (field : Z)
    (arg : simple) (x : variable) (shape : flambda_type) (r : value),
    load_shape kind field x = Some shape ->
    holds_a_block_of_values statics vars arg ->
    exec_named statics hp rd vars (block_load kind mut field arg)
    = Some (r, hp', rd') ->
    hp' = hp
    ∧ rd' = rd
    ∧ ∃ v : value,
        eval_simple vars arg = Some v
        ∧ ∀ valuation : env,
            lookup x valuation = Some r ->
            type_satisfied statics valuation v shape.
