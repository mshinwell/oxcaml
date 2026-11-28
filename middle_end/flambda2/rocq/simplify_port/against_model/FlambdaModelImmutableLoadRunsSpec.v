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

(* THE LOAD OF AN IMMUTABLE FIELD OF A BLOCK OF VALUES, ON RUNS OF THE
   MODEL: three definitions and three statements about the model's
   machine and its types, each proved
   (FlambdaModelImmutableLoadRunsProofs.v). They are of what the
   model's prover of a field and the model's type of the blocks that
   have a field say of a load. NO STATEMENT OF THIS FILE IS OF A RUN
   OF SIMPLIFY, none is a claim about the compiler, and no theorem
   about Simplify takes them yet.

   THE DEFINITIONS.
   - [access_tag]: the tag of an access kind, as the creators of
     types take it.
   - [load_shape kind field x]: THE SHAPE OF THE LOAD, the model's
     type of the blocks of values that have the field, of the tag of
     the access kind where it is known, of which the variable [x]
     holds that field
     (FlambdaTypeGrammar.immutable_block_with_size_at_least). It is
     an option: the creator has no answer for a tag that a block of
     values cannot have.
   - [holds_a_block_of_values statics vars arg]: OF ONE STATE. The
     value that the argument has in the state is no location; and
     where it is a block, the block has the shape of a block of
     values. It is a premise of the third statement.

   THE STATEMENTS.
   - [load_shape_no_names_statement]: the shape names nothing in a
     relation, at any depth. So no name of it is under a [Get_tag]
     relation.
   - [load_known_statement]: where the model's prover
     [Provers.meet_block_field_simple] answers a simple of the type
     of the argument, the load runs as the simple, the simple may
     occur in terms, and every value of the load has the alias type
     of the simple. No premise on the block: where the prover
     answers, no value of the type is a location.
   - [load_has_shape_statement]: OF ONE STATE, WITH NO ENVIRONMENT.
     A load that has run from a state in which the argument holds a
     block of values that is no location leaves the heap and the
     record as they came; and the value of the argument has the type
     of the shape under every valuation in which the variable holds
     the value loaded.
   THE MARK OF THE LOAD IS IN NO PREMISE: the model's load on a
   value that is no location does not look at it.

   NOT SAID: that a load has a value; anything of a load from a
   location (the premise shuts it out: the model's load marked
   [Immutable] or [Immutable_unique] has a value on a location whose
   cell was made [Immutable_unique], and the type of the shape does
   not hold of a location); anything of a block whose fields are not
   all of the kind of the values (the model's load tests the kind of
   the one field that it loads). NOT SAID EITHER: of which
   environments every state holds a block of values in the argument.
   The unknown type of the kind of the values holds of a location
   and of a block of any shape: THAT TYPE ALONE shuts neither out.
   An environment may say more of the argument than its type (an
   alias of it fixes its value).

   No REACH line: three statements about the model, and no statement
   and no claim about Simplify; nothing is proved or assumed here
   about a run of Simplify.

   This file follows no file of the compiler: it names the model
   only. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaPrimitiveModel FlambdaHeapSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyProjectionsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  FlambdaModelBlockLoadRunsSpec FlambdaModelTagsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The shape of a load, and the block that is loaded from                *)
(* ======================================================================== *)

(* The tag of an access kind, as the creators of types take it. *)
Definition access_tag (kind : block_access_kind) : Or_unknown.t Z :=
  match kind with
  | Block_access_values (Some tag) _ _ => Or_unknown.Known tag
  | Block_access_values None _ _ => Or_unknown.Unknown
  end.

(* THE SHAPE OF THE LOAD: the type of the blocks of values of the tag
   of the access kind, where it is known, that have the field, of
   which the variable holds that field
   (FlambdaTypeGrammar.immutable_block_with_size_at_least). [None]
   where that creator has no answer (a tag that a block of values
   cannot have). *)
Definition load_shape (kind : block_access_kind) (field : Z) (x : variable)
    : option flambda_type :=
  immutable_block_with_size_at_least (access_tag kind) (S (Z.to_nat field))
    (Scannable Value_only) x.

(* THE SHAPE OF A LOAD NAMES NOTHING IN A RELATION: no naked immediate
   in it is the result of a relation, at any depth
   (FlambdaModelTagsSpec.names_in, whatever names of a list of
   relations are taken). So no name of it is under a [Get_tag]
   relation ([tag_names]). *)
Definition load_shape_no_names_statement : Prop :=
  ∀ (of_relations : list (Relation.t * name) -> list name)
    (kind : block_access_kind) (field : Z) (x : variable)
    (shape : flambda_type),
    load_shape kind field x = Some shape ->
    names_in of_relations shape = [].

(* THE BLOCK THAT IS LOADED FROM IS A VALUE, AND A BLOCK OF VALUES, IN
   ONE STATE: the value that the argument has there is no location,
   and where it is a block (itself, or behind a symbol:
   FlambdaValueSpec.block_of) the block has the shape of a block of
   values (FlambdaTypeMeaningSpec.block_has_shape: its tag is below
   [no_scan_tag] and every field of it is of the kind of the values).
   It is asked of the state given and of no other. WHY IT IS A
   PREMISE: the model's load tests the kind of the field that it
   loads only, and a load marked [Immutable] or [Immutable_unique]
   has a value on a location whose cell was made [Immutable_unique]
   (FlambdaHeapSpec.load_allowed); the type of the shape holds of
   neither. *)
Definition holds_a_block_of_values (statics : static_env) (vars : env)
    (arg : simple) : Prop :=
  ∀ v : value,
    eval_simple vars arg = Some v ->
    (∀ l : location, v <> Value_location l)
    ∧ ∀ (tag : Z) (fields : list value),
        block_of statics v = Some (tag, fields) ->
        block_has_shape (Scannable Value_only) tag fields.

(* ======================================================================== *)
(* 2. Where the prover answers a [Simple]                                   *)
(* ======================================================================== *)

(* Where the model's prover [Provers.meet_block_field_simple] answers
   a [Simple] of the type of the argument: the load runs as that
   [Simple] ([runs_as]: it has its value, and leaves the heap and the
   record as they came); the [Simple] may occur in terms; and every
   value of the load has the alias type of the [Simple], at the kind
   of the values. NO PREMISE ON THE BLOCK: where the prover answers,
   no value of the type is a location. *)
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
(* 3. Where the load stays                                                  *)
(* ======================================================================== *)

(* A load that has run, from a state in which the argument holds a
   block of values that is a value: the heap and the record are as
   they came, and the value of the argument has the type of the
   shape, under every valuation in which the variable holds the value
   of the load. OF ONE STATE: no typing environment is in the
   statement. *)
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
