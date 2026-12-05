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



(* Where reification lifts an immutable block.

   [Reify.reify] (FlambdaReify.v) turns a type into a structure from
   which Simplify builds a term. Simplify passes it the type that the
   typing environment has for the variable that a [Let] binds
   ([try_to_reify], simplify/lifting/reification.ml). Where it answers
   [Lift] of an immutable block, the variable has the name mode
   [Normal] and lifting is allowed, Simplify uses a symbol for a
   static block with the fields answered: the symbol of a constant
   that is shared already, if there is one, and a new symbol if not.

   The first two statements give conditions under which [Reify.reify]
   answers [Lift] of an immutable block. They are sufficient
   conditions: they are for a block whose fields are aliases, where
   [Typing_env.get_canonical_simple_exn] answers a symbol or a
   constant for the simple of each field, asked at the least name mode
   [Normal] with no name mode given for the simple. For such fields
   [Reify.reify] does not consult its three arguments on variables:
   the environment in which a variable must be defined, the test for a
   variable defined at toplevel and the test for a projection from a
   symbol. The function lifts other blocks too, with a field that is
   a variable that those arguments allow.

   - [reify_lifts_immutable_block_statement]: the conditions on the
     lookup of the canonical simple of the type, on the expansion of
     the type ([expand_head], FlambdaExpandHead.v), on the row of
     blocks ([row_like_for_blocks_get_singleton],
     FlambdaTypeAccessSpec.v) and on the fields.
   - [reify_lifts_immutable_block_type_statement]: the first statement
     at the type that [immutable_block] (FlambdaTypeGrammar.v) makes
     from the types of the fields. The conditions on the shape, on the
     tag and on the fields stay.
   - [canonical_in_terms_lookup_of_non_symbol_statement]: for a simple
     [c] that is a variable or a constant, if
     [canonical_in_terms tenv c s] holds
     (FlambdaTypingEnvRefinementSpec.v), the lookup that the first two
     statements name answers [s] for [c].
   The proofs are in FlambdaReifyBlockProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeAccessSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaExpandHead FlambdaProvers
  FlambdaReify.
Import ListNotations.

(* ======================================================================== *)
(* A field that is an alias of a symbol or of a constant                    *)
(* ======================================================================== *)

(* This holds exactly of a symbol and of a constant. *)
Definition symbol_or_constant (s : simple) : Prop :=
  match s with
  | Symbol _ | Const _ => True
  | Var _ => False
  end.

(* For a pair of a type and a kind: the type has the kind and is an
   alias of a simple [c], and [Typing_env.get_canonical_simple_exn],
   asked for [c] in [tenv] at the least name mode [Normal] with no
   name mode given for [c], answers [s], a symbol or a constant. *)
Definition field_is_symbol_or_constant_alias (tenv : Typing_env.t)
    (field : flambda_type * flambda_kind) (s : simple) : Prop :=
  kind (fst field) = snd field
  ∧ (∃ c : simple,
       get_alias_opt (fst field) = Some c
       ∧ Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal)
           None c
         = Some (Some s))
  ∧ symbol_or_constant s.

(* ======================================================================== *)
(* Where reification lifts a block                                          *)
(* ======================================================================== *)

(* [Typing_env.get_alias_then_canonical_simple_exn], asked for [t] at
   the least name mode [Normal], answers. It answers no simple, as it
   does where [t] is not an alias, or it answers a variable.
   [expand_head] answers, for [t], an expanded type whose description
   is a head of values that does not allow null, a variant with a
   known type of immediates and a known row of blocks.
   [Provers.is_bottom], asked for the type of the immediates, answers
   [Some true]. [row_like_for_blocks_get_singleton] answers, for the
   row, the tag [tag], the scannable shape [shape], the exact size
   [size], the types [field_types] of the fields and an allocation
   mode. [size] is the length of [field_types], and the shape gives
   one kind for each type of [field_types]. The tag is scannable. The
   list [fields] is, in order, the symbols or constants that the
   lookups answer for the types of [field_types] at the kinds that the
   shape gives. Then [Reify.reify] answers [Lift] of the immutable
   block of [tag], of the uniqueness of the variant, of [shape] and of
   [fields], whatever its three arguments on variables are. *)
Definition reify_lifts_immutable_block_statement : Prop :=
  ∀ (allowed_if_free_vars_defined_in : Typing_env.t)
    (var_is_defined_at_toplevel var_is_symbol_projection : variable -> bool)
    (tenv : Typing_env.t) (t : flambda_type) (e : Expanded_type.t)
    (is_int get_tag : option variable) (immediates : flambda_type)
    (blocks : row_like_for_blocks) (extensions : variant_extensions)
    (is_unique : bool) (tag : Z) (shape : scannable_block_shape)
    (size : nat) (field_types : list flambda_type)
    (alloc_mode : Alloc_mode.t) (fields : list simple),
    (Typing_env.get_alias_then_canonical_simple_exn tenv
       (Some Name_mode.normal) None t
     = Some None
     ∨ ∃ x : variable,
         Typing_env.get_alias_then_canonical_simple_exn tenv
           (Some Name_mode.normal) None t
         = Some (Some (Var x))) ->
    expand_head tenv t = Some e ->
    Expanded_type.descr e
    = Ok
        (Expanded_type.Head_value
           (Head_of_kind_value
              (Ok
                 (Variant is_int (Or_unknown.Known immediates) get_tag
                    (Or_unknown.Known blocks) extensions is_unique))
              Not_null)) ->
    Provers.is_bottom tenv immediates = Some true ->
    row_like_for_blocks_get_singleton blocks
    = Some (tag, Scannable shape, size, field_types, alloc_mode) ->
    size = length field_types ->
    length (field_kinds (Scannable shape) (length field_types))
    = length field_types ->
    Provers.tag_is_scannable tag = true ->
    Forall2 (field_is_symbol_or_constant_alias tenv)
      (combine field_types
         (field_kinds (Scannable shape) (length field_types)))
      fields ->
    Reify.reify allowed_if_free_vars_defined_in var_is_defined_at_toplevel
      var_is_symbol_projection tenv t
    = Some
        (Reification_result.Lift
           (To_lift.Immutable_block tag is_unique shape fields)).

(* ======================================================================== *)
(* At the type of an immutable block                                        *)
(* ======================================================================== *)

(* The statement above at the type
   [immutable_block is_unique tag (Scannable shape) alloc_mode
   field_types]. That type is not an alias; it expands to a variant
   that does not allow null, whose type of immediates expands to the
   bottom type and whose row has the one tag and the exact size of the
   length of [field_types]. Three conditions stay: the shape gives one
   kind for each type of [field_types]; the tag is scannable; and the
   list [fields] is, in order, the symbols or constants that the
   lookups in [tenv] answer for the types of [field_types] at the
   kinds that the shape gives. Then [Reify.reify] answers [Lift] of
   the immutable block of [tag], of [is_unique], of [shape] and of
   [fields], whatever its three arguments on variables are. *)
Definition reify_lifts_immutable_block_type_statement : Prop :=
  ∀ (allowed_if_free_vars_defined_in : Typing_env.t)
    (var_is_defined_at_toplevel var_is_symbol_projection : variable -> bool)
    (tenv : Typing_env.t) (is_unique : bool) (tag : Z)
    (shape : scannable_block_shape) (alloc_mode : Alloc_mode.t)
    (field_types : list flambda_type) (fields : list simple),
    length (field_kinds (Scannable shape) (length field_types))
    = length field_types ->
    Provers.tag_is_scannable tag = true ->
    Forall2 (field_is_symbol_or_constant_alias tenv)
      (combine field_types
         (field_kinds (Scannable shape) (length field_types)))
      fields ->
    Reify.reify allowed_if_free_vars_defined_in var_is_defined_at_toplevel
      var_is_symbol_projection tenv
      (immutable_block is_unique tag (Scannable shape) alloc_mode field_types)
    = Some
        (Reification_result.Lift
           (To_lift.Immutable_block tag is_unique shape fields)).

(* ======================================================================== *)
(* The canonical element in terms                                           *)
(* ======================================================================== *)

(* For a simple [c] that is a variable or a constant: if
   [canonical_in_terms tenv c s] holds, then
   [Typing_env.get_canonical_simple_exn], asked for [c] at the least
   name mode [Normal] with no name mode given for [c], answers [s].
   The statement is one implication. It does not say that
   [canonical_in_terms] holds of some [s], or that [s] is a symbol or
   a constant. Of the two parts of [canonical_in_terms] the
   implication needs the one on [Typing_env.type_simple_in_term_exn]
   only.

   A symbol is left out. Both lookups ask for the least name mode
   [Normal]; they differ in the name mode that they take the symbol
   itself to have. [canonical_in_terms] goes through
   [Typing_env.type_simple_in_term_exn], which takes the name mode of
   the binding of the symbol in the environment as it is in the
   current scope, or [Normal] for a defined symbol that has no
   binding. [Typing_env.get_canonical_simple_exn], with no name mode
   given for the simple, takes [Normal] for every symbol. Where the
   first is not [Normal] the two lookups can answer two simples. *)
Definition canonical_in_terms_lookup_of_non_symbol_statement : Prop :=
  ∀ (tenv : Typing_env.t) (c s : simple),
    (∀ sym : symbol, c <> Symbol sym) ->
    canonical_in_terms tenv c s ->
    Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal) None c
    = Some (Some s).
