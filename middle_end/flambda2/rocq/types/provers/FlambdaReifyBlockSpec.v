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



(* Conditions under which [Reify.reify] lifts an immutable block.

   [Reify.reify] (FlambdaReify.v) turns the type that the typing environment
   has for the variable that a [Let] binds into a structure from which
   Simplify builds a term ([try_to_reify], simplify/lifting/reification.ml).
   Where it answers [Lift] of an immutable block, the variable has the name
   mode [Normal] and lifting is allowed, Simplify uses a symbol for a static
   block with the fields answered: the symbol of a shared constant if there
   is one, and a new symbol if not.

   - [reify_lifts_immutable_block_statement]: [Reify.reify] lifts a block
     whose fields have symbols or constants as canonical simples, under
     conditions on the lookup of the canonical element of the type, on its
     expansion ([expand_head], FlambdaExpandHead.v) and on its row of blocks
     ([row_like_for_blocks_get_singleton], FlambdaTypeAccessSpec.v).
   - [reify_lifts_immutable_block_type_statement]: the same at the type that
     [immutable_block] (FlambdaTypeGrammar.v) makes from the field types.
   - [canonical_in_terms_lookup_of_non_symbol_statement]: for a simple [c]
     that is not a symbol, if [canonical_in_terms tenv c s] holds
     (FlambdaTypingEnvRefinementSpec.v), the lookup of the canonical element
     that the first two statements use answers [s] for [c].

   The proofs are in FlambdaReifyBlockProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec.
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

(* The type has the kind and is an alias of a simple [c], and
   [Typing_env.get_canonical_simple_exn], asked for [c] in [tenv] at the
   least name mode [Normal], answers [s], a symbol or a constant. *)
Definition field_is_symbol_or_constant_alias (tenv : Typing_env.t)
    (field : flambda_type * flambda_kind) (s : simple) : Prop :=
  kind (fst field) = snd field
  ∧ (∃ c : simple,
       get_alias_opt (fst field) = Some c
       ∧ Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal)
           None c
         = Some (Some s))
  (* CR-someday mshinwell: Both lifting statements leave out fields whose
     canonical simple is a variable that [Reify.var_allowed] accepts. *)
  ∧ symbol_or_constant s.

(* ======================================================================== *)
(* Where reification lifts a block                                          *)
(* ======================================================================== *)

(* When the checks below succeed, [Reify.reify] lifts the immutable block
   with the canonical symbols or constants of its fields, whatever its three
   arguments on variables are. *)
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

(* [reify_lifts_immutable_block_statement] at the type that
   [immutable_block] makes. That type meets the conditions on the alias, the
   expansion and the row; the conditions on the shape, the tag and the fields
   stay. *)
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

(* For a simple [c] that is not a symbol, if [canonical_in_terms tenv c s]
   holds, [Typing_env.get_canonical_simple_exn] asked for [c] at the least
   name mode [Normal], with no mode given for [c], answers [s]. *)
Definition canonical_in_terms_lookup_of_non_symbol_statement : Prop :=
  ∀ (tenv : Typing_env.t) (c s : simple),
    (* CR-someday mshinwell: Symbols are excluded. For a defined symbol,
       [canonical_in_terms] uses the mode of its binding in the current
       scope, or [Normal] if it has no binding. The lookup below uses
       [Normal] for every symbol, so the two answers can differ. *)
    (∀ sym : symbol, c <> Symbol sym) ->
    canonical_in_terms tenv c s ->
    Typing_env.get_canonical_simple_exn tenv (Some Name_mode.normal) None c
    = Some (Some s).
