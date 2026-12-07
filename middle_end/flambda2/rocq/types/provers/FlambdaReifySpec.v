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



(* What the answers of reification say of a value.

   This file is to be reviewed: what an answer is said to say of a
   value ([reification_holds]) and the statement. Reification is
   FlambdaReify.v, to be checked against
   middle_end/flambda2/types/reify.ml; the provers that it calls are
   FlambdaProvers.v, with their statements in FlambdaProversSpec.v. The
   README.md of middle_end/flambda2/rocq/ explains the terms valuation
   and satisfies.

   The compiler uses an answer in [Reification.try_to_reify]
   (simplify/lifting/reification.ml), which simplify/simplify_named.ml
   calls on the result of a primitive that sets the flag [try_reify] of
   [Simplify_primitive_result], with the type that the environment has
   for the bound variable. [Simple s] replaces the term by [s], unless
   [s] is the bound variable. [Lift] replaces the term by a symbol bound
   to a static constant made of the answer, a new symbol or one already
   bound to an equal constant, if the variable is bound at the normal
   name mode and lifting is allowed. [Invalid] makes the term invalid,
   and [Cannot_reify] leaves it as it is.

   [reify_sound_statement] assumes a valuation that satisfies the typing
   environment strictly, and that the types of the environment and the
   type reified are well formed ([well_formed_input]). For [Simple s],
   every value of the type is then the value of [s]. For [Lift], every
   value of the type is, or is a symbol bound to, the block or the boxed
   number described by the answer; the fields of the block are the
   values of the [Simple]s answered, in order. For [Invalid], the type
   has no value. The file also states the kind of the contents of a
   boxed number, and gives examples.

   The proofs are in FlambdaReifyProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaExpandHead FlambdaProvers
  FlambdaProversSpec FlambdaReify.
Import ListNotations.

(* What an answer of reification says of a value. *)
(* CR mshinwell: nothing here says that lifting is right. The answer
   [Lift] says what the value is, not that a static constant made of
   it may take its place: the model tells a block from a symbol bound
   to an equal block, and it has no allocation modes, which are what
   [Reify.var_allowed] guards. It would be wrong to read the
   statement as the soundness of what [Reification.try_to_reify] does
   with [Lift]. Decision D6. *)
Definition reification_holds (statics : static_env) (valuation : env)
    (result : Reification_result.t) (v : value) : Prop :=
  match result with
  (* CR-someday mshinwell: [Simple s] gives the value of [s], not that the
     typing environment has [s] at the normal name mode, which a term that
     uses [s] needs. [reify_simple_in_terms] (SimplifyReifyContractsSpec.v)
     assumes it of the compiler's reification. *)
  | Reification_result.Simple s => eval_simple valuation s = Some v
  (* CR-someday mshinwell: [Immutable_block] gives the values of the fields,
     not that a variable among them is in scope where the static block is
     bound. *)
  | Reification_result.Lift (To_lift.Immutable_block tag _ shape fields) =>
    ∃ field_values : list value,
      block_of statics v = Some (tag, field_values)
      ∧ block_has_shape (Scannable shape) tag field_values
      ∧ eval_simples valuation fields = Some field_values
  | Reification_result.Lift (To_lift.Boxed_number k n) =>
    boxed_number_of statics v
    = Some (const_of_naked_number (Reify.unboxed_number_kind k) n)
  (* CR-someday mshinwell: Nothing is said of a value whose type
     reifies to [Cannot_reify]. *)
  | Reification_result.Cannot_reify => True
  | Reification_result.Invalid => False
  end.

(* What [Reify.reify] answers holds of every value of the type
   ([reification_holds]), whatever the conditions under which a variable
   may be a field of what is lifted. *)
Definition reify_sound_statement : Prop :=
  ∀ (allowed_if_free_vars_defined_in : Typing_env.t)
    (var_is_defined_at_toplevel var_is_symbol_projection : variable -> bool)
    (statics : static_env) (valuation : env) (tenv : Typing_env.t)
    (t : flambda_type) (result : Reification_result.t) (v : value),
    (* CR-someday mshinwell: This premise leaves out calls at which a name
       that holds poison does not have the type that the environment gives
       it, as can happen after the unboxing of variants. Reification trusts
       what the environment says of a name, as the provers do (discrepancy
       T6-1; see the CR at [prover_sound] in FlambdaProversSpec.v). *)
    typing_env_satisfied_strictly statics valuation tenv ->
    well_formed_input tenv t ->
    type_satisfied statics valuation v t ->
    Reify.reify allowed_if_free_vars_defined_in var_is_defined_at_toplevel
      var_is_symbol_projection tenv t
    = Some result ->
    reification_holds statics valuation result v.

(* The kind of naked numbers of a boxed number is its unboxed kind. *)
Definition unboxed_number_kind_statement : Prop :=
  ∀ k : boxable_number,
    Naked_number (Reify.unboxed_number_kind k) = unboxed_kind k.

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* Reification in the empty environment. The examples use types without
   variables, made with the creation functions of FlambdaTypeGrammar.v, so
   the conditions for lifting a variable do not matter. *)
Definition reify_in_empty_env (t : flambda_type)
    : option Reification_result.t :=
  Reify.reify Typing_env.create (fun _ => false) (fun _ => false)
    Typing_env.create t.

(* The answers for two tagged immediates, a block of constants, a boxed
   float, a block with a field not known as a [Simple], a block of which
   nothing is known, and the type with no value. *)
Definition example_reify_statement : Prop :=
  reify_in_empty_env (this_tagged_immediate 3%Z)
  = Some (Reification_result.Simple (Const (Tagged_immediate 3%Z)))
  ∧ reify_in_empty_env
      (tag_immediate
         (Type_naked_immediate
            (Ok
               (No_alias
                  (Head_of_kind_naked_immediate (Or_unknown.Known [3%Z])
                     [])))))
    = Some (Reification_result.Simple (Const (Tagged_immediate 3%Z)))
  ∧ reify_in_empty_env
      (immutable_block false 0%Z (Scannable Value_only) Alloc_mode.Heap
         [this_tagged_immediate 1%Z; this_tagged_immediate 2%Z])
    = Some
        (Reification_result.Lift
           (To_lift.Immutable_block 0%Z false Value_only
              [Const (Tagged_immediate 1%Z); Const (Tagged_immediate 2%Z)]))
  ∧ reify_in_empty_env
      (box_number Boxable_naked_float
         (Type_naked_number Kind_naked_float (Ok (No_alias [5%Z])))
         Alloc_mode.Heap)
    = Some
        (Reification_result.Lift
           (To_lift.Boxed_number Boxable_naked_float 5%Z))
  ∧ reify_in_empty_env
      (immutable_block false 0%Z (Scannable Value_only) Alloc_mode.Heap
         [this_tagged_immediate 1%Z; any_block])
    = Some Reification_result.Cannot_reify
  ∧ reify_in_empty_env any_block = Some Reification_result.Cannot_reify
  ∧ reify_in_empty_env (bottom Value) = Some Reification_result.Invalid.
