(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The header above is that of
   middle_end/flambda2/simplify/simplify_binary_primitive.ml,
   the file of the compiler that this file transcribes. *)



(* This pass rewrites integer operations and physical comparisons in [Let]s.
   It applies Simplify's identities, as a normalisation that refines.

   This file is to be reviewed: [apply_identities] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/ as one of the normalisations of
   the term before Simplify (FlambdaValidateSpec.v), and the statement.

   Where Simplify knows one integer of an arithmetic operation or a
   shift, it may apply an identity of the operation
   (middle_end/flambda2/simplify/simplify_binary_primitive.ml:
   [Int_ops_for_binary_arith] and [Int_ops_for_binary_shift]). With [x]
   for the other argument, the result is [x], a constant, [0 - x] or the
   complement of [x].

   The integer rules use no types: they apply where one argument is a
   constant in range, of the kind of the operation or, for the amount of
   a shift, a naked immediate, and the other is not a constant. An
   operation such as [x + 2], with no identity, is left as it is. The
   pass replaces the defining expression of a [Let]
   ([identity_named]). As in FlambdaBlockLoadSpec.v, it goes into the
   handlers of non-recursive continuations, but not into those of
   recursive ones or into the bodies of code.

   The result refines the term ([apply_identities_refines_statement]),
   and the pass commutes with renaming. The README.md of
   middle_end/flambda2/rocq/ explains these terms. The proofs are in
   FlambdaIdentitiesProofs.v, which needs no review.

   For [Phys_equal], Simplify uses the prover [prove_physical_equality]
   (middle_end/flambda2/types/provers.ml) in [simplify_phys_equal] of
   simplify_binary_primitive.ml. The prover also compares symbols, and
   the pass does not. One of its proofs needs nothing but the term, two
   arguments that are the same variable: the pass replaces [Phys_eq] of
   them by 1 and [Phys_neq] by 0.

   That one is here, in code of this file's own: no line of those two
   functions is written again. Five functions below are written again
   in Rocq, on integers, after functions of that file, case by case in
   its order and with its names: [symmetric_op_one_side_unknown],
   [op_lhs_unknown] and [op_rhs_unknown] after the three of its
   [Int_ops_for_binary_arith], and [shift_lhs_unknown] and
   [shift_rhs_unknown] after the [op_lhs_unknown] and the
   [op_rhs_unknown] of its [Int_ops_for_binary_shift]. The type
   [outcome] has five of the seven constructors of its
   [binary_arith_outcome_for_one_side_only], with their names, and
   [is_signed] is its test of a signedness, made a function. The notice
   at the head of this file is that file's, as it has it. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKindModel FlambdaModel
  FlambdaValueSpec FlambdaPrimitiveModel FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
Import ListNotations.
Open Scope Z_scope.

(* ======================================================================== *)
(* The identities                                                           *)
(* ======================================================================== *)

(* What an operation with one argument known comes to:
   [Simplify_binary_primitive.binary_arith_outcome_for_one_side_only],
   without [Invalid] and without the negation of floats. *)
Inductive outcome : Type :=
  | Exactly (i : Z)
  | The_other_side
  | Negation_of_the_other_side
  | Bitwise_not_of_the_other_side
  | Cannot_simplify.

(* [symmetric_op_one_side_unknown]: the operations that give the same
   whichever side the known integer is on. *)
Definition symmetric_op_one_side_unknown (op : binary_int_arith_op)
    (this_side : Z) : outcome :=
  match op with
  | Add => if this_side =? 0 then The_other_side else Cannot_simplify
  | Mul =>
    if this_side =? 0 then Exactly 0
    else if this_side =? 1 then The_other_side
    else if this_side =? -1 then Negation_of_the_other_side
    else Cannot_simplify
  | And =>
    if this_side =? -1 then The_other_side
    else if this_side =? 0 then Exactly 0
    else Cannot_simplify
  | Or =>
    if this_side =? -1 then Exactly (-1)
    else if this_side =? 0 then The_other_side
    else Cannot_simplify
  | Xor =>
    if this_side =? 0 then The_other_side
    else if this_side =? -1 then Bitwise_not_of_the_other_side
    else Cannot_simplify
  | Sub | Div _ | Mod _ => Cannot_simplify
  end.

Definition is_signed (s : signedness) : bool :=
  match s with
  | Signed => true
  | Unsigned => false
  end.

(* [op_lhs_unknown]: the right argument is known. A division or a
   remainder by 0 is kept as it is, where Simplify makes it [Invalid]. *)
Definition op_lhs_unknown (op : binary_int_arith_op) (rhs : Z) : outcome :=
  match op with
  | Add | Mul | And | Or | Xor => symmetric_op_one_side_unknown op rhs
  | Sub => if rhs =? 0 then The_other_side else Cannot_simplify
  | Div s =>
    if rhs =? 1 then The_other_side
    else if (rhs =? -1) && is_signed s then Negation_of_the_other_side
    else Cannot_simplify
  | Mod s =>
    if rhs =? 1 then Exactly 0
    else if (rhs =? -1) && is_signed s then Exactly 0
    else Cannot_simplify
  end.

(* [op_rhs_unknown]: the left argument is known. *)
Definition op_rhs_unknown (op : binary_int_arith_op) (lhs : Z) : outcome :=
  match op with
  | Add | Mul | And | Or | Xor => symmetric_op_one_side_unknown op lhs
  | Sub => if lhs =? 0 then Negation_of_the_other_side else Cannot_simplify
  | Div _ | Mod _ => Cannot_simplify
  end.

(* The same for the shifts: the amount is known, or the integer that is
   shifted. *)
Definition shift_lhs_unknown (op : int_shift_op) (rhs : Z) : outcome :=
  if rhs =? 0 then The_other_side else Cannot_simplify.

Definition shift_rhs_unknown (op : int_shift_op) (lhs : Z) : outcome :=
  match op with
  | Lsl | Lsr => if lhs =? 0 then Exactly 0 else Cannot_simplify
  | Asr =>
    if lhs =? 0 then Exactly 0
    else if lhs =? -1 then Exactly (-1)
    else Cannot_simplify
  end.

(* ======================================================================== *)
(* Applying one                                                             *)
(* ======================================================================== *)

(* The integer that an argument is, where it is a constant of the kind,
   in range. *)
Definition int_of_simple (kind : standard_int) (s : simple) : option Z :=
  match s with
  | Const c => int_of_value kind (Value_const c)
  | Var _ | Symbol _ => None
  end.

Definition is_const (s : simple) : bool :=
  match s with
  | Const _ => true
  | Var _ | Symbol _ => false
  end.

(* What an outcome makes of the operation at a kind, where [other] is the
   argument that is not known. *)
Definition named_of_outcome (kind : standard_int) (o : outcome)
    (other : simple) : option named :=
  match o with
  | Exactly i => Some (Simple (Const (const_of_int kind i)))
  | The_other_side => Some (Simple other)
  | Negation_of_the_other_side =>
    Some
      (Prim (Binary (Int_arith kind Sub))
         [Const (const_of_int kind 0); other])
  | Bitwise_not_of_the_other_side =>
    Some (Prim (Unary (Unary_int_arith kind Not)) [other])
  | Cannot_simplify => None
  end.

(* The constant that replaces [Phys_equal] of a variable and itself: a
   naked immediate, 1 for [Phys_eq] and 0 for [Phys_neq]. *)
Definition same_value_const (op : equality_comparison) : const :=
  Naked_immediate
    match op with
    | Phys_eq => 1
    | Phys_neq => 0
    end.

(* What replaces a binary primitive, if anything: an identity of an
   arithmetic operation or a shift with one constant argument and one that
   is not a constant, or the constant for [Phys_equal] of a variable and
   itself. *)
Definition identity_of_binary (p : binary_primitive) (arg1 arg2 : simple)
    : option named :=
  match p with
  | Int_arith kind op =>
    match int_of_simple kind arg1, int_of_simple kind arg2 with
    | Some lhs, None =>
      if is_const arg2 then None
      else named_of_outcome kind (op_rhs_unknown op lhs) arg2
    | None, Some rhs =>
      if is_const arg1 then None
      else named_of_outcome kind (op_lhs_unknown op rhs) arg1
    | _, _ => None
    end
  | Int_shift kind op =>
    match
      int_of_simple kind arg1, int_of_simple Standard_naked_immediate arg2
    with
    | Some lhs, None =>
      if is_const arg2 then None
      else named_of_outcome kind (shift_rhs_unknown op lhs) arg2
    | None, Some rhs =>
      if is_const arg1 then None
      else named_of_outcome kind (shift_lhs_unknown op rhs) arg1
    | _, _ => None
    end
  | Phys_equal op =>
    match arg1, arg2 with
    | Var x, Var y =>
      if Pos.eqb x y then Some (Simple (Const (same_value_const op)))
      else None
    | _, _ => None
    end
  | Array_load _ _ _ | String_or_bigstring_load _ | Int_comp _ _ => None
  end.

(* The binary primitive and its two arguments, where a primitive is binary
   and is applied to two arguments. *)
Definition binary_applied (p : prim) (args : list simple)
    : option (binary_primitive * simple * simple) :=
  match p, args with
  | Binary p, [arg1; arg2] => Some (p, arg1, arg2)
  | _, _ => None
  end.

Definition identity_named (d : named) : named :=
  match d with
  | Prim p args =>
    match binary_applied p args with
    | Some (p, arg1, arg2) =>
      match identity_of_binary p arg1 arg2 with
      | Some d' => d'
      | None => d
      end
    | None => d
    end
  | _ => d
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

Fixpoint apply_identities (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (identity_named d) (apply_identities body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (apply_identities body)
  | Let_static bindings body => Let_static bindings (apply_identities body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (apply_identities_in_handler h)
      (apply_identities body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (apply_identities body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with apply_identities_in_handler (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (apply_identities handler)
  end.

(* CR-someday mshinwell: [apply_identities] can replace a multiplication
   by zero with zero where the other argument is not an integer of the
   kind, so that the multiplication has no value. *)
Definition apply_identities_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (apply_identities e).

(* What the pass makes of one defining expression commutes with renaming,
   and so does the pass. *)
Definition identity_named_equivariant_statement : Prop :=
  ∀ (r : renaming) (d : named),
    identity_named (rename_named r d) = rename_named r (identity_named d).

Definition apply_identities_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    apply_identities (rename_expr r e) = rename_expr r (apply_identities e).
