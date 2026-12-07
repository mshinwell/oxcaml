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


(* Simplifying the arithmetic of tagged immediates from argument types.

   This file is to be reviewed: the definition and the statements,
   against middle_end/flambda2/simplify/simplify_binary_primitive.ml
   (the functor [Binary_arith_like] at [Int_ops_for_binary_arith] of
   the tagged immediates). The statements that use the prover assume
   the argument types ([argument_type], FlambdaSimplifyPrimitivesSpec.v)
   and well-formed types for the provers ([well_formed_input],
   FlambdaProversSpec.v). [expr_refines_under tenv] is refinement at
   every state whose variables and static environment satisfy [tenv]
   strictly; the README.md of middle_end/flambda2/rocq/ explains
   refinement.

   Simplify asks [Provers.meet_equals_tagged_immediates] about each
   argument type. If both answer at most ten numbers, it computes the
   operation on every pair: with no result the term becomes [Invalid],
   with one the primitive becomes that constant, and with several its
   variable gets the type of the results. With one side known, it
   consults [op_lhs_unknown] or [op_rhs_unknown], which need not give a
   rewrite. If either type has no tagged immediate, the term becomes
   [Invalid].

   [possible_tagged_immediate] gives the numbers that an argument may
   be, and [let_int_arith_tagged_statement] states the rewrites over
   them. [int_arith_identities_statement] gives the operation at the
   table entries that return a constant, the other argument or
   [Invalid]. [let_int_arith_tagged_these_statement] and
   [let_int_arith_tagged_unknown_statement] give types under which the
   body may be refined while the primitive stays. The proofs, in
   FlambdaSimplifyArithProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaPrimitive
  FlambdaPrimitiveSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaProvers
  FlambdaProversSpec FlambdaSimplifyPrimitivesSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The numbers that an argument may be                                      *)
(* ======================================================================== *)

(* The width of the tagged immediates. *)
Definition tagged_width : Z := int_width Standard_tagged_immediate.

(* The numbers in range that an argument of type [ty] may be, by what
   [Provers.meet_equals_tagged_immediates] answers: those answered, any
   if it does not know, and none if the type has no tagged immediate.
   The arithmetic has no value on a number out of range. *)
Definition possible_tagged_immediate (tenv : Typing_env.t)
    (ty : flambda_type) (i : Z) : Prop :=
  in_range tagged_width i = true
  ∧ match Provers.meet_equals_tagged_immediates tenv ty with
    | Some (Meet_shortcut.Known_result imms) => i ∈ imms
    | Some Meet_shortcut.Invalid => False
    | Some Meet_shortcut.Need_meet | None => True
    end.

(* If the state satisfies [tenv] strictly, [arg] has the type [ty] and
   the types in [tenv] and [ty] are well formed, a value of [arg] that is
   a tagged immediate in range is one of the numbers of
   [possible_tagged_immediate tenv ty]. *)
Definition argument_possible_statement : Prop :=
  ∀ (tenv : Typing_env.t) (statics : static_env) (vars : env) (arg : simple)
    (ty : flambda_type) (i : Z),
    env_satisfies_strictly tenv statics vars ->
    argument_type tenv arg ty ->
    well_formed_input tenv ty ->
    eval_simple vars arg = Some (Value_const (Tagged_immediate i)) ->
    in_range tagged_width i = true ->
    possible_tagged_immediate tenv ty i.

(* ======================================================================== *)
(* The four conclusions                                                     *)
(* ======================================================================== *)

(* Consider every pair of possible arguments. Under [tenv], the primitive
   may be replaced by a constant, the first argument or the second if
   every defined result equals that replacement's value. If no pair gives
   a result, the [Let] is equivalent to [Invalid]. *)
Definition let_int_arith_tagged_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (op : binary_int_arith_op) (arg1 arg2 : simple) (ty1 ty2 : flambda_type)
    (body : expr),
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    let results (holds : Z -> Z -> option Z -> Prop) : Prop :=
      ∀ i1 i2 : Z,
        possible_tagged_immediate tenv ty1 i1 ->
        possible_tagged_immediate tenv ty2 i2 ->
        holds i1 i2 (eval_int_arith tagged_width op i1 i2)
    in
    (∀ result : Z,
      results (fun _ _ r => ∀ r' : Z, r = Some r' -> r' = result) ->
      expr_refines_under tenv (Let x declared arith body)
        (Let x declared (Simple (Const (Tagged_immediate result))) body))
    ∧ (results (fun _ i2 r => ∀ r' : Z, r = Some r' -> r' = i2) ->
       expr_refines_under tenv (Let x declared arith body)
         (Let x declared (Simple arg2) body))
    ∧ (results (fun i1 _ r => ∀ r' : Z, r = Some r' -> r' = i1) ->
       expr_refines_under tenv (Let x declared arith body)
         (Let x declared (Simple arg1) body))
    ∧ (results (fun _ _ r => r = None) ->
       expr_equivalent_under tenv (Let x declared arith body) Invalid).

(* The lines of the tables of [Int_ops_for_binary_arith]
   ([symmetric_op_one_side_unknown], [op_lhs_unknown],
   [op_rhs_unknown]) that give [The_other_side], [Exactly] or
   [Invalid]: what the operation is there, on a number in range, at
   the width of every kind of integer. *)
Definition int_arith_identities_statement : Prop :=
  ∀ (kind : standard_int) (j : Z),
    let width := int_width kind in
    in_range width j = true ->
    (* [Add]: zero on either side. *)
    eval_int_arith width Add 0 j = Some j
    ∧ eval_int_arith width Add j 0 = Some j
    (* [Sub]: zero on the right. *)
    ∧ eval_int_arith width Sub j 0 = Some j
    (* [Mul]: zero and one on either side. *)
    ∧ eval_int_arith width Mul 0 j = Some 0
    ∧ eval_int_arith width Mul j 0 = Some 0
    ∧ eval_int_arith width Mul 1 j = Some j
    ∧ eval_int_arith width Mul j 1 = Some j
    (* [And]: minus one and zero on either side. *)
    ∧ eval_int_arith width And (-1) j = Some j
    ∧ eval_int_arith width And j (-1) = Some j
    ∧ eval_int_arith width And 0 j = Some 0
    ∧ eval_int_arith width And j 0 = Some 0
    (* [Or]: minus one and zero on either side. *)
    ∧ eval_int_arith width Or (-1) j = Some (-1)
    ∧ eval_int_arith width Or j (-1) = Some (-1)
    ∧ eval_int_arith width Or 0 j = Some j
    ∧ eval_int_arith width Or j 0 = Some j
    (* [Xor]: zero on either side. *)
    ∧ eval_int_arith width Xor 0 j = Some j
    ∧ eval_int_arith width Xor j 0 = Some j
    (* [Div] and [Mod]: zero and one on the right; for [Mod], minus one
       on the right where it is signed. *)
    ∧ (∀ s : signedness,
        eval_int_arith width (Div s) j 0 = None
        ∧ eval_int_arith width (Mod s) j 0 = None
        ∧ eval_int_arith width (Div s) j 1 = Some j
        ∧ eval_int_arith width (Mod s) j 1 = Some 0)
    ∧ eval_int_arith width (Mod Signed) j (-1) = Some 0.

(* ======================================================================== *)
(* Where the primitive stays                                                *)
(* ======================================================================== *)

(* The body of the [Let] of the primitive may be refined under [tenv]
   with [x] given the type of the tagged immediates of a list that holds
   every possible result. *)
Definition let_int_arith_tagged_these_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (op : binary_int_arith_op) (arg1 arg2 : simple) (ty1 ty2 : flambda_type)
    (results : list Z) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    argument_type tenv arg1 ty1 ->
    argument_type tenv arg2 ty2 ->
    well_formed_input tenv ty1 ->
    well_formed_input tenv ty2 ->
    (∀ i1 i2 r : Z,
      possible_tagged_immediate tenv ty1 i1 ->
      possible_tagged_immediate tenv ty2 i2 ->
      eval_int_arith tagged_width op i1 i2 = Some r ->
      r ∈ results) ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) (these_tagged_immediates results))
      body body' ->
    expr_refines_under tenv (Let x declared arith body)
      (Let x declared arith body').

(* The body may also be refined with [x] given the type of any tagged
   immediate. *)
Definition let_int_arith_tagged_unknown_statement : Prop :=
  ∀ (tenv : Typing_env.t) (x : variable) (declared : flambda_kind)
    (op : binary_int_arith_op) (arg1 arg2 : simple) (body body' : expr),
    typing_env_well_formed tenv = true ->
    Typing_env.mem None tenv (Name_var x) = false ->
    let arith :=
      Prim (Binary (Int_arith Standard_tagged_immediate op)) [arg1; arg2]
    in
    expr_refines_under
      (Typing_env.replace_equation
         (Typing_env.add_variable_definition tenv x Value Name_mode.normal)
         (Name_var x) any_tagged_immediate)
      body body' ->
    expr_refines_under tenv (Let x declared arith body)
      (Let x declared arith body').

(* ======================================================================== *)
(* Examples                                                                 *)
(* ======================================================================== *)

(* The variables are those of FlambdaTypingEnvExamplesSpec.v. *)

(* Under all environments, [let x = 3 in let y = x + 4 in apply_cont k y]
   may be replaced by the same term with [y] bound to 7 and 7 passed to
   [k]: once [x] is known to be 3, both provers answer one number. *)
Definition example_add_constants_statement : Prop :=
  ∀ k : continuation,
    expr_refines
      (Let example_x Value (Simple (Const (Tagged_immediate 3)))
         (Let example_y Value
            (Prim (Binary (Int_arith Standard_tagged_immediate Add))
               [Var example_x; Const (Tagged_immediate 4)])
            (Apply_cont (Apply_cont_expr k [Var example_y] None))))
      (Let example_x Value (Simple (Const (Tagged_immediate 3)))
         (Let example_y Value (Simple (Const (Tagged_immediate 7)))
            (Apply_cont
               (Apply_cont_expr k [Const (Tagged_immediate 7)] None)))).

(* Under the environment that defines [x] at the kind [Value] and knows
   nothing more of it, [let y = x + 0 in apply_cont k y] may be replaced
   by the same term with [y] bound to [x] and [x] passed to [k]. *)
Definition example_add_zero_statement : Prop :=
  ∀ k : continuation,
    expr_refines_under
      (Typing_env.add_definitions_of_params Typing_env.create
         [(example_x, Value)])
      (Let example_y Value
         (Prim (Binary (Int_arith Standard_tagged_immediate Add))
            [Var example_x; Const (Tagged_immediate 0)])
         (Apply_cont (Apply_cont_expr k [Var example_y] None)))
      (Let example_y Value (Simple (Var example_x))
         (Apply_cont (Apply_cont_expr k [Var example_x] None))).
