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


(* This file models the unit [let f x = x + 1] before and after Simplify.

   The two terms are written by hand, by the rules of [convert_unit]
   (tests/tools/flsemantics.ml): [plus_one_given] from the unit that the
   compiler gives Simplify in tests/semantics/guard/after_same_text.fl,
   [plus_one_returned] from the unit that it prints after Simplify. Unlike the
   conversion, and as the compiler prints, each piece of code says that it does
   not use [my_closure], and the new code says that it is a newer version of the
   code received. The new code has a code id of its own and the code id of the
   code received is declared deleted; [convert_both] instead gives the new code
   the old code id and leaves out the declaration, so the terms that the tool
   checks are not these. The terms leave out what the conversion drops, such as
   debug information and the [Let] of the next depth that begins the code
   received. Variables and continuations have their printed stamps; the numbers
   of symbols, code ids and function slots are a choice, the same in both terms.

   The file states that each term, run on its own, exits after a given number
   of steps, and that each is well formed. The check
   [validate_unit_related_renamed] accepts the pair at a renaming that
   exchanges the two code ids, and refuses it at the identity renaming. The
   term returned refines the term received as observers see them, and so does
   every term that is it up to a renaming of symbols and code ids and up to
   bound names. The README.md of middle_end/flambda2/rocq/ explains the terms
   run on its own, world of an exit and observer. The proofs are in
   FlambdaExamplePlusOneProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaUnusedStaticsSpec FlambdaLiftSpec FlambdaImportsSpec
  FlambdaExitWorldSpec FlambdaObserversSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesVariantSpec FlambdaWellFormedSpec
  FlambdaValidateRelatedSpec FlambdaValidateRelatedRenamedSpec.
Import ListNotations.
Open Scope positive_scope.

(* ======================================================================== *)
(* The code                                                                 *)
(* ======================================================================== *)

(* The subkind of the parameter and of the result of the code: not null, a
   tagged immediate. *)
Definition plus_one_subkind : param_subkind :=
  (false, Subkind_tagged_immediate).

(* The metadata of the code of f, received and new. [older] is the code id of
   the code that it is a newer version of, if there is one. *)
Definition plus_one_metadata (older : option code_id) : code_metadata :=
  {| cm_params_arity := [Singleton Value];
     cm_params_subkinds := [plus_one_subkind];
     cm_result_arity := [Singleton Value];
     cm_result_subkinds := [plus_one_subkind];
     cm_is_tupled := false;
     cm_is_stub := false;
     cm_newer_version_of := older;
     cm_is_my_closure_used := false |}.

(* The sum of the variable [x] and the tagged immediate 1. *)
Definition plus_one_sum (x : variable) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Add))
    [Var x; Const (Tagged_immediate 1)].

(* The code received: the parameter x is 6, [my_closure] 3, and the return
   and exception continuations 4 and 5. Its body binds the variable 8 to the
   sum and returns it. *)
Definition plus_one_code_given : code :=
  Code [6] 3 4 5 (plus_one_metadata None)
    (Let 8 Value (plus_one_sum 6)
       (Apply_cont (Apply_cont_expr 4 [Var 8] None))).

(* The new code: the parameter x is 14, [my_closure] 15, and the return and
   exception continuations 10 and 11. It is a newer version of the code id 1,
   and returns the sum in the variable 19. *)
Definition plus_one_code_returned : code :=
  Code [14] 15 10 11 (plus_one_metadata (Some 1))
    (Let 19 Value (plus_one_sum 14)
       (Apply_cont (Apply_cont_expr 10 [Var 19] None))).

(* ======================================================================== *)
(* The two units                                                            *)
(* ======================================================================== *)

(* The term received binds the symbol 2 to an empty block and passes a block
   of the closure of f to the continuation 1, whose handler binds the module
   symbol 1 to a block of the field 0 of that block and returns the symbol. *)
Definition plus_one_given : expr :=
  Let_static [Bind_symbol 2 (Static_const_block 0 [])]
    (Let_cont_non_recursive 1
       (Handler [1] (make_handler_metadata [Value])
          (Let 10 Value
             (Prim
                (Unary
                   (Block_load
                      (Block_access_values (Some 0%Z) (Some 1%Z) Any_value)
                      Immutable 0))
                [Var 1])
             (Let_static [Bind_symbol 1 (Static_const_block 0 [Var 10])]
                (Apply_cont (Apply_cont_expr 3 [Symbol 1] None)))))
       (Let_static [Bind_code 1 plus_one_code_given]
          (Let 2 Value (Closure_of_set 1 [(1, 1)] [])
             (Let 9 Value
                (Prim (Variadic (Make_block (Block_kind_values 0))) [Var 2])
                (Apply_cont (Apply_cont_expr 1 [Var 9] None)))))).

(* The term returned declares the code id 1 deleted, and binds the code id 2
   to the new code, the symbol 3 to the closure of f and the module symbol 1
   to a block of the symbol 3, each alone, as in the compiler's print. *)
Definition plus_one_returned : expr :=
  Let_static [Bind_deleted_code 1]
    (Let_static [Bind_code 2 plus_one_code_returned]
       (Let_static
          [Bind_symbol 3
             (Static_const_closure_of_set 1 [(1, 3)] [(1, 2)] [])]
          (Let_static [Bind_symbol 1 (Static_const_block 0 [Symbol 3])]
             (Apply_cont (Apply_cont_expr 3 [Symbol 1] None))))).

(* A unit run on its own: no variable, no continuation, no import, the empty
   heap and the empty read record. *)
Definition plus_one_start (e : expr) : state :=
  State e [] [] (imports_statics []) empty_heap no_reads.

(* ======================================================================== *)
(* The two runs                                                             *)
(* ======================================================================== *)

(* The term received, run on its own, takes 8 steps and exits at the ninth,
   by the continuation 3 with the module symbol. In the world of the exit,
   the module symbol is bound to a block of the closure of f. *)
Definition plus_one_given_exits_statement : Prop :=
  (∃ s : state, run 8 (plus_one_start plus_one_given) = Step s)
  ∧ run 9 (plus_one_start plus_one_given)
    = Exit 3 [Value_symbol 1] empty_heap no_reads
  ∧ ∃ w : exit_world,
      exits_world (plus_one_start plus_one_given) w
      ∧ lookup 1 (static_values (exit_statics w))
        = Some (Static_block 0 [Value_closure_of_set 1 [(1, 1)] []]).

(* The term returned, run on its own, takes 4 steps and exits at the fifth,
   by the continuation 3 with the module symbol, which is bound to a block of
   the symbol 3. The symbol 3 names the closure of f in a static set. *)
Definition plus_one_returned_exits_statement : Prop :=
  (∃ s : state, run 4 (plus_one_start plus_one_returned) = Step s)
  ∧ run 5 (plus_one_start plus_one_returned)
    = Exit 3 [Value_symbol 1] empty_heap no_reads
  ∧ ∃ w : exit_world,
      exits_world (plus_one_start plus_one_returned) w
      ∧ lookup 1 (static_values (exit_statics w))
        = Some (Static_block 0 [Value_symbol 3])
      ∧ lookup 3 (static_values (exit_statics w))
        = Some (Static_closure_of_set 1 [(1, 3)] [(1, 2)] []).

(* ======================================================================== *)
(* The two units are well formed                                            *)
(* ======================================================================== *)

(* The interface of the unit: the return continuation 3 and the exception
   continuation 2. *)
Definition plus_one_interface : unit_interface := Unit_interface 3 2.

(* Each of the two terms passes [well_formed_unit] at that interface. *)
Definition plus_one_well_formed_statement : Prop :=
  well_formed_unit plus_one_interface plus_one_given = true
  ∧ well_formed_unit plus_one_interface plus_one_returned = true.

(* ======================================================================== *)
(* The parameters of the check                                              *)
(* ======================================================================== *)

(* The renaming that exchanges the code ids 1 and 2 and moves no symbol.
   Applied to the term returned, it gives the new code the code id of the
   code received. *)
Definition plus_one_renaming : static_renaming := Static_renaming [] [(1, 2)].

(* The symbol 2 is dropped, and no code id: the term received binds the
   symbol 2 and nothing refers to it, and the term returned does not bind it. *)
Definition plus_one_dropped : dropped := Dropped [2] [].

(* The one lifting. The check reads the path 8 in the term received, through
   the bodies of the [Let_static] of the symbol 2, the [Let_cont] and the
   [Let_static] of the code, to the [Let] of f, and lifts it to the symbol 3. *)
Definition plus_one_lifting : lifting :=
  Lifting plus_one_interface [(8, Lift_to_closure_symbols [(1, 3)])] [] [] []
    [] [] [] [] false false.

(* ======================================================================== *)
(* The check accepts the two units, and what follows                        *)
(* ======================================================================== *)

(* The check answers [Related_once_lifted] at [plus_one_renaming], no import,
   50 rounds, [plus_one_dropped], the empty list of value slots, no code to
   make a loop of, [plus_one_lifting] and no code id kept from inlining. *)
Definition plus_one_accepted_statement : Prop :=
  validate_unit_related_renamed plus_one_renaming [] 50 plus_one_dropped []
    [] [plus_one_lifting] [] plus_one_given plus_one_returned
  = Related_once_lifted.

(* At the identity renaming and the other parameters unchanged, the check
   answers [Not_related]: there it is [validate_unit_related_tidied], which
   compares code ids by equality. *)
Definition plus_one_refused_without_renaming_statement : Prop :=
  validate_unit_related_renamed identity_static_renaming [] 50
    plus_one_dropped [] [] [plus_one_lifting] [] plus_one_given
    plus_one_returned
  = Not_related.

(* Under every continuation environment of observers, which may project any
   value slot, [observed_refines] relates the run of the term received to
   that of the term returned, from no import, an empty heap and no reads. *)
Definition plus_one_under_observers_statement : Prop :=
  refines_under_observers [] (imports_statics []) empty_heap no_reads
    plus_one_given plus_one_returned.

(* The term returned refines the term received with the worlds of two exits
   related by [worlds_observed] at the empty list of value slots, each term
   run on its own. *)
Definition plus_one_observed_statement : Prop :=
  refines_world (worlds_observed []) (plus_one_start plus_one_given)
    (plus_one_start plus_one_returned).

(* Every [static_variant] of the term returned, at any lists of names that
   the renaming fixes, refines the term received under [worlds_observed] at
   the empty list, each run on its own. No function slot is renamed. *)
Definition plus_one_variant_observed_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (returned' : expr),
    static_variant symbols code_ids plus_one_returned returned' ->
    refines_world (worlds_observed []) (plus_one_start plus_one_given)
      (plus_one_start returned').
