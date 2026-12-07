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


(* What the validation concludes of tests/semantics/ocaml/exported_function.ml.
   The file defines that unit as Simplify receives it and as Simplify
   returns it, and states what [validate_unit_related_renamed] concludes.

   The source binds succ to the function of x that gives x + 1, and result
   to succ applied to the opaque identity of 3; Simplify inlines the call
   and binds the closure of succ to a symbol. The terms are written by hand
   from exported_function.fl and the compiler's print after Simplify,
   following [convert_unit] (tests/tools/flsemantics.ml) apart from the
   metadata of code. As in the print, each piece of code marks [my_closure],
   which no body uses, as unused, where the conversion marks it as used;
   and the new code names the code received as its older version, which
   the conversion does not write. The terms leave out what it drops, such
   as region variables and the [Let] of the next depth in the code received.

   The statements: each term, run on its own, exits by the return
   continuation with the module symbol, and is a well-formed unit. The
   check answers [Related_once_lifted] at the renaming that exchanges the
   two code ids, and [Not_related] at the renaming that moves nothing. So
   [refines_under_observers] holds from the term received to the term
   returned; and, each run on its own, the term returned and every
   [static_variant] of it refine the term received with the worlds of the
   exits related by [worlds_observed]. The README.md of
   middle_end/flambda2/rocq/ explains the terms used. The proofs are in
   FlambdaExampleExportedFunctionProofs.v. *)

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

(* The subkind of the parameter and the result of the code, and of the
   parameter of the continuation that the call returns to: not null, a
   tagged immediate. *)
Definition exported_function_subkind : param_subkind :=
  (false, Subkind_tagged_immediate).

(* The metadata of the code of succ, received and new, where [older] gives
   the code id of an older version, if any: one parameter and one result
   of kind [Value], each with [exported_function_subkind]. *)
Definition exported_function_metadata (older : option code_id)
    : code_metadata :=
  {| cm_params_arity := [Singleton Value];
     cm_params_subkinds := [exported_function_subkind];
     cm_result_arity := [Singleton Value];
     cm_result_subkinds := [exported_function_subkind];
     cm_is_tupled := false;
     cm_is_stub := false;
     cm_newer_version_of := older;
     cm_is_my_closure_used := false |}.

(* The sum of the variable [x] and the tagged immediate 1. *)
Definition exported_function_sum (x : variable) : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Add))
    [Var x; Const (Tagged_immediate 1)].

(* The opaque identity of the tagged immediate 3, at the kind [Value]. *)
Definition exported_function_opaque : named :=
  Prim (Unary (Opaque_identity Value)) [Const (Tagged_immediate 3)].

(* The code received: the parameter 6, [my_closure] 3, the return
   continuation 4 and the exception continuation 5. Its body binds the
   variable 8 to the sum and returns it. *)
Definition exported_function_code_given : code :=
  Code [6] 3 4 5 (exported_function_metadata None)
    (Let 8 Value (exported_function_sum 6)
       (Apply_cont (Apply_cont_expr 4 [Var 8] None))).

(* The new code: the parameter 17, [my_closure] 18, the return
   continuation 11 and the exception continuation 12. As in the compiler's
   unit, and unlike the conversion, it is a newer version of the code id 1. *)
Definition exported_function_code_returned : code :=
  Code [17] 18 11 12 (exported_function_metadata (Some 1))
    (Let 22 Value (exported_function_sum 17)
       (Apply_cont (Apply_cont_expr 11 [Var 22] None))).

(* ======================================================================== *)
(* The two units                                                            *)
(* ======================================================================== *)

(* An immutable load of the field [field] of the module block, the
   variable 1, as a block of the tag 0 with 2 fields. *)
Definition exported_function_load (field : Z) : named :=
  Prim
    (Unary
       (Block_load (Block_access_values (Some 0%Z) (Some 2%Z) Any_value)
          Immutable field))
    [Var 1].

(* The direct call of the code id 1, with the variable 2 as callee and the
   variable 10 as argument. It returns to the continuation 6 and raises to
   the exception continuation 2 of the unit. *)
Definition exported_function_call : apply_expr :=
  Apply_expr (Some (Var 2)) (Direct 1) [Var 10] 6 2 [] [Singleton Value]
    [Singleton Value].

(* The term that Simplify receives. The symbol 2 is bound to a block with
   no field. The handler of the continuation 1 takes the module block,
   binds the module symbol 1 to a block of its two fields, and exits by the
   return continuation 3 with that symbol. The body binds the code id 1 to
   the code received and the variable 2 to the closure of succ, and calls
   it on the opaque identity of 3; the continuation 6 of the call applies
   the continuation 1 to a block of the closure and the result. *)
Definition exported_function_given : expr :=
  Let_static [Bind_symbol 2 (Static_const_block 0 [])]
    (Let_cont_non_recursive 1
       (Handler [1] (make_handler_metadata [Value])
          (Let 12 Value (exported_function_load 0)
             (Let 13 Value (exported_function_load 1)
                (Let_static
                   [Bind_symbol 1 (Static_const_block 0 [Var 12; Var 13])]
                   (Apply_cont (Apply_cont_expr 3 [Symbol 1] None))))))
       (Let_static [Bind_code 1 exported_function_code_given]
          (Let 2 Value (Closure_of_set 1 [(1, 1)] [])
             (Let_cont_non_recursive 6
                (Handler [9]
                   (Handler_metadata [Value] [exported_function_subkind]
                      false)
                   (Let 11 Value
                      (Prim (Variadic (Make_block (Block_kind_values 0)))
                         [Var 2; Var 9])
                      (Apply_cont (Apply_cont_expr 1 [Var 11] None))))
                (Let 10 Value exported_function_opaque
                   (Apply exported_function_call)))))).

(* The term that Simplify returns. The code id 1 is deleted, the code id 2
   is bound to the new code, and the symbol 3 to the closure of succ in a
   static set. The call is inlined, and the module block holds the symbol 3
   and the result. As in the compiler's print, each static binding is a
   [Let_static] of its own. The term that the tool checks differs: where it
   converts the two units together ([convert_both]), it gives the new code
   the code id 1 and leaves out the declaration that 1 is deleted. *)
Definition exported_function_returned : expr :=
  Let_static [Bind_deleted_code 1]
    (Let_static [Bind_code 2 exported_function_code_returned]
       (Let_static
          [Bind_symbol 3
             (Static_const_closure_of_set 1 [(1, 3)] [(1, 2)] [])]
          (Let 24 Value exported_function_opaque
             (Let 32 Value (exported_function_sum 24)
                (Let_static
                   [Bind_symbol 1
                      (Static_const_block 0 [Symbol 3; Var 32])]
                   (Apply_cont (Apply_cont_expr 3 [Symbol 1] None))))))).

(* The state in which a unit is run on its own, from no import. *)
Definition exported_function_start (e : expr) : state :=
  State e [] [] (imports_statics []) empty_heap no_reads.

(* ======================================================================== *)
(* The two runs                                                             *)
(* ======================================================================== *)

(* The term received, run on its own, takes 14 steps and exits at the
   fifteenth by the continuation 3 with the module symbol, the heap and the
   read record empty. At that exit the module symbol is bound to a block of
   the closure of succ and the tagged immediate 4. *)
Definition exported_function_given_exits_statement : Prop :=
  (∃ s : state,
    run 14 (exported_function_start exported_function_given) = Step s)
  ∧ run 15 (exported_function_start exported_function_given)
    = Exit 3 [Value_symbol 1] empty_heap no_reads
  ∧ ∃ w : exit_world,
      exits_world (exported_function_start exported_function_given) w
      ∧ lookup 1 (static_values (exit_statics w))
        = Some
            (Static_block 0
               [Value_closure_of_set 1 [(1, 1)] [];
                Value_const (Tagged_immediate 4)]).

(* The term returned, run on its own, takes 6 steps and exits at the
   seventh by the continuation 3 with the module symbol, the heap and the
   read record empty. At that exit the module symbol is bound to a block of
   the symbol 3 and the tagged immediate 4, and the symbol 3 to the closure
   of succ in a static set, with the code id 2. *)
Definition exported_function_returned_exits_statement : Prop :=
  (∃ s : state,
    run 6 (exported_function_start exported_function_returned) = Step s)
  ∧ run 7 (exported_function_start exported_function_returned)
    = Exit 3 [Value_symbol 1] empty_heap no_reads
  ∧ ∃ w : exit_world,
      exits_world (exported_function_start exported_function_returned) w
      ∧ lookup 1 (static_values (exit_statics w))
        = Some
            (Static_block 0
               [Value_symbol 3; Value_const (Tagged_immediate 4)])
      ∧ lookup 3 (static_values (exit_statics w))
        = Some (Static_closure_of_set 1 [(1, 3)] [(1, 2)] []).

(* ======================================================================== *)
(* The two units are well formed                                            *)
(* ======================================================================== *)

(* The interface of the unit: the return continuation 3 and the exception
   continuation 2. *)
Definition exported_function_interface : unit_interface :=
  Unit_interface 3 2.

(* Each of the two terms passes [well_formed_unit] at that interface. *)
Definition exported_function_well_formed_statement : Prop :=
  well_formed_unit exported_function_interface exported_function_given = true
  ∧ well_formed_unit exported_function_interface exported_function_returned
    = true.

(* ======================================================================== *)
(* The parameters of the check                                              *)
(* ======================================================================== *)

(* The renaming that exchanges the code ids 1 and 2 and moves no symbol.
   The check applies it to the term returned, whose new code then has the
   code id of the code received. *)
Definition exported_function_renaming : static_renaming :=
  Static_renaming [] [(1, 2)].

(* The symbol 2 is dropped, and no code id: the term received binds the
   symbol 2 and nothing refers to it; the term returned does not bind it. *)
Definition exported_function_dropped : dropped := Dropped [2] [].

(* The one lifting: the [Let] of the closure of succ, at the path 8 of the
   term received, is lifted to a static set whose closure at the function
   slot 1 is the symbol 3. The path 1 is the whole term, and the paths 2, 4
   and 8 each go into the body of the binding before. The lifting is at the
   interface of the unit, and its other fields are empty or false. *)
Definition exported_function_lifting : lifting :=
  Lifting exported_function_interface
    [(8, Lift_to_closure_symbols [(1, 3)])] [] [] [] [] [] [] [] false false.

(* ======================================================================== *)
(* The check accepts the two units, and what follows                        *)
(* ======================================================================== *)

(* The check answers [Related_once_lifted] at these parameters, which are a
   choice. With no code id kept from inlining, the check may inline the
   direct call in the term that it makes of the term received. *)
Definition exported_function_accepted_statement : Prop :=
  validate_unit_related_renamed exported_function_renaming [] 50
    exported_function_dropped [] [] [exported_function_lifting] []
    exported_function_given exported_function_returned
  = Related_once_lifted.

(* At the renaming that moves nothing the check answers [Not_related]:
   there it is [validate_unit_related_tidied]
   ([validate_unit_related_renamed_identity_statement]), which compares code
   ids by equality. *)
Definition exported_function_refused_without_renaming_statement : Prop :=
  validate_unit_related_renamed identity_static_renaming [] 50
    exported_function_dropped [] [] [exported_function_lifting] []
    exported_function_given exported_function_returned
  = Not_related.

(* [refines_under_observers] holds from the term received to the term
   returned, from no import. At the empty list of value slots an observer
   may project any value slot. This follows from
   [validate_unit_related_renamed_under_observers_statement]. *)
Definition exported_function_under_observers_statement : Prop :=
  refines_under_observers [] (imports_statics []) empty_heap no_reads
    exported_function_given exported_function_returned.

(* The term returned refines the term received with the worlds of the two
   exits related by [worlds_observed], each term run on its own. This
   follows from [validate_unit_related_renamed_sound_statement]. *)
Definition exported_function_observed_statement : Prop :=
  refines_world (worlds_observed [])
    (exported_function_start exported_function_given)
    (exported_function_start exported_function_returned).

(* Every [static_variant] of the term returned, at any lists of symbols
   and code ids for the renaming to fix, refines the term received as in
   [exported_function_observed_statement]. A function slot is not renamed.
   This follows from [observed_static_variant_statement]
   (FlambdaStaticNamesVariantSpec.v). *)
Definition exported_function_variant_observed_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (returned' : expr),
    static_variant symbols code_ids exported_function_returned returned' ->
    refines_world (worlds_observed [])
      (exported_function_start exported_function_given)
      (exported_function_start returned').
