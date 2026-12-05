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


(* This file defines two terms of the model, the unit of
   tests/semantics/ocaml/exported_function.ml as Simplify receives it
   and as Simplify returns it with its call inlined, and states that the
   unit returned refines the unit received as the observers of a unit
   see the two.

   The source binds succ to the function of x that gives x + 1, and
   binds result to succ applied to the opaque identity of 3. The two
   terms are written by hand.
   - [exported_function_given] follows
     tests/semantics/ocaml/exported_function.fl, the term that the
     compiler gives Simplify, by the rules by which the test tool
     converts one unit (tests/tools/flsemantics.ml, [convert_unit]),
     with one difference: each piece of code says that [my_closure] is
     not used ([cm_is_my_closure_used] is false), as the compiler
     prints; the conversion writes true. No body here reads
     [my_closure].
   - [exported_function_returned] follows the unit that the compiler
     prints where Simplify returns for that source, by the same rules
     and with that difference. It has one more, as in the compiler's
     unit: the new code states that it is a newer version of the code
     received; the conversion writes no older version.
   - As in the compiler's unit, [exported_function_returned] declares
     that the code id of the code received is deleted, and its new code
     has a code id of its own. The term that the tool checks is another.
     Where the tool converts the two units together ([convert_both]), it
     converts the unit returned twice, each time by [convert_unit]. The
     first conversion writes the declaration and gives the new code a
     number of its own. Then, for new code whose older version the unit
     declares deleted and the term of the first conversion neither
     binds, calls nor makes a closure of, as here, the tool gives the
     new code the number of that older version. The second conversion
     writes that number and leaves the declaration out.
   - The terms do not have what the conversion drops: for example the
     depth variables and the [Let] of the next depth, with which the
     body of the code received begins in the compiler's term, the region
     variables, the allocation mode and the subkinds of the fields of a
     block made, the sort of a continuation, the subkinds of the arities
     and the inlining state of a call, the return mode of a call, debug
     information, inlining attributes, cost metrics and the inlining
     decision. They have the subkinds of the parameters and of the
     result of code and of the parameter of the continuation that the
     call returns to.
   - For variables and continuations the numbers are the stamps of the
     compiler's print of the two units. Variables: module_block is 1,
     succ is 2, my_closure is 3, x is 6, int_add is 8, result is 9,
     Popaque is 10, Pmakeblock is 11, field_0 is 12, field_1 is 13; in
     the new code, x is 17, my_closure is 18 and int_add is 22; in the
     term returned, Popaque is 24 and int_add is 32. Continuations: that
     of the module block is 1, the exception continuation of the unit is
     2, its return continuation is 3; the return and the exception
     continuation of the code received are 4 and 5; the continuation
     that the call returns to is 6; the return and the exception
     continuation of the new code are 11 and 12. The compiler prints a
     symbol, a code id and a function slot by its name; their numbers
     here are a choice, the same in both terms. Symbols: the module
     symbol is 1, the symbol of the first constant is 2, the symbol of
     the closure, which Simplify makes, is 3. Code ids: the code
     received is 1 and the new code is 2. The function slot of succ is
     1. The last statement holds of the term returned under every
     renaming of its symbols and code ids; a function slot is not
     renamed.

   What is stated, in this order.
   - Each term run on its own from no import, the empty heap and the
     empty read record: the term received takes 14 steps and exits at
     the fifteenth, the term returned takes 6 steps and exits at the
     seventh, each by the return continuation 3 with the module symbol,
     the heap and the read record empty. In the world of the exit of the
     term received the module symbol is bound to a block whose two
     fields are the closure of succ, a closure with no value slot, and
     the tagged immediate 4; in that of the term returned, to a block
     whose two fields are the symbol 3 and the tagged immediate 4, and
     the symbol 3 to the closure of succ in a static set, with no value
     slot. tests/semantics/ocaml/exported_function.expected has these
     two numbers of steps, and displays the two results as one block:
     the two statements say more of the closure than the test displays.
   - Each term passes FlambdaWellFormedSpec.well_formed_unit at the
     return continuation 3 and the exception continuation 2.
   - FlambdaValidateRelatedRenamedSpec.validate_unit_related_renamed
     answers [Related_once_lifted] of the two terms at these parameters,
     which are a choice: the renaming that exchanges the code ids 1 and
     2 and moves no symbol; no import; a limit of 50 rounds for each
     rewrite that the check repeats; the symbol 2 dropped; the empty
     list of value slots; no code to make a loop of; one lifting, of the
     [Let] of the closure of succ to the symbol 3; no code id kept from
     inlining. With no code id kept from inlining, the check may inline
     the direct call in the term that it makes of the term received.
   - At the renaming that moves nothing and the same other parameters,
     the check answers [Not_related]. At that renaming it is
     FlambdaValidateRelatedTidiedSpec.validate_unit_related_tidied
     ([validate_unit_related_renamed_identity_statement]), which
     compares code ids by equality.
   - So, by the two theorems of soundness of the check
     ([validate_unit_related_renamed_under_observers_statement] and
     [validate_unit_related_renamed_sound_statement]): the relation
     FlambdaObserversSpec.refines_under_observers holds from the term
     received to the term returned; and the term returned refines the
     term received with the worlds of two exits related by
     FlambdaObserversSpec.worlds_observed
     (FlambdaExitWorldSpec.refines_world). Both are at the empty list of
     value slots: an observer may project any value slot. Both go from
     the term received to the term returned.
   - So, by
     FlambdaStaticNamesVariantSpec.observed_static_variant_statement:
     every term that is the term returned up to a renaming of symbols
     and code ids and up to bound names
     (FlambdaStaticNamesVariantSpec.static_variant, at any two lists of
     names to fix) refines the term received with the worlds related by
     [worlds_observed] at the empty list of value slots.
   The proofs are in FlambdaExampleExportedFunctionProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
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

(* What the parameter and the result of the code, and the parameter of
   the continuation that the call returns to, state beyond their kind:
   not null, a tagged immediate. *)
Definition exported_function_subkind : param_subkind :=
  (false, Subkind_tagged_immediate).

(* The metadata of the code of succ, received and new, with the older
   version [older] that the code states: one parameter and one result
   of kind [Value], each with [exported_function_subkind]; not tupled;
   not a stub; [my_closure] not used. *)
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

(* The opaque identity, at the kind [Value], of the tagged immediate
   3. *)
Definition exported_function_opaque : named :=
  Prim (Unary (Opaque_identity Value)) [Const (Tagged_immediate 3)].

(* The code received: the parameter 6, [my_closure] 3, the return
   continuation 4 and the exception continuation 5. It states no older
   version. Its body binds the variable 8 to the sum and returns it. *)
Definition exported_function_code_given : code :=
  Code [6] 3 4 5 (exported_function_metadata None)
    (Let 8 Value (exported_function_sum 6)
       (Apply_cont (Apply_cont_expr 4 [Var 8] None))).

(* The new code: the parameter 17, [my_closure] 18, the return
   continuation 11 and the exception continuation 12. It states that
   it is a newer version of the code id 1. Its body binds the variable
   22 to the sum and returns it. *)
Definition exported_function_code_returned : code :=
  Code [17] 18 11 12 (exported_function_metadata (Some 1))
    (Let 22 Value (exported_function_sum 17)
       (Apply_cont (Apply_cont_expr 11 [Var 22] None))).

(* ======================================================================== *)
(* The two units                                                            *)
(* ======================================================================== *)

(* The load of the field [field] of the variable 1, the module block:
   an immutable load of any value from a block of the tag 0 and of 2
   fields. *)
Definition exported_function_load (field : Z) : named :=
  Prim
    (Unary
       (Block_load (Block_access_values (Some 0%Z) (Some 2%Z) Any_value)
          Immutable field))
    [Var 1].

(* The direct call of the code id 1, with the variable 2 for its
   callee and the variable 10 for its one argument. It returns to the
   continuation 6 and raises to the continuation 2, with no more
   argument for the exception continuation. The arity of its
   arguments and the arity of its result are each one [Value]. *)
Definition exported_function_call : apply_expr :=
  Apply_expr (Some (Var 2)) (Direct 1) [Var 10] 6 2 [] [Singleton Value]
    [Singleton Value].

(* The term that Simplify receives. The symbol 2 is bound to a block
   of no field. The continuation 1 is bound around the rest: its
   handler takes the module block for the variable 1, which states
   nothing beyond its kind, loads its fields 0 and 1 to the variables
   12 and 13, binds the module symbol 1 to a
   block of those two variables, and exits by the return continuation
   3 with the module symbol. The body of that [Let_cont] binds the
   code id 1 to the code received, and binds the variable 2 to the
   closure at the function slot 1 of a set whose one function, at that
   slot, has the code id 1, with no value slot. Then the continuation
   6 is bound: its handler takes the result of the call for the
   variable 9, which states [exported_function_subkind]; binds the
   variable 11 to a block of the tag 0 whose fields are the closure
   and that result; and applies the continuation 1 to the block. The
   body of that second [Let_cont] binds the variable 10 to the opaque
   identity of 3 and makes the call. *)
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

(* The term that Simplify returns. The code id 1 is declared deleted;
   the code id 2 is bound to the new code; the symbol 3 is bound to
   the closure at the function slot 1 of a static set whose one
   closure, at that slot, is the symbol 3 and has the code id 2, with
   no value slot. The variable 24 is bound to the opaque identity of
   3, and the variable 32 to the sum of the variable 24 and 1. The
   module symbol 1 is bound to a block whose fields are the symbol 3
   and the variable 32, and the unit exits by the return continuation
   3 with the module symbol. The term has no call and no [Let_cont].
   Each of the four static bindings is a [Let_static] of its own: the
   compiler's print marks each binding of a group after the first with
   the word "and", and marks none here. The symbol 2 is not bound. No
   application of a continuation in the two terms has a trap
   action. *)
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

(* The state in which a unit is run on its own: no variable, no
   continuation, no import, the empty heap and the empty read
   record. *)
Definition exported_function_start (e : expr) : state :=
  State e [] [] (imports_statics []) empty_heap no_reads.

(* ======================================================================== *)
(* The two runs                                                             *)
(* ======================================================================== *)

(* The term received, run on its own, is a state after 14 steps, and
   exits at the fifteenth by the continuation 3 with the module
   symbol, the heap and the read record empty. In the world of that
   exit the module symbol is bound to a block of the tag 0 whose
   fields are the closure at the function slot 1 of a set whose one
   function has the code id 1, with no value slot, and the tagged
   immediate 4. *)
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

(* The term returned, run on its own, is a state after 6 steps, and
   exits at the seventh by the continuation 3 with the module symbol,
   the heap and the read record empty. In the world of that exit the
   module symbol is bound to a block of the tag 0 whose fields are the
   symbol 3 and the tagged immediate 4, and the symbol 3 to the
   closure at the function slot 1 of a static set whose one closure is
   the symbol 3 and has the code id 2, with no value slot. *)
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

(* The interface of the unit: the return continuation 3 and the
   exception continuation 2. *)
Definition exported_function_interface : unit_interface :=
  Unit_interface 3 2.

(* Each of the two terms passes [well_formed_unit] at that
   interface. *)
Definition exported_function_well_formed_statement : Prop :=
  well_formed_unit exported_function_interface exported_function_given = true
  ∧ well_formed_unit exported_function_interface exported_function_returned
    = true.

(* ======================================================================== *)
(* The parameters of the check                                              *)
(* ======================================================================== *)

(* The renaming that exchanges the code ids 1 and 2 and moves no
   symbol. The check applies it to the term returned, whose new code
   then has the code id of the code received. *)
Definition exported_function_renaming : static_renaming :=
  Static_renaming [] [(1, 2)].

(* The symbol 2 is dropped, and no code id: the term received binds
   the symbol 2 and nothing refers to it; the term returned does not
   bind it. *)
Definition exported_function_dropped : dropped := Dropped [2] [].

(* The one lifting, at the interface of the unit: the [Let] at the
   path 8 is lifted to a static set of closures whose closure at the
   function slot 1 is the symbol 3. The check reads the path in the
   term that it makes of the term received before it lifts, which is
   the term received. There the path 1 is the [Let_static] of the
   symbol 2; the path 2 its body, the [Let_cont] of the continuation
   1; the path 4 the body of that, the [Let_static] of the code; and
   the path 8 the body of that, the [Let] of the closure of succ.
   Every other field of the lifting is empty or false. *)
Definition exported_function_lifting : lifting :=
  Lifting exported_function_interface
    [(8, Lift_to_closure_symbols [(1, 3)])] [] [] [] [] [] [] [] false false.

(* ======================================================================== *)
(* The check accepts the two units, and what follows                        *)
(* ======================================================================== *)

(* The check answers [Related_once_lifted] of the two terms at:
   [exported_function_renaming]; no import; a limit of 50 rounds;
   [exported_function_dropped]; the empty list of value slots; no code
   to make a loop of; the one lifting [exported_function_lifting]; no
   code id kept from inlining. *)
Definition exported_function_accepted_statement : Prop :=
  validate_unit_related_renamed exported_function_renaming [] 50
    exported_function_dropped [] [] [exported_function_lifting] []
    exported_function_given exported_function_returned
  = Related_once_lifted.

(* At the renaming that moves nothing, and the other parameters as
   they are in [exported_function_accepted_statement], the check
   answers [Not_related]. *)
Definition exported_function_refused_without_renaming_statement : Prop :=
  validate_unit_related_renamed identity_static_renaming [] 50
    exported_function_dropped [] [] [exported_function_lifting] []
    exported_function_given exported_function_returned
  = Not_related.

(* [refines_under_observers] at the empty list of value slots holds
   from the term received to the term returned, from no import, the
   empty heap and the empty read record: for every continuation
   environment whose entries are observers, the two terms run with
   that continuation environment and no variable, and
   FlambdaObserversSpec.observed_refines relates the run of the term
   received to the run of the term returned. *)
Definition exported_function_under_observers_statement : Prop :=
  refines_under_observers [] (imports_statics []) empty_heap no_reads
    exported_function_given exported_function_returned.

(* The term returned refines the term received with the worlds of two
   exits related by [worlds_observed] at the empty list of value
   slots, each term run on its own. *)
Definition exported_function_observed_statement : Prop :=
  refines_world (worlds_observed [])
    (exported_function_start exported_function_given)
    (exported_function_start exported_function_returned).

(* Every [static_variant] of the term returned, at any list of
   symbols and any list of code ids that the renaming must fix,
   refines the term received with the worlds of two exits related by
   [worlds_observed] at the empty list of value slots, each term run
   on its own. *)
Definition exported_function_variant_observed_statement : Prop :=
  ∀ (symbols : list symbol) (code_ids : list code_id) (returned' : expr),
    static_variant symbols code_ids exported_function_returned returned' ->
    refines_world (worlds_observed [])
      (exported_function_start exported_function_given)
      (exported_function_start returned').
