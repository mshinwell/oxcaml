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


(* This file gives one instance in which the conditions that the theorem of
   SimplifyReifyBindsSpec.v places on the model, in its premises and inside
   its conclusion, hold together. Its three statements are about the model
   alone, make no claim about the compiler, and are proved in
   SimplifyReifyWitnessProofs.v. README.md explains the terms model, start
   and in range.

   The instance is a [Let], in the typing environment that knows nothing
   ([Typing_env.create]), that binds a variable of kind [Value] to the sum of
   the tagged immediates 3 and 4. After the binding, the variable has the
   type of the tagged immediate 7, which is not an alias type.
   - [reify_conditions_hold_statement]: the six conditions on the model hold.
   - [reify_answer_in_the_instance_statement]: the model's text of
     reification answers the constant 7, which is not the variable.
   - [sum_runs_from_a_start_statement]: a start exists, and the sum runs in
     range to 7.

   [valid_with_tags_of_blocks] is [valid_with_tags] of
   SimplifyBindsWitnessSpec.v and [valid_and_tagged] of
   SimplifyBlockAccessWitnessSpec.v under another name; those files are not
   imported. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaProversSpec FlambdaMeetSpec
  FlambdaReify.
From SimplifyAgainstModel Require Export SimplifyReifyBindsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The instance                                                          *)
(* ======================================================================== *)

(* The variable of the [Let]. *)
Definition sum_variable : variable := 1%positive.

(* Its defining expression: the sum of the tagged immediates 3 and 4. *)
Definition the_sum : named :=
  Prim (Binary (Int_arith Standard_tagged_immediate Add))
    [Const (Tagged_immediate 3); Const (Tagged_immediate 4)].

(* The constant 7, the value of the sum. *)
Definition seven : simple := Const (Tagged_immediate 7).

(* The type of the single tagged immediate 7, not an alias type: the head
   that the model's meet makes for one tagged immediate
   (FlambdaTypeMeaningSpec.heads_of_meet_statement). *)
Definition type_of_seven : flambda_type :=
  tag_immediate (this_naked_immediate 7).

(* The typing environment after the binding: it defines the variable at
   kind [Value] and the normal name mode, with the type [type_of_seven]. *)
Definition env_after_the_sum : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_variable_definition Typing_env.create sum_variable Value
       FlambdaBindingTime.Name_mode.normal)
    (Name_var sum_variable) type_of_seven.

(* The property of a start before and after the [Let]: the static
   environment is valid, and no name under a [Get_tag] relation of the typing
   environment holds an immediate. *)
Definition valid_with_tags_of_blocks
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* ======================================================================== *)
(* 2. What the theorem asks of the model                                    *)
(* ======================================================================== *)

(* [let_starts] holds of the binding; under [env_after_the_sum] the variable
   may occur in terms and [typing_env_fits] holds; the sum is not a heap
   primitive; [good_valid] and [good_kept_by_equation] hold. *)
Definition reify_conditions_hold_statement : Prop :=
  let_starts valid_with_tags_of_blocks valid_with_tags_of_blocks
    Typing_env.create sum_variable Value the_sum env_after_the_sum
  /\ in_scope_in_terms env_after_the_sum sum_variable
  /\ typing_env_fits env_after_the_sum
  /\ named_changes_heap the_sum = false
  /\ good_valid valid_with_tags_of_blocks
  /\ good_kept_by_equation valid_with_tags_of_blocks env_after_the_sum.

(* ======================================================================== *)
(* 3. The type found and the answer of reification, in the model            *)
(* ======================================================================== *)

(* The variable has the type [type_of_seven]; [well_formed_input] holds of it.
   With two predicates false, [Reify.reify] answers 7, which may occur in
   terms, has the type's kind, is its only value, and is not the variable. *)
Definition reify_answer_in_the_instance_statement : Prop :=
  Typing_env.find env_after_the_sum (Name_var sum_variable) (Some Value)
  = Some type_of_seven
  /\ well_formed_input env_after_the_sum type_of_seven
  /\ Reify.reify env_after_the_sum (fun _ => false) (fun _ => false)
       env_after_the_sum type_of_seven
     = Some (Reification_result.Simple seven)
  /\ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
       env_after_the_sum seven
     = true
  /\ simple_of_kind env_after_the_sum seven
       (FlambdaTypeGrammar.kind type_of_seven)
  /\ only_value_of env_after_the_sum type_of_seven seven
  /\ seven <> Var sum_variable.

(* ======================================================================== *)
(* 4. A start and a run                                                     *)
(* ======================================================================== *)

(* A start with the property exists under [Typing_env.create]. From the
   empty state, the sum runs in range to 7, of kind [Value], and leaves the
   heap and the record as they were. *)
Definition sum_runs_from_a_start_statement : Prop :=
  let v := Value_const (Tagged_immediate 7) in
  (exists valuation : env,
     starts valid_with_tags_of_blocks Typing_env.create empty_static_env []
       valuation)
  /\ exec_named empty_static_env [] no_reads [] the_sum
     = Some (v, [], no_reads)
  /\ named_run_in_range [] empty_static_env [] v []
  /\ kind_of_value v = Value.
