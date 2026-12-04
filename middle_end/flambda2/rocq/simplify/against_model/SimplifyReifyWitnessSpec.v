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


(* A WITNESS, NOT A RESULT ABOUT SIMPLIFY: that what the theorem of
   SimplifyReifyBindsSpec.v asks on the model's side, in its premises
   and inside its conclusion, can hold together, and with it what the
   claims about [T.reify] say where the answer is another [Simple]. A
   condition that nothing can satisfy makes a theorem that says
   nothing. This file shows ONE CLOSED INSTANCE. It has no theorem
   about Simplify and no claim about the compiler: its three
   statements are about the model alone, and are proved
   (SimplifyReifyWitnessProofs.v).

   THE INSTANCE. The [Let] is in the environment that knows nothing
   ([Typing_env.create]). Its defining expression is the sum of the
   tagged immediates 3 and 4 ([the_sum]), and its variable is of the
   kind of the values. The environment after the binding
   ([env_after_the_sum]) has the variable, at the normal name mode,
   with THE TYPE OF THE ONE TAGGED IMMEDIATE 7 THAT IS NO ALIAS
   ([type_of_seven]): the head that the model's meet makes for one
   tagged immediate (FlambdaTypeMeaningSpec.heads_of_meet_statement).
   The property of the valuation, before and after
   ([valid_with_tags_of_blocks]): the static environment is valid,
   and no name under a [Get_tag] relation of the environment holds an
   immediate.

   THE THREE STATEMENTS.
   - [reify_conditions_hold_statement]: THE SIX THINGS THAT THE
     THEOREM ASKS OF THE MODEL hold of the instance. Its two premises
     about the model: the variable may occur in terms under the
     environment after, which fits ([typing_env_fits]). The
     condition of everything that it says of a [Let]: the environment
     after follows the [Let] ([let_starts]). The condition under
     which it says that the [Simple] does as the defining expression
     does: the sum is no primitive of the heap. The two conditions
     under which it says that the environment returned follows the
     [Let]: the property says what a property of a start has to say
     ([good_valid]) and is kept by an equation
     ([good_kept_by_equation]).
   - [reify_answer_in_the_instance_statement]: what the theorem gets
     from the claims about [TE.find] and [T.reify], AS FACTS OF THE
     MODEL in the instance. The environment after finds, for the
     variable, the type of the one tagged immediate 7, which is an
     input that reification may be asked about. THE MODEL'S OWN TEXT
     OF REIFICATION ([Reify.reify], with two functions that answer
     false) ANSWERS THE [Simple] THAT IS THE CONSTANT 7. That
     constant may occur in terms, is of the kind of the type, is the
     only value of the type ([only_value_of]), and is not the
     variable.
   - [sum_runs_from_a_start_statement]: a start exists under the
     environment that knows nothing, with the property; from the
     empty state the sum runs to the tagged immediate 7 and leaves
     the heap and the record as they came; the run is in range
     ([named_run_in_range]); the value is of the kind of the values.
     So what the theorem says of a [Let], which is of every start
     and every such run, is not true for want of a start or of a
     run. THAT IS ALL THAT IT SHOWS OF THE THEOREM'S OTHER PREMISES:
     the readings, the claims and what is asked of the calls are not
     witnessed.

   WHAT THIS DOES NOT SHOW. That those six hold of an environment
   that Simplify builds. That the premises on the calls hold
   ([reify_binds_asks], the accumulator and the variable reading):
   they are about what calls of the compiler return, and nothing here
   is. That the compiler's [T.reify] answers as the model's text
   does: that is what the comparison in the head of
   SimplifyReifyContractsSpec.v is about. What the equation that the
   text adds answers (the environment that the theorem concludes
   with): the claims of the group [environments] are about it. An
   instance where the answer is Invalid: a type with no value, in an
   environment that fits and is not bottom, is not here. An instance
   with a variable or a symbol as the [Simple], or where the type
   found is an alias.

   THE PROPERTY OF THE INSTANCE is that of the instances of
   SimplifyBindsWitnessSpec.v ([valid_with_tags]) and of
   SimplifyBlockAccessWitnessSpec.v ([valid_and_tagged]), under
   another name; the plan of a start under the environment that knows
   nothing is theirs. Those files are not imported: they are built on
   files that this one is not built on.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvKindedSpec FlambdaProversSpec FlambdaMeetSpec
  FlambdaReify.
From SimplifyPortAgainstModel Require Export SimplifyReifyBindsSpec.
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

(* The constant that the sum is. *)
Definition seven : simple := Const (Tagged_immediate 7).

(* The type of the one tagged immediate 7 that is no alias. *)
Definition type_of_seven : flambda_type :=
  tag_immediate (this_naked_immediate 7).

(* The environment after the binding: the variable is defined, of the
   kind of the values and at the normal name mode, and has that
   type. *)
Definition env_after_the_sum : Typing_env.t :=
  Typing_env.replace_equation
    (Typing_env.add_variable_definition Typing_env.create sum_variable Value
       FlambdaBindingTime.Name_mode.normal)
    (Name_var sum_variable) type_of_seven.

(* The static environment is valid, and no name under a [Get_tag]
   relation of the environment holds an immediate. *)
Definition valid_with_tags_of_blocks
    : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* ======================================================================== *)
(* 2. What the theorem asks of the model                                    *)
(* ======================================================================== *)

(* The environment after follows the [Let]; the two premises of the
   theorem about the model; the condition on the defining expression;
   the two conditions on the property. *)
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

Definition sum_runs_from_a_start_statement : Prop :=
  let v := Value_const (Tagged_immediate 7) in
  (exists valuation : env,
     starts valid_with_tags_of_blocks Typing_env.create empty_static_env []
       valuation)
  /\ exec_named empty_static_env [] no_reads [] the_sum
     = Some (v, [], no_reads)
  /\ named_run_in_range [] empty_static_env [] v []
  /\ kind_of_value v = Value.
