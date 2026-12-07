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

(* An example of a renaming that the model's join does not commute with.

   This file is to be reviewed: the inputs and the three statements.

   The join is [join_with_parameters] of FlambdaJoinMeetRenameSpec.v,
   with the compiler's choices, the model's source of new names
   (FlambdaFreshNameSpec.fresh_name), and the depth and fuels of
   FlambdaJoinMeetExamplesSpec.v. FlambdaJoinMeetRenameSpec.v states that
   the join with the source renamed, of renamed arguments, gives the
   renamed answer. This file shows that with one source on both sides the
   equation is false.

   The analysis of the join of the inputs defines one variable in the
   joined environments, [example_made]
   ([example_join_makes_variable_statement]). The renaming
   [example_exchange] exchanges it with [example_elsewhere], which is
   nowhere in the inputs, so it leaves the inputs and the names to avoid
   as they are. The join of the renamed inputs is then the join of the
   inputs, whose answer has [example_made] where the renamed answer has
   [example_elsewhere] ([example_join_one_source_statement]). With the
   source renamed, the join gives the renamed answer
   ([example_join_renamed_source_statement]).

   This is no discrepancy with the compiler: its join is never given
   renamed environments, and the variables it makes differ from every
   other. The README.md of middle_end/flambda2/rocq/ explains renaming.
   The proofs, in FlambdaJoinMeetRenameExampleProofs.v, are computations. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaEnvRenameSpec FlambdaJoinEnv FlambdaJoinSpec
  FlambdaJoinTypesExamplesSpec FlambdaMeetGrammar FlambdaMeet FlambdaJoinMeet
  FlambdaJoinMeetExamplesSpec FlambdaEnvRenameJoinSpec
  FlambdaJoinMeetRenameSpec.
Import ListNotations.

(* ======================================================================== *)
(* The inputs                                                               *)
(* ======================================================================== *)

(* Two uses of the source environment of FlambdaJoinMeetExamplesSpec.v:
   [example_p] is the tagged immediate 0 at the first, and at the second
   a block of tag 0 whose one field is [example_y]. *)
Definition example_renamed_uses : option (list Typing_env.t) :=
  example_all
    [example_use [] (this_tagged_immediate 0%Z);
     example_use []
       (example_join_block 0%Z [alias_type_of Value (Var example_y)])].

Definition example_renamed_inputs (envs : list Typing_env.t)
    : join_inputs unit :=
  {| source := example_source_env;
     cut_after := Typing_env.current_scope example_source_env;
     uses := map (fun env => (tt, env)) envs |}.

(* The join that Simplify calls, with the parameters [p] and the
   compiler's choices, of the inputs and the names to avoid, both renamed
   by [r]. *)
Definition example_renamed_join (r : renaming) (p : Join_env.parameters)
    : option (Typing_env.t * Analysis.t unit) :=
  let* envs := example_renamed_uses in
  join_with_parameters p Join_env.compiler_choices compiler_choices
    example_fuel
    (map (rename_variable r) [example_y; example_z; example_p; example_a])
    (rename_join_inputs r (example_renamed_inputs envs)).

(* [example_made] is the variable that the join makes and
   [example_elsewhere] one that is nowhere in the inputs;
   [example_exchange] exchanges the two. *)
Definition example_made : variable := 5%positive.

Definition example_elsewhere : variable := 9%positive.

Definition example_exchange : renaming :=
  Renaming [(example_made, example_elsewhere)] [].

(* The answer of a join, renamed. *)
Definition rename_join_answer (r : renaming)
    (answer : Typing_env.t * Analysis.t unit)
    : Typing_env.t * Analysis.t unit :=
  (rename_typing_env r (fst answer), rename_analysis r (snd answer)).

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* The join of the inputs answers, and its analysis defines one variable
   in the joined environments: [example_made]. *)
Definition example_join_makes_variable_statement : Prop :=
  option_map
    (fun answer : Typing_env.t * Analysis.t unit =>
       map fst (Analysis.definitions_in_joined_envs (snd answer)))
    (example_renamed_join identity_renaming (join_parameters 5))
  = Some [example_made].

(* With the model's source of new names, the join of the inputs renamed
   by [example_exchange] is not the renamed answer of the join of the
   inputs. *)
Definition example_join_one_source_statement : Prop :=
  ¬ (example_renamed_join example_exchange (join_parameters 5)
     = option_map (rename_join_answer example_exchange)
         (example_renamed_join identity_renaming (join_parameters 5))).

(* With the source of new names renamed as well, the join of the renamed
   inputs is the renamed answer. *)
Definition example_join_renamed_source_statement : Prop :=
  example_renamed_join example_exchange
    (renamed_join_parameters example_exchange 5)
  = option_map (rename_join_answer example_exchange)
      (example_renamed_join identity_renaming (join_parameters 5)).
