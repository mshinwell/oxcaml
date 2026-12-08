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


(* CR mshinwell: the definitions alias_name_mode_at_least and
   aliases_of_simple write out, in the model's operations, the
   function aliases_of_simple of
   middle_end/flambda2/types/env/typing_env.ml (1034-1043; Git blob
   ce7f7761fa8979c61e38a23991a455cb51adfd87), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The remainder is
   written for these proofs: the statements and the comments. The head
   above is the MIT head of this folder. For this mixed file, which
   notice should it carry: the donor's head, this one, or both with
   separately scoped notices? The place of the two definitions in the
   model is types/env/FlambdaTypingEnv.v, which has the donor's head. *)

(* This file writes the compiler's [Typing_env.aliases_of_simple]
   (middle_end/flambda2/types/env/typing_env.ml) in the model and states
   three facts about it, proved in FlambdaModelAliasesOfSimpleProofs.v. It
   names no file of the Rocq text of Simplify. README.md explains the terms
   model and Rocq text of Simplify.

   When all the arms of a [Switch] go to one continuation, Simplify looks for
   an alias that all the arms have at an argument position: for an argument
   that is a symbol or a constant other than poison, [find_all_aliases]
   (middle_end/flambda2/simplify/simplify_switch_expr.ml) calls the function
   at the normal name mode. The statements say what the set holds; that at
   the normal name mode its variables may occur in terms; and that, if the
   input is a symbol, a constant or a variable that may occur in terms, each
   member then has the input's value in every state that satisfies the
   environment. They assume neither that the aliases are consistent nor that
   the environment is well formed. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* An alias passes if its name mode is at least [min_name_mode]. [None] is
   the compiler's fatal error on an unbound variable. The model has one unit;
   the compiler gives imported variables [In_types] without a lookup. *)
Definition alias_name_mode_at_least (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (alias : simple) : option bool :=
  match Typing_env.binding_time_and_mode_of_simple tenv alias with
  | None => None
  | Some binding_time_and_mode =>
    Some
      match
        Name_mode.compare_partial_order
          (Binding_time.With_name_mode.name_mode binding_time_and_mode)
          min_name_mode
      with
      | None => false
      | Some c => 0 <=? c
      end
  end.

(* The aliases of [simple] that pass the test, or [None] if a name of the set
   is an unbound variable. A variable bound from [Binding_time.earliest_var]
   up to before [Typing_env.min_binding_time] is tested at [In_types]. *)
Definition aliases_of_simple (tenv : Typing_env.t)
    (min_name_mode : Name_mode.t) (simple : simple)
    : option Aliases.Alias_set.t :=
  let aliases := Aliases.get_aliases (Typing_env.aliases tenv) simple in
  let test (alias : FlambdaIdentifiers.simple) : option bool :=
    alias_name_mode_at_least tenv min_name_mode alias
  in
  if
    forallb
      (fun name =>
         match test (simple_of_name name) with
         | Some _ => true
         | None => false
         end)
      (Aliases.Alias_set.set_names aliases)
  then
    Some
      (Aliases.Alias_set.filter aliases
         (fun alias =>
            match test alias with
            | Some passes => passes
            | None => false
            end))
  else None.

(* The set holds exactly the aliases of [s] that pass the test. *)
Definition aliases_of_simple_has_statement : Prop :=
  ∀ (tenv : Typing_env.t) (min_name_mode : Name_mode.t) (s a : simple)
    (set : Aliases.Alias_set.t),
    aliases_of_simple tenv min_name_mode s = Some set ->
    (alias_set_has set a
     <-> alias_set_has (Aliases.get_aliases (Typing_env.aliases tenv) s) a
         ∧ alias_name_mode_at_least tenv min_name_mode a = Some true).

(* At the normal name mode, a variable of the set may occur in terms: the
   environment binds it with the normal name mode and it is in scope
   ([in_scope_in_terms]). *)
Definition aliases_of_simple_in_scope_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s : simple) (set : Aliases.Alias_set.t)
    (x : variable),
    aliases_of_simple tenv Name_mode.normal s = Some set ->
    alias_set_has set (Var x) ->
    in_scope_in_terms tenv x.

(* The statement assumes that [s], if it is a variable, may occur in terms.
   At the normal name mode, every member of the set then has the value of [s]
   in every state that satisfies the environment. *)
Definition aliases_of_simple_same_value_statement : Prop :=
  ∀ (tenv : Typing_env.t) (s a : simple) (set : Aliases.Alias_set.t),
    (* CR-someday mshinwell: This premise leaves out the case where [s] is a
       variable that may not occur in terms; [env_satisfies] does not ask the
       machine to bind such a variable. *)
    (∀ x : variable, s = Var x -> in_scope_in_terms tenv x) ->
    aliases_of_simple tenv Name_mode.normal s = Some set ->
    alias_set_has set a ->
    ∀ (statics : static_env) (vars : env),
      env_satisfies tenv statics vars ->
      eval_simple vars a = eval_simple vars s.
