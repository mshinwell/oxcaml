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

(* THE PARAMETERS OF A CONTINUATION AT THE UNKNOWN TYPES OF THEIR
   SUBKINDS: the statement of [DE.add_parameters_with_unknown_types]
   of Simplify (its text: env/Downwards_env.v), called with neither of
   its optional arguments, for either value of its flag [extra].
   Join_points.v calls it so where it makes the environment of a
   handler without a join: it defines each parameter, in turn, and
   gives it the unknown type of its kind and subkind.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [equation_terms] of
   [environments] (coverage and conditions: the input environment, which
   fits, with its one variable in its own cache, the name and the type
   of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. The table of reach (a count outside this
   tree, version 8, 27 November 2026) has no row for this function.
   (No run of Simplify on a term is recorded in which the premises
   hold together. What was checked, on states that the tester built:
   selected projections of some premises, as they were observed
   there, one at a time; no premise that is over every fuel and
   state is validated by it. The three fields that had no test have
   one now, on inputs built by hand (a test outside this tree, test
   61, on 27 November 2026). OUTSIDE, by the premises: a parameter
   whose kind with a subkind does not read as one of the model;
   WHERE THERE IS A PARAMETER, a machine that is not of 64 bits (of
   no parameter the statement is of every width). That the
   environment read fits has no test for this function (the table
   decides that premise, from its version 6, for the functions that
   have a row).)

   THE STATEMENT. Under the readings, the six groups of contracts that
   it shows and ALL THE PREMISES OF THE STATEMENT: if the typing
   environment of the downwards environment reads as [tenv], and the
   parameters as [params] and [kinds], then, IF THE FUNCTION RETURNS,
   the typing environment of what it returns reads as an environment
   [tenv'] of the model that has [params_typed]: [tenv'] keeps
   [tenv]; THE NAMES THAT IT KNOWS ARE THOSE OF [tenv] AND THE
   PARAMETERS, AND NO OTHER; the simples that may occur in terms are
   those of [tenv] and the parameters; and a valuation OF WHICH THREE
   THINGS ARE SUPPOSED, with the parameters bound to values of their
   kinds and subkinds, gives a valuation that agrees with it, the
   parameters bound, on what [tenv'] knows, satisfies [tenv']
   strictly, and in which no name under a [Get_tag] relation of
   [tenv'] holds an immediate. THE THREE THINGS SUPPOSED: the static
   environment is valid; the valuation satisfies [tenv] strictly; no
   name under a [Get_tag] relation of [tenv] holds an immediate in it.

   THE ENVIRONMENT [tenv'] IS NOT NAMED: it is not said to be the
   model's environment after its own definitions and equations. What
   the statement says of it is what the claims about
   [TE.add_definition] ([definitions], SimplifyBindingSpec.v), about
   [T.Typing_env.add_equation] and about [T.unknown_with_subkind]
   ([environments], SimplifyTypingEnvContractsSpec.v) say, for each
   parameter in turn.

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS:
   - the environment fits; the parameters are distinct, and the
     environment knows none of them;
   - if there is a parameter, the width of the machine of the
     downwards environment is the 64-bit one (the claims of
     [T.unknown_with_subkind] are of that width only);
   - WHAT IS ASKED OF THE CALLS ([unknown_types_asks]). IT IS NO
     RECORD OF ONE RUN: wherever the call that makes the allocation
     modes returns, and wherever, for each parameter in turn, the two
     calls that make its type return ([types_ask]), and then, for
     each parameter in turn, wherever the calls of its definition
     return, THE ENVIRONMENT AFTER THE EQUATION ON
     THE PARAMETER STILL FITS ([equation_keeps],
     SimplifyTypingEnvContractsSpec.v) AND KNOWS NO NEW NAME
     ([equation_adds_no_name], SimplifyJoinUseEnvSpec.v), with every
     fuel and from every state; and so on, from the environment that
     the equation answers. It does not say that a call returns. No
     field claims what an equation keeps, nor that it defines no
     variable.

   NOT SAID: that the function returns (as for
   [DE.define_parameters], SimplifyJoinDefineSpec.v, an empty stack
   of the variables defined by scope can make it stop). NOR AT WHICH
   KIND [tenv'] HAS EACH PARAMETER. Nothing is said of the function
   called with allocation modes or with a name mode, nor of the other
   fields of the downwards environment. WHAT THE FLAG CHANGES: OF AN
   ENVIRONMENT THAT IS RETURNED, only fields other than the typing
   environment (the replay history, the variables defined by scope);
   AND WHETHER THE FUNCTION RETURNS: with the flag set, the calls on
   the replay history and on the stack of the variables defined by
   scope are not made, so the stop at an empty stack is passed by.
   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinUnknownTypesProofs.v. This file
   follows no file of the compiler; [fold_asks] names, in their
   order, the calls that the Rocq text of Simplify makes for one
   parameter (env/Downwards_env.v 1055 to 1059, 917 to 926 and 474
   to 475; the OCaml original: simplify/env/downwards_env.ml 499 to
   503, 422 to 426 and 219 to 220); [types_ask] names the two calls
   that make the type of one parameter (env/Downwards_env.v 1094 to
   1096; the original: 520 to 522), each as a property of what the
   declared call returns; and [unknown_types_asks] the call that
   makes the allocation modes (env/Downwards_env.v 1085; the
   original: 517). NO PROGRAM OF THE TEXT IS WRITTEN HERE: the
   function that the text gives to [ListLabels.map2] is not named.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_env Flambda2_types Flambda_kind List
  ListLabels Name Name_mode Target_system.
From SimplifyPortAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUnknownTypesContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the calls                                            *)
(* ======================================================================== *)

(* WHAT IS ASKED OF THE CALLS FOR THE PARAMETERS, FROM THE TYPES ON: A
   PREMISE, NOT COVERED BY A CONTRACT. It follows the fold over the
   parameters and their types, pair by pair, and IS NO RECORD OF ONE
   RUN: each property is asked of a call wherever the calls before it
   return, with every fuel and from every state ([if_returns]). It
   does not say that a call returns. The calls for one parameter and
   its type, from the typing environment [te]: the variable of the
   parameter; the bound variable made of it at the normal mode; the
   kind of the type; the bound name of the bound variable; the
   definition in [te]; the variable of the bound variable; its name.
   Then the equation of the type on that name, in the environment
   that the definition answered, is asked [equation_keeps] and
   [equation_adds_no_name]; and the next pair is asked from the
   environment that the equation answers. *)
Fixpoint fold_asks (R : readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let equation :=
      fun (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) =>
        equation_keeps R te1 nm ty
        /\ equation_adds_no_name R te1 nm ty
        /\ if_returns (T.Typing_env.add_equation te1 nm ty)
             (fun te' => fold_asks R te' params tys)
    in
    if_returns (SimplifyPort.decl.Bound_parameter.var_and_uid param)
      (fun var_and_uid =>
         if_returns
           (SimplifyPort.decl.Bound_var.create (fst var_and_uid)
              (snd var_and_uid) SimplifyPort.decl.Name_mode.normal)
           (fun bv =>
              if_returns (T.kind ty)
                (fun k =>
                   if_returns
                     (SimplifyPort.decl.Bound_name.create_var bv)
                     (fun the_name =>
                        if_returns (T.Typing_env.add_definition te the_name k)
                          (fun te1 =>
                             if_returns
                               (SimplifyPort.decl.Bound_var.var bv)
                               (fun v =>
                                  if_returns (SimplifyPort.decl.Name.var v)
                                    (fun nm => equation te1 nm)))))))
  | _, _ => True
  end.

(* WHAT IS ASKED OF THE TYPES MADE for the parameters and their
   allocation modes, pair by pair, at a width: A PART OF THE PREMISE
   BELOW. Wherever the call that gives the kind with a subkind of a
   parameter returns, and wherever the call that then gives the
   unknown type of it, at the mode and the width, returns, the same
   is asked of the pairs after it; and [asked] is asked of the types
   that the calls returned, in the order of the parameters. For two
   lists of two lengths it asks nothing. It does not say that a call
   returns. *)
Fixpoint types_ask
    (width : SimplifyPort.decl.Target_system.Machine_width.t)
    (params : list SimplifyPort.decl.Bound_parameter.t)
    (modes : list SimplifyPort.decl.Alloc_mode.For_types.t)
    (asked : list T.t -> Prop) {struct params} : Prop :=
  match params, modes with
  | [], [] => asked []
  | param :: params, mode :: modes =>
    if_returns (SimplifyPort.decl.Bound_parameter.kind param)
      (fun ks =>
         if_returns (T.unknown_with_subkind (Some mode) width ks)
           (fun ty =>
              types_ask width params modes (fun tys => asked (ty :: tys))))
  | _, _ => True
  end.

(* WHAT IS ASKED OF THE CALLS OF THE FUNCTION: A PREMISE, NOT COVERED
   BY A CONTRACT. IT IS NO RECORD OF ONE RUN. Wherever the call that
   makes one unknown allocation mode for each parameter returns, and
   wherever, for each parameter and its mode in turn, the two calls
   that make its type return ([types_ask], at the width of the
   machine of the downwards environment), the fold over the
   parameters and those types, from the typing environment of the
   downwards environment, is asked [fold_asks]. It does not say that
   a call returns. *)
Definition unknown_types_asks (R : readings) (X : expr_readings)
    (J : join_readings) (denv : SimplifyPort.decl.Downwards_env.t)
    (params' : SimplifyPort.decl.Bound_parameters.t) : Prop :=
  if_returns
    (SimplifyPort.decl.List.map
       (fun _ : SimplifyPort.decl.Bound_parameter.t =>
          SimplifyPort.decl.Alloc_mode.For_types.unknown tt)
       (params_of J params'))
    (fun modes =>
       types_ask
         (SimplifyPort.env.Downwards_env.machine_width (de_text X denv))
         (params_of J params') modes
         (fun tys =>
            fold_asks R (denv_typing_env X denv) (params_of J params') tys)).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* WHAT THE FUNCTION MAKES OF AN ENVIRONMENT. [tenv'] keeps [tenv]
   ([typing_env_kept], rocq/types/meet/FlambdaMeetKeepsSpec.v). It
   knows, at any name mode, the names that [tenv] knows and the
   parameters, and no other. The simples that may occur in terms are
   those that could and the parameters. And a valuation of which three
   things are supposed (the static environment is valid; it satisfies
   [tenv] strictly; no name under a [Get_tag] relation of [tenv] holds
   an immediate in it), with the parameters bound to values of the
   kinds and of the subkinds [kinds], one for one ([bind_params],
   rocq/semantics/FlambdaSemanticsSpec.v), gives a valuation that
   gives each variable that [tenv'] knows the value that the first,
   parameters bound, gives it ([extended_from],
   rocq/types/meet/FlambdaMeetSpec.v), satisfies [tenv'] strictly, and
   in which no name under a [Get_tag] relation of [tenv'] holds an
   immediate. *)
Definition params_typed (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (tenv' : Typing_env.t)
    : Prop :=
  typing_env_kept tenv tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv s
           = true)
  /\ forall (statics : static_env) (valuation valuation' : env)
       (vs : list value),
       statics_valid statics ->
       typing_env_satisfied_strictly statics valuation tenv ->
       tags_of_blocks valuation tenv ->
       map kind_of_value vs = map fst kinds ->
       values_of_subkinds statics vs (map snd kinds) = true ->
       bind_params params vs valuation = Some valuation' ->
       exists valuation_typed : env,
         extended_from tenv' valuation' valuation_typed
         /\ typing_env_satisfied_strictly statics valuation_typed tenv'
         /\ tags_of_blocks valuation_typed tenv'.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition add_parameters_unknown_types_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    unknown_types_texts X ->
    two_lists ->
    forall (extra : bool) (denv : SimplifyPort.decl.Downwards_env.t)
      (params' : SimplifyPort.decl.Bound_parameters.t) (tenv : Typing_env.t)
      (params : list variable) (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X denv) tenv ->
      params_read X J params' params kinds ->
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      (params <> [] ->
       SimplifyPort.env.Downwards_env.machine_width (de_text X denv)
       = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four) ->
      unknown_types_asks R X J denv params' ->
      if_returns
        (SimplifyPort.decl.Downwards_env.add_parameters_with_unknown_types
           extra None None denv params')
        (fun denv' =>
           exists tenv' : Typing_env.t,
             env_reads R (denv_typing_env X denv') tenv'
             /\ params_typed tenv params kinds tenv').
