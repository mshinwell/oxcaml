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

(* The theorem here, proved in SimplifyJoinUnknownTypesProofs.v, is about
   [DE.add_parameters_with_unknown_types] (env/Downwards_env.v), called on a
   downwards environment [denv] with neither of its optional arguments, for
   either value of its flag [extra]. Join_points.v calls it so where it makes
   the environment of a handler without a join: it defines each parameter in
   turn and gives it the unknown type of its kind and subkind. README.md
   explains the terms reading, contract, model, declared function and Rocq
   text of Simplify, and the definitions [if_returns] and [typing_env_fits].

   If the function returns, the typing environment of the downwards
   environment that it returns has a reading [tenv'] of which [params_typed]
   holds: [tenv'] keeps [tenv] ([typing_env_kept]) and binds the names that
   [tenv] binds and the parameters, and no other. Under the conditions given
   there, bind the parameters to values of their kinds and subkinds in a
   valuation that satisfies [tenv] strictly; some valuation that satisfies
   [tenv'] strictly agrees with the result on the variables of [tenv'].

   The theorem assumes six groups of contracts. It assumes that [tenv] is a
   reading of the typing environment of [denv] and satisfies [typing_env_fits],
   that the parameters have the readings [params] and [kinds] ([params_read]),
   that they are distinct, and that [tenv] does not bind them. If there is a
   parameter, it assumes that the machine width of [denv] is 64 bits, the only
   width of the contracts about [T.unknown_with_subkind]. Last, it assumes
   [unknown_types_asks], a premise on the declared calls that no contract
   covers. The file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_env.
From Simplify.decl Require Alloc_mode Bound_name Bound_parameter
  Bound_parameters Bound_var Downwards_env Flambda2_types Flambda_kind List
  ListLabels Name Name_mode Target_system.
From SimplifyAgainstModel Require Export SimplifyJoinUseEnvSpec
  SimplifyJoinUnknownTypesContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the calls                                            *)
(* ======================================================================== *)

(* This is the premise on the calls that define the parameters, pair by pair
   with their types, from the typing environment [te]. Wherever the calls that
   make the bound variable of the parameter, its name and its definition in
   [te] return, [equation_keeps] and [equation_adds_no_name] hold of the
   equation of the type on that name, and [fold_asks] holds of the next pair
   from the environment that the equation returns. The calls are those of
   env/Downwards_env.v 1055 to 1059, 917 to 926 and 474 to 475, in their
   order (the OCaml source: simplify/env/downwards_env.ml 499 to 503, 422 to
   426 and 219 to 220). *)
Fixpoint fold_asks (R : readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let equation :=
      fun (te1 : T.Typing_env.t) (nm : Simplify.decl.Name.t) =>
        equation_keeps R te1 nm ty
        /\ equation_adds_no_name R te1 nm ty
        /\ if_returns (T.Typing_env.add_equation te1 nm ty)
             (fun te' => fold_asks R te' params tys)
    in
    if_returns (Simplify.decl.Bound_parameter.var_and_uid param)
      (fun var_and_uid =>
         if_returns
           (Simplify.decl.Bound_var.create (fst var_and_uid)
              (snd var_and_uid) Simplify.decl.Name_mode.normal)
           (fun bv =>
              if_returns (T.kind ty)
                (fun k =>
                   if_returns
                     (Simplify.decl.Bound_name.create_var bv)
                     (fun the_name =>
                        if_returns (T.Typing_env.add_definition te the_name k)
                          (fun te1 =>
                             if_returns
                               (Simplify.decl.Bound_var.var bv)
                               (fun v =>
                                  if_returns (Simplify.decl.Name.var v)
                                    (fun nm => equation te1 nm)))))))
  | _, _ => True
  end.

(* For lists of equal length, [asked] holds of the types made for the
   parameters, in their order, wherever the calls that make them return: for
   each parameter and its allocation mode, the call that gives the kind and
   subkind of the parameter, then [T.unknown_with_subkind] at that mode and
   [width]. The calls are those of env/Downwards_env.v 1094 to 1096, and of
   the OCaml source 520 to 522. *)
Fixpoint types_ask
    (width : Simplify.decl.Target_system.Machine_width.t)
    (params : list Simplify.decl.Bound_parameter.t)
    (modes : list Simplify.decl.Alloc_mode.For_types.t)
    (asked : list T.t -> Prop) {struct params} : Prop :=
  match params, modes with
  | [], [] => asked []
  | param :: params, mode :: modes =>
    if_returns (Simplify.decl.Bound_parameter.kind param)
      (fun ks =>
         if_returns (T.unknown_with_subkind (Some mode) width ks)
           (fun ty =>
              types_ask width params modes (fun tys => asked (ty :: tys))))
  | _, _ => True
  end.

(* This is the premise on the declared calls of the function, which no
   contract covers. Wherever the call that makes an unknown allocation mode
   for each parameter returns (env/Downwards_env.v 1085; the OCaml source:
   517), and the calls that make the types of the parameters return
   ([types_ask], at the machine width of [denv]), [fold_asks] holds from the
   typing environment of [denv]. *)
Definition unknown_types_asks (R : readings) (X : expr_readings)
    (J : join_readings) (denv : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t) : Prop :=
  if_returns
    (Simplify.decl.List.map
       (fun _ : Simplify.decl.Bound_parameter.t =>
          Simplify.decl.Alloc_mode.For_types.unknown tt)
       (params_of J params'))
    (fun modes =>
       types_ask
         (Simplify.env.Downwards_env.machine_width (de_text X denv))
         (params_of J params') modes
         (fun tys =>
            fold_asks R (denv_typing_env X denv) (params_of J params') tys)).

(* ======================================================================== *)
(* 2. What the function gives                                               *)
(* ======================================================================== *)

(* [tenv'] keeps [tenv] ([typing_env_kept], FlambdaMeetKeepsSpec.v). It binds
   the names that [tenv] binds and the parameters, and no other, and a simple
   is a member of it at the normal name mode exactly when it is a parameter or
   a member of [tenv] at that mode. Take a valid static environment and a
   valuation that satisfies [tenv] strictly, with no immediate under a
   [Get_tag] relation of [tenv] ([tags_of_blocks]). Bind the parameters in it
   to values of the kinds and subkinds [kinds] ([bind_params]). Then some
   valuation agrees with the result on the variables that [tenv'] binds
   ([extended_from]), satisfies [tenv'] strictly and has [tags_of_blocks] for
   [tenv']. *)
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
    forall (extra : bool) (denv : Simplify.decl.Downwards_env.t)
      (params' : Simplify.decl.Bound_parameters.t) (tenv : Typing_env.t)
      (params : list variable) (kinds : list (flambda_kind * param_subkind)),
      env_reads R (denv_typing_env X denv) tenv ->
      (* CR-someday mshinwell: This premise leaves out parameters whose kind
         and subkind have no reading in the model ([subkind_of]). *)
      params_read X J params' params kinds ->
      typing_env_fits tenv ->
      NoDup params ->
      Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
      (* CR-someday mshinwell: This premise leaves out runs with a parameter
         on a machine whose width is not 64 bits. *)
      (params <> [] ->
       Simplify.env.Downwards_env.machine_width (de_text X denv)
       = Simplify.decl.Target_system.Machine_width.mk_Sixty_four) ->
      unknown_types_asks R X J denv params' ->
      (* CR-someday mshinwell: The statement leaves out calls with allocation
         modes or a name mode; Simplify_set_of_closures.v calls the function
         with allocation modes. *)
      if_returns
        (Simplify.decl.Downwards_env.add_parameters_with_unknown_types
           extra None None denv params')
        (fun denv' =>
           exists tenv' : Typing_env.t,
             env_reads R (denv_typing_env X denv') tenv'
             /\ params_typed tenv params kinds tenv').
