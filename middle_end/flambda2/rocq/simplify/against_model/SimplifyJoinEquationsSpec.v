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

(* The theorem here, proved in SimplifyJoinEquationsProofs.v, is about
   [add_equations_on_params] (Join_points.v), the loop of Simplify that adds
   an equation for each parameter of a continuation at a use. Where the
   subkind of the parameter has useful information, the loop first meets
   the type of the argument with the unknown type of that subkind. README.md
   explains the terms reading, contract, model and Rocq text of Simplify,
   and, at "which join and which meet", the join and meet meant here.

   If the loop returns an environment, that environment has a reading
   [tenv'] such that [equations_added] holds: [tenv'] keeps [tenv], and a
   valuation that satisfies [tenv] strictly, in which each parameter holds
   the value of its argument, gives one that satisfies [tenv'] strictly,
   under the conditions that [equations_added] states.

   The theorem assumes the groups of contracts [environments]
   (SimplifyTypingEnvContractsSpec.v) and [parameters]
   (SimplifyJoinContractsSpec.v). It assumes that [tenv] is a reading of the
   environment given, that the parameters have the readings [params] and
   [kinds] ([params_read]), and that each argument type has a reading that
   is an alias of the simple at its place in [args] ([arg_types_read]). It
   also assumes [equations_inputs_fit] and [loop_asks], below.

   This file follows no file of the compiler. [loop_asks] names the calls
   of the loop in their order in the Rocq text of Simplify (Join_points.v
   389 to 437; the OCaml original: simplify/join_points.ml 267 to 301). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points.
From Simplify.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Or_bottom Target_system.
From SimplifyAgainstModel Require Export SimplifyJoinContractsSpec
  SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises on the inputs                                            *)
(* ======================================================================== *)

(* The inputs of the loop: [typing_env_fits] holds of [tenv], [tenv] binds
   each parameter, and each reading of each type fits [tenv] and has the
   kind of its parameter. *)
Definition equations_inputs_fit (R : readings) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (tys : list T.t) : Prop :=
  typing_env_fits tenv
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = true) params
  (* CR-someday mshinwell: This conjunct leaves out inputs in which the
     numbers of argument types and of parameters differ, or a reading of an
     argument type does not fit [tenv] or has another kind than its
     parameter. *)
  /\ Forall2
       (fun ty k =>
          forall t : flambda_type,
            type_reads R ty t -> type_fits tenv t /\ kind t = fst k)
       tys kinds.

(* The premises on the calls of the loop, each asked by [if_returns]: every
   equation has [equation_keeps], and at a parameter whose subkind has useful
   information the width is 64 bits and the meet has [meet_keeps]. *)
Fixpoint loop_asks (R : readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : Simplify.decl.Name.t)
        (ty1 : T.t) =>
        (* CR-someday mshinwell: This conjunct and [meet_keeps] below leave
           out runs in which an equation or a meet of the loop does not keep
           the environment given. Under the flag of the n-way join, some
           meets with a type of several cases are known not to keep it (the
           head of SimplifyTypingEnvContractsSpec.v, point 2). *)
        equation_keeps R te1 nm ty1
        /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
             (fun te' => loop_asks R te' params tys)
    in
    if_returns (Simplify.decl.Bound_parameter.name param)
      (fun nm =>
         if_returns (Simplify.decl.Bound_parameter.kind param)
           (fun ks =>
              if_returns (K.With_subkind.has_useful_subkind_info ks)
                (fun useful =>
                   if useful
                   then
                     if_returns (K.With_subkind.kind ks)
                       (fun raw_kind =>
                          if_returns (T.Typing_env.machine_width te)
                            (fun width =>
                               (* CR-someday mshinwell: This conjunct
                                  leaves out runs whose machine width is
                                  not 64 bits, at a parameter for which
                                  [has_useful_subkind_info] is true. *)
                               width
                               = Simplify.decl.Target_system
                                 .Machine_width.mk_Sixty_four
                               /\ if_returns
                                    (T.unknown_with_subkind None width ks)
                                    (fun ty_kind =>
                                       meet_keeps R te ty_kind ty
                                       /\ if_returns
                                            (T.meet te ty_kind ty)
                                            (fun answer =>
                                               match answer with
                                               | Simplify.decl.Or_bottom
                                                 .Bottom =>
                                                 if_returns
                                                   (T.bottom raw_kind)
                                                   (fun ty_bottom =>
                                                      step te nm ty_bottom)
                                               | Simplify.decl.Or_bottom
                                                 .Ok (meet_ty, te1) =>
                                                 step te1 nm meet_ty
                                               end))))
                   else step te nm ty)))
  | _, _ => True
  end.

(* ======================================================================== *)
(* 2. What the loop gives                                                   *)
(* ======================================================================== *)

(* Each parameter holds, in the valuation, the value of its argument, and
   that value is of the kind of the parameter and of its subkind. *)
Definition params_hold (statics : static_env) (valuation : env)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (args : list simple) : Prop :=
  exists vs : list value,
    eval_simples valuation args = Some vs
    /\ Forall2 (fun x v => lookup x valuation = Some v) params vs
    /\ map kind_of_value vs = map fst kinds
    /\ values_of_subkinds statics vs (map snd kinds) = true.

(* [tenv'] keeps [tenv] ([typing_env_kept]), and the same simples may occur
   in terms. A valuation under the four premises below gives one that agrees
   with it on the variables that [tenv] binds, satisfies [tenv'] strictly,
   and in which no name under a [Get_tag] relation of [tenv'] holds an
   immediate ([tags_of_blocks]). *)
Definition equations_added (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv'
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv s)
  /\ forall (statics : static_env) (valuation : env),
       statics_valid statics ->
       typing_env_satisfied_strictly statics valuation tenv ->
       tags_of_blocks valuation tenv ->
       params_hold statics valuation params kinds args ->
       exists valuation' : env,
         extended_from tenv valuation valuation'
         /\ typing_env_satisfied_strictly statics valuation' tenv'
         /\ tags_of_blocks valuation' tenv'.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition add_equations_on_params_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      env_reads R te tenv ->
      params_read X J params' params kinds ->
      (* CR-someday mshinwell: This premise leaves out uses whose argument
         types are not aliases of simples, such as the use that a call
         records for its exception continuation, and the use for its return
         continuation where the result types of the callee are not known and
         the callee returns at least one value. *)
      arg_types_read R tys args ->
      equations_inputs_fit R tenv params kinds tys ->
      loop_asks R te (params_of J params') tys ->
      if_returns
        (Simplify.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun te' =>
           exists tenv' : Typing_env.t,
             env_reads R te' tenv'
             /\ equations_added tenv params kinds args tenv').
