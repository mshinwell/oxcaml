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

(* THE EQUATIONS ON THE PARAMETERS OF A CONTINUATION AT A USE: the
   statement of [add_equations_on_params] of Simplify (Join_points.v),
   the loop that gives each parameter, in the environment of a use, the
   type of its argument met with the unknown type of its subkind.

   THE STATEMENT. Under the readings (SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v, SimplifyJoinReadingsSpec.v), the two
   groups of contracts that it shows and ALL THE PREMISES OF THE
   STATEMENT: if the environment reads as [tenv], the parameters as
   [params] and [kinds], and the types as aliases of the arguments
   [args], then, IF THE FUNCTION RETURNS, the environment returned
   reads as an environment [tenv'] of the model that has
   [equations_added]: [tenv'] keeps [tenv]; the same simples may occur
   in terms; and a valuation OF WHICH FOUR THINGS ARE SUPPOSED gives a
   valuation that agrees with it on what [tenv] knew, satisfies [tenv']
   strictly, and in which no name under a [Get_tag] relation of [tenv']
   holds an immediate. THE FOUR THINGS SUPPOSED OF THE VALUATION: the
   static environment is valid; the valuation satisfies [tenv]
   strictly; no name under a [Get_tag] relation of [tenv] holds an
   immediate in it; and each parameter holds in it the value of its
   argument, which is of the kind of the parameter and of its subkind.

   WHAT NO CONTRACT COVERS IS A PREMISE THAT THE STATEMENT SHOWS:
   - the environment fits, it knows the parameters, and the type of
     each argument fits it and is of the kind of its parameter
     ([equations_inputs_fit]): so ill-kinded code is shut out, and
     there are as many types as parameters;
   - WHAT IS ASKED OF THE CALLS OF THE LOOP ([loop_asks]). IT IS NO
     RECORD OF ONE RUN: of each call that the loop makes, from the
     environment that the call before it answered, it asks a property
     WHEREVER THAT CALL RETURNS, with every fuel and from every state.
     It does not say that a call returns, nor that the loop ends. The
     properties: where the loop asks an environment the width of the
     machine, the answer is the 64-bit one; and THE ENVIRONMENT AFTER
     EACH MEET AND EACH EQUATION STILL FITS ([meet_keeps] and
     [equation_keeps] of SimplifyTypingEnvContractsSpec.v, for that
     call): no field claims what a meet with the unknown type of a
     subkind keeps, nor what an equation keeps, and of a meet of
     several cases it is known false of the compiler under the flag of
     the n-way join.
     THE WIDTH IS ASKED ONLY WHERE THE LOOP ASKS IT: for a parameter
     whose subkind says something. A loop over no parameter, or over
     parameters of which none has such a subkind, is not shut out on a
     32-bit build.

   WHERE A MEET OF THE LOOP ANSWERS [Bottom] the compiler gives the
   parameter the bottom type, and the statement holds there too: the
   environment returned reads and keeps [tenv], and, by the claim of a
   meet that is bottom, NO VALUATION HAS THE FOUR THINGS SUPPOSED. That
   is said of those valuations only, not of every run of the compiler
   in which a meet answers [Bottom].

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
   state is validated by it. OUTSIDE, by the premises: a use whose
   arguments have types that are not aliases of simples, as the use
   that a call records for its exception continuation has, and for
   its return continuation where the result types of the callee are
   not known and the callee returns at least one value; a loop that
   asks the width of the machine where it is not of 64 bits; a loop
   of which a meet or an equation answers, from some state, an
   environment that does not fit.)

   NOT SAID: that the function returns (it stops where there are more
   parameters than types). NOR THAT [tenv'] KNOWS NO VARIABLE THAT
   [tenv] DID NOT (a meet of the loop may define a variable that exists
   only in types), which the join asks of a use. THE LIMITS of every
   theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   The proofs are in SimplifyJoinEquationsProofs.v. This file follows
   no file of the compiler; [loop_asks] names, in their order, the
   calls of the loop in the Rocq text of Simplify (Join_points.v 389 to
   437; the OCaml original: simplify/join_points.ml 267 to 301).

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
Require SimplifyPort.Join_points.
From SimplifyPort.decl Require Bound_parameter Bound_parameters
  Flambda2_types Flambda_kind Name Or_bottom Target_system.
From SimplifyPortAgainstModel Require Export SimplifyJoinContractsSpec
  SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises on the inputs                                            *)
(* ======================================================================== *)

(* The inputs are such as the claims of a meet and of an equation speak
   of: the environment fits; it knows each parameter; and each type,
   as it reads, fits the environment and is of the kind of the
   parameter at its place. *)
Definition equations_inputs_fit (R : readings) (tenv : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (tys : list T.t) : Prop :=
  typing_env_fits tenv
  /\ Forall (fun x => Typing_env.mem None tenv (Name_var x) = true) params
  /\ Forall2
       (fun ty k =>
          forall t : flambda_type,
            type_reads R ty t -> type_fits tenv t /\ kind t = fst k)
       tys kinds.

(* WHAT IS ASKED OF THE CALLS OF THE LOOP: A PREMISE, NOT COVERED BY A
   CONTRACT. It follows the loop, parameter by parameter (Join_points.v,
   [add_equations_on_params]), and speaks of the calls that the loop
   makes and of no other. IT IS NO RECORD OF ONE RUN: each property is
   asked of a call wherever that call returns, with every fuel and from
   every state ([if_returns]), and the calls that follow are asked from
   whatever it returns. It does not say that a call returns. For a
   parameter whose subkind says something: the environment answers the
   64-bit width (the claims of [T.unknown_with_subkind] are of that
   width only; of another parameter the width is not asked); the meet
   of the unknown type of the subkind with the type of the argument
   keeps ([meet_keeps]); then the equation on the name of the parameter
   (of the type answered, or of the bottom type where the meet is
   [Bottom]) keeps ([equation_keeps]). For another parameter, the
   equation of the type of the argument keeps. And so on, from the
   environment that the equation answers. *)
Fixpoint loop_asks (R : readings) (te : T.Typing_env.t)
    (params : list SimplifyPort.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t)
        (ty1 : T.t) =>
        equation_keeps R te1 nm ty1
        /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
             (fun te' => loop_asks R te' params tys)
    in
    if_returns (SimplifyPort.decl.Bound_parameter.name param)
      (fun nm =>
         if_returns (SimplifyPort.decl.Bound_parameter.kind param)
           (fun ks =>
              if_returns (K.With_subkind.has_useful_subkind_info ks)
                (fun useful =>
                   if useful
                   then
                     if_returns (K.With_subkind.kind ks)
                       (fun raw_kind =>
                          if_returns (T.Typing_env.machine_width te)
                            (fun width =>
                               width
                               = SimplifyPort.decl.Target_system
                                 .Machine_width.mk_Sixty_four
                               /\ if_returns
                                    (T.unknown_with_subkind None width ks)
                                    (fun ty_kind =>
                                       meet_keeps R te ty_kind ty
                                       /\ if_returns
                                            (T.meet te ty_kind ty)
                                            (fun answer =>
                                               match answer with
                                               | SimplifyPort.decl.Or_bottom
                                                 .Bottom =>
                                                 if_returns
                                                   (T.bottom raw_kind)
                                                   (fun ty_bottom =>
                                                      step te nm ty_bottom)
                                               | SimplifyPort.decl.Or_bottom
                                                 .Ok (meet_ty, te1) =>
                                                 step te1 nm meet_ty
                                               end))))
                   else step te nm ty)))
  | _, _ => True
  end.

(* ======================================================================== *)
(* 2. What the loop gives                                                   *)
(* ======================================================================== *)

(* Each parameter holds, in the valuation, the value of its argument,
   and that value is of the kind of the parameter and of its
   subkind. *)
Definition params_hold (statics : static_env) (valuation : env)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (args : list simple) : Prop :=
  exists vs : list value,
    eval_simples valuation args = Some vs
    /\ Forall2 (fun x v => lookup x valuation = Some v) params vs
    /\ map kind_of_value vs = map fst kinds
    /\ values_of_subkinds statics vs (map snd kinds) = true.

(* WHAT THE LOOP MAKES OF AN ENVIRONMENT. [tenv'] keeps [tenv]
   ([typing_env_kept], rocq/types/meet/FlambdaMeetKeepsSpec.v); the
   same simples may occur in terms; and a valuation of which four
   things are supposed (the static environment is valid; it satisfies
   [tenv] strictly; no name under a [Get_tag] relation of [tenv] holds
   an immediate in it; the parameters hold the values of the
   arguments, [params_hold]) gives a valuation that agrees with it on
   what [tenv] knew, satisfies [tenv'] strictly and in which no name
   under a [Get_tag] relation of [tenv'] holds an immediate. *)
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
      (params' : SimplifyPort.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      env_reads R te tenv ->
      params_read X J params' params kinds ->
      arg_types_read R tys args ->
      equations_inputs_fit R tenv params kinds tys ->
      loop_asks R te (params_of J params') tys ->
      if_returns
        (SimplifyPort.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun te' =>
           exists tenv' : Typing_env.t,
             env_reads R te' tenv'
             /\ equations_added tenv params kinds args tenv').
