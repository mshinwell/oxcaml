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

(* The two theorems here, proved in SimplifyJoinUseEnvProofs.v, are about
   Join_points.v of the Rocq text of Simplify, where it makes the
   environment of a use of a continuation. README.md explains the terms
   reading, contract, model, Rocq text of Simplify, [typing_env_fits] and
   [typing_env_kept], and which join and which meet are meant.

   [add_equations_on_params_names_statement] is a second statement of the
   loop [add_equations_on_params], with the premise [loop_adds_no_name] added
   to those of the first (SimplifyJoinEquationsSpec.v). If the loop returns,
   the environment returned has a reading with [equations_added] that binds
   no name that [tenv], the reading of the given one, does not. The model's
   join is stated for uses that bind the source's variables and no other.

   [compute_use_env_with_ids_statement]: from the environment recorded with a
   use, the function sets the replay history, defines the parameters of the
   continuation (SimplifyJoinDefineSpec.v) and, by the loop, adds an equation
   for each parameter, meeting the argument type with the type of the
   parameter's subkind when the subkind gives useful information. The theorem
   assumes eight groups of contracts and premises including [use_inputs_fit]
   and [use_asks]. If the function returns, the typing environment of the
   downwards environment returned has a reading with [use_made].

   [loop_adds_no_name] follows the calls of the loop in Join_points.v lines
   389 to 437, and [use_asks] follows two calls in lines 453 to 455
   (simplify/join_points.ml 305 to 315). *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Bound_parameter Bound_parameters
  Downwards_env Flambda2_types Flambda_kind Name One_continuation_use
  Or_bottom Replay_history.
From SimplifyAgainstModel Require Export SimplifyJoinEquationsSpec
  SimplifyJoinDefineSpec SimplifyJoinUseEnvContractsSpec
  FlambdaModelJoinExitsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. No new name: the second statement of the loop                         *)
(* ======================================================================== *)

(* Every name that [tenv'] binds, whatever its name mode, [tenv] binds. *)
Definition no_new_name (tenv tenv' : Typing_env.t) : Prop :=
  forall n : name,
    Typing_env.mem None tenv' n = true -> Typing_env.mem None tenv n = true.

(* For every reading of the environment given to [T.meet] and every
   reading of the one that it answers with [Ok], [no_new_name] holds. *)
(* CR-someday mshinwell: This premise leaves out a loop with a meet that
   defines variables that exist only in types, as a meet of several cases
   can do under the flag of the n-way join (SimplifyTypingEnvContractsSpec.v,
   item 2 of its head comment). *)
Definition meet_adds_no_name (R : readings) (te : T.Typing_env.t)
    (ty1 ty2 : T.t) : Prop :=
  if_returns (T.meet te ty1 ty2)
    (fun answer =>
       forall (ty : T.t) (te' : T.Typing_env.t) (tenv tenv' : Typing_env.t),
         answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         no_new_name tenv tenv').

(* The same property of what [T.Typing_env.add_equation] answers. *)
Definition equation_adds_no_name (R : readings) (te : T.Typing_env.t)
    (nm : Simplify.decl.Name.t) (ty : T.t) : Prop :=
  if_returns (T.Typing_env.add_equation te nm ty)
    (fun te' =>
       forall tenv tenv' : Typing_env.t,
         env_reads R te tenv ->
         env_reads R te' tenv' ->
         no_new_name tenv tenv').

(* A premise on the calls of the loop, which follows them as [loop_asks]
   does: wherever a call returns, the next meet and equation are asked
   [meet_adds_no_name] and [equation_adds_no_name]. No contract covers this
   premise, and no statement of the tree gives it of a call of the
   compiler. *)
Fixpoint loop_adds_no_name (R : readings) (te : T.Typing_env.t)
    (params : list Simplify.decl.Bound_parameter.t) (tys : list T.t)
    {struct params} : Prop :=
  match params, tys with
  | param :: params, ty :: tys =>
    let step :=
      fun (te1 : T.Typing_env.t) (nm : Simplify.decl.Name.t)
        (ty1 : T.t) =>
        equation_adds_no_name R te1 nm ty1
        /\ if_returns (T.Typing_env.add_equation te1 nm ty1)
             (fun te' => loop_adds_no_name R te' params tys)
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
                               if_returns
                                 (T.unknown_with_subkind None width ks)
                                 (fun ty_kind =>
                                    meet_adds_no_name R te ty_kind ty
                                    /\ if_returns (T.meet te ty_kind ty)
                                         (fun answer =>
                                            match answer with
                                            | Simplify.decl.Or_bottom
                                              .Bottom =>
                                              if_returns (T.bottom raw_kind)
                                                (fun ty_bottom =>
                                                   step te nm ty_bottom)
                                            | Simplify.decl.Or_bottom.Ok
                                                (meet_ty, te1) =>
                                              step te1 nm meet_ty
                                            end))))
                   else step te nm ty)))
  | _, _ => True
  end.

Definition add_equations_on_params_names_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    forall (te : T.Typing_env.t) (is_recursive : bool)
      (params' : Simplify.decl.Bound_parameters.t) (tys : list T.t)
      (tenv : Typing_env.t) (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (args : list simple),
      env_reads R te tenv ->
      params_read X J params' params kinds ->
      arg_types_read R tys args ->
      equations_inputs_fit R tenv params kinds tys ->
      loop_asks R te (params_of J params') tys ->
      loop_adds_no_name R te (params_of J params') tys ->
      if_returns
        (Simplify.Join_points.add_equations_on_params te is_recursive
           params' tys)
        (fun te' =>
           exists tenv' : Typing_env.t,
             env_reads R te' tenv'
             /\ equations_added tenv params kinds args tenv'
             /\ no_new_name tenv tenv').

(* ======================================================================== *)
(* 2. The environment of a use                                              *)
(* ======================================================================== *)

(* The static environment is valid, no name under a [Get_tag] relation of
   the environment holds an immediate in the valuation ([tags_of_blocks]),
   and the static environment and the value of each variable that the
   environment binds are in range ([known_in_range]). *)
Definition use_good : Typing_env.t -> static_env -> env -> Prop :=
  fun (tenv : Typing_env.t) (statics : static_env) (valuation : env) =>
    statics_valid statics
    /\ tags_of_blocks valuation tenv
    /\ known_in_range tenv statics valuation.

(* [typing_env_fits] holds of the environment of the use; the parameters
   are distinct and it binds none of them; each argument may occur in terms
   under it; and [tys] and [kinds] have the same length. Each reading of an
   argument type fits the environment ([type_fits]) and has the raw kind at
   the corresponding position in [kinds]. No contract covers this premise,
   and no statement of the tree gives it of a call of the compiler. *)
Definition use_inputs_fit (R : readings) (tenv_use : Typing_env.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (args : list simple) (tys : list T.t) : Prop :=
  typing_env_fits tenv_use
  /\ NoDup params
  /\ Forall (fun x => Typing_env.mem None tenv_use (Name_var x) = false)
       params
  /\ Forall
       (fun s =>
          Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
            tenv_use s
          = true)
       args
  /\ Forall2
       (fun ty k =>
          forall t : flambda_type,
            type_reads R ty t -> type_fits tenv_use t /\ kind t = fst k)
       tys kinds.

(* Wherever [DE.with_replay_history] returns on the environment of the
   use, and [DE.define_parameters] then returns, the loop is asked
   [loop_asks] and [loop_adds_no_name] from the typing environment of the
   downwards environment that [DE.define_parameters] returns. No contract
   covers this premise, and no statement of the tree gives it of a call of
   the compiler. *)
Definition use_asks (R : readings) (X : expr_readings) (J : join_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (params' : Simplify.decl.Bound_parameters.t)
    (use : Simplify.decl.One_continuation_use.t) : Prop :=
  if_returns
    (Simplify.decl.Downwards_env.with_replay_history replay
       (Simplify.env.One_continuation_use.env (ocu_text X use)))
    (fun denv1 =>
       if_returns
         (Simplify.decl.Downwards_env.define_parameters false denv1
            params')
         (fun denv2 =>
            loop_asks R (denv_typing_env X denv2) (params_of J params')
              (Simplify.env.One_continuation_use.arg_types
                 (ocu_text X use))
            /\ loop_adds_no_name R (denv_typing_env X denv2)
                 (params_of J params')
                 (Simplify.env.One_continuation_use.arg_types
                    (ocu_text X use)))).

(* [tenv'] keeps [tenv_use]. The names that it binds, whatever their name
   mode, and the simples that may occur in terms under it, are those of
   [tenv_use] and the parameters. For every handler whose parameters have
   the kinds and subkinds [kinds], it is shown of the use with [use_good]
   ([use_shown], FlambdaModelJoinExitsSpec.v). *)
Definition use_made (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv_use : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv_use tenv'
  /\ (forall n : name,
        Typing_env.mem None tenv' n = true <->
        (exists x : variable, In x params /\ n = Name_var x)
        \/ Typing_env.mem None tenv_use n = true)
  /\ (forall s : simple,
        Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
          tenv' s
        = true <->
        (exists x : variable, In x params /\ s = Var x)
        \/ Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
             tenv_use s
           = true)
  /\ forall metadata : handler_metadata,
       hm_params_kinds metadata = map fst kinds ->
       hm_params_subkinds metadata = map snd kinds ->
       use_shown good use_good params metadata (tenv_use, args) tenv'.

(* [good] is any property of a start that gives [use_good]. *)
Definition compute_use_env_with_ids_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (replay : option (Simplify.decl.Replay_history.t * bool))
        (is_recursive : bool)
        (params' : Simplify.decl.Bound_parameters.t)
        (use : Simplify.decl.One_continuation_use.t)
        (tenv_use : Typing_env.t) (args : list simple)
        (params : list variable)
        (kinds : list (flambda_kind * param_subkind)),
        (* CR-someday mshinwell: By [arg_types_read], this premise asks that
           each argument type have a reading that is an alias of the
           argument. It leaves out the use that a call records for its
           exception continuation, and the use for its return continuation
           where the result types of the callee are not known and the callee
           returns at least one value. *)
        use_reads R X use (tenv_use, args) ->
        params_read X J params' params kinds ->
        use_inputs_fit R tenv_use params kinds args
          (Simplify.env.One_continuation_use.arg_types (ocu_text X use)) ->
        use_asks R X J replay params' use ->
        if_returns
          (Simplify.Join_points.compute_use_env_with_ids replay
             is_recursive params' use)
          (fun '(T3 denv' _ _) =>
             exists tenv' : Typing_env.t,
               env_reads R (denv_typing_env X denv') tenv'
               /\ use_made good tenv_use params kinds args tenv').
