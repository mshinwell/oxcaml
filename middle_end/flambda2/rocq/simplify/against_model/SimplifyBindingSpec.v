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


(* The theorem here, proved in SimplifyBindingProofs.v, is about
   [DA.add_variable], by which Simplify gives the variable of a result its
   type before the body of its [Let]. README.md explains the terms reading,
   contract, claim of text, the accumulator, [binding_keeps] and
   [typing_env_fits]. Files are named from middle_end/flambda2/.

   If [DA.add_variable] returns an accumulator, it has a reading [tenv']
   such that [let_starts] holds (FlambdaModelExitsSpec.v): if the defining
   expression [d] runs in range from a [good] start under [tenv] to a value
   of the [Let]'s kind, a [good'] start under [tenv'] exists with the
   variable bound to that value.

   Its text defines the variable in the typing environment, then adds the
   equation of its type. The theorem assumes the claims of text
   [binding_texts] and the groups [texts], [definitions], about the
   definition, and [environments] (SimplifyTypingEnvContractsSpec.v), about
   the equation; the fields of [binding_texts] and [definitions] are
   unproved claims. It assumes that [tenv] is a reading of [dacc], is well
   formed and satisfies [typing_env_fits]; that [x_m] is a reading of the
   bound variable at the normal name mode and [tenv] does not bind it; that
   [ty_m] is a reading of the type and satisfies [type_fits]; that every
   value that [d] returns from a state that strictly satisfies [tenv] has
   the type [ty_m] ([runs_typed]); that the free variables of [ty_m] may
   occur in terms; and [binding_keeps], [good_valid], [type_tags_hold] and
   [good_kept_by_binding], defined below. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Int_ids Name.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec FlambdaModelExitsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings                                                          *)
(* ======================================================================== *)

(* The group [definitions] and the statement take three readings as
   arguments, in the manner of SimplifyReadingsSpec.v: [name_of] for the
   names of the compiler, which [environments] takes too, [var_of] for its
   variables and [kind_of] for its kinds. *)

(* The bound variable [x] has the reading [x_m] at the normal name mode:
   if they return, the declared projections [Bound_var.var] and
   [Bound_var.name_mode] give a variable with the reading [x_m] and the
   normal mode. *)
Definition bound_variable_reads
    (var_of : Simplify.decl.Variable_.t -> variable)
    (x : Simplify.decl.Bound_var.t) (x_m : variable) : Prop :=
  if_returns (Simplify.decl.Bound_var.var x) (fun v => var_of v = x_m)
  (* CR-someday mshinwell: This conjunct leaves out a bound variable whose
     name mode projection returns a mode other than the normal one. *)
  /\ if_returns (Simplify.decl.Bound_var.name_mode x)
       (fun mode => mode = Simplify.decl.Name_mode.normal).

(* ======================================================================== *)
(* 2. The two texts                                                         *)
(* ======================================================================== *)

Record binding_texts (X : expr_readings) : Prop := {
  (* [DA.add_variable] runs as its text, rocq/simplify/env/Downwards_acc.v
     lines 328 to 331, which follows simplify/env/downwards_acc.ml line
     163. *)
  text_da_add_variable :
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (da_text X)
        (Simplify.env.Downwards_acc.add_variable (da_text X dacc) x ty);
  (* [DE.add_variable] runs as its text, rocq/simplify/env/Downwards_env.v
     lines 917 to 931 with 439 to 487, which follows
     simplify/env/downwards_env.ml lines 422 to 429 with 196 to 232. *)
  text_de_add_variable :
    forall (denv : Simplify.decl.Downwards_env.t)
      (x : Simplify.decl.Bound_var.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text (Simplify.decl.Downwards_env.add_variable denv x ty)
        (de_text X)
        (Simplify.env.Downwards_env.add_variable (de_text X denv) x ty)
}.

(* ======================================================================== *)
(* 3. The definition of a variable                                          *)
(* ======================================================================== *)

(* The model's environment after the definition of [x_m] at the kind
   [kind_m] and the normal name mode. *)
Definition variable_defined (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) : Typing_env.t :=
  Typing_env.add_variable_definition tenv x_m kind_m Name_mode.normal.

(* The premises of every claim about the definition of a variable: [tenv]
   is a reading of [te], [x_m] is a reading of [x] at the normal name mode
   ([bound_variable_reads]), and [tenv] does not bind [x_m]. *)
Definition definition_asked (R : readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (te : T.Typing_env.t) (x : Simplify.decl.Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) : Prop :=
  env_reads R te tenv
  /\ bound_variable_reads var_of x x_m
  /\ Typing_env.mem None tenv (Name_var x_m) = false.

(* On inputs that satisfy [definition_asked], if [Bound_name.create_var]
   and [TE.add_definition] return, [holds] relates [tenv], [x_m] and the
   model's kind of [k] to every reading of the environment returned. *)
Definition definition_answers (R : readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (x : Simplify.decl.Bound_var.t) (k : K.t)
    (tenv : Typing_env.t) (x_m : variable),
    definition_asked R var_of te x tenv x_m ->
    if_returns (Simplify.decl.Bound_name.create_var x)
      (fun the_name =>
         if_returns (T.Typing_env.add_definition te the_name k)
           (fun te' =>
              forall tenv' : Typing_env.t,
                env_reads R te' tenv' -> holds tenv x_m (kind_of k) tenv')).

Record definitions (R : readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* The name of a variable has the reading [Name_var] of the variable's
     reading. Evidence: identifiers/int_ids.ml line 645, where the name of
     a variable is the variable. *)
  variable_name :
    forall v : Simplify.decl.Variable_.t,
      if_returns (Simplify.decl.Name.var v)
        (fun nm => name_of nm = Some (Name_var (var_of v)));
  (* A bound variable made of a variable at the normal name mode has the
     reading of that variable at that mode. Evidence:
     bound_identifiers/bound_var.ml lines 30 to 35 and 41, a record of the
     variable and the mode, and its two projections. *)
  bound_variable_created :
    forall (v : Simplify.decl.Variable_.t)
      (uid : Simplify.decl.Flambda_debug_uid.t),
      if_returns
        (Simplify.decl.Bound_var.create v uid
           Simplify.decl.Name_mode.normal)
        (fun x => bound_variable_reads var_of x (var_of v));
  (* [T.kind] of a type with the reading [ty_m] gives a kind whose reading
     is the kind of [ty_m]. Evidence: types/grammar/type_grammar.ml lines
     3851 to 3866, which give the kind by the head of the type. *)
  kind_of_type :
    forall (ty : T.t) (ty_m : flambda_type),
      type_reads R ty ty_m ->
      if_returns (T.kind ty)
        (fun k => kind_of k = FlambdaTypeGrammar.kind ty_m);
  (* On inputs that satisfy [definition_asked], the environment that
     [TE.add_definition] returns for the bound name of the variable has a
     reading. *)
  definition_answer_reads :
    forall (te : T.Typing_env.t) (x : Simplify.decl.Bound_var.t)
      (k : K.t) (tenv : Typing_env.t) (x_m : variable),
      definition_asked R var_of te x tenv x_m ->
      if_returns (Simplify.decl.Bound_name.create_var x)
        (fun the_name =>
           if_returns (T.Typing_env.add_definition te the_name k)
             (fun te' => exists tenv' : Typing_env.t, env_reads R te' tenv'));
  (* [TE.add_definition] loses no valuation: a valuation that strictly
     satisfies [tenv], with [x_m] bound to a value of the kind, strictly
     satisfies every reading of the environment returned. If no name under
     a [Get_tag] relation of [tenv] holds an immediate in the valuation
     ([tags_of_blocks]), the same holds of that reading in the valuation
     with [x_m] bound. Evidence: bound_identifiers/bound_name.ml lines 30
     to 31, where the bound name holds the variable and its mode, and
     types/env/typing_env.ml lines 714 to 717 and 642 to 678, where the
     variable is added to the level, its type in the cached level is the
     unknown type of its kind, and the types of the other names do not
     change. *)
  definition_ok :
    definition_answers R var_of kind_of
      (fun tenv x_m kind_m tenv' =>
         forall (statics : static_env) (valuation : env) (v : value),
           typing_env_satisfied_strictly statics valuation tenv ->
           kind_of_value v = kind_m ->
           typing_env_satisfied_strictly statics ((x_m, v) :: valuation)
             tenv'
           /\ (tags_of_blocks valuation tenv ->
               tags_of_blocks ((x_m, v) :: valuation) tenv'));
  (* The simples that may occur in terms under the environment returned
     are those of [variable_defined]. Evidence: types/env/typing_env.ml
     lines 670 to 673, which add the binding at the mode of the bound name,
     and the model's [add_variable_definition] in
     rocq/types/env/FlambdaTypingEnv.v. *)
  definition_terms :
    definition_answers R var_of kind_of
      (fun tenv x_m kind_m tenv' =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal)
               (variable_defined tenv x_m kind_m) s);
  (* The names that the environment returned binds, whatever their mode, are
     those of [variable_defined]: those of [tenv], and [x_m]. Evidence: as
     for [definition_terms]. *)
  definition_names :
    definition_answers R var_of kind_of
      (fun tenv x_m kind_m tenv' =>
         forall n : name,
           Typing_env.mem None tenv' n
           = Typing_env.mem None (variable_defined tenv x_m kind_m) n);
  (* If [tenv] satisfies [typing_env_fits], the environment returned keeps
     it ([typing_env_kept]). Evidence: the model proves this of its own
     definition of a variable under the same premises
     ([add_variable_definition_keeps_statement],
     rocq/types/meet/FlambdaMeetEnvSpec.v). *)
  definition_kept :
    definition_answers R var_of kind_of
      (fun tenv _ _ tenv' => typing_env_fits tenv -> typing_env_kept tenv tenv')
}.

(* ======================================================================== *)
(* 4. The premises about the run and about the valuation                    *)
(* ======================================================================== *)

(* The typing environment of an accumulator, from its record in the text
   ([da_text]). *)
Definition accumulator_typing_env (X : expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t) : T.Typing_env.t :=
  denv_typing_env X (Simplify.env.Downwards_acc.denv (da_text X dacc)).

(* For whatever the calls of the text of [DA.add_variable] before the
   equation return, at every fuel and state, every reading of the
   environment that [TE.add_equation] returns keeps every reading of the
   one given ([equation_keeps], SimplifyTypingEnvContractsSpec.v). *)
Definition binding_keeps (R : readings) (X : expr_readings)
    (dacc : Simplify.decl.Downwards_acc.t)
    (x : Simplify.decl.Bound_var.t) (ty : T.t) : Prop :=
  if_returns (T.kind ty)
    (fun k =>
       if_returns (Simplify.decl.Bound_name.create_var x)
         (fun the_name =>
            if_returns
              (T.Typing_env.add_definition (accumulator_typing_env X dacc)
                 the_name k)
              (fun te' =>
                 if_returns (Simplify.decl.Bound_var.var x)
                   (fun v =>
                      if_returns (Simplify.decl.Name.var v)
                        (fun nm => equation_keeps R te' nm ty))))).

(* [good] of a valuation implies that the static environment is valid
   ([statics_valid]) and that no name under a [Get_tag] relation of the
   typing environment holds an immediate ([tags_of_blocks]). *)
Definition good_valid
    (good : Typing_env.t -> static_env -> env -> Prop) : Prop :=
  forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
    good tenv statics valuation ->
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* Once [d] has run in range ([named_run_in_range]) from a [good] start
   under [tenv] to a value, no name under a [Get_tag] relation of [ty_m]
   holds an immediate in the start's valuation with [x_m] bound to that
   value. The premise holds when [ty_m] names nothing. *)
Definition type_tags_hold
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (ty_m : flambda_type) : Prop :=
  forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    type_tags_of_blocks ((x_m, v) :: valuation) ty_m.

(* Once [d] has run in range from a [good] start under [tenv] to a value of
   the kind [kind_m], [good'] holds at each [tenv'] and valuation that
   satisfy [extended_from], [typing_env_satisfied_strictly] and
   [tags_of_blocks] below. *)
Definition good_kept_by_binding
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind_m : flambda_kind)
    (d : named) : Prop :=
  forall (tenv' : Typing_env.t) (statics : static_env) (hp hp' : heap)
    (rd rd' : read_record) (vars valuation valuation' : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    kind_of_value v = kind_m ->
    extended_from (variable_defined tenv x_m kind_m)
      ((x_m, v) :: valuation) valuation' ->
    typing_env_satisfied_strictly statics valuation' tenv' ->
    tags_of_blocks valuation' tenv' ->
    good' tenv' statics valuation'.

(* ======================================================================== *)
(* 5. The statement                                                         *)
(* ======================================================================== *)

(* [d] is the defining expression of the [Let] that binds the variable, and
   [ty] the type that Simplify gives the variable, with the reading [ty_m];
   the kind of the [Let] is that of [ty_m]. *)
Definition add_variable_starts_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t) (ty : T.t)
      (tenv : Typing_env.t) (x_m : variable) (ty_m : flambda_type)
      (d : named),
      accumulator_reads R dacc tenv ->
      bound_variable_reads var_of x x_m ->
      type_reads R ty ty_m ->
      typing_env_well_formed tenv = true ->
      Typing_env.mem None tenv (Name_var x_m) = false ->
      typing_env_fits tenv ->
      type_fits tenv ty_m ->
      (forall y : variable,
         In y (free_variables ty_m) -> in_scope_in_terms tenv y) ->
      runs_typed tenv d ty_m ->
      binding_keeps R X dacc x ty ->
      good_valid good ->
      type_tags_hold good tenv x_m d ty_m ->
      good_kept_by_binding good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
        d ->
      if_returns (Simplify.decl.Downwards_acc.add_variable dacc x ty)
        (fun dacc' =>
           exists tenv' : Typing_env.t,
             accumulator_reads R dacc' tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').
