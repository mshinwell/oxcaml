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


(* THE BINDING OF THE VARIABLE OF A RESULT: what [DA.add_variable] of
   Simplify gives the [Let] that binds the variable. One statement, and
   what it takes beside the interface: three readings, two claims of
   text and one group of contracts, [definitions], about the definition
   of a variable in a typing environment. THE GROUP IS SHARED: the
   theorems about the parameters of a handler take it too.

   WHAT THE [Let] NEEDS (FlambdaModelExitsSpec.v, [let_starts]): from
   a start under the environment ([starts good]), where the defining
   expression [d] has run in range ([named_run_in_range]) to a value
   of the kind of the [Let], SOME valuation starts a run under the
   environment that follows, with the variable bound to the value. ALL
   THREE ARE PREMISES OF WHAT IS GIVEN: the start, the run in range,
   and the kind of the value. THE STATEMENT GIVES THAT of an
   environment that the accumulator returned READS AS. IT DOES NOT SAY
   WHICH ENVIRONMENT OF THE MODEL THAT IS: no claim here says that what
   the compiler records equals an environment that the model makes.
   The compiler records what it has normalised (an alias of a constant
   for a type of one constant, for one), and a claim of equality was
   found false twice.

   HOW IT IS SHOWN: by what the two calls of the text of
   [DA.add_variable] MEAN. The text (env/Downwards_acc.v,
   env/Downwards_env.v) defines the variable in the typing environment
   ([TE.add_definition]) and then adds the equation of its type
   ([TE.add_equation]). Of the definition, the group [definitions] of
   this file says: the environment answered reads; a valuation that
   satisfied the one given, with the variable bound to a value of the
   kind, satisfies it; the simples that may occur in terms are those of
   the model's definition. Of the equation, the shared group
   [environments] (SimplifyTypingEnvContractsSpec.v) says the same in
   its own form: it loses no valuation. The model's rule
   [let_starts_extended] makes the start from the two.

   THE PREMISES THAT ARE ABOUT WHAT THE CALLS RETURN OR ABOUT THE
   VALUATION, AND THAT NO CLAIM GIVES. Each is shown in the statement.
   - [typing_env_well_formed tenv], [typing_env_fits tenv] and
     [type_fits tenv ty_m]: the environment and the type fit
     (FlambdaMeetSpec.v), which the claims of an equation ask. THE
     PREMISE [typing_env_fits] IS SHOWN AND NOT DISCHARGED: the model
     does not claim it of the environments of the compiler (the
     comments above [no_bottom_types] and [type_fits] there).
   - [binding_keeps]: what the equation answers keeps the environment
     that the definition answered ([typing_env_kept]). IT IS A NEST OF
     PREMISES ON WHAT EACH CALL RETURNS. The calls are those that the
     text of [DA.add_variable] makes: the kind of the type, the
     definition, the name of the variable, the equation. Each is asked
     of whatever the call before it returned, at every fuel and in
     every state. IT IS NOT ONE TRACE OF ONE RUN, and no state is
     carried from one call to the next. It is a premise and no field,
     as [meet_keeps] and [equation_keeps] are in
     SimplifyTypingEnvContractsSpec.v: the like is known false of some
     meets. Of the definition the like is a field, [definition_kept]:
     nothing false is known of it. THAT FIELD IS A LOCAL ASSUMPTION
     THAT THE DEFINITION KEEPS THE ENVIRONMENT; it is not that the
     [Let] is right.
   - [good_valid]: the property [good] of the valuation of a start says
     that the static environment is valid and that no name under a
     [Get_tag] relation holds an immediate. A start does not say it.
   - [type_tags_hold]: no name under a [Get_tag] relation of the type
     holds an immediate once [d] has run. It holds of a type that names
     nothing.
   - [good_kept_by_binding]: the property [good'] holds of a valuation
     that an equation gives. The statement cannot show it: [good'] is
     any property. IT GIVES [good'] ONLY. That there is such a
     valuation is no part of it: the claims of the definition and of
     the equation give the valuation.
   - every value that [d] gives has the type ([runs_typed],
     FlambdaModelPrimitiveRunsSpec.v), and the free variables of the
     type may occur in terms.
   THE VARIABLE IS FRESH AND AT THE NORMAL NAME MODE: the premises
   [mem None tenv (Name_var x_m) = false] and [bound_variable_reads].

   A CONTRACT IS ASSUMED, NOT PROVED, as in SimplifyContractsSpec.v:
   each field has one line of what it says and one line of evidence
   that begins ASSUMED. Evidence is no proof. A file without a folder
   before it is under middle_end/flambda2/ of the tree of this commit.
   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   WHAT WAS TESTED, on 27 November 2026, outside this tree: each of the
   eight fields and each of the two claims of text. The line of
   evidence of each says on which inputs. THE READER. Types, simples,
   names, variables and kinds of the compiler were read as the model's
   by tests/semantics/types/type_converter.ml. The typing environments
   were read by a copy, outside the tree, of the replay of
   tests/semantics/types/provers_of_compilations.ml (131 to 356). For
   [definition_ok], that a value has a type and that a valuation
   satisfies an environment was decided by a program outside the tree,
   which nobody but its writer has read. For the two texts, the
   compiler's function was compared with the OCaml that the build
   extracts from the text (simplify_extracted/dune). A test is no
   proof.

   NOT SAID: that [DA.add_variable] returns. It stops with a fatal
   error where the variable is of another compilation unit or of
   another kind than the type (types/env/typing_env.ml 647 to 664).

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [equation_terms] of
   [environments] (coverage and conditions: the input environment, which
   fits, with its one variable in its own cache, the name and the type
   of the equation, and a faithful reading of the modes of the
   environment answered), which fails as specified in its entry
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply.

   ON RUNS: reach not shown. By a count outside this tree (version 7 of
   the table of reach, row add_variable_starts), on runs of Simplify on
   the tree's test units the premises that it checks hold together on
   12021 of the 12473 calls of [DA.add_variable] that it checked (of
   15493; [type_fits] and [binding_keeps] in part). On the others the
   environment or the type does not read as one of the model's. It does
   not check [runs_typed] nor the three premises on the two properties.

   The proof is in SimplifyBindingProofs.v. This file follows no file
   of the compiler: the lines that it names as read are named, and none
   is taken. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Int_ids Name.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec FlambdaModelExitsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings                                                          *)
(* ======================================================================== *)

(* THREE READINGS ARE ARGUMENTS of the group of this file and of its
   statement, given as the readings of SimplifyReadingsSpec.v are:
   [name_of], a name of the compiler as the model's, which the shared
   group [environments] takes too; [var_of], a variable of the compiler
   as the model's; [kind_of], a kind of the compiler as the model's.
   If they are not what the compiler's values are, the claims below are
   false of the compiler. *)

(* A bound variable of the compiler reads as the model's variable [x_m]
   AT THE NORMAL NAME MODE: its variable reads as [x_m], and its mode
   is the normal one. The two are declared projections. *)
Definition bound_variable_reads
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (x : SimplifyPort.decl.Bound_var.t) (x_m : variable) : Prop :=
  if_returns (SimplifyPort.decl.Bound_var.var x) (fun v => var_of v = x_m)
  /\ if_returns (SimplifyPort.decl.Bound_var.name_mode x)
       (fun mode => mode = SimplifyPort.decl.Name_mode.normal).

(* ======================================================================== *)
(* 2. The two texts                                                         *)
(* ======================================================================== *)

Record binding_texts (X : expr_readings) : Prop := {
  (* [DA.add_variable] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 328 to 331; the original:
     simplify/env/downwards_acc.ml 163.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: the compiler's function and the OCaml extracted from the
     text on 913 inputs, in 11 accumulators (their downwards
     environments are 2 values): the two agree on each (on 108 of them
     neither returns); the control (another type) differs on 11 of
     11. *)
  text_da_add_variable :
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.add_variable (da_text X dacc) x ty);
  (* [DE.add_variable] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 917 to 931, with 439 to 487;
     the original: simplify/env/downwards_env.ml 422 to 429, with 196
     to 232.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: on 473 inputs, in 11 downwards environments that are each
     another value: the two agree on each (on 139 of them neither
     returns). And on the 913 inputs of the claim before this one: the
     two agree on each; the control differs on 11 of 11. *)
  text_de_add_variable :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      runs_as_text (SimplifyPort.decl.Downwards_env.add_variable denv x ty)
        (de_text X)
        (SimplifyPort.env.Downwards_env.add_variable (de_text X denv) x ty)
}.

(* ======================================================================== *)
(* 3. The definition of a variable                                          *)
(* ======================================================================== *)

(* The model's environment after the definition of the variable [x_m]
   at the kind [kind_m] and at the normal name mode. *)
Definition variable_defined (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) : Typing_env.t :=
  Typing_env.add_variable_definition tenv x_m kind_m Name_mode.normal.

(* THE PREMISES OF EVERY CLAIM ABOUT THE DEFINITION OF A VARIABLE: the
   environment and the bound variable read, and the environment has
   not the variable. *)
Definition definition_asked (R : readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (te : T.Typing_env.t) (x : SimplifyPort.decl.Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) : Prop :=
  env_reads R te tenv
  /\ bound_variable_reads var_of x x_m
  /\ Typing_env.mem None tenv (Name_var x_m) = false.

(* EVERY reading of the environment that [TE.add_definition] answers on
   such inputs, for the bound name of the variable and a kind, has
   [holds] for the model's kind. *)
Definition definition_answers (R : readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (x : SimplifyPort.decl.Bound_var.t) (k : K.t)
    (tenv : Typing_env.t) (x_m : variable),
    definition_asked R var_of te x tenv x_m ->
    if_returns (SimplifyPort.decl.Bound_name.create_var x)
      (fun the_name =>
         if_returns (T.Typing_env.add_definition te the_name k)
           (fun te' =>
              forall tenv' : Typing_env.t,
                env_reads R te' tenv' -> holds tenv x_m (kind_of k) tenv')).

Record definitions (R : readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* The name of a variable reads as the model's name of what the
     variable reads as. *)
  (* ASSUMED. Read: identifiers/int_ids.ml 645 (the name of a variable
     is the variable). Tested: [Name.var] on 300 variables of 15
     kinds: none fails. *)
  variable_name :
    forall v : SimplifyPort.decl.Variable_.t,
      if_returns (SimplifyPort.decl.Name.var v)
        (fun nm => name_of nm = Some (Name_var (var_of v)));
  (* A bound variable made of a variable at the normal mode reads as
     what the variable reads as. *)
  (* ASSUMED. Read: bound_identifiers/bound_var.ml 30 to 35 and 41 (a
     record of the variable and the mode, and its two projections).
     Tested: a bound variable made of each of 300 variables: none
     fails; the control (made at the mode of types only) fails on 300
     of 300. *)
  bound_variable_created :
    forall (v : SimplifyPort.decl.Variable_.t)
      (uid : SimplifyPort.decl.Flambda_debug_uid.t),
      if_returns
        (SimplifyPort.decl.Bound_var.create v uid
           SimplifyPort.decl.Name_mode.normal)
        (fun x => bound_variable_reads var_of x (var_of v));
  (* [T.kind] of a type that reads returns a kind that reads as the
     model's kind of the type. *)
  (* ASSUMED. Read: types/grammar/type_grammar.ml 3851 to 3866 (by the
     head of the type). Tested: [T.kind] on 7962 types that read: none
     fails. *)
  kind_of_type :
    forall (ty : T.t) (ty_m : flambda_type),
      type_reads R ty ty_m ->
      if_returns (T.kind ty)
        (fun k => kind_of k = FlambdaTypeGrammar.kind ty_m);
  (* [TE.add_definition] of the bound name of a variable: the
     environment that it returns reads. *)
  (* ASSUMED. NONE: that a value of the compiler reads is shown nowhere
     (the head of SimplifyReadingsSpec.v). Tested: a fresh variable of
     each of 15 kinds defined in 4961 environments, 74415 definitions:
     each returns, and the environment answered reads. *)
  definition_answer_reads :
    forall (te : T.Typing_env.t) (x : SimplifyPort.decl.Bound_var.t)
      (k : K.t) (tenv : Typing_env.t) (x_m : variable),
      definition_asked R var_of te x tenv x_m ->
      if_returns (SimplifyPort.decl.Bound_name.create_var x)
        (fun the_name =>
           if_returns (T.Typing_env.add_definition te the_name k)
             (fun te' => exists tenv' : Typing_env.t, env_reads R te' tenv'));
  (* [TE.add_definition] LOSES NO VALUATION: a valuation that satisfies
     the environment given strictly, with the variable bound to a value
     of the kind, satisfies the environment returned strictly. And if
     no name under a [Get_tag] relation of the environment given holds
     an immediate in the valuation, none of the environment returned
     does in the valuation with the variable bound. *)
  (* ASSUMED. Read: bound_identifiers/bound_name.ml 30 to 31 (the bound
     name has the variable and its mode); types/env/typing_env.ml 714
     to 717 and 642 to 678 (the variable is added to the level, and its
     type in the cached level is the unknown type of the kind; the
     types of the other names are not changed). Tested: 89775 cases
     (a definition, a valuation that satisfies the environment given
     strictly, a value of the kind): none fails, in either part; the
     control (a value of another kind) fails 29925 times. *)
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
     are those of the model's definition of the variable at the normal
     mode ([variable_defined]). *)
  (* ASSUMED. Read: types/env/typing_env.ml 670 to 673 (the binding is
     added at the mode of the bound name). The model:
     rocq/types/env/FlambdaTypingEnv.v, [add_variable_definition].
     Tested: the two compared, on the 74415 definitions of
     [definition_answer_reads], on every name of the two environments,
     the variable, three constants and two names that neither has:
     none fails. *)
  definition_terms :
    definition_answers R var_of kind_of
      (fun tenv x_m kind_m tenv' =>
         forall s : simple,
           Typing_env.mem_simple (Some Name_mode.normal) tenv' s
           = Typing_env.mem_simple (Some Name_mode.normal)
               (variable_defined tenv x_m kind_m) s);
  (* The names that the environment returned has, at any mode, are
     those of the model's definition of the variable: the names that
     the one given had, and the variable. *)
  (* ASSUMED. Read: as for [definition_terms]. Tested: on the same
     74415 definitions: none fails; the control (against the
     environment given) fails on each. *)
  definition_names :
    definition_answers R var_of kind_of
      (fun tenv x_m kind_m tenv' =>
         forall n : name,
           Typing_env.mem None tenv' n
           = Typing_env.mem None (variable_defined tenv x_m kind_m) n);
  (* The environment returned keeps the one given, if that one fits
     ([typing_env_kept], rocq/types/meet/FlambdaMeetKeepsSpec.v: it
     fits, what fitted fits it, a simple keeps its kind, a name stays
     known). IT IS SAID OF THE DEFINITION THAT SIMPLIFY MAKES AND OF NO
     OTHER: a variable that the environment has at no mode
     ([definition_asked]), defined at the normal mode, with the unknown
     type of its kind. Of a name that the environment has, the compiler
     stops only where its checks of invariants are on
     (types/env/typing_env.ml 656 to 659), and nothing is claimed. *)
  (* ASSUMED. Evidence, and no proof: the model proves this of ITS OWN
     function, under the same two premises
     (rocq/types/meet/FlambdaMeetEnvSpec.v,
     [add_variable_definition_keeps_statement]). NOTHING FALSE IS KNOWN
     OF IT FOR A DEFINITION. Of a meet and of an equation the like is
     known false, and is a premise about the run. IF A TEST FINDS ONE
     CASE AGAINST IT, it becomes such a premise too.
     TESTED IN PART, on the same 74415 definitions:
     the environment answered, read back, passes the model's tests of a
     well-formed environment and of well-formed types; no name has the
     bottom type unless the environment is bottom; every name known is
     known; a name keeps the kind of its type; every name that the
     environment given had has the same type. None fails. NOT TESTED:
     that the environment answered is kinded and that its equations
     are; and the parts of [typing_env_kept] that are of every type
     and of every simple. *)
  definition_kept :
    definition_answers R var_of kind_of
      (fun tenv _ _ tenv' => typing_env_fits tenv -> typing_env_kept tenv tenv')
}.

(* ======================================================================== *)
(* 4. The premises about the run and about the valuation                    *)
(* ======================================================================== *)

(* The typing environment of an accumulator, as its text has it. *)
Definition accumulator_typing_env (X : expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t) : T.Typing_env.t :=
  denv_typing_env X (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)).

(* WHAT THE EQUATION ANSWERS KEEPS THE ENVIRONMENT THAT THE DEFINITION
   ANSWERED ([equation_keeps], SimplifyTypingEnvContractsSpec.v), SAID
   AS A NEST: for whatever [T.kind ty] returns, for whatever the bound
   name of [x] is, for whatever environment the definition returns of
   the typing environment of [dacc], for whatever the variable of [x]
   and its name are, the equation keeps. The calls are those that the
   text of [DA.add_variable] makes on [x] and [ty]. EACH [if_returns]
   IS OF EVERY FUEL AND EVERY STATE AT ITS CALL: the premise is not of
   one trace of one run, and it carries no state from call to call. *)
Definition binding_keeps (R : readings) (X : expr_readings)
    (dacc : SimplifyPort.decl.Downwards_acc.t)
    (x : SimplifyPort.decl.Bound_var.t) (ty : T.t) : Prop :=
  if_returns (T.kind ty)
    (fun k =>
       if_returns (SimplifyPort.decl.Bound_name.create_var x)
         (fun the_name =>
            if_returns
              (T.Typing_env.add_definition (accumulator_typing_env X dacc)
                 the_name k)
              (fun te' =>
                 if_returns (SimplifyPort.decl.Bound_var.var x)
                   (fun v =>
                      if_returns (SimplifyPort.decl.Name.var v)
                        (fun nm => equation_keeps R te' nm ty))))).

(* The property of the valuation of a start says that the static
   environment is valid and that no name under a [Get_tag] relation of
   the environment holds an immediate. *)
Definition good_valid
    (good : Typing_env.t -> static_env -> env -> Prop) : Prop :=
  forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
    good tenv statics valuation ->
    statics_valid statics /\ tags_of_blocks valuation tenv.

(* Once [d] has run in range ([named_run_in_range],
   FlambdaModelExitsSpec.v) from a start under [tenv] to a value, no
   name under a [Get_tag] relation of the type holds an immediate, in
   the valuation of the start with the variable bound to the value. *)
Definition type_tags_hold
    (good : Typing_env.t -> static_env -> env -> Prop) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (ty_m : flambda_type) : Prop :=
  forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
    (vars valuation : env) (v : value),
    starts good tenv statics vars valuation ->
    named_run_in_range vars statics hp v hp' ->
    exec_named statics hp rd vars d = Some (v, hp', rd') ->
    type_tags_of_blocks ((x_m, v) :: valuation) ty_m.

(* [good'] holds of a valuation that an equation gives after [d] has
   run in range from a start under [tenv] to a value of the kind: one
   that keeps what the valuation of the start with the variable bound
   knew, satisfies the environment [tenv'] strictly, and in which no
   name under a [Get_tag] relation of [tenv'] holds an immediate. *)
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

(* [d] is the defining expression of the [Let] that binds the variable;
   [ty] is the type that Simplify gives the variable, which reads as
   [ty_m]; the kind of the [Let] is the kind of that type. *)
Definition add_variable_starts_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t) (ty : T.t)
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
      if_returns (SimplifyPort.decl.Downwards_acc.add_variable dacc x ty)
        (fun dacc' =>
           exists tenv' : Typing_env.t,
             accumulator_reads R dacc' tenv'
             /\ let_starts good good' tenv x_m (FlambdaTypeGrammar.kind ty_m)
                  d tenv').
