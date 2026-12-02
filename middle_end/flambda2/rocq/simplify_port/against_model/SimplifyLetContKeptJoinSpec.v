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

(* THE EXITS OF A BODY ADMIT THE ENVIRONMENT OF A KEPT HANDLER, FROM
   WHAT [compute_handler_env] IS STATED TO MAKE: four statements of
   the model and of the definitions that the statements of
   [compute_handler_env] conclude with ([params_defined], [use_made],
   [handler_made]). No function of Simplify is named. The proofs are
   in SimplifyLetContKeptJoinProofs.v.

   WHY. The clause of the way down of a [Let_cont] whose handler is
   kept (SimplifyLetContKeptClausesSpec.v) asks, of the environment
   [target] under which the handler is simplified, that every exit of
   the body by the continuation admits it, with every list of outer
   places kept ([exits_admit] at [within_all]). The statement of
   [compute_handler_env] for the cases other than one inlinable use
   (SimplifyJoinHandlerJoinSpec.v) concludes that the environment of
   the handler reads as a [target] of which one of two things holds:
   NO JOIN ([handler_made]: the environment of the [Let_cont] with
   the parameters at the unknown types of their subkinds), or A JOIN
   (a source with the parameters defined, an environment made of each
   use, and a relation of them, [target] and what the join answers).
   Here each of the two gives what the clause asks.

   WHAT IS STATED.
   1. [params_defined_source_shown_statement]: an environment with
      the parameters defined is shown as a source ([source_shown] of
      the model).
   2. A JOIN ([join_of_uses_admits_statement]; and
      [join_of_uses_reversed_admits_statement], for inputs whose uses
      are in the reverse order of the applications): by the model's
      [joined_exits_admit] and [within_target_good]. THE GUARANTEE OF
      THE JOIN IS ONE NAMED PREMISE, in the model's form:
      [join_guarantees_on] of the target and the analysis, on the
      runs with values. NOTHING HERE GIVES IT.
   3. NO JOIN ([handler_made_admits_statement]): by the model's
      [unjoined_exits_admit]. No premise on a join.

   WHAT THE STATEMENTS TAKE BESIDE THE ENVIRONMENTS.
   - The exits of the body are shown of the applications with every
     list kept ([exits_shown_all]: what the way down of the body
     gives); in 2, the environment of each application keeps that of
     the [Let_cont] ([uses_know]).
   - The environment of the [Let_cont] is well formed and knows no
     parameter; the parameters have the kinds and the subkinds of
     the metadata and, in 2, are distinct.
   - IN 2: the source is well formed; and [target_good] at [good]:
     what the contract of the join gives of the valuation of the
     target gives [good] of it. The model shows [target_good] of
     the property that every valuation has, and carries it through
     [within]; of another [good] it is A PREMISE.
   - IN 3: [use_good] gives [good]; and a valuation that is [good]
     at the environment of an application has [use_good] at the
     environment of the [Let_cont]. A PREMISE: nothing here shows
     that [use_good] goes from the environment of a use to the
     environment that it keeps.

   WHICH JOIN. The named premise of 2, [join_guarantees_on], is the
   contract of a join and an addendum on the analysis that the n-way
   join answers (FlambdaModelJoinContractSpec.v). It is proved for
   the n-way join (the theorem [types_join_guarantees_on_sound],
   whose statement is in SimplifyTypesJoinGuaranteesOnSpec.v, under
   its premises). THE
   BINARY JOIN, WHICH IS THE DEFAULT (driver/oxcaml_flags.ml,
   [join_algorithm]), IS NOT MODELLED: nothing gives the premise
   for it, and it answers no analysis. The two statements over the
   contract alone, which name no analysis, are in
   SimplifyLetContKeptJoinContractSpec.v. NOTHING HERE GIVES THE
   PREMISE OF A RUN. Statement 3 does not depend on
   it: with two uses or more the text makes the join only where the
   flag of the join at join points is set (the head of
   SimplifyJoinHandlerJoinSpec.v), and the driver's default record
   has that flag off (driver/oxcaml_flags.ml).

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec SimplifyExprFormsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The source                                                            *)
(* ======================================================================== *)

(* AN ENVIRONMENT WITH THE PARAMETERS DEFINED IS SHOWN AS A SOURCE:
   where the parameters are distinct and [source] is [tenv] with the
   parameters defined at the kinds of the metadata ([params_defined],
   SimplifyJoinDefineSpec.v), the source holds where the handler is
   entered ([source_shown], FlambdaModelJoinExitsSpec.v). *)
Definition params_defined_source_shown_statement : Prop :=
  forall (tenv source : Typing_env.t) (params : list variable)
    (metadata : handler_metadata),
    NoDup params ->
    params_defined tenv params (hm_params_kinds metadata) source ->
    source_shown tenv params metadata source.

(* ======================================================================== *)
(* 2. The exits of a body and a join of the environments of its uses        *)
(* ======================================================================== *)

(* THE EXITS OF A BODY BY A CONTINUATION ADMIT THE TARGET OF A JOIN OF
   THE ENVIRONMENTS MADE OF ITS USES, WITH EVERY LIST OF OUTER PLACES
   KEPT. Under [tenv], which is well formed and knows no parameter,
   for parameters that are distinct and have the kinds and the
   subkinds of the metadata: if
   - the exits of [body] by [k] are shown of [applications] with
     every list kept ([exits_shown_all]), and the environment of each
     application keeps [tenv] ([uses_know]);
   - the source of the inputs is [tenv] with the parameters defined
     and is well formed;
   - THE USE OF THE INPUTS AT EACH INDEX IS MADE OF THE APPLICATION AT
     THAT INDEX ([use_made], SimplifyJoinUseEnvSpec.v);
   - [target] and the analysis have the contract of a join on the
     runs with values ([join_guarantees_on],
     FlambdaModelJoinOnRunsSpec.v);
   - what that contract gives of the valuation of the target gives
     [good] of it ([target_good], from [good] and [use_good]);
   then, for every list of outer places that [tenv] knows, every exit
   of [body] by [k] admits [target], at the property with the list
   kept on both sides ([exits_admit]). *)
Definition join_of_uses_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (analysis : Analysis.t A) (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use =>
         use_made good (fst application) params kinds (snd application)
           (snd use))
      applications (uses inputs) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    target_good good use_good good params applications inputs target
      analysis ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* THE SAME, WITH THE USES OF THE INPUTS IN THE REVERSE ORDER OF THE
   APPLICATIONS, each with an identifier: the form in which the
   statement of the n-way join at a join point gives its inputs
   ([join_guarantees_shown] of SimplifyTypesJoinGuaranteesOnSpec.v:
   index [i] of the inputs is the use [n - 1 - i] of the list). The
   exits are shown of the applications in the order of the inputs,
   which is the reverse of [applications]. *)
Definition join_of_uses_reversed_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple)) (ids : list A)
    (use_ms : list Typing_env.t) (inputs : join_inputs A)
    (target : Typing_env.t) (analysis : Analysis.t A)
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata (rev applications) ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use_m =>
         use_made good (fst application) params kinds (snd application)
           use_m)
      applications use_ms ->
    length ids = length use_ms ->
    uses inputs = rev (combine ids use_ms) ->
    join_guarantees_on
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target analysis ->
    target_good good use_good good params (rev applications) inputs target
      analysis ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* ======================================================================== *)
(* 3. The exits of a body and an environment made with no join              *)
(* ======================================================================== *)

(* THE EXITS OF A BODY BY A CONTINUATION ADMIT AN ENVIRONMENT OF THE
   HANDLER THAT IS MADE WITH NO JOIN, WITH EVERY LIST OF OUTER PLACES
   KEPT. Under [tenv], which is well formed and knows no parameter,
   for parameters that have the kinds and the subkinds of the
   metadata, where [use_good] gives [good]: if
   - the exits of [body] by [k] are shown of [applications] with
     every list kept ([exits_shown_all]);
   - [target] is [tenv] with the parameters at the unknown types of
     their subkinds ([handler_made],
     SimplifyJoinHandlerNoJoinSpec.v);
   - a valuation that is [good] at the environment of an application
     has [use_good] at [tenv];
   then, for every list of outer places that [tenv] knows, every exit
   of [body] by [k] admits [target], at the property with the list
   kept on both sides. By the model's [unjoined_exits_admit]. *)
Definition handler_made_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (k : continuation) (params : list variable)
    (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (target : Typing_env.t) (outers : list (Typing_env.t * env)),
    (forall (tenv0 : Typing_env.t) (statics : static_env) (valuation : env),
       use_good tenv0 statics valuation -> good tenv0 statics valuation) ->
    typing_env_well_formed tenv = true ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    handler_made tenv params kinds target ->
    (forall (application : Typing_env.t * list simple) (statics : static_env)
       (valuation : env),
       In application applications ->
       good (fst application) statics valuation ->
       use_good tenv statics valuation) ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.
