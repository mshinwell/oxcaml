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


(* The contracts of reification: the group [reification] of claims about
   the compiler that [try_to_reify_binds_statement] (SimplifyReifyBindsSpec.v)
   assumes, beside the shared groups [texts], [definitions] and
   [environments]. README.md explains the terms reading, contract, model and
   Rocq text of Simplify.

   The twelve fields of [reification] are unproved claims. A field stated
   with [if_returns] describes the answer if the call returns. Seven fields
   are particular to this file:
   - [find_reads], about [TE.find];
   - four about [T.reify], in the form [reify_answers]: [reify_simple_reads],
     [reify_simple_in_terms], [reify_simple_only_value] and [reify_invalid].
     The last two are what the model proves of its own reification
     ([reify_sound_statement], rocq/types/provers/FlambdaReifySpec.v);
   - [alias_type_reads], about [T.alias_type_of];
   - [text_de_add_equation_on_variable], a claim of text.
   The other five restate claims from other files: four are record fields,
   and [simple_equal_is_equality] is a standalone claim.

   Paths of the compiler, such as types/reify.ml, are relative to
   middle_end/flambda2/. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Downwards_acc Downwards_env Flambda
  Flambda2_types Flambda_kind Name Simple Simplified_named Target_system
  Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  FlambdaModelReifyRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The form of a claim about [T.reify]                                   *)
(* ======================================================================== *)

(* Let [tenv] and [t] be readings of a typing environment and a type, with
   the types of [tenv] and [t] well formed ([well_formed_input]). Then, with
   any two functions, the answer of [T.reify] satisfies [holds] of [tenv] and
   [t]. The environment is passed in both places, as [try_to_reify] does. *)
Definition reify_answers (R : readings)
    (holds : Typing_env.t -> flambda_type -> T.reification_result -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t)
    (f g : Simplify.decl.Variable_.t -> M bool) (ty : T.t)
    (tenv : Typing_env.t) (t : flambda_type),
    env_reads R te tenv ->
    type_reads R ty t ->
    well_formed_input tenv t ->
    if_returns (T.reify te f g te ty) (holds tenv t).

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

(* [name_of], [var_of] and [kind_of] are the readings of the groups
   [definitions] (SimplifyBindingSpec.v) and [environments]
   (SimplifyTypingEnvContractsSpec.v); [X] gives the readings of the texts. *)
Record reification (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* Where [tenv] is a reading of the typing environment and binds the
     reading [n] of a name, a reading of the type that [TE.find] returns for
     the name at a kind is the type that the model's [Typing_env.find] gives
     [n] at the reading of the kind. Evidence: the model's [find], which calls
     [find_with_binding_time_and_mode'] (rocq/types/env/FlambdaTypingEnv.v),
     and the compiler's, types/env/typing_env.ml lines 408 to 478. *)
  find_reads :
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (k : K.t)
      (tenv : Typing_env.t) (n : name),
      env_reads R te tenv ->
      name_of nm = Some n ->
      Typing_env.mem None tenv n = true ->
      if_returns (T.Typing_env.find te nm (Some k))
        (fun ty =>
           exists t : flambda_type,
             Typing_env.find tenv n (Some (kind_of k)) = Some t
             /\ type_reads R ty t);
  (* An answer [Simple] of [T.reify] has a reading. *)
  (* CR mshinwell: this field and [reify_simple_only_value] cannot hold
     together for a reading that covers the witness in README.md, section
     "Claims that do not hold of the compiler": in alternative calls from
     the same empty table of constants, reification answers one identifier
     for the naked 0 and the tagged 0, and the two fields then require one
     model simple to evaluate to both constants in one valuation that
     strictly satisfies the environment. *)
  reify_simple_reads :
    reify_answers R
      (fun _ _ answer =>
         forall s : Simple.t,
           answer = T.Simple s ->
           exists s_m : simple, simple_reads R s s_m);
  (* A reading of an answer [Simple] of [T.reify] is in [tenv] at the normal
     name mode, so that it may occur in terms, and has there the kind of [t]
     ([simple_of_kind]). Evidence: the paths of types/reify.ml at two types
     with no alias of one number. *)
  reify_simple_in_terms :
    reify_answers R
      (fun tenv t answer =>
         forall (s : Simple.t) (s_m : simple),
           answer = T.Simple s ->
           simple_reads R s s_m ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true
           /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t));
  (* If [T.reify] answers [Simple] and the simple has the reading [s_m],
     then in every valuation that strictly satisfies [tenv], each value of
     [t] is the value of [s_m] ([only_value_of],
     FlambdaModelReifyRunsSpec.v). The model proves this of
     its own reification ([reify_sound_statement] with [reification_holds]).
     Evidence: the paths of types/reify.ml at two types with no alias of one
     number. *)
  (* CR mshinwell: this field cannot hold together with
     [reify_simple_reads] for a reading that covers the witness that the CR
     at that field describes. *)
  reify_simple_only_value :
    reify_answers R
      (fun tenv t answer =>
         forall (s : Simple.t) (s_m : simple),
           answer = T.Simple s ->
           simple_reads R s s_m ->
           only_value_of tenv t s_m);
  (* Where [T.reify] answers Invalid, [t] has no value in a valuation that
     strictly satisfies [tenv] ([no_value_of]). The model proves this of its
     own reification, as for [reify_simple_only_value]. *)
  reify_invalid :
    reify_answers R
      (fun tenv t answer => answer = T.Invalid_ -> no_value_of tenv t);
  (* For a simple with the reading [s_m], a reading of the type that
     [T.alias_type_of] returns at a kind is the model's alias type of [s_m]
     at the reading of the kind. It is [alias_of_tagged]
     (SimplifyIntArithTaggedBindsSpec.v) at every kind; that field is stated
     at the kind of the tagged immediates, and gives its evidence. *)
  alias_type_reads :
    forall (k : K.t) (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (T.alias_type_of k s)
        (fun ty => type_reads R ty (alias_type_of (kind_of k) s_m));
  (* The declared [DE.add_equation_on_variable] runs as its text, in the
     form of the group [texts] (SimplifyExprContractsSpec.v). The text is
     env/Downwards_env.v lines 957 to 964, which names as its source
     simplify/env/downwards_env.ml lines 446 to 448. *)
  text_de_add_equation_on_variable :
    forall (denv : Simplify.decl.Downwards_env.t)
      (v : Simplify.decl.Variable_.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.Downwards_env.add_equation_on_variable denv v ty)
        (de_text X)
        (Simplify.env.Downwards_env.add_equation_on_variable
           (de_text X denv) v ty);
  (* [Simple.var] of a variable returns a simple that has as a reading the
     model's [Var] of the reading of the variable. It is [simple_var]
     (SimplifyExprInlineContractsSpec.v), except that here the reading of
     variables gives a variable, where there it gives an option. *)
  simple_of_variable :
    forall v : Simplify.decl.Variable_.t,
      if_returns (Simplify.decl.Simple.var v)
        (fun s => simple_reads R s (Var (var_of v)));
  (* For two simples with the readings [a] and [b], [Simple.equal] answers
     true exactly when [a] and [b] are equal. It is the claim
     [simple_equal_is_equality] of SimplifyExprInlineContractsSpec.v, word
     for word. *)
  (* CR mshinwell: this field is false of the compiler for a reading that
     covers the witness in README.md, section "Claims that do not hold of
     the compiler": two poisons of kind Value with different strings get
     different identifiers, so [Simple.equal] answers false, while the
     reading gives both the model simple [Const (Poison Value)]. *)
  simples_equal :
    forall (s t : Simplify.decl.Simple.t) (a b : simple),
      simple_reads R s a ->
      simple_reads R t b ->
      if_returns (Simplify.decl.Simple.equal s t)
        (fun e => e = true <-> a = b);
  (* [Named.create_simple] returns the term of the simple. It is
     [make_simple] of the group [makers] (SimplifyContractsSpec.v), word for
     word; its evidence is terms/flambda.ml line 1398. *)
  simple_created : create_simple_is_simple;
  (* Of a term that is a simple or a primitive, [Simplified_named.create]
     returns a record whose term is that one ([is_the_term],
     SimplifyContractsSpec.v). It is [named_of_term] of the group
     [block_access] (SimplifyBlockAccessContractsSpec.v), word for word; its
     evidence is simplify/simplified_named.ml lines 38 to 61. *)
  term_of_created :
    forall (machine_width : Simplify.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns (Simplify.decl.Simplified_named.create machine_width term)
        (fun sn =>
           is_the_term term (Simplify.decl.Simplified_named.named sn));
  (* [DA.with_denv] runs as its text. It is [text_da_with_denv] of
     SimplifySwitchContractsSpec.v, word for word. The text is
     env/Downwards_acc.v lines 240 to 241, which names as its source
     simplify/env/downwards_acc.ml line 124. *)
  text_da_with_denv :
    forall (dacc : DA.t) (denv : Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (Simplify.env.Downwards_acc.with_denv (da_text X dacc) denv)
}.
