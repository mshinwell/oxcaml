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

(* [try_to_reify_binds_statement] states what a return from [try_to_reify]
   gives the [Let]; to apply it to the declared call in [simplify_named],
   relate that call to the text. README.md explains the terms reading,
   contract, model and Rocq text of Simplify. [try_to_reify] asks the declared
   [T.reify] about the type of the bound variable; by the answer it returns
   Invalid, lifts a constant, returns a simple of which it makes the variable
   an alias, or returns the term and accumulator given (lifting/Reification.v
   281 to 333 read; simplify/lifting/reification.ml not opened).

   If [try_to_reify] returns, [reified_binds] holds of what it returns, for
   every [Let] that binds [x_m] to [d] such that
   [let_starts good good' tenv x_m kind d tenv1]. If the result is Invalid, no
   run of [d] in range from a [good] start under [tenv] gives a value of the
   [Let]'s kind. Otherwise the term and accumulator are those given, or the
   term is a simple with a reading [s_m] and the new accumulator has a reading
   [tenv2] that keeps [tenv1]; under conditions in [reified_binds], [named_as]
   holds of [d] and [Simple s_m], and [let_starts] holds of [tenv2].

   The theorem assumes the contracts of [reification]
   (SimplifyReifyContractsSpec.v), [texts], [definitions] and [environments];
   that the given accumulator has the reading [tenv1]; that the bound variable
   has the reading [x_m] at the normal name mode and may occur in terms under
   [tenv1]; that [typing_env_fits] holds of [tenv1]; and [reify_binds_asks],
   which rules out lifting a constant. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.lifting.Reification.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyReifyContractsSpec
  SimplifyReifyKeepsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* The equation by which [try_to_reify] makes [v] an alias of [s] keeps
   the typing environment of [dacc] ([equation_keeps]), whatever
   [T.kind], [T.alias_type_of] and [Name.var] return before it. *)
Definition alias_equation_keeps (R : readings) (X : expr_readings)
    (dacc : DA.t) (v : Simplify.decl.Variable_.t) (ty : T.t)
    (s : Simple.t) : Prop :=
  if_returns (T.kind ty)
    (fun k =>
       if_returns (T.alias_type_of k s)
         (fun alias =>
            if_returns (Simplify.decl.Name.var v)
              (fun nm =>
                 equation_keeps R (accumulator_typing_env X dacc) nm
                   alias))).

(* This is the premise on the answer of [T.reify], for the [mode], [v]
   and [ty] that the calls before it return. Unlike [answer_keeps], this
   premise allows [Invalid_]. For [Simple], it requires
   [alias_equation_keeps] if [Simple.equal] returns false. *)
Definition answer_binds (R : readings) (X : expr_readings) (dacc : DA.t)
    (mode : Simplify.decl.Name_mode.t)
    (v : Simplify.decl.Variable_.t) (ty : T.t) (allow_lifting : bool)
    (answer : T.reification_result) : Prop :=
  match answer with
  | T.Cannot_reify => True
  (* CR-someday mshinwell: This arm rules out the lifting of a constant, at the
     normal name mode with lifting allowed, so the theorem does not cover
     it. Extend the statement to describe the returned accumulator and
     justify the replacement by a lifted constant (FlambdaReifySpec.v,
     decision D6). *)
  | T.Lift _ =>
    if_returns (Simplify.decl.Name_mode.is_normal mode)
      (fun normal => normal && allow_lifting = false)
  | T.Simple s =>
    if_returns (Simplify.decl.Simple.var v)
      (fun sv =>
         if_returns (Simplify.decl.Simple.equal s sv)
           (fun same => same = false -> alias_equation_keeps R X dacc v ty s))
  | T.Invalid_ => True
  end.

(* This is the premise on the declared calls of [try_to_reify]:
   [reify_keeps] (SimplifyReifyKeepsSpec.v) with [answer_binds] for the
   answer of [T.reify]. The premise quantifies over every pair of
   functions satisfying [tests_defined_at_toplevel] and
   [tests_symbol_projection], respectively. *)
Definition reify_binds_asks (R : readings) (X : expr_readings) (dacc : DA.t)
    (x : Simplify.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    : Prop :=
  if_returns (Simplify.decl.Bound_var.name_mode x)
    (fun mode =>
     if_returns (Simplify.decl.Bound_var.var x)
       (fun v =>
        if_returns (DA.denv dacc)
          (fun denv =>
           if_returns (Simplify.decl.Name.var v)
             (fun nm =>
              if_returns (DE.typing_env denv)
                (fun te =>
                 if_returns (T.Typing_env.find te nm (Some kind))
                   (fun ty =>
                    if_returns (DE.typing_env denv)
                      (fun te' =>
                       forall f g : Simplify.decl.Variable_.t -> M bool,
                         tests_defined_at_toplevel denv f ->
                         tests_symbol_projection denv g ->
                         if_returns (T.reify te' f g te' ty)
                           (answer_binds R X dacc mode v ty
                              allow_lifting)))))))).

(* ======================================================================== *)
(* 2. What the pair returned gives the [Let]                                *)
(* ======================================================================== *)

(* [term] and [dacc] are two arguments of [try_to_reify], and [out] its
   result. In the second case for a term, the same [tenv2] serves every
   [Let], [good] and [good']. [typing_env_kept] (FlambdaMeetKeepsSpec.v)
   says that [typing_env_fits] holds of [tenv2], that every type that fits
   [tenv1] fits [tenv2], and that [tenv2] keeps the kinds of simples and
   the names of [tenv1]. [named_as] says that [Simple s_m] gives the same
   value, heap and record as [d] wherever [d] runs in range from a [good]
   start to a value of the [Let]'s kind. *)
Definition reified_binds (R : readings) (X : expr_readings) (x_m : variable)
    (tenv1 : Typing_env.t) (term : Simplify.decl.Simplified_named.t)
    (dacc : DA.t)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * DA.t)
    : Prop :=
  (* CR-someday mshinwell: The theorem does not cover a valuation that satisfies
     the environment only in the model's weaker sense, which exempts the
     names that hold poison: reification trusts what the environment says
     of a name (the head of FlambdaReifySpec.v, discrepancy T6-1). *)
  match fst out with
  | Simplify.decl.Or_invalid.Invalid =>
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
      let_starts good good' tenv x_m kind d tenv1 ->
      forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
        (vars valuation : env) (v : value),
        starts good tenv statics vars valuation ->
        named_run_in_range vars statics hp v hp' ->
        exec_named statics hp rd vars d = Some (v, hp', rd') ->
        kind_of_value v <> kind
  | Simplify.decl.Or_invalid.Ok sn =>
    out = (Simplify.decl.Or_invalid.Ok term, dacc)
    (* CR-someday mshinwell: This case does not state that [tenv2] makes [x_m]
       an alias of [s_m], nor that the free names of the new term are those of
       [s]. *)
    \/ exists (s : Simple.t) (s_m : simple) (tenv2 : Typing_env.t),
         Simplify.decl.Simplified_named.named sn
         = Simplify.decl.Simplified_named.Simple s
         /\ simple_reads R s s_m
         /\ accumulator_reads R (snd out) tenv2
         /\ cue_of X (snd out) = cue_of X dacc
         /\ typing_env_kept tenv1 tenv2
         /\ forall (good good' : Typing_env.t -> static_env -> env -> Prop)
              (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
              let_starts good good' tenv x_m kind d tenv1 ->
              (* CR-someday mshinwell: Where [d] is a primitive of the heap, the
                 theorem does not give [named_as]: such a primitive may
                 change the heap, and a simple does not. The test
                 [named_changes_heap] is conservative (FlambdaHeapLawsSpec.v),
                 so [named_as] may hold of some of them. *)
              (named_changes_heap d = false ->
               named_as good tenv kind d (FlambdaTermLanguage.Simple s_m))
              /\ (good_valid good' ->
                  good_kept_by_equation good' tenv1 ->
                  let_starts good good' tenv x_m kind d tenv2)
  end.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [tenv1] is a reading of the typing environment of the given
   accumulator, the one after the binding of [x]. *)
(* CR-someday mshinwell: SimplifyReifyWitnessSpec.v shows, of one closed
   instance, that the conditions about the model in the premises and the
   conclusion can hold together, but that example does not establish the
   readings or [reify_binds_asks]. *)
Definition try_to_reify_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    reification R X name_of var_of kind_of ->
    forall (dacc : DA.t) (dbg : Simplify.decl.Debuginfo.t)
      (term : Simplify.decl.Simplified_named.t)
      (x : Simplify.decl.Bound_var.t) (kind_c : K.t)
      (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable),
      accumulator_reads R dacc tenv1 ->
      bound_variable_reads var_of x x_m ->
      in_scope_in_terms tenv1 x_m ->
      typing_env_fits tenv1 ->
      reify_binds_asks R X dacc x kind_c allow_lifting ->
      if_returns
        (Simplify.lifting.Reification.try_to_reify dacc dbg term x kind_c
           allow_lifting)
        (fun out => reified_binds R X x_m tenv1 term dacc out).
