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

(* REIFICATION FOR A [Let]: one statement of the function
   [try_to_reify] of the Rocq text of Simplify
   (lifting/Reification.v), FOR ALL THE ANSWERS OF [T.reify] BUT A
   CONSTANT THAT IS LIFTED: what the pair that the text returns gives
   the [Let] whose primitive was simplified. It is under one group of
   claims about the compiler (SimplifyReifyContractsSpec.v) and three
   shared groups, under a premise on what the declared calls return,
   and under conditions on the model's side that it takes and does
   not show.
   The declared function of that name is the one that
   [simplify_named] calls on the result of a primitive that asks for
   reification (the flag [try_reify] of the result).

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [reify_simple_reads] with
   [reify_simple_only_value] of [reification] (coverage and conditions:
   the two types of the witness, with no variables, symbols or aliases,
   for naked 0 and tagged 0, covered faithfully, and one model
   environment for both that is well formed and strictly satisfiable);
   [equation_terms] of [environments] (coverage and conditions: the
   input environment, which fits, with its one variable in its own
   cache, the name and the type of the equation, and a faithful reading
   of the modes of the environment answered), which fail separately or
   cannot hold together, as specified in their respective entries
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A
   reading outside an entry's coverage and conditions is not classified
   by that entry; another entry may still apply. It also assumes
   [simples_equal] of [reification] for every pair of simples; that
   field fails under the separate two-poison coverage and native-history
   conditions of the entry THE EQUALITY OF SIMPLES THAT READ AS POISON
   (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER).
   This is an additional reason for its existing coverage category, not
   another counted statement.

   ON RUNS: reach not shown. Counted on runs of the compiler's Simplify,
   on 27 November 2026, outside this tree, by a compiler that logs what
   [T.reify] answers at each call of [try_to_reify]: at 5370 of 6295
   calls at the default flags, and at 5671 of 6597 at -O3, the answer in
   that run was one of those that the premise on the calls lets through.
   THE PREMISES WERE CHECKED AT NO CALL: the one on the calls is of
   every fuel and every state, and of every two functions that have its
   two predicates; the conditions on the model's side are of an
   environment and of every start under it. A run decides neither. THE
   COUNT. The units: the 1021 of the tree's tests that are files .fl (in
   the run counted in SimplifyReifyKeepsSpec.v, Simplify returned on 975
   of the 1021). No input was built by hand. At the default flags, 6295
   calls. [T.reify] answered [Cannot_reify] at 2238, a Simple of
   which [Simple.equal] answered true with the simple of the variable
   at 244, and another Simple at 2888: those 5370 are the answers
   that the premise lets through. It answered a
   [Lift] where a constant was then lifted at 925: those it shuts
   out. It answered a [Lift] where nothing was lifted at none, and
   Invalid at none: OF THE BRANCH FOR INVALID THERE IS NO
   OBSERVATION ON A RUN. At -O3, 6597 calls: 2339, 312 and 3020
   (5671); 926; none and none.
   THE DEFINING EXPRESSION WHERE THE ANSWER WAS ANOTHER SIMPLE (the
   2888 calls at the default flags), by the compiler's own account
   of the effects of the primitive as it was before it was
   simplified: no effect and no coeffect at 2878; an allocation at
   10 (an immutable block of values at 8, a boxed number at 2). NONE
   IS ONE OF THE FOUR PRIMITIVES THAT THE MODEL HAS AS PRIMITIVES OF
   THE HEAP (below). THAT CLASSES THE PRIMITIVES OF THE COMPILER THAT
   THE RUN RECORDED, by its table of the primitives at those calls.
   IT DOES NOT CHECK THE CONDITION ON THE HEAP OF A READING IN THE
   MODEL ([named_changes_heap d = false]), NOR THE PREMISES TOGETHER.
   In the model an immutable block and a boxed
   number are values: THE MODEL DOES NOT SEE THAT AN ALLOCATION IS
   DROPPED, and of those 10 the statement says what it says of the
   others.
   WHAT THAT COUNT IS: what [T.reify] answered at each call, in the
   state of that run, with the two functions of the text. IT IS NOT
   THE PREMISE OF THE STATEMENT. What was compared for the claims
   about the compiler is in the head of SimplifyReifyContractsSpec.v.
   LIMITS: those units only; no program in OCaml source, and nothing
   of the standard library.

   WHAT THE TEXT DOES (lifting/Reification.v 281 to 333). It takes the
   name mode and the variable of the bound variable given, and the
   type that the typing environment of the accumulator has for that
   variable, and asks the declared [T.reify] about that type. By the
   answer:
   - [Cannot_reify]: it returns the term and the accumulator given.
   - [Lift]: where the name mode is the normal one and lifting is
     allowed, it calls the two functions of that file that make a
     static constant and lift it, and returns what the second
     returns. Otherwise it returns the term and the accumulator
     given.
   - [Simple]: where [Simple.equal] answers true of the simple and
     the variable, it returns the term and the accumulator given.
     Otherwise it adds, to the environment of the accumulator, the
     equation that makes the variable an alias of the simple, and
     returns a term that it makes of the simple with the accumulator
     that has that environment.
   - [Invalid_]: it returns Invalid, with the accumulator given.

   THE STATEMENT ([try_to_reify_binds_statement]). [x_m] is the
   variable of the [Let], and [tenv1] the environment that the
   accumulator given reads as: THE ENVIRONMENT AFTER THE BINDING.
   WHAT IT SAYS OF A [Let], IT SAYS OF EVERY [Let] OF THAT VARIABLE
   THAT [tenv1] FOLLOWS: of every two properties of a valuation
   [good] and [good'], every environment [tenv] where the [Let] is,
   every kind and every defining expression [d] as the model has it,
   such that [let_starts good good' tenv x_m kind d tenv1]. That
   [tenv1] follows the [Let] is what the theorem of the binding
   concludes of the accumulator that it returns
   ([add_variable_starts_statement], SimplifyBindingSpec.v). Under the
   premises, IF THE TEXT RETURNS, the pair that it returns has
   [reified_binds]:
   - Invalid: of every such [Let]: from a start under [tenv]
     ([starts good]), no run of [d] that is in range
     ([named_run_in_range]: of the variables, the static
     environment, the heap before, the value and the heap after)
     gives a value of the kind. It is the premise of the model's
     rule for a [Let] that goes wrong ([let_wrong_statement],
     FlambdaModelExitsSpec.v).
   - a term: EITHER the pair is the pair given; OR the term is a
     simple that reads as a simple [s_m] of the model, and THERE IS
     ONE ENVIRONMENT [tenv2] such that:
     the accumulator returned reads as [tenv2];
     the record of the uses of continuations of the accumulator
     returned is that of the accumulator given ([cue_of]);
     [tenv2] keeps [tenv1] ([typing_env_kept]: it fits, and what
     fitted [tenv1], was of a kind in it or was known to it is so in
     [tenv2]);
     and, of every such [Let]: IF [d] IS NO PRIMITIVE OF THE HEAP,
     [Simple s_m] does as [d] does ([named_as]: from a start under
     [tenv] where [d] has run in range to a value of the kind, it
     runs to the same value, heap and record); and, IF THE PROPERTY
     [good'] says that the static environment is valid and that no
     name under a [Get_tag] relation holds an immediate ([good_valid])
     and is kept by an equation that loses no valuation
     ([good_kept_by_equation], FlambdaModelReifyRunsSpec.v), [tenv2]
     follows the [Let] ([let_starts]).
   THE ENVIRONMENT IS SAID BEFORE THE PROPERTIES: it is one for every
   two of them, so a caller may take the conclusion at as many pairs
   of properties as it needs, with the one environment (for one, at
   the properties that keep what an outer place knew: [within],
   FlambdaModelExitsSpec.v).
   IT DOES NOT SAY WHICH OF THE TWO HOLDS OF A TERM, nor that the
   second is another pair than the pair given. It says nothing of the
   term where the pair is the pair given: what a theorem says of the
   term and the accumulator before this step, it says of them after
   it.

   THE CONDITION ON [d]. A RULE OF THE MODEL THAT TAKES [named_as]
   TAKES IT AS IT IS, with no condition (for one,
   [let_starts_named_as_statement], FlambdaModelExitsSpec.v). THE
   STATEMENT GIVES IT ONLY OF A [d] THAT IS NO PRIMITIVE OF THE HEAP:
   OF ANOTHER [d] IT DOES NOT GIVE THE [Let] THAT PREMISE. The
   condition is asked so that the heap after is the heap before:
   [named_as] is of the heap after, a simple leaves the heap as it
   came, and a primitive of the heap MAY change it. The test is
   conservative (its comment in FlambdaHeapLawsSpec.v): it is not said
   that the step is false of every primitive of the heap.
   The model has four ([heap_primitive], FlambdaPrimitiveModel.v):
   a block that is made mutable or unique, an array that is made
   mutable, and the two stores. [named_changes_heap]
   (FlambdaHeapLawsSpec.v) is true of them and of nothing else. OF A
   [Let] OF ONE OF THEM WHOSE TERM BECOMES ANOTHER SIMPLE, THE STATEMENT
   GIVES THE ENVIRONMENT ONLY. In the runs counted no such call was
   seen (above); nothing here says that there is none.

   THE PREMISE ON THE CALLS, [reify_binds_asks]. It is the nest of
   [reify_keeps] (SimplifyReifyKeepsSpec.v) on the declared calls of
   the text, in the order of the text, each with the arguments that
   the text gives it, with another thing asked of the answer of
   [T.reify] ([answer_binds]):
   - [Cannot_reify] and [Invalid_]: nothing is asked;
   - [Lift]: of what [Name_mode.is_normal] returns of the name mode,
     that it and the permission to lift are not both true. THE
     STATEMENT DOES NOT COVER A CONSTANT THAT IS LIFTED, and the
     premise shuts it out;
   - [Simple]: of what [Simple.var] returns of the variable and then
     [Simple.equal] of the two simples, WHERE IT IS FALSE: that the
     equation which makes the variable an alias of the simple keeps
     the environment ([alias_equation_keeps]). That is
     [equation_keeps] of SimplifyTypingEnvContractsSpec.v, of what
     [TE.add_equation] returns on the typing environment of the
     accumulator, for whatever [T.kind], [T.alias_type_of] and
     [Name.var] return before it. Where [Simple.equal] is true,
     nothing is asked.
   THE TWO FUNCTIONS THAT THE TEXT GIVES [T.reify] ARE NOT WRITTEN:
   each is said by what it returns, with the two predicates of
   SimplifyReifyKeepsSpec.v, whose head says what they are and what
   they are not. [T.reify] is asked with every two functions that
   have them; the proof shows that the two of the text do.
   Each call is asked wherever it returns, at every fuel and from
   every state: IT IS NO RECORD OF ONE RUN, and it does not say that
   a call returns.

   THE OTHER PREMISES. The accumulator given reads as [tenv1]
   ([accumulator_reads]), and the bound variable reads as [x_m], at
   the normal name mode ([bound_variable_reads], SimplifyBindingSpec.v).
   TWO ARE ABOUT THE MODEL, AND THIS STATEMENT TAKES THEM AS
   PREMISES: the variable may occur in terms under [tenv1]
   ([in_scope_in_terms]), and [tenv1] fits ([typing_env_fits],
   FlambdaMeetSpec.v of the model).
   THE CONDITIONS INSIDE THE CONCLUSION are about the model too: that
   [tenv1] follows the [Let]; that [d] is no primitive of the heap;
   that [good'] is valid and kept by an equation. THE STATEMENT TAKES
   THEM AS CONDITIONS. NO THEOREM OF THIS FILE SHOWS ANY OF THE SIX
   OF AN ENVIRONMENT THAT SIMPLIFY BUILDS: that is for the theorem
   that applies this one.
   THAT THE SIX CAN HOLD TOGETHER is shown of one closed instance of
   the model, with what the claims say of an answer that is another
   simple (SimplifyReifyWitnessSpec.v). THE WITNESS IS OF THOSE SIX
   CONDITIONS ONLY: not of the readings, not of what is asked of the
   calls ([reify_binds_asks]), not of what is asked of the equation.
   THE KIND THAT THE TEXT IS GIVEN ([kind_c]) IS NOT ASKED TO READ AS
   THE KIND OF A [Let]: the type found is the one that [tenv1] finds
   for the variable at the kind read, whatever that kind is.

   STRICT SATISFACTION, AND POISON. A start ([starts],
   FlambdaModelExitsSpec.v) has a valuation that satisfies the
   environment STRICTLY, and the two claims that carry the result
   ([reify_simple_only_value] and [reify_invalid]) are of such
   valuations only. STRICT IS WITH NO NAME EXEMPTED. The model has a
   weaker satisfaction, which exempts the names that hold poison. OF
   A VALUATION THAT SATISFIES THE ENVIRONMENT IN THAT WEAKER WAY ONLY
   THE STATEMENT SAYS NOTHING: reification trusts what the
   environment says of a name (the head of
   types/provers/FlambdaReifySpec.v of the model, discrepancy T6-1).

   IT IS OF THE TEXT, NOT OF THE DECLARED FUNCTION. [simplify_named]
   calls the declared [try_to_reify] (decl/Reification.v). That the
   declared function runs as this text is a claim of text. IT IS NOT
   MADE HERE: a statement of [simplify_named] that applies this one
   has to assume it.

   NOT COVERED.
   - A CONSTANT IS LIFTED (the answer [Lift], at the normal name
     mode, with lifting allowed): 925 of the 6295 calls counted. The
     text there calls the two functions of its file that make a
     static constant and lift it; what they do to the accumulator is
     not said here. The model's file of reification says, in the
     comment before [FlambdaReifySpec.reification_holds], that
     nothing there says that lifting is right (decision D6).
   - That the text returns.
   - That [Simple s_m] does as [d] does, where [d] is a primitive of
     the heap (above).
   - Which environment the accumulator returned reads as. It keeps
     [tenv1] and follows the [Let]; that it knows that the variable
     is the simple is not said.
   - That the free names of the term made are those of the simple.

   SimplifyReifyKeepsSpec.v states the answers after which the text
   returns the pair given, about the text alone and under no claim.
   This file imports it for its two predicates. The proof of this
   statement steps through the text once, for all the answers, and
   does not use the theorem of that file.

   This file is to be reviewed: the definitions of sections 1 and 2
   and the statement. The proof is in SimplifyReifyBindsProofs.v. The
   limits of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. This file follows no file of the
   compiler: it names the functions of the Rocq text of Simplify and
   of its declarations, and writes out no line of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Option
  Or_invalid Simple Simplified_named Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require Import FlambdaHeapLawsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyReifyContractsSpec
  SimplifyReifyKeepsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on what the calls return                                  *)
(* ======================================================================== *)

(* THE EQUATION THAT MAKES THE VARIABLE AN ALIAS OF THE SIMPLE KEEPS
   THE ENVIRONMENT ([equation_keeps],
   SimplifyTypingEnvContractsSpec.v), SAID AS A NEST on the calls that
   the text makes where it takes another simple: for whatever
   [T.kind] returns of the type found, for whatever [T.alias_type_of]
   returns of that kind and the simple, for whatever the name of the
   variable is, the equation of that name and that type, added to the
   typing environment of the accumulator, keeps. The form is that of
   [binding_keeps] (SimplifyBindingSpec.v). *)
Definition alias_equation_keeps (R : readings) (X : expr_readings)
    (dacc : DA.t) (v : SimplifyPort.decl.Variable_.t) (ty : T.t)
    (s : Simple.t) : Prop :=
  if_returns (T.kind ty)
    (fun k =>
       if_returns (T.alias_type_of k s)
         (fun alias =>
            if_returns (SimplifyPort.decl.Name.var v)
              (fun nm =>
                 equation_keeps R (accumulator_typing_env X dacc) nm
                   alias))).

(* WHAT IS ASKED OF THE ANSWER OF [T.reify], where [mode] and [v] are
   the name mode and the variable that the calls before it returned
   and [ty] is the type found. As [answer_keeps]
   (SimplifyReifyKeepsSpec.v), but: of an answer [Simple] of which
   [Simple.equal] answers false with the variable, that the equation
   keeps; and of Invalid, nothing. *)
Definition answer_binds (R : readings) (X : expr_readings) (dacc : DA.t)
    (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (ty : T.t) (allow_lifting : bool)
    (answer : T.reification_result) : Prop :=
  match answer with
  | T.Cannot_reify => True
  | T.Lift _ =>
    if_returns (SimplifyPort.decl.Name_mode.is_normal mode)
      (fun normal => normal && allow_lifting = false)
  | T.Simple s =>
    if_returns (SimplifyPort.decl.Simple.var v)
      (fun sv =>
         if_returns (SimplifyPort.decl.Simple.equal s sv)
           (fun same => same = false -> alias_equation_keeps R X dacc v ty s))
  | T.Invalid_ => True
  end.

(* WHAT IS ASKED OF THE DECLARED CALLS OF [try_to_reify], in the order
   of the text: the nest of [reify_keeps] (SimplifyReifyKeepsSpec.v),
   with [answer_binds] of the answer of [T.reify]. *)
Definition reify_binds_asks (R : readings) (X : expr_readings) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    : Prop :=
  if_returns (SimplifyPort.decl.Bound_var.name_mode x)
    (fun mode =>
     if_returns (SimplifyPort.decl.Bound_var.var x)
       (fun v =>
        if_returns (DA.denv dacc)
          (fun denv =>
           if_returns (SimplifyPort.decl.Name.var v)
             (fun nm =>
              if_returns (DE.typing_env denv)
                (fun te =>
                 if_returns (T.Typing_env.find te nm (Some kind))
                   (fun ty =>
                    if_returns (DE.typing_env denv)
                      (fun te' =>
                       forall f g : SimplifyPort.decl.Variable_.t -> M bool,
                         tests_defined_at_toplevel denv f ->
                         tests_symbol_projection denv g ->
                         if_returns (T.reify te' f g te' ty)
                           (answer_binds R X dacc mode v ty
                              allow_lifting)))))))).

(* ======================================================================== *)
(* 2. What the pair returned gives the [Let]                                *)
(* ======================================================================== *)

(* [x_m] is the variable of the [Let], and [tenv1] the environment
   that the accumulator given reads as; [term] and [dacc] are the term
   and the accumulator that [try_to_reify] was given. WHAT IS SAID OF
   A [Let] IS SAID OF EVERY [Let] OF THAT VARIABLE THAT [tenv1]
   FOLLOWS: of every two properties [good] and [good'], every
   environment [tenv] where the [Let] is, every kind and every
   defining expression [d] as the model has it, such that
   [let_starts good good' tenv x_m kind d tenv1]. Of the pair
   returned:
   - Invalid: of every such [Let]: from a start under [tenv]
     ([starts good]), no run of [d] that is in range
     ([named_run_in_range]) gives a value of the kind (the premise of
     the model's rule [let_wrong_statement], FlambdaModelExitsSpec.v);
   - a term: the pair is the pair given; or the term is a simple that
     reads as [s_m], and THERE IS ONE ENVIRONMENT [tenv2] such that:
     the accumulator returned reads as it; the record of the uses of
     continuations is that of the accumulator given ([cue_of],
     SimplifyExprReadingsSpec.v); [tenv2] keeps [tenv1]
     ([typing_env_kept], FlambdaMeetKeepsSpec.v of the model: it
     fits, and what fitted [tenv1], was of a kind in it or was known
     to it is so in [tenv2]); and, of every such [Let]:
     IF [d] IS NO PRIMITIVE OF THE HEAP ([named_changes_heap],
     FlambdaHeapLawsSpec.v of the model), [Simple s_m] does as [d] does
     ([named_as]); and, if the property [good'] says that the static
     environment is valid and that no name under a [Get_tag] relation
     holds an immediate ([good_valid]) and is kept by an equation
     that loses no valuation ([good_kept_by_equation]), [tenv2]
     follows the [Let] ([let_starts]). *)
Definition reified_binds (R : readings) (X : expr_readings) (x_m : variable)
    (tenv1 : Typing_env.t) (term : SimplifyPort.decl.Simplified_named.t)
    (dacc : DA.t)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t)
    : Prop :=
  match fst out with
  | SimplifyPort.decl.Or_invalid.Invalid =>
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
      let_starts good good' tenv x_m kind d tenv1 ->
      forall (statics : static_env) (hp hp' : heap) (rd rd' : read_record)
        (vars valuation : env) (v : value),
        starts good tenv statics vars valuation ->
        named_run_in_range vars statics hp v hp' ->
        exec_named statics hp rd vars d = Some (v, hp', rd') ->
        kind_of_value v <> kind
  | SimplifyPort.decl.Or_invalid.Ok sn =>
    out = (SimplifyPort.decl.Or_invalid.Ok term, dacc)
    \/ exists (s : Simple.t) (s_m : simple) (tenv2 : Typing_env.t),
         SimplifyPort.decl.Simplified_named.named sn
         = SimplifyPort.decl.Simplified_named.Simple s
         /\ simple_reads R s s_m
         /\ accumulator_reads R (snd out) tenv2
         /\ cue_of X (snd out) = cue_of X dacc
         /\ typing_env_kept tenv1 tenv2
         /\ forall (good good' : Typing_env.t -> static_env -> env -> Prop)
              (tenv : Typing_env.t) (kind : flambda_kind) (d : named),
              let_starts good good' tenv x_m kind d tenv1 ->
              (named_changes_heap d = false ->
               named_as good tenv kind d (FlambdaModel.Simple s_m))
              /\ (good_valid good' ->
                  good_kept_by_equation good' tenv1 ->
                  let_starts good good' tenv x_m kind d tenv2)
  end.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* [tenv1] is the environment that the accumulator given reads as: the
   one after the binding of the variable. *)
Definition try_to_reify_binds_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of ->
    reification R X name_of var_of kind_of ->
    forall (dacc : DA.t) (dbg : SimplifyPort.decl.Debuginfo.t)
      (term : SimplifyPort.decl.Simplified_named.t)
      (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t)
      (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable),
      accumulator_reads R dacc tenv1 ->
      bound_variable_reads var_of x x_m ->
      in_scope_in_terms tenv1 x_m ->
      typing_env_fits tenv1 ->
      reify_binds_asks R X dacc x kind_c allow_lifting ->
      if_returns
        (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
           allow_lifting)
        (fun out => reified_binds R X x_m tenv1 term dacc out).
