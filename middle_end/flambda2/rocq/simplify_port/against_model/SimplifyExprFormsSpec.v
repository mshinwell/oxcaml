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

(* THE FORMS OF THE STATEMENTS ABOUT THE FUNCTIONS OF SIMPLIFY ON
   EXPRESSIONS, shared by the statement of [simplify_expr] and of
   [rebuild_expr] (Simplify_expr.v) and by the statements of each
   constructor. THREE DEFINITIONS, and the forms that a statement of one
   constructor takes. NO STATEMENT, AND ONE GROUP OF CLAIMS
   ([simplified_eliminator], below): the rest only defines.

   1. [term_data]: WHAT A SIMPLIFIED EXPRESSION SAYS OF A TERM OF THE
      MODEL, under an environment, BY THE CONSTRUCTOR OF THE TERM. Of an
      [Apply_cont] it is the data of the landed theorem
      ([apply_cont_data], SimplifyApplyContSpec.v); of a [Switch], that
      of its landed theorem ([switch_described], SimplifySwitchSpec.v);
      of [Invalid], that the expression is the terminator Invalid. Of a
      [Let], a [Let_cont] (non-recursive or recursive) and an [Apply] it
      is an argument, one field of [in_work] for each: each is given the
      data of the terms inside (the body, the handlers); so is it of a
      [Let_static] (its body).
      Of a [Let_set_of_closures] it is False: NOT COVERED.
   2. [down]: THE WAY DOWN. A function [simplify] (the shape
      of [simplify_expr] at a fuel) satisfies [down] at the terms that
      [covered] admits if: for every term [e_m] that the expression reads
      as ([reads]), every accumulator that reads as [tenv] (which fits)
      with uses read as [old], and every [down_to_up] that gives [Q]
      wherever, for SOME VARIANT [e_m'] of [e_m] ([variant]), the new
      uses of each continuation SHOW THE EXITS of [e_m'] and the
      expression answered describes [e_m'] ([data]), the function
      gives [Q]; under what the constructor asks of the run ([asks]).
      THE EXITS ARE SHOWN AT EVERY PROPERTY THAT IS [good] SEEN FROM
      OUTER PLACES ([exits_shown_all], FlambdaModelExitsSpec.v): for
      every list of outer places that [tenv] knows, at [within_all good
      outers]. The empty list is the exits at [good]; the place of a
      [Let_cont] put in front is what the model's rules of its handler
      ask of the body. AND THE ENVIRONMENT OF EACH NEW USE KEEPS [tenv]
      ([uses_know]): it is kept from [tenv] as the meet keeps an
      environment (the model's [typing_env_kept]: it fits, what fits
      [tenv] fits it, a simple keeps its kind, every name known stays
      known), and every simple that may occur in terms under [tenv]
      may occur in terms under it. AND [kept] RELATES THE
      ACCUMULATOR GIVEN AND THE ONE HANDED ON (below). The landed theorems of an
      [Apply_cont] and of a [Switch] show the exits at [good] only: the
      steps at those constructors take stronger statements of them,
      each in a file of its constructor.
      A VARIANT, because a [Let] that [Let.pattern_match] opens shows a
      fresh variable, and the parameters of a handler are opened fresh
      too: the run speaks of the term with those names. [variant] IS
      ONE RELATION, FIXED HERE: the model's alpha_equivalent
      (nominal/FlambdaAlphaSpec.v), reflexive and a congruence (its
      rule Alpha_context); at the top its soundness and the model's
      refinement of equivalent terms carry the refinement of the
      variant to the term.
   3. [up]: THE WAY UP, in the form of the landed theorems of the way
      up. A function [rebuild] (the shape of [rebuild_expr] at a fuel)
      satisfies [up] if: of a simplified expression that describes
      [e_m] ([data]), under an upwards accumulator that has the
      property [acc_ok], is related to the answers [after]
      ([answers_of]) and has the free names [names], and an
      [after_rebuild] that gives [Q] of every term rebuilt that is a
      right rebuilding of [e_m] ([rebuilt_under]) under every
      accumulator that has [acc_ok] (and the three things below), the
      function gives [Q]; under what the constructor asks of the way up
      ([asks_up]).
   4. THE FORM OF A STATEMENT OF ONE CONSTRUCTOR ([down_step],
      [up_step]): given that [simplify_expr] (resp. [rebuild_expr]) at
      every fuel below [f] satisfies [down] (resp. [up]) at the terms
      that [covered] admits, it satisfies it at [f] at the terms of that
      constructor. The statement of the top then goes by induction on
      the fuel; a run that is out of fuel proves nothing.

   [answers_of] IS AN ARGUMENT TOO: the relation between an upwards
   accumulator and the answers of the model at the continuations that
   it has an entry for (one case for each kind of entry: it stays, it is
   unreachable, its rewrite drops arguments, a shortcut is recorded,
   its handler is inlinable). The landed [uacc_relates]
   (SimplifyExprUpRelationSpec.v) is that relation, with a case for
   each kind of entry; the landed [uacc_answers] is it at its first two
   cases. A statement that takes these forms names the relation that it
   takes.
   [answers_ok] IS AN ARGUMENT TOO: what the rules of the model ask of
   the answers around a term, which the relation does not give (that
   they permit every ending where the run fails, avoid the
   continuations and are stable in the variables that are not in scope
   of the term: answers_fail_any, answers_avoid, answers_stable of
   FlambdaModelExitsSpec.v). At the top it is of [answers_same]; a unit
   that rebuilds a term inside shows it of the answers inside.

   ONE GROUP OF CLAIMS, [simplified_eliminator], 1 field: the
   eliminator of a simplified expression runs its function on the parts
   that [se_parts] reads; for the way up, which opens a simplified
   expression with it. ASSUMED, NOT PROVED, with one line of what it
   says and one line of evidence that begins ASSUMED.

   [uses_of] IS AN ARGUMENT TOO, of [down]: the reading of the uses that
   an accumulator has recorded for a continuation. The landed
   [uses_read] reads only uses whose argument types are aliases of
   simples; the uses of a call carry unknown types, or aliases of
   variables bound in types only. So the reading is a parameter; the
   landed theorems take [uses_read].

   [kept] IS AN ARGUMENT TOO, of [down]: a relation between the
   accumulator that the function is given and the one that it hands to
   [down_to_up], told to [down_to_up] with the uses ([kept dacc
   dacc']). The way down of a [Let_cont] reads that accumulator, not
   only its uses (whether continuations are lifted, its lifted
   constants, the arities that it has recorded), and the unit of the
   [Let_cont] chooses the relation that it needs. A statement of one
   constructor holds FOR EVERY [kept] under premises on it: that it is
   reflexive ([kept_refl]), transitive ([kept_trans]) where the
   function makes two calls on the accumulator in a row, and kept by
   each declared call on the accumulator that the function makes
   ([kept_by], one premise for each call, each from any state). A
   statement that needs none of it takes [kept] as [fun _ _ => True].

   [acc_ok] IS AN ARGUMENT TOO, of [up]: a property of an upwards
   accumulator, asked of the one that the function is given and told to
   [after_rebuild] of each one that the function hands on. WHY: of the
   accumulator that the rebuilding hands on, [up] says three things
   only (the upwards environment and the creation accumulator of the
   one given; the free names). A step that reads more of the
   accumulator that the rebuilding of a term inside hands back (the
   way up of a [Let] reads the name modes of the free names, the lifted
   constants, the rewrites of the unboxing) has to ask what it reads of
   EVERY accumulator with those three things. They do not give the
   other properties that such a step may need, and such a premise may
   be false of some accumulators that have them. With [acc_ok], a step
   asks such premises only of accumulators that have [acc_ok]. A
   statement of one constructor holds FOR EVERY [acc_ok] under
   premises that the calls by which it makes the accumulator that it
   hands on keep [acc_ok], as one of the way down is of every [kept];
   the top chooses [acc_ok] and shows it of the first accumulator. A
   PROPERTY, NOT A RELATION: no step is known to need how the
   accumulator handed on relates to the one given. AT [acc_always],
   WHICH HOLDS OF EVERY ACCUMULATOR, THE FORM IS THAT OF BEFORE
   [acc_ok]: the hypothesis [acc_ok uacc] and the premise
   [acc_ok uacc'] are [True]. A statement that needs none of it takes
   [acc_always].

   [reads], [asks], [asks_up] and [covered] are ARGUMENTS: the reading
   of an expression of the compiler as a term of the model is not
   defined here (a [Let] that [Let.pattern_match] opens shows a fresh
   variable, so a reading is a relation and not a function), nor what
   each constructor asks of its run. A statement that takes these forms
   names them.

   This file follows no file of the compiler: it names functions of the
   Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetSpec
  FlambdaTypeGrammar FlambdaMeetKeepsSpec FlambdaBindingTime.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifySwitchSpec
  SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The data of a term                                                    *)
(* ======================================================================== *)

(* The simplified expression is the terminator Invalid and nothing
   around it. *)
Definition is_simplified_invalid (X : expr_readings)
    (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  exists (inv : SimplifyPort.decl.Flambda.Invalid.t)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_invalid inv, removed,
       is_cold).

(* THE TERMS OF EACH CONSTRUCTOR. *)
Definition is_let (e_m : FlambdaModel.expr) : Prop :=
  exists x kind d body, e_m = FlambdaModel.Let x kind d body.

Definition is_let_cont (e_m : FlambdaModel.expr) : Prop :=
  exists k h body, e_m = FlambdaModel.Let_cont_non_recursive k h body.

Definition is_let_cont_recursive (e_m : FlambdaModel.expr) : Prop :=
  exists handlers body, e_m = FlambdaModel.Let_cont_recursive handlers body.

Definition is_apply (e_m : FlambdaModel.expr) : Prop :=
  exists ap, e_m = FlambdaModel.Apply ap.

Definition is_apply_cont (e_m : FlambdaModel.expr) : Prop :=
  exists ac_m : FlambdaModel.apply_cont, e_m = FlambdaModel.Apply_cont ac_m.

Definition is_switch (e_m : FlambdaModel.expr) : Prop :=
  exists (s_m : FlambdaModel.simple)
    (arms_m : list (Z * FlambdaModel.apply_cont)),
    e_m = FlambdaModel.Switch s_m arms_m.

Definition is_invalid (e_m : FlambdaModel.expr) : Prop :=
  e_m = FlambdaModel.Invalid.

(* What the data of a term inside says: under an environment, of a
   simplified expression. *)
Definition inner_data : Type :=
  FlambdaTypingEnv.Typing_env.t -> SimplifyPort.decl.Simplified_expr.t ->
  Prop.

(* THE DATA OF A TERM OF EACH OF THOSE CONSTRUCTORS, AN ARGUMENT: one
   field for each constructor, each given the data of the terms inside
   it. *)
Record in_work : Type := {
  (* [Let x kind named body], given the data of [body]. *)
  let_data :
    inner_data -> FlambdaTypingEnv.Typing_env.t -> FlambdaModel.variable ->
    FlambdaKindModel.flambda_kind -> FlambdaModel.named ->
    FlambdaModel.expr -> SimplifyPort.decl.Simplified_expr.t -> Prop;
  (* [Let_cont_non_recursive k handler body], given the data of the
     handler's term and of [body]. *)
  let_cont_data :
    inner_data -> inner_data -> FlambdaTypingEnv.Typing_env.t ->
    FlambdaModel.continuation -> FlambdaModel.continuation_handler ->
    FlambdaModel.expr -> SimplifyPort.decl.Simplified_expr.t -> Prop;
  (* [Let_cont_recursive handlers body], given the data of the term of
     each handler (by its continuation) and of [body]. *)
  let_cont_recursive_data :
    (FlambdaModel.continuation -> inner_data) -> inner_data ->
    FlambdaTypingEnv.Typing_env.t ->
    list (FlambdaModel.continuation * FlambdaModel.continuation_handler) ->
    FlambdaModel.expr -> SimplifyPort.decl.Simplified_expr.t -> Prop;
  (* [Apply ap]. *)
  apply_data :
    FlambdaTypingEnv.Typing_env.t -> FlambdaModel.apply_expr ->
    SimplifyPort.decl.Simplified_expr.t -> Prop;
  (* [Let_static bindings body], given the data of [body]. *)
  let_static_data :
    inner_data -> FlambdaTypingEnv.Typing_env.t ->
    list FlambdaModel.static_binding ->
    SimplifyPort.decl.Simplified_expr.t -> Prop
}.

(* The term of a handler. *)
Definition handler_term (h : FlambdaModel.continuation_handler)
    : FlambdaModel.expr :=
  match h with FlambdaModel.Handler _ _ e => e end.

(* THE DATA OF A TERM, by its constructor. *)
Fixpoint term_data (R : readings) (X : expr_readings)
    (S : switch_readings) (W : in_work)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (e_m : FlambdaModel.expr) {struct e_m} : inner_data :=
  fun tenv se =>
    match e_m with
    | FlambdaModel.Let x kind named body =>
      let_data W (term_data R X S W good body) tenv x kind named body se
    | FlambdaModel.Let_cont_non_recursive k h body =>
      let_cont_data W
        (match h with
         | FlambdaModel.Handler _ _ e => term_data R X S W good e
         end)
        (term_data R X S W good body) tenv k h body se
    | FlambdaModel.Let_cont_recursive handlers body =>
      let_cont_recursive_data W
        ((fix of_handlers
              (l : list (FlambdaModel.continuation
                         * FlambdaModel.continuation_handler))
              : FlambdaModel.continuation -> inner_data :=
            match l with
            | [] => fun _ _ _ => False
            | (k', FlambdaModel.Handler _ _ e) :: l' =>
              fun k tenv' se' =>
                (k = k' /\ term_data R X S W good e tenv' se')
                \/ (k <> k' /\ of_handlers l' k tenv' se')
            end) handlers)
        (term_data R X S W good body) tenv handlers body se
    | FlambdaModel.Apply ap => apply_data W tenv ap se
    | FlambdaModel.Apply_cont ac_m => apply_cont_data R X tenv ac_m se
    | FlambdaModel.Switch s_m arms_m =>
      switch_described R X S good tenv s_m arms_m se
    | FlambdaModel.Invalid => is_simplified_invalid X se
    | FlambdaModel.Let_set_of_closures _ _ _ _ => False
    | FlambdaModel.Let_static bindings body =>
      let_static_data W (term_data R X S W good body) tenv bindings se
    end.

(* ======================================================================== *)
(* 2. The way down                                                          *)
(* ======================================================================== *)

(* THE VARIANTS OF A TERM: the model's alpha-equivalence. *)
Definition variant : FlambdaModel.expr -> FlambdaModel.expr -> Prop :=
  FlambdaAlphaSpec.alpha_equivalent.

(* THE ENVIRONMENT OF EACH USE KEEPS [tenv]: [typing_env_kept] of the
   model (FlambdaMeetKeepsSpec.v), whose last part is that every name
   that [tenv] knows it knows; and every simple that may occur in terms
   under [tenv] (bound at the normal mode) may occur in terms under
   it, which [typing_env_kept] does not say (it speaks of names at any
   mode). *)
Definition uses_know (tenv : FlambdaTypingEnv.Typing_env.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    : Prop :=
  Forall
    (fun use =>
       FlambdaMeetKeepsSpec.typing_env_kept tenv (fst use)
       /\ (forall s : FlambdaModel.simple,
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s = true ->
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) (fst use) s
             = true))
    uses.

(* THE PREMISES ON [kept] THAT A STATEMENT OF ONE CONSTRUCTOR TAKES. *)
Definition kept_refl (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc : DA.t, kept dacc dacc.

Definition kept_trans (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc1 dacc2 dacc3 : DA.t,
    kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3.

(* A call [m] made on [dacc], wherever it returns, answers an
   accumulator ([acc_of] of its answer) related to [dacc] by [kept]. A
   premise on one declared call, from any state. *)
Definition kept_by {A : Type} (kept : DA.t -> DA.t -> Prop) (dacc : DA.t)
    (m : M A) (acc_of : A -> DA.t) : Prop :=
  if_returns m (fun a => kept dacc (acc_of a)).

(* The shape of a function on the way down: [simplify_expr] at a fuel. *)
Definition down_function : Type :=
  DA.t -> SimplifyPort.decl.Flambda.Expr.t ->
  SimplifyPort.decl.Simplify_common.down_to_up
    SimplifyPort.decl.Simplified_expr.t ->
  M (SimplifyPort.decl.Simplified_expr.t * DA.t).

(* THE WAY DOWN, at the terms that [covered] admits. *)
Definition down (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (covered : FlambdaModel.expr -> Prop)
    (uses_of :
       DA.t -> SimplifyPort.decl.Continuation.t ->
       list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple) ->
       Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (asks : DA.t -> FlambdaTypingEnv.Typing_env.t ->
            (SimplifyPort.decl.Continuation.t ->
             FlambdaModel.handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (data : FlambdaModel.expr -> inner_data) (simplify : down_function)
    : Prop :=
  forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
    (dacc : DA.t) (expr : SimplifyPort.decl.Flambda.Expr.t)
    (e_m : FlambdaModel.expr) (tenv : FlambdaTypingEnv.Typing_env.t)
    (old : SimplifyPort.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (down_to_up :
       SimplifyPort.decl.Simplify_common.down_to_up
         SimplifyPort.decl.Simplified_expr.t),
    covered e_m ->
    reads expr e_m ->
    accumulator_reads R dacc tenv ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    (forall k, uses_of dacc k (old k)) ->
    asks dacc tenv metadata_of expr e_m ->
    (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t)
       (e_m' : FlambdaModel.expr),
       variant e_m e_m' ->
       (forall k : SimplifyPort.decl.Continuation.t,
          exists new,
            uses_of dacc' k (new ++ old k)
            /\ FlambdaModelExitsSpec.exits_shown_all good tenv e_m'
                 (cont_of X k) (metadata_of k) new
            /\ uses_know tenv new) ->
       kept dacc dacc' ->
       data e_m' tenv se ->
       if_returns (down_to_up dacc' se) Q) ->
    if_returns (simplify dacc expr down_to_up) Q.

(* ======================================================================== *)
(* 3. The way up                                                            *)
(* ======================================================================== *)

(* THE ELIMINATOR OF A SIMPLIFIED EXPRESSION runs its function on the
   parts that [se_parts] reads. *)
Record simplified_eliminator (X : expr_readings) : Prop := {
  (* [SE.match_t se f] runs as [f] on the four parts of [se]. *)
  (* ASSUMED. Read: decl/Simplified_expr.v 82 to 83 (the extraction is
     the record pattern of the four fields) and simplify/
     simplified_expr.ml (the type). MAY FAIL IF [se_parts] reads the parts
     wrongly. Tested: by a test outside this tree, on 27 November 2026:
     the text that the extraction puts for [match_t], applied to what
     the compiler's [simplify_expr] answers on 8 terms built by hand
     (Apply_conts, Lets of primitives and of a simple, nested Lets, a
     Switch of two arms, an Invalid; none cold), the parts read by the
     four fields of the record: [f] gets the four fields, is called
     once, and an exception of [f] passes, in 8 of 8; two controls (the
     first two parts swapped; the terminator of another expression) are
     seen. Not a run of Simplify on a unit. *)
  match_t_parts :
    forall (A : Type) (se : SimplifyPort.decl.Simplified_expr.t)
      (f : SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_ ->
           SimplifyPort.decl.Simplified_expr.simplified_terminator_ ->
           SimplifyPort.decl.Removed_operations.t -> bool -> M A)
      (n : nat) (s : ocaml_state),
      SimplifyPort.Port_monad.run
        (SimplifyPort.decl.Simplified_expr.match_t se f) n s
      = SimplifyPort.Port_monad.run
          (let '(l, t, r, c) := se_parts X se in f l t r c) n s
}.

(* THE PROPERTY OF AN UPWARDS ACCUMULATOR THAT ALWAYS HOLDS: at it,
   [up] is the form without [acc_ok]. *)
Definition acc_always : SimplifyPort.decl.Upwards_acc.t -> Prop :=
  fun _ => True.

(* The shape of a function on the way up: [rebuild_expr] at a fuel. *)
Definition up_function : Type :=
  SimplifyPort.decl.Simplified_expr.t -> SimplifyPort.decl.Upwards_acc.t ->
  SimplifyPort.decl.Simplify_common.after_rebuild ->
  M (SimplifyPort.decl.Rebuilt_expr.t * SimplifyPort.decl.Upwards_acc.t).

(* THE WAY UP, at the terms that [covered] admits. *)
Definition up (X : expr_readings) (U : up_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (answers_of :
       SimplifyPort.decl.Upwards_acc.t -> FlambdaModelExitsSpec.answers ->
       Prop)
    (answers_ok : FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaModel.expr -> Prop)
    (asks_up : SimplifyPort.decl.Upwards_acc.t ->
               FlambdaTypingEnv.Typing_env.t ->
               SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr ->
               Prop)
    (acc_ok : SimplifyPort.decl.Upwards_acc.t -> Prop)
    (data : FlambdaModel.expr -> inner_data) (rebuild : up_function)
    : Prop :=
  forall (Q : SimplifyPort.decl.Rebuilt_expr.t
              * SimplifyPort.decl.Upwards_acc.t -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers)
    (names : list FlambdaModel.variable) (e_m : FlambdaModel.expr)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild),
    covered e_m ->
    data e_m tenv se ->
    asks_up uacc tenv se e_m ->
    acc_ok uacc ->
    answers_of uacc after ->
    answers_ok e_m after ->
    uacc_names X U uacc names ->
    (forall (re : SimplifyPort.decl.Rebuilt_expr.t)
       (uacc' : SimplifyPort.decl.Upwards_acc.t) (e' : FlambdaModel.expr),
       rebuilt_reads X re e' ->
       FlambdaModelExitsSpec.rebuilt_under good tenv after e_m e' ->
       ue_of X uacc' = ue_of X uacc ->
       SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
       = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
       uacc_names X U uacc'
         (names ++ FlambdaBindersSpec.free_variables_of_expr e') ->
       acc_ok uacc' ->
       if_returns (after_rebuild re uacc') Q) ->
    if_returns (rebuild se uacc after_rebuild) Q.

(* ======================================================================== *)
(* 4. The form of a statement of one constructor                            *)
(* ======================================================================== *)

(* [f'] is below [f]: [f] is [f'] with one [More] or more. *)
Inductive below (f' : fuel) : fuel -> Prop :=
| Below_one : below f' (More f')
| Below_more : forall f : fuel, below f' f -> below f' (More f).

(* THE WAY DOWN AT ONE CONSTRUCTOR ([is_c] says which terms are of it):
   if [simplify_expr] at every fuel below [f] satisfies [down] at the
   terms that [covered] admits, it satisfies [down] at [f] at those of
   them that are of the constructor. *)
Definition down_step (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (covered is_c : FlambdaModel.expr -> Prop)
    (uses_of :
       DA.t -> SimplifyPort.decl.Continuation.t ->
       list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple) ->
       Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (asks : DA.t -> FlambdaTypingEnv.Typing_env.t ->
            (SimplifyPort.decl.Continuation.t ->
             FlambdaModel.handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> FlambdaModel.expr -> Prop)
    (data : FlambdaModel.expr -> inner_data) : Prop :=
  forall f : fuel,
    (forall f' : fuel,
       below f' f ->
       down R X good covered uses_of kept reads asks data
         (SimplifyPort.Simplify_expr.simplify_expr f')) ->
    down R X good (fun e_m => covered e_m /\ is_c e_m) uses_of kept reads
      asks data (SimplifyPort.Simplify_expr.simplify_expr f).

(* THE WAY UP AT ONE CONSTRUCTOR, in the same form, of [rebuild_expr]. *)
Definition up_step (X : expr_readings) (U : up_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop)
    (answers_of :
       SimplifyPort.decl.Upwards_acc.t -> FlambdaModelExitsSpec.answers ->
       Prop)
    (answers_ok : FlambdaModel.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered is_c : FlambdaModel.expr -> Prop)
    (asks_up : SimplifyPort.decl.Upwards_acc.t ->
               FlambdaTypingEnv.Typing_env.t ->
               SimplifyPort.decl.Simplified_expr.t -> FlambdaModel.expr ->
               Prop)
    (acc_ok : SimplifyPort.decl.Upwards_acc.t -> Prop)
    (data : FlambdaModel.expr -> inner_data) : Prop :=
  forall f : fuel,
    (forall f' : fuel,
       below f' f ->
       up X U good answers_of answers_ok covered asks_up acc_ok data
         (SimplifyPort.Simplify_expr.rebuild_expr f')) ->
    up X U good answers_of answers_ok (fun e_m => covered e_m /\ is_c e_m)
      asks_up acc_ok data (SimplifyPort.Simplify_expr.rebuild_expr f).
