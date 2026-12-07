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

(* The forms of the statements about the functions of Simplify on
   expressions, shared by the statements of [simplify_expr] and
   [rebuild_expr] (Simplify_expr.v) and by the statement of each
   constructor. The file states no theorem. README.md explains the terms
   reading, contract, covered, the accumulator, the way down and the way up.

   - [term_data] is what a simplified expression says of a term of the
     model, by the constructor of the term.
   - [down] is the form of the way down and [up] the form of the way up,
     each at the terms that the parameter [covered] admits.
   - [down_step] and [up_step] are the form of the statement of one
     constructor: if [simplify_expr] (or [rebuild_expr]) satisfies the form
     at the covered terms at every fuel below [f], it satisfies it at [f] at
     the covered terms of that constructor. A statement of the two functions
     on every covered term then goes by induction on the fuel.

   The forms take as parameters the reading of an expression of the
   compiler as a term of the model ([reads]), which is a relation since a
   [Let] that [Let.pattern_match] opens shows a fresh variable; what each
   constructor asks of its run on the way down and on the way up ([asks],
   [asks_up]); and the parameters explained at [down] and [up].

   The file declares one contract, [simplified_eliminator], whose field is
   an unproved claim. It follows no file of the compiler: it names
   functions of the Rocq text of Simplify and writes out none of them. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaBindersSpec FlambdaAlphaSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetSpec
  FlambdaTypeGrammar FlambdaMeetKeepsSpec FlambdaBindingTime.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.env.Upwards_acc.
From Simplify.decl Require Continuation Downwards_acc Flambda
  Rebuilt_expr Simplified_expr Simplify_common Upwards_acc.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifySwitchSpec
  SimplifyExprUpReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The data of a term                                                    *)
(* ======================================================================== *)

(* The simplified expression is the terminator Invalid and nothing
   around it. *)
Definition is_simplified_invalid (X : expr_readings)
    (se : Simplify.decl.Simplified_expr.t) : Prop :=
  exists (inv : Simplify.decl.Flambda.Invalid.t)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_invalid inv, removed,
       is_cold).

(* The terms of each constructor. *)
Definition is_let (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists x kind d body, e_m = FlambdaTermLanguage.Let x kind d body.

Definition is_let_cont (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists k h body, e_m = FlambdaTermLanguage.Let_cont_non_recursive k h body.

Definition is_let_cont_recursive (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists handlers body, e_m = FlambdaTermLanguage.Let_cont_recursive handlers body.

Definition is_apply (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists ap, e_m = FlambdaTermLanguage.Apply ap.

Definition is_apply_cont (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists ac_m : FlambdaApplyContExpr.apply_cont, e_m = FlambdaTermLanguage.Apply_cont ac_m.

Definition is_switch (e_m : FlambdaTermLanguage.expr) : Prop :=
  exists (s_m : FlambdaIdentifiers.simple)
    (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)),
    e_m = FlambdaTermLanguage.Switch s_m arms_m.

Definition is_invalid (e_m : FlambdaTermLanguage.expr) : Prop :=
  e_m = FlambdaTermLanguage.Invalid.

(* What the data of a term inside says of a simplified expression, under
   a typing environment. *)
Definition inner_data : Type :=
  FlambdaTypingEnv.Typing_env.t -> Simplify.decl.Simplified_expr.t ->
  Prop.

(* The data of a [Let], a [Let_cont], a recursive [Let_cont], an [Apply]
   and a [Let_static], a parameter: one field for each constructor, each
   given the data of the terms inside it. *)
Record in_work : Type := {
  (* [Let x kind named body], given the data of [body]. *)
  let_data :
    inner_data -> FlambdaTypingEnv.Typing_env.t -> FlambdaIdentifiers.variable ->
    FlambdaKind.flambda_kind -> FlambdaTermLanguage.named ->
    FlambdaTermLanguage.expr -> Simplify.decl.Simplified_expr.t -> Prop;
  (* [Let_cont_non_recursive k handler body], given the data of the
     handler's term and of [body]. *)
  let_cont_data :
    inner_data -> inner_data -> FlambdaTypingEnv.Typing_env.t ->
    FlambdaIdentifiers.continuation -> FlambdaTermLanguage.continuation_handler ->
    FlambdaTermLanguage.expr -> Simplify.decl.Simplified_expr.t -> Prop;
  (* [Let_cont_recursive handlers body], given the data of the term of
     each handler (by its continuation) and of [body]. *)
  let_cont_recursive_data :
    (FlambdaIdentifiers.continuation -> inner_data) -> inner_data ->
    FlambdaTypingEnv.Typing_env.t ->
    list (FlambdaIdentifiers.continuation * FlambdaTermLanguage.continuation_handler) ->
    FlambdaTermLanguage.expr -> Simplify.decl.Simplified_expr.t -> Prop;
  (* [Apply ap]. *)
  apply_data :
    FlambdaTypingEnv.Typing_env.t -> FlambdaApplyExpr.apply_expr ->
    Simplify.decl.Simplified_expr.t -> Prop;
  (* [Let_static bindings body], given the data of [body]. *)
  let_static_data :
    inner_data -> FlambdaTypingEnv.Typing_env.t ->
    list FlambdaTermLanguage.static_binding ->
    Simplify.decl.Simplified_expr.t -> Prop
}.

(* The term of a handler. *)
Definition handler_term (h : FlambdaTermLanguage.continuation_handler)
    : FlambdaTermLanguage.expr :=
  match h with FlambdaTermLanguage.Handler _ _ e => e end.

(* The data of a term, by its constructor: for an [Apply_cont],
   [apply_cont_data] (SimplifyApplyContSpec.v); for a [Switch],
   [switch_described] (SimplifySwitchSpec.v); for [Invalid],
   [is_simplified_invalid]; for the constructors of the fields of [W], those
   fields. *)
Fixpoint term_data (R : readings) (X : expr_readings)
    (S : switch_readings) (W : in_work)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (e_m : FlambdaTermLanguage.expr) {struct e_m} : inner_data :=
  fun tenv se =>
    match e_m with
    | FlambdaTermLanguage.Let x kind named body =>
      let_data W (term_data R X S W good body) tenv x kind named body se
    | FlambdaTermLanguage.Let_cont_non_recursive k h body =>
      let_cont_data W
        (match h with
         | FlambdaTermLanguage.Handler _ _ e => term_data R X S W good e
         end)
        (term_data R X S W good body) tenv k h body se
    | FlambdaTermLanguage.Let_cont_recursive handlers body =>
      let_cont_recursive_data W
        ((fix of_handlers
              (l : list (FlambdaIdentifiers.continuation
                         * FlambdaTermLanguage.continuation_handler))
              : FlambdaIdentifiers.continuation -> inner_data :=
            match l with
            | [] => fun _ _ _ => False
            | (k', FlambdaTermLanguage.Handler _ _ e) :: l' =>
              fun k tenv' se' =>
                (k = k' /\ term_data R X S W good e tenv' se')
                \/ (k <> k' /\ of_handlers l' k tenv' se')
            end) handlers)
        (term_data R X S W good body) tenv handlers body se
    | FlambdaTermLanguage.Apply ap => apply_data W tenv ap se
    | FlambdaTermLanguage.Apply_cont ac_m => apply_cont_data R X tenv ac_m se
    | FlambdaTermLanguage.Switch s_m arms_m =>
      switch_described R X S good tenv s_m arms_m se
    | FlambdaTermLanguage.Invalid => is_simplified_invalid X se
    (* CR-someday mshinwell: [term_data] gives no description of a
       [Let_set_of_closures]. *)
    | FlambdaTermLanguage.Let_set_of_closures _ _ _ _ => False
    | FlambdaTermLanguage.Let_static bindings body =>
      let_static_data W (term_data R X S W good body) tenv bindings se
    end.

(* ======================================================================== *)
(* 2. The way down                                                          *)
(* ======================================================================== *)

(* The variants of a term: the model's alpha-equivalence. [down] speaks of
   a variant because a [Let] that [Let.pattern_match] opens shows a fresh
   variable, and the parameters of a handler are opened fresh too. At the
   top, the soundness of alpha-equivalence and the model's refinement of
   equivalent terms carry the refinement of the variant to the term. *)
Definition variant : FlambdaTermLanguage.expr -> FlambdaTermLanguage.expr -> Prop :=
  FlambdaAlphaSpec.alpha_equivalent.

(* The typing environment of each use keeps [tenv] ([typing_env_kept],
   FlambdaMeetKeepsSpec.v), and every simple that may occur in terms under
   [tenv] ([mem_simple] at the normal name mode) may occur in terms under
   it. The name-membership test in [typing_env_kept] does not specify a
   name mode. *)
Definition uses_know (tenv : FlambdaTypingEnv.Typing_env.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple))
    : Prop :=
  Forall
    (fun use =>
       FlambdaMeetKeepsSpec.typing_env_kept tenv (fst use)
       /\ (forall s : FlambdaIdentifiers.simple,
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s = true ->
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) (fst use) s
             = true))
    uses.

(* [kept] is a parameter of [down]: a relation between the accumulator
   that the function is given and the one that it hands to [down_to_up],
   since the way down of a [Let_cont] looks at that accumulator, not only at
   its uses. A statement of one constructor holds for every [kept], under
   the premises that it is reflexive ([kept_refl]), transitive
   ([kept_trans]) where the function makes two calls on the accumulator in
   a row, and kept by each declared call on the accumulator that the
   function makes ([kept_by]). *)
Definition kept_refl (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc : DA.t, kept dacc dacc.

Definition kept_trans (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc1 dacc2 dacc3 : DA.t,
    kept dacc1 dacc2 -> kept dacc2 dacc3 -> kept dacc1 dacc3.

(* If the call [m] on [dacc] returns, [kept] relates [dacc] to the
   accumulator [acc_of] of its answer. It is a premise on one declared
   call, at every fuel and from every state. *)
Definition kept_by {A : Type} (kept : DA.t -> DA.t -> Prop) (dacc : DA.t)
    (m : M A) (acc_of : A -> DA.t) : Prop :=
  if_returns m (fun a => kept dacc (acc_of a)).

(* The shape of a function on the way down: [simplify_expr] at a fuel. *)
Definition down_function : Type :=
  DA.t -> Simplify.decl.Flambda.Expr.t ->
  Simplify.decl.Simplify_common.down_to_up
    Simplify.decl.Simplified_expr.t ->
  M (Simplify.decl.Simplified_expr.t * DA.t).

(* The way down, at the terms that [covered] admits. Assume [reads]
   relates the expression to [e_m], [dacc] has a reading [tenv]
   ([accumulator_reads]) that satisfies [typing_env_fits], [old k] is a
   reading by [uses_of] of the uses of each continuation [k], and [asks]
   holds. Assume [down_to_up] gives [Q] on every [dacc'] and [se] such
   that, for some variant [e_m'] of [e_m], the uses of each continuation
   [k] in [dacc'] have a reading [new ++ old k] where [new] satisfies
   [exits_shown_all] and [uses_know], [kept dacc dacc'] holds, and [data]
   holds of [se] at [e_m']. Then [simplify] gives [Q]. A function gives
   [Q] when [Q] holds of what it returns, if it returns.

   [uses_of] is a parameter because [uses_read]
   (SimplifyExprReadingsSpec.v) gives a reading only to uses whose argument
   types are aliases of simples, and the uses of a call carry unknown types
   or aliases of variables bound only in types. *)
Definition down (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       DA.t -> Simplify.decl.Continuation.t ->
       list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple) ->
       Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (asks : DA.t -> FlambdaTypingEnv.Typing_env.t ->
            (Simplify.decl.Continuation.t ->
             FlambdaTermLanguage.handler_metadata) ->
            Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (data : FlambdaTermLanguage.expr -> inner_data) (simplify : down_function)
    : Prop :=
  forall (Q : Simplify.decl.Simplified_expr.t * DA.t -> Prop)
    (dacc : DA.t) (expr : Simplify.decl.Flambda.Expr.t)
    (e_m : FlambdaTermLanguage.expr) (tenv : FlambdaTypingEnv.Typing_env.t)
    (old : Simplify.decl.Continuation.t ->
           list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple))
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (down_to_up :
       Simplify.decl.Simplify_common.down_to_up
         Simplify.decl.Simplified_expr.t),
    covered e_m ->
    reads expr e_m ->
    accumulator_reads R dacc tenv ->
    FlambdaMeetSpec.typing_env_fits tenv ->
    (forall k, uses_of dacc k (old k)) ->
    asks dacc tenv metadata_of expr e_m ->
    (forall (dacc' : DA.t) (se : Simplify.decl.Simplified_expr.t)
       (e_m' : FlambdaTermLanguage.expr),
       variant e_m e_m' ->
       (forall k : Simplify.decl.Continuation.t,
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

(* The eliminator of a simplified expression runs its function on the
   parts of the expression that [se_parts] gives. *)
Record simplified_eliminator (X : expr_readings) : Prop := {
  (* [SE.match_t se f] runs as [f] on the four parts of [se]. *)
  (* Evidence: decl/Simplified_expr.v lines 82 to 83, where the extraction
     is the record pattern of the four fields, and
     simplify/simplified_expr.ml (the type). *)
  match_t_parts :
    forall (A : Type) (se : Simplify.decl.Simplified_expr.t)
      (f : Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_ ->
           Simplify.decl.Simplified_expr.simplified_terminator_ ->
           Simplify.decl.Removed_operations.t -> bool -> M A)
      (n : nat) (s : ocaml_state),
      Simplify.Port_monad.run
        (Simplify.decl.Simplified_expr.match_t se f) n s
      = Simplify.Port_monad.run
          (let '(l, t, r, c) := se_parts X se in f l t r c) n s
}.

(* The property of an upwards accumulator that always holds: at it,
   [acc_ok uacc] and [acc_ok uacc'] in [up] are [True]. A statement that
   needs no [acc_ok] takes [acc_always]. *)
Definition acc_always : Simplify.decl.Upwards_acc.t -> Prop :=
  fun _ => True.

(* The shape of a function on the way up: [rebuild_expr] at a fuel. *)
Definition up_function : Type :=
  Simplify.decl.Simplified_expr.t -> Simplify.decl.Upwards_acc.t ->
  Simplify.decl.Simplify_common.after_rebuild ->
  M (Simplify.decl.Rebuilt_expr.t * Simplify.decl.Upwards_acc.t).

(* The way up, at the terms that [covered] admits. Assume [data] holds of
   [se] at [e_m], [uacc] has [acc_ok], [answers_of] relates it to the
   answers [after], its free names have the reading [names], and [asks_up]
   and [answers_ok] hold. Assume [after_rebuild] gives [Q] on every rebuilt
   term with a reading [e'] that satisfies [rebuilt_under], and every
   accumulator [uacc'] with [acc_ok], the upwards environment and creation
   accumulator of [uacc], and as free names [names] and those of [e']. Then
   [rebuild] gives [Q].

   [answers_of] relates an upwards accumulator to the answers of the model
   at the continuations for which it has an entry; [uacc_relates]
   (SimplifyExprUpRelationSpec.v) is one such relation. [answers_ok] is
   what the model's rules ask of those answers and [answers_of] does not
   give; [the_answers_ok] (SimplifyExprCorrectBaseSpec.v) is one choice.

   With [acc_ok], a statement that looks at more of [uacc'] than [up] gives,
   as the way up of a [Let] does, assumes it only of accumulators with
   [acc_ok]. A statement of one constructor holds for every [acc_ok] that
   the calls making [uacc'] keep. *)
Definition up (X : expr_readings) (U : up_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (answers_of :
       Simplify.decl.Upwards_acc.t -> FlambdaModelExitsSpec.answers ->
       Prop)
    (answers_ok : FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered : FlambdaTermLanguage.expr -> Prop)
    (asks_up : Simplify.decl.Upwards_acc.t ->
               FlambdaTypingEnv.Typing_env.t ->
               Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr ->
               Prop)
    (acc_ok : Simplify.decl.Upwards_acc.t -> Prop)
    (data : FlambdaTermLanguage.expr -> inner_data) (rebuild : up_function)
    : Prop :=
  forall (Q : Simplify.decl.Rebuilt_expr.t
              * Simplify.decl.Upwards_acc.t -> Prop)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers)
    (names : list FlambdaIdentifiers.variable) (e_m : FlambdaTermLanguage.expr)
    (se : Simplify.decl.Simplified_expr.t)
    (uacc : Simplify.decl.Upwards_acc.t)
    (after_rebuild : Simplify.decl.Simplify_common.after_rebuild),
    covered e_m ->
    data e_m tenv se ->
    asks_up uacc tenv se e_m ->
    acc_ok uacc ->
    answers_of uacc after ->
    answers_ok e_m after ->
    uacc_names X U uacc names ->
    (forall (re : Simplify.decl.Rebuilt_expr.t)
       (uacc' : Simplify.decl.Upwards_acc.t) (e' : FlambdaTermLanguage.expr),
       rebuilt_reads X re e' ->
       FlambdaModelExitsSpec.rebuilt_under good tenv after e_m e' ->
       ue_of X uacc' = ue_of X uacc ->
       Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
       = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc) ->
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

(* The way down at one constructor ([is_c] says which terms are of it):
   if [simplify_expr] at every fuel below [f] satisfies [down] at the
   terms that [covered] admits, it satisfies [down] at [f] at those of
   them that are of the constructor. *)
Definition down_step (R : readings) (X : expr_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (covered is_c : FlambdaTermLanguage.expr -> Prop)
    (uses_of :
       DA.t -> Simplify.decl.Continuation.t ->
       list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple) ->
       Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (asks : DA.t -> FlambdaTypingEnv.Typing_env.t ->
            (Simplify.decl.Continuation.t ->
             FlambdaTermLanguage.handler_metadata) ->
            Simplify.decl.Flambda.Expr.t -> FlambdaTermLanguage.expr -> Prop)
    (data : FlambdaTermLanguage.expr -> inner_data) : Prop :=
  forall f : fuel,
    (forall f' : fuel,
       below f' f ->
       down R X good covered uses_of kept reads asks data
         (Simplify.Simplify_expr.simplify_expr f')) ->
    down R X good (fun e_m => covered e_m /\ is_c e_m) uses_of kept reads
      asks data (Simplify.Simplify_expr.simplify_expr f).

(* The way up at one constructor, in the same form, of [rebuild_expr]. *)
Definition up_step (X : expr_readings) (U : up_readings)
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop)
    (answers_of :
       Simplify.decl.Upwards_acc.t -> FlambdaModelExitsSpec.answers ->
       Prop)
    (answers_ok : FlambdaTermLanguage.expr -> FlambdaModelExitsSpec.answers -> Prop)
    (covered is_c : FlambdaTermLanguage.expr -> Prop)
    (asks_up : Simplify.decl.Upwards_acc.t ->
               FlambdaTypingEnv.Typing_env.t ->
               Simplify.decl.Simplified_expr.t -> FlambdaTermLanguage.expr ->
               Prop)
    (acc_ok : Simplify.decl.Upwards_acc.t -> Prop)
    (data : FlambdaTermLanguage.expr -> inner_data) : Prop :=
  forall f : fuel,
    (forall f' : fuel,
       below f' f ->
       up X U good answers_of answers_ok covered asks_up acc_ok data
         (Simplify.Simplify_expr.rebuild_expr f')) ->
    up X U good answers_of answers_ok (fun e_m => covered e_m /\ is_c e_m)
      asks_up acc_ok data (Simplify.Simplify_expr.rebuild_expr f).
