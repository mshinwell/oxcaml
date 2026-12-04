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


(* The two theorems here, proved in SimplifyLetDownProofs.v, are the step of
   a [Let] on the way down: they are of the form [down_step]
   (SimplifyExprFormsSpec.v) at [simplify_expr] (Simplify_expr.v). If
   [simplify_expr] satisfies [down] at the covered terms at every fuel below
   [f], it satisfies [down] at [f] at the covered terms that are a [Let],
   or, for the second theorem, a [Let] of a binary primitive.
   README.md explains the terms reading, contract, model, Rocq text of
   Simplify, the way down, covered, fuel and [if_returns].

   - [let_down_step_statement] is of every defining expression. It assumes
     a premise on what [simplify_named] answers ([let_asks]).
   - [let_binary_down_step_statement] is of a [Let] of a binary primitive on
     two simples, at the kind of its results, and follows from the first.
     It assumes the premises of the theorem of
     SimplifyNamedBinaryBindsFullySpec.v instead ([let_binary_asks]).

   The text ([Simplify_let_expr.simplify_let];
   simplify/simplify_let_expr.ml lines 455 to 461 and 377 to 453) opens the
   [Let] with [Let.pattern_match], and the readings require the opened
   [Let] to be alpha-equivalent to the term. It sets the lifted constants
   aside and calls [simplify_named]. On Invalid it calls the [down_to_up]
   given with the terminator Invalid; on a result it puts the constants
   back, records the binding for the data flow and goes down the body.

   The fields of [let_texts], [let_results] and [named_text] are contracts. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_expr.
Require Simplify.Simplify_named Simplify.env.Downwards_acc.
From Simplify.decl Require Bound_pattern Bound_var Closure_info
  Continuation Debuginfo Downwards_acc Flambda Flambda_primitive Flow
  Lifted_constant_state Name_mode Named_rewrite_id Or_invalid
  Removed_operations Simple Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Simplify_named Simplify_named_result
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaAlphaSpec FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export SimplifyBindsFullySpec
  SimplifyExprFormsSpec.
Import ListNotations.

(* Short names for the Rocq text of Simplify_let_expr and for the declared
   module of the simplified expressions. *)
Module SL := Simplify.Simplify_let_expr.
Module SE := Simplify.decl.Simplified_expr.

(* ======================================================================== *)
(* 1. Three declared functions run as their texts                           *)
(* ======================================================================== *)

Record let_texts (X : expr_readings) : Prop := {
  (* The declared [Simplify_let_expr.simplify_let] runs as its text, for
     every function on expressions and on the bodies of functions. Text:
     Simplify_let_expr.v lines 595 to 605, with 488 to 593; the original:
     simplify/simplify_let_expr.ml lines 455 to 461, with 377 to 453. *)
  text_simplify_let :
    forall
      (simplify_expr :
         Simplify.decl.Simplify_common.expr_simplifier
           Simplify.decl.Flambda.Expr.t)
      (simplify_function_body :
         Simplify.decl.Simplify_common.simplify_function_body)
      (dacc : DA.t) (le : Simplify.decl.Flambda.Let.t)
      (down_to_up : Simplify.decl.Simplify_common.down_to_up SE.t),
      runs_as_text
        (Simplify.decl.Simplify_let_expr.simplify_let simplify_expr
           simplify_function_body dacc le down_to_up)
        (fun answer => answer)
        (SL.simplify_let simplify_expr simplify_function_body dacc le
           down_to_up);
  (* [DA.get_and_clear_lifted_constants] runs as its text, where [da_text]
     gives the text's record for a declared accumulator. Text:
     env/Downwards_acc.v lines 416 to 420; the original:
     simplify/env/downwards_acc.ml (get_and_clear_lifted_constants). *)
  text_da_get_and_clear_lifted_constants :
    forall dacc : DA.t,
      runs_as_text
        (Simplify.decl.Downwards_acc.get_and_clear_lifted_constants dacc)
        (fun cleared => (da_text X (fst cleared), snd cleared))
        (Simplify.env.Downwards_acc.get_and_clear_lifted_constants
           (da_text X dacc));
  (* [DA.add_to_lifted_constant_accumulator] runs as its text, with the same
     reading. Text: env/Downwards_acc.v lines 365 to 377. *)
  text_da_add_to_lifted_constant_accumulator :
    forall (also_add_to_env : option unit) (dacc : DA.t)
      (constants : Simplify.decl.Lifted_constant_state.t),
      runs_as_text
        (Simplify.decl.Downwards_acc.add_to_lifted_constant_accumulator
           also_add_to_env dacc constants)
        (da_text X)
        (Simplify.env.Downwards_acc.add_to_lifted_constant_accumulator
           also_add_to_env (da_text X dacc) constants)
}.

(* ======================================================================== *)
(* 2. The simplified expressions that the way down makes                    *)
(* ======================================================================== *)

Record let_results (X : expr_readings) : Prop := {
  (* [SE.simplified_invalid] returns the terminator Invalid with nothing
     around it. Read: simplify/simplified_expr.ml lines 152 to 157 and 184
     to 185. *)
  se_simplified_invalid :
    forall inv : Simplify.decl.Flambda.Invalid.t,
      if_returns (SE.simplified_invalid inv) (is_simplified_invalid X);
  (* [SE.simplified_let] puts one [Let] around the simplified body. The record
     of the [Let] holds the arguments; the terminator, the count of removed
     operations and the mark of a cold term are those of the body. Read:
     simplify/simplified_expr.ml lines 130 to 144. *)
  simplified_let_parts :
    forall
      (bindings :
         list Simplify.decl.Simplified_named.binding_to_place)
      (removed : Simplify.decl.Removed_operations.t)
      (lifted : Simplify.decl.Lifted_constant_state.t)
      (at_unit_toplevel : bool)
      (closure_info : Simplify.decl.Closure_info.t)
      (rewrite_id : Simplify.decl.Named_rewrite_id.t) (se_body : SE.t),
      if_returns
        (SE.simplified_let bindings removed lifted at_unit_toplevel
           closure_info rewrite_id se_body)
        (fun se =>
           let '(lets, terminator, removed_body, is_cold) :=
             se_parts X se_body
           in
           se_parts X se
           = (SE.Simplified_let
                {| SE.bindings_to_place := bindings;
                   SE.removed_operations := removed;
                   SE.lifted_constants_from_defining_expr := lifted;
                   SE.at_unit_toplevel := at_unit_toplevel;
                   SE.closure_info := closure_info;
                   SE.rewrite_id := rewrite_id |}
                lets,
              terminator, removed_body, is_cold));
  (* [SE.notify_removed] changes only the count of removed operations. This
     is the field of that name of [switches] (SimplifySwitchContractsSpec.v),
     repeated so that the statement need not take that group. Read:
     simplify/simplified_expr.ml lines 123 to 126. *)
  se_notify_removed :
    forall (r : Simplify.decl.Removed_operations.t) (se : SE.t),
      if_returns (SE.notify_removed r se)
        (fun se' =>
           let '(lets, terminator, _, is_cold) := se_parts X se in
           exists removed : Simplify.decl.Removed_operations.t,
             se_parts X se' = (lets, terminator, removed, is_cold))
}.

(* ======================================================================== *)
(* 4. The data of a [Let]                                                   *)
(* ======================================================================== *)

(* The data of [Let x kind d b] under [tenv], where [inner] is the data of
   the body. Either [se] is the terminator Invalid and [named_no_value]
   holds of [d]; or [se] is one [Let] that binds [x] to a term with a
   reading [d'] by [rd], with [named_as] of [d] and [d'], around a body
   that has the data [inner] under an environment [tenv'] that follows the
   [Let] ([let_starts]). *)
Definition let_described (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop) (inner : inner_data)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (b : expr) (se : SE.t) : Prop :=
  (is_simplified_invalid X se /\ named_no_value good tenv kind d)
  \/ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (xb : Bound_var.t)
       (sn : Simplify.decl.Simplified_named.t)
       (original : option Named.t) (d' : named) (tenv' : Typing_env.t),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ SE.bindings_to_place sde
          = [Simplify.decl.Simplified_named.Keep_binding
               (Simplify.decl.Bound_pattern.Singleton xb) sn original]
       /\ bound_variable_reads var_of xb x
       /\ rd (Simplify.decl.Simplified_named.named sn) d'
       /\ named_as good tenv kind d d'
       /\ let_starts good good tenv x kind d tenv'
       /\ inner tenv' se_body.

(* ======================================================================== *)
(* 5. The reading of a [Let], and what an opening shows                     *)
(* ======================================================================== *)

(* An opening of a [Let] has readings: the pattern is one bound variable
   with a reading [x'] at the normal name mode, the body has a reading [b'],
   and [Let x' kind d b'] is alpha-equivalent to [Let x kind d b]. *)
Definition opening_reads
    (var_of : Simplify.decl.Variable_.t -> variable)
    (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (x : variable) (kind : flambda_kind) (d : named) (b : expr)
    (pattern : Simplify.decl.Bound_pattern.t)
    (body : Simplify.decl.Flambda.Expr.t) : Prop :=
  exists (xb : Bound_var.t) (x' : variable) (b' : expr),
    (* CR-someday mshinwell: An opening whose pattern is not one bound
       variable has no reading, so the theorems leave out the [Let]s whose
       openings have another pattern. *)
    pattern = Simplify.decl.Bound_pattern.Singleton xb
    /\ bound_variable_reads var_of xb x'
    /\ reads body b'
    /\ FlambdaAlphaSpec.alpha_equivalent (Let x kind d b) (Let x' kind d b').

(* Premises on [reads], the readings of expressions, and on [shown], which
   says which patterns and bodies an opening of a [Let] may show. The
   statement that chooses [reads] and [shown] must establish them, by
   claims about the compiler's abstraction of names. *)
Record let_reading
    (var_of : Simplify.decl.Variable_.t -> variable)
    (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : Simplify.decl.Flambda.Let.t ->
             Simplify.decl.Bound_pattern.t ->
             Simplify.decl.Flambda.Expr.t -> Prop)
    : Prop := {
  (* If [term] has the reading [Let x kind d b], [Expr.descr] answers a [Let]
     of which every opening that [shown] admits has readings. *)
  (* CR mshinwell: under a reading that is faithful to the [Let], to its
     variables as different and to the free names of the body answered, this
     field and [let_opens] cannot hold together for the opening shown at a state
     that a history of 2^63 - 1 creations of temporaries, with resets between
     them, reaches (README.md, section "Claims that do not hold of the
     compiler", the part LISTED APART). This history is not counted as one that
     a real run can perform, so the two fields should be restricted to states of
     the intended runs: the witness shows a defect of the statement, not of the
     compiler. *)
  let_descr :
    forall (term : Simplify.decl.Flambda.Expr.t) (x : variable)
      (kind : flambda_kind) (d : named) (b : expr),
      reads term (Let x kind d b) ->
      if_returns (Simplify.decl.Flambda.Expr.descr term)
        (fun descr =>
           exists le : Simplify.decl.Flambda.Let.t,
             descr = Simplify.decl.Flambda.Let le
             /\ forall (pattern : Simplify.decl.Bound_pattern.t)
                  (body : Simplify.decl.Flambda.Expr.t),
                  shown le pattern body ->
                  opening_reads var_of reads x kind d b pattern body);
  (* A property of the function's answers at every opening that [shown]
     admits holds of every answer of [Let.pattern_match]. *)
  let_opens :
    forall (A : Type) (le : Simplify.decl.Flambda.Let.t)
      (f : Simplify.decl.Bound_pattern.t ->
           Simplify.decl.Flambda.Expr.t -> M A)
      (Q : A -> Prop),
      (forall (pattern : Simplify.decl.Bound_pattern.t)
         (body : Simplify.decl.Flambda.Expr.t),
         shown le pattern body -> if_returns (f pattern body) Q) ->
      if_returns (Simplify.decl.Flambda.Let.pattern_match le f) Q
}.

(* ======================================================================== *)
(* 6. What the [Let] asks of its run                                        *)
(* ======================================================================== *)

(* The uses of continuations are kept from [dacc] to [dacc']: if [uses_of]
   gives a continuation a list of uses at [dacc], it gives it that list at
   [dacc']. *)
Definition uses_kept
    (uses_of : DA.t -> Simplify.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (dacc dacc' : DA.t) : Prop :=
  forall (k : Simplify.decl.Continuation.t)
    (uses : list (Typing_env.t * list simple)),
    uses_of dacc k uses -> uses_of dacc' k uses.

(* The calls of a [Let] on the accumulator, in the order of the text, keep
   [kept] around [simplify_named]: from any [dacc1] related by [kept] to
   the accumulator that [DA.get_and_clear_lifted_constants] answers,
   putting the constants back and mapping the data flow, with any function,
   answer an accumulator related to [dacc]. It is one premise on the three
   calls because the first clears the lifted constants: a relation that
   speaks of them may hold across the three calls and not across the
   first. *)
Definition kept_by_let_calls (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc : DA.t,
    if_returns
      (Simplify.decl.Downwards_acc.get_and_clear_lifted_constants dacc)
      (fun cleared =>
         forall dacc1 : DA.t,
           kept (fst cleared) dacc1 ->
           if_returns
             (Simplify.decl.Downwards_acc
              .add_to_lifted_constant_accumulator None dacc1 (snd cleared))
             (fun dacc2 =>
                forall
                  f : Simplify.decl.Flow.Acc.t ->
                      M Simplify.decl.Flow.Acc.t,
                  if_returns
                    (Simplify.decl.Downwards_acc.map_flow_acc dacc2 f)
                    (fun dacc3 => kept dacc dacc3))).

(* What is asked after a result of [simplify_named], where [cleared] is what
   [DA.get_and_clear_lifted_constants] answered. The accumulator of the
   result keeps the uses of [fst cleared] and is related to it by [kept].
   After the constants are put back and the data flow is mapped, with any
   function, the accumulator that goes to the body has a reading [tenv']
   with [typing_env_kept], [terms_kept] and [let_starts_all] from [tenv],
   and [asks_body] holds of that accumulator and [tenv']. *)
Definition after_named (R : readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (uses_of : DA.t -> Simplify.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (asks_body : DA.t -> Typing_env.t -> Prop)
    (cleared : DA.t * Simplify.decl.Lifted_constant_state.t)
    (tenv : Typing_env.t) (x' : variable) (kind : flambda_kind) (d : named)
    (named_result : SNR.t) : Prop :=
  if_returns (SNR.dacc named_result)
    (fun dacc1 =>
       uses_kept uses_of (fst cleared) dacc1
       /\ kept (fst cleared) dacc1
       /\ if_returns
            (Simplify.decl.Downwards_acc
             .add_to_lifted_constant_accumulator None dacc1 (snd cleared))
            (fun dacc2 =>
               forall
                 f : Simplify.decl.Flow.Acc.t ->
                     M Simplify.decl.Flow.Acc.t,
                 if_returns
                   (Simplify.decl.Downwards_acc.map_flow_acc dacc2 f)
                   (fun dacc3 =>
                      exists tenv' : Typing_env.t,
                        accumulator_reads R dacc3 tenv'
                        /\ typing_env_kept tenv tenv'
                        /\ terms_kept tenv tenv'
                        /\ let_starts_all good good tenv x' kind d tenv'
                        /\ asks_body dacc3 tenv'))).

(* What [Let x kind d b] asks of its run. At every opening that [shown]
   admits, with readings [x'] and [b'] as in [opening_reads], [b'] is
   covered; and for whatever [DA.get_and_clear_lifted_constants] and
   [Let.defining_expr] answer, and every function on the bodies of
   functions, what [simplify_named] answers satisfies [named_binds_as rd]
   and, if it is a result, [after_named] with what the body asks. *)
Definition let_asks (R : readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (uses_of : DA.t -> Simplify.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : Simplify.decl.Flambda.Let.t ->
             Simplify.decl.Bound_pattern.t ->
             Simplify.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (Simplify.decl.Continuation.t -> handler_metadata) ->
            Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (dacc : DA.t) (tenv : Typing_env.t)
    (metadata_of : Simplify.decl.Continuation.t -> handler_metadata)
    (term : Simplify.decl.Flambda.Expr.t) (x : variable)
    (kind : flambda_kind) (d : named) (b : expr) : Prop :=
  if_returns (Simplify.decl.Flambda.Expr.descr term)
    (fun descr =>
       forall (le : Simplify.decl.Flambda.Let.t)
         (pattern : Simplify.decl.Bound_pattern.t)
         (body : Simplify.decl.Flambda.Expr.t) (xb : Bound_var.t)
         (x' : variable) (b' : expr),
         descr = Simplify.decl.Flambda.Let le ->
         shown le pattern body ->
         pattern = Simplify.decl.Bound_pattern.Singleton xb ->
         bound_variable_reads var_of xb x' ->
         reads body b' ->
         FlambdaAlphaSpec.alpha_equivalent (Let x kind d b)
           (Let x' kind d b') ->
         covered b'
         /\ if_returns
              (Simplify.decl.Downwards_acc
               .get_and_clear_lifted_constants dacc)
              (fun cleared =>
                 if_returns (Simplify.decl.Flambda.Let.defining_expr le)
                   (fun named =>
                      forall
                        simplify_function_body :
                          Simplify.decl.Simplify_common
                          .simplify_function_body,
                        if_returns
                          (Simplify.decl.Simplify_named.simplify_named
                             (fst cleared) pattern named
                             simplify_function_body)
                          (fun answer =>
                             (* CR-someday mshinwell: [named_binds_as] is
                                [False] at an answer [Rewritten], so this
                                premise leaves out the runs in which
                                [simplify_named] answers [Rewritten]. *)
                             named_binds_as rd good tenv kind d pattern
                               named answer
                             /\ match answer with
                                | Simplify.decl.Simplified_named
                                  .Simplified
                                    (Simplify.decl.Or_invalid.Ok
                                       named_result, _) =>
                                  after_named R good uses_of kept
                                    (fun dacc3 tenv' =>
                                       asks dacc3 tenv' metadata_of body b')
                                    cleared tenv x' kind d named_result
                                | _ => True
                                end)))).

(* ======================================================================== *)
(* 7. The statement                                                         *)
(* ======================================================================== *)

(* [rd] gives the readings of the term that a binding keeps. The theorem
   assumes [let_reading]; that [uses_of] depends only on the record of the
   uses ([cue_of]); that [kept] is reflexive, transitive and holds across
   the calls of a [Let] ([kept_by_let_calls]); that [asks] gives [let_asks]
   at a [Let]; and that [let_described] gives [data] at a [Let]. *)
Definition let_down_step_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (rd : Simplify.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (uses_of : DA.t -> Simplify.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : Simplify.decl.Flambda.Let.t ->
             Simplify.decl.Bound_pattern.t ->
             Simplify.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (Simplify.decl.Continuation.t -> handler_metadata) ->
            Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (data : expr -> inner_data),
    texts X -> let_texts X -> let_results X ->
    let_reading var_of reads shown ->
    (forall dacc dacc' : DA.t,
       cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
    kept_refl kept -> kept_trans kept -> kept_by_let_calls kept ->
    (forall (dacc : DA.t) (tenv : Typing_env.t)
       (metadata_of : Simplify.decl.Continuation.t -> handler_metadata)
       (term : Simplify.decl.Flambda.Expr.t) (x : variable)
       (kind : flambda_kind) (d : named) (b : expr),
       asks dacc tenv metadata_of term (Let x kind d b) ->
       let_asks R var_of rd good covered uses_of kept reads shown asks dacc
         tenv metadata_of term x kind d b) ->
    (forall (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
       (d : named) (b : expr) (se : SE.t),
       let_described R X var_of rd good (data b) tenv x kind d b se ->
       data (Let x kind d b) tenv se) ->
    down_step R X good covered is_let uses_of kept reads asks data.

(* ======================================================================== *)
(* 8. The [Let] of a binary primitive                                       *)
(* ======================================================================== *)

Record named_text : Prop := {
  (* The declared [simplify_named] runs as its text, for every defining
     expression and every function on the bodies of functions. Text:
     Simplify_named.v lines 399 to 425, with 104 to 397; the original:
     simplify/simplify_named.ml lines 317 to 333, with 69 to 250. *)
  text_simplify_named :
    forall (dacc : DA.t) (pattern : Simplify.decl.Bound_pattern.t)
      (named : Named.t)
      (simplify_function_body :
         Simplify.decl.Simplify_common.simplify_function_body),
      runs_as_text
        (Simplify.decl.Simplify_named.simplify_named dacc pattern named
           simplify_function_body)
        (fun answer => answer)
        (SN.simplify_named dacc pattern named simplify_function_body)
}.

(* The terms that are a [Let] of a binary primitive of the model on two
   simples, at the kind of the results of the primitive. *)
Definition is_let_binary (e_m : expr) : Prop :=
  exists (x : variable) (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (o1_m o2_m : simple) (b : expr),
    e_m
    = Let x (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
        (binary_term prim_m o1_m o2_m) b.

(* What the theorem of SimplifyNamedBinaryBindsFullySpec.v asks of the
   defining expression [named]: it is a primitive [prim] with the reading
   [prim_m] on two simples with the readings [o1_m] and [o2_m], which [tenv]
   has at the normal name mode; the types of [tenv] are well formed;
   [pattern_binds] holds: if the calls return, the name mode of the pattern
   is normal and its one variable is [xb]; and [primitive_premises] holds
   at [dacc], the accumulator given to [simplify_named]. *)
Definition binary_named_asks (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (tenv : Typing_env.t) (pattern : Simplify.decl.Bound_pattern.t)
    (xb : Bound_var.t) (x' : variable)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1_m o2_m : simple)
    (named : Named.t) : Prop :=
  exists (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t),
    named = Simplify.decl.Flambda.Prim (P.Binary prim o1 o2) dbg
    (* CR-someday mshinwell: This premise leaves out the binary primitives of
       the compiler that have no reading as a binary primitive of the model. *)
    /\ binary_primitive_reads prim = Some prim_m
    /\ simple_reads R o1 o1_m
    /\ simple_reads R o2 o2_m
    /\ Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true
    /\ Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true
    /\ types_well_formed tenv
    /\ pattern_binds pattern xb
    /\ primitive_premises R X var_of good good dacc prim o1 o2 dbg xb tenv
         x' o1_m o2_m.

(* What the body asks after a result, where [cleared] is what
   [DA.get_and_clear_lifted_constants] answered. After [SNR.dacc], putting
   the constants back and mapping the data flow, with any function,
   [asks_body] holds of the accumulator that goes to the body under each of
   its readings [tenv'] with [typing_env_kept], [terms_kept] and
   [let_starts_all] from [tenv]. The premise asks this for every such
   reading. *)
Definition body_asks_after (R : readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (asks_body : DA.t -> Typing_env.t -> Prop)
    (cleared : DA.t * Simplify.decl.Lifted_constant_state.t)
    (tenv : Typing_env.t) (x' : variable) (kind : flambda_kind) (d : named)
    (named_result : SNR.t) : Prop :=
  if_returns (SNR.dacc named_result)
    (fun dacc1 =>
       if_returns
         (Simplify.decl.Downwards_acc.add_to_lifted_constant_accumulator
            None dacc1 (snd cleared))
         (fun dacc2 =>
            forall
              f : Simplify.decl.Flow.Acc.t ->
                  M Simplify.decl.Flow.Acc.t,
              if_returns
                (Simplify.decl.Downwards_acc.map_flow_acc dacc2 f)
                (fun dacc3 =>
                   forall tenv' : Typing_env.t,
                     accumulator_reads R dacc3 tenv' ->
                     typing_env_kept tenv tenv' ->
                     terms_kept tenv tenv' ->
                     let_starts_all good good tenv x' kind d tenv' ->
                     asks_body dacc3 tenv'))).

(* What the [Let] of a binary primitive asks of its run: [let_asks], with
   [binary_named_asks] of what [Let.defining_expr] answers in place of
   [named_binds_as], and [body_asks_after] in place of [after_named]. *)
Definition let_binary_asks (R : readings) (X : expr_readings)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : Simplify.decl.Flambda.Let.t ->
             Simplify.decl.Bound_pattern.t ->
             Simplify.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (Simplify.decl.Continuation.t -> handler_metadata) ->
            Simplify.decl.Flambda.Expr.t -> expr -> Prop)
    (dacc : DA.t) (tenv : Typing_env.t)
    (metadata_of : Simplify.decl.Continuation.t -> handler_metadata)
    (term : Simplify.decl.Flambda.Expr.t) (x : variable)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1_m o2_m : simple)
    (b : expr) : Prop :=
  let kind := FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m in
  let d := binary_term prim_m o1_m o2_m in
  if_returns (Simplify.decl.Flambda.Expr.descr term)
    (fun descr =>
       forall (le : Simplify.decl.Flambda.Let.t)
         (pattern : Simplify.decl.Bound_pattern.t)
         (body : Simplify.decl.Flambda.Expr.t) (xb : Bound_var.t)
         (x' : variable) (b' : expr),
         descr = Simplify.decl.Flambda.Let le ->
         shown le pattern body ->
         pattern = Simplify.decl.Bound_pattern.Singleton xb ->
         bound_variable_reads var_of xb x' ->
         reads body b' ->
         FlambdaAlphaSpec.alpha_equivalent (Let x kind d b)
           (Let x' kind d b') ->
         covered b'
         /\ if_returns
              (Simplify.decl.Downwards_acc
               .get_and_clear_lifted_constants dacc)
              (fun cleared =>
                 if_returns (Simplify.decl.Flambda.Let.defining_expr le)
                   (fun named =>
                      binary_named_asks R X var_of good (fst cleared) tenv
                        pattern xb x' prim_m o1_m o2_m named
                      /\ forall
                           simplify_function_body :
                             Simplify.decl.Simplify_common
                             .simplify_function_body,
                           if_returns
                             (Simplify.decl.Simplify_named
                              .simplify_named (fst cleared) pattern named
                                simplify_function_body)
                             (fun answer =>
                                match answer with
                                | Simplify.decl.Simplified_named
                                  .Simplified
                                    (Simplify.decl.Or_invalid.Ok
                                       named_result, _) =>
                                  body_asks_after R good
                                    (fun dacc3 tenv' =>
                                       asks dacc3 tenv' metadata_of body b')
                                    cleared tenv x' kind d named_result
                                | _ => True
                                end)))).

(* The theorem assumes the groups of contracts of the theorem of
   SimplifyNamedBinaryBindsFullySpec.v, the last of which is [result_names]
   at the reading [U], and [let_texts], [let_results] and [named_text]. The
   kept term has the readings [result_term_reads] (SimplifyResultBindsSpec.v).
   Besides the three premises on [kept] of [let_down_step_statement], it
   assumes [kept_by_add_variable], [kept_by_map_denv] and
   [kept_by_merge_debuginfo]. *)
Definition let_binary_down_step_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    Simplify.contracts.Port_monad.mk_ref_holds ->
    Simplify.contracts.Port_monad.set_holds ->
    Simplify.contracts.List.iter_is_its_text ->
    writes_no_reference -> library -> named_texts X -> named_results ->
    result_names R U -> let_texts X -> let_results X -> named_text ->
    forall (good : Typing_env.t -> static_env -> env -> Prop)
      (covered : expr -> Prop)
      (uses_of : DA.t -> Simplify.decl.Continuation.t ->
                 list (Typing_env.t * list simple) -> Prop)
      (kept : DA.t -> DA.t -> Prop)
      (reads : Simplify.decl.Flambda.Expr.t -> expr -> Prop)
      (shown : Simplify.decl.Flambda.Let.t ->
               Simplify.decl.Bound_pattern.t ->
               Simplify.decl.Flambda.Expr.t -> Prop)
      (asks : DA.t -> Typing_env.t ->
              (Simplify.decl.Continuation.t -> handler_metadata) ->
              Simplify.decl.Flambda.Expr.t -> expr -> Prop)
      (data : expr -> inner_data),
      let_reading var_of reads shown ->
      (forall dacc dacc' : DA.t,
         cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
      kept_refl kept -> kept_trans kept -> kept_by_let_calls kept ->
      kept_by_add_variable kept -> kept_by_map_denv X kept ->
      kept_by_merge_debuginfo kept ->
      (forall (dacc : DA.t) (tenv : Typing_env.t)
         (metadata_of :
            Simplify.decl.Continuation.t -> handler_metadata)
         (term : Simplify.decl.Flambda.Expr.t) (x : variable)
         (prim_m : FlambdaPrimitiveModel.binary_primitive)
         (o1_m o2_m : simple) (b : expr),
         asks dacc tenv metadata_of term
           (Let x
              (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
              (binary_term prim_m o1_m o2_m) b) ->
         let_binary_asks R X var_of good covered reads shown asks dacc tenv
           metadata_of term x prim_m o1_m o2_m b) ->
      (forall (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
         (d : named) (b : expr) (se : SE.t),
         let_described R X var_of (result_term_reads R) good (data b) tenv x
           kind d b se ->
         data (Let x kind d b) tenv se) ->
      down_step R X good covered is_let_binary uses_of kept reads asks data.
