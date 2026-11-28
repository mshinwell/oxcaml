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

(* THE READINGS OF THE WAY UP, for the theorems about the functions of
   Simplify that rebuild an expression: what an upwards accumulator says
   that each continuation has become, its free names, and a rebuilt
   term. They continue SimplifyExprReadingsSpec.v and change nothing of
   it.

   1. THE RECORD [up_readings] holds what Rocq cannot define: the
      declared map of the specialised continuations, and the free names
      of a [Name_occurrences.t]. Each field is a FUNCTION.
   2. DEFINED: what the upwards environment holds for a continuation
      (through the readings [ua_text], [ue_text], [da_text] and
      [cmap_find] of SimplifyExprReadingsSpec.v), and the reading of an
      accumulator as [answers] (FlambdaModelExitsSpec.v).

   WHAT IS READ SO FAR. [uacc_answers] reads what the accumulator says
   of the exits by a continuation in TWO CASES: the continuation stays
   (it is not inlinable, or it is a return or exception continuation of
   the unit or a function, and it has no shortcut and no rewrite), and
   the continuation is unreachable ([Invalid]). For the other cases (a
   shortcut, a rewrite of its arguments, a handler to inline in place)
   it says NOTHING: the theorems that cover them will read them, in a
   definition of their own. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaSemanticsSpec
  FlambdaExitWorldSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPort.decl Require Apply_cont_rewrite Apply_cont_rewrite_id
  Continuation Continuation_callsite_map Continuation_in_env
  Continuation_shortcut Name_occurrences Rebuilt_expr Upwards_acc.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record up_readings : Type := {
  (* What the map of the specialised continuations holds for a
     continuation and a rewrite id. If it holds nothing, the claim of
     [Continuation_callsite_map.find] is false where an entry exists. *)
  callsite_find :
    SimplifyPort.decl.Continuation_callsite_map.t
      SimplifyPort.decl.Continuation.t ->
    SimplifyPort.decl.Continuation.t ->
    SimplifyPort.decl.Apply_cont_rewrite_id.t ->
    option SimplifyPort.decl.Continuation.t;
  (* The variables that a set of name occurrences holds. THE READING
     THAT IS MEANT: the variables of the compiler that the set has
     with an occurrence at some name mode (those of which
     [Name_occurrences.greatest_name_mode_var] does not answer
     absent), each read as a variable of the model by ONE reading of
     variables, the same for every set. A set can have a variable
     with a count of zero at every name mode (the downgrade of
     occurrences to a name mode leaves one): that variable is NOT
     meant. THIS FIELD IS AN ARGUMENT, AND THIS COMMENT DOES NOT
     RESTRICT IT: each claim about the names of a set asks one thing
     of it, and no claim says that it is the reading that is meant.
     That it fits the readings of a variable and of a simple, and
     that no two variables read as one, are other conditions; this
     file asks neither. A set may hold no variable (the empty set,
     the names of a constant). A reading that holds none of ANY set
     makes the claims of the free names false of a term that reads
     and has a free variable, where its free names are returned. *)
  names_of :
    SimplifyPort.decl.Name_occurrences.t -> list FlambdaModel.variable
}.

(* ======================================================================== *)
(* 2. What is defined                                                       *)
(* ======================================================================== *)

(* The upwards environment of an accumulator, as its text has it. *)
Definition ue_of (X : expr_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    : SimplifyPort.env.Upwards_env.t :=
  ue_text X (SimplifyPort.env.Upwards_acc.uenv (ua_text X uacc)).

(* What the upwards environment holds for [k]: what [k] has become; its
   shortcut; the rewrite of its arguments. *)
Definition cont_in_env (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Continuation_in_env.t :=
  cmap_find X _ (SimplifyPort.env.Upwards_env.continuations (ue_of X uacc)) k.

Definition shortcut_of (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Continuation_shortcut.t :=
  cmap_find X _
    (SimplifyPort.env.Upwards_env.continuation_shortcuts (ue_of X uacc)) k.

Definition rewrite_of (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    : option SimplifyPort.decl.Apply_cont_rewrite.t :=
  cmap_find X _
    (SimplifyPort.env.Upwards_env.apply_cont_rewrites (ue_of X uacc)) k.

(* The continuation that a use [id] of [k] is specialised to, if any:
   the map of the accumulator from which the accumulator was made. *)
Definition specialised_to (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
    : option SimplifyPort.decl.Continuation.t :=
  callsite_find U
    (SimplifyPort.env.Downwards_acc.specialization_map
       (da_text X (SimplifyPort.env.Upwards_acc.creation_dacc
                     (ua_text X uacc))))
    k id.

(* [k] stays: no shortcut, no rewrite, and it is not inlinable, or a
   return or exception continuation. *)
Definition stays (X : expr_readings) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (SimplifyPort.decl.Continuation_in_env.Non_inlinable_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Non_inlinable_non_zero_arity _)
     | Some (SimplifyPort.decl.Continuation_in_env
               .Toplevel_or_function_return_or_exn_continuation _) =>
       True
     | _ => False
     end.

(* [k] is unreachable: no shortcut, no rewrite, and [Invalid]. *)
Definition unreachable (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (k : SimplifyPort.decl.Continuation.t) : Prop :=
  shortcut_of X uacc k = None
  /\ rewrite_of X uacc k = None
  /\ match cont_in_env X uacc k with
     | Some (SimplifyPort.decl.Continuation_in_env.Invalid _) => True
     | _ => False
     end.

(* THE ACCUMULATOR READS AS [after], in the two cases read so far: at an
   exit by a continuation that stays, [after] permits only that the
   rebuilt term leaves as the term does; at an exit by an unreachable
   continuation, it permits only [Fails]. This is a reading, not a
   proof that the continuation is unreachable. *)
Definition uacc_answers (X : expr_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (after : FlambdaModelExitsSpec.answers) : Prop :=
  forall (k : SimplifyPort.decl.Continuation.t)
    (vars : FlambdaSemanticsSpec.env)
    (w : FlambdaExitWorldSpec.exit_world)
    (o : FlambdaModelExitsSpec.ending),
    FlambdaExitWorldSpec.exit_cont w = cont_of X k ->
    (stays X uacc k ->
     (after vars w o <-> o = FlambdaModelExitsSpec.Leaves w))
    /\ (unreachable X uacc k ->
        (after vars w o <-> o = FlambdaModelExitsSpec.Fails)).

(* A set of name occurrences reads as the variables [names]. *)
Definition names_read (U : up_readings)
    (no : SimplifyPort.decl.Name_occurrences.t)
    (names : list FlambdaModel.variable) : Prop :=
  forall x : FlambdaModel.variable, In x (names_of U no) <-> In x names.

(* The free names of what the accumulator has rebuilt so far read as
   [names]. *)
Definition uacc_names (X : expr_readings) (U : up_readings)
    (uacc : SimplifyPort.decl.Upwards_acc.t)
    (names : list FlambdaModel.variable) : Prop :=
  names_read U (SimplifyPort.env.Upwards_acc.name_occurrences (ua_text X uacc))
    names.

(* A rebuilt term reads as a term of the model. *)
Definition rebuilt_reads (X : expr_readings)
    (re : SimplifyPort.decl.Rebuilt_expr.t) (e : FlambdaModel.expr) : Prop :=
  rebuilt_of X re = Some e.
