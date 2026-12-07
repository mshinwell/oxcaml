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


(* This file gives the readings of the expressions of the Rocq text of
   Simplify for the theorems about its functions on expressions: readings of
   an [Apply_cont], of the uses of continuations that a downward accumulator
   records, of the accumulators and environments, and of a rebuilt term. It
   adds to SimplifyReadingsSpec.v. README.md explains the terms reading,
   contract, model and Rocq text of Simplify.

   The record [expr_readings] gives what Rocq cannot define. In the Rocq text
   of Simplify the accumulators and environments (Downwards_acc, Upwards_env
   and others) are declared, with declared types; the same modules also have
   a Rocq text in env/, in which each type is a record. A field whose name
   ends in [_text] gives a value of a declared type as the record of the
   text, and a contract of SimplifyExprContractsSpec.v says that selected
   declared functions run as their texts through these fields. The fields
   [ac_parts], [se_parts], [sac_parts] and [rebuilt_of] give the compiler's
   terms ([Apply_cont.t], [Simplified_expr.t], [Rebuilt_expr.t]) in parts or
   as the model's, and [cmap_find] gives what a map of continuations holds.

   From the record the file defines the readings of an [Apply_cont], of a
   use, and of the uses and the arity recorded for a continuation, and
   [apply_cont_described], what Simplify's data says of an [Apply_cont].

   Each field is a function, so it gives a value one reading at most. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env
  Simplify.env.Continuation_uses_env Simplify.env.Continuation_uses
  Simplify.env.One_continuation_use Simplify.env.Upwards_acc
  Simplify.env.Upwards_env.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Continuation_uses Continuation_uses_env Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_arity Flambda_kind
  One_continuation_use Rebuilt_expr Removed_operations Simple
  Simplified_expr Trap_action Upwards_acc Upwards_env.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* The parts of an [Apply_cont] that the model has: the continuation, the
   arguments and the trap action. *)
Definition ac_parts_type : Type :=
  (Simplify.decl.Continuation.t * list Simplify.decl.Simple.t
   * option Simplify.decl.Trap_action.t)%type.

(* The parts of a simplified expression, as its eliminator gives them. *)
Definition se_parts_type : Type :=
  (Simplify.decl.Simplified_expr.simplified_lets_and_let_conts_
   * Simplify.decl.Simplified_expr.simplified_terminator_
   * Simplify.decl.Removed_operations.t * bool)%type.

Record expr_readings : Type := {
  (* A continuation as the model's. *)
  cont_of : Simplify.decl.Continuation.t -> FlambdaIdentifiers.continuation;
  (* The parts of an [Apply_cont]. *)
  ac_parts : Simplify.decl.Apply_cont_expr.t -> ac_parts_type;
  (* What a map of continuations holds for a continuation. *)
  cmap_find :
    forall A : Type,
      Simplify.decl.Continuation.Map.t A ->
      Simplify.decl.Continuation.t -> option A;
  (* A subkind of the compiler as the model's kind and parameter subkind, if
     it has a reading. *)
  subkind_of :
    Simplify.decl.Flambda_kind.With_subkind.t ->
    option (FlambdaKind.flambda_kind * FlambdaKind.param_subkind);
  (* The declared accumulators and environments, as the records of their
     texts. *)
  da_text :
    Simplify.decl.Downwards_acc.t -> Simplify.env.Downwards_acc.t;
  de_text :
    Simplify.decl.Downwards_env.t -> Simplify.env.Downwards_env.t;
  cue_text :
    Simplify.decl.Continuation_uses_env.t ->
    Simplify.env.Continuation_uses_env.t;
  cu_text :
    Simplify.decl.Continuation_uses.t ->
    Simplify.env.Continuation_uses.t;
  ocu_text :
    Simplify.decl.One_continuation_use.t ->
    Simplify.env.One_continuation_use.t;
  ua_text :
    Simplify.decl.Upwards_acc.t -> Simplify.env.Upwards_acc.t;
  ue_text :
    Simplify.decl.Upwards_env.t -> Simplify.env.Upwards_env.t;
  (* The parts of a simplified expression, and of the [Apply_cont] of its
     terminator. *)
  se_parts : Simplify.decl.Simplified_expr.t -> se_parts_type;
  sac_parts :
    Simplify.decl.Simplified_expr.simplified_apply_cont_ ->
    (Simplify.decl.Apply_cont_expr.t * list Simplify.decl.Simple.t
     * Simplify.decl.Apply_cont_rewrite_id.t);
  (* A rebuilt term as the model's term, if it has a reading. *)
  rebuilt_of : Simplify.decl.Rebuilt_expr.t -> option FlambdaTermLanguage.expr
}.

(* ======================================================================== *)
(* 2. What is defined: an [Apply_cont]                                      *)
(* ======================================================================== *)

(* A raise kind of the compiler as the model's: [Regular], [Reraise] and
   [No_trace] (terms/trap_action.ml, Raise_kind) as the model's constructors
   of the same names. *)
Definition raise_kind_of (k : Simplify.decl.Trap_action.Raise_kind.t)
    : FlambdaApplyContExpr.raise_kind :=
  match k with
  | Simplify.decl.Trap_action.Raise_kind.Regular => FlambdaApplyContExpr.Regular
  | Simplify.decl.Trap_action.Raise_kind.Reraise => FlambdaApplyContExpr.Reraise
  | Simplify.decl.Trap_action.Raise_kind.No_trace =>
    FlambdaApplyContExpr.No_trace
  end.

(* A trap action as the model's: a [Push] of its handler, or a [Pop] of its
   handler with its raise kind, if it has one. So a trap action has one
   reading at most. *)
Definition trap_reads (X : expr_readings)
    (t : option Simplify.decl.Trap_action.t)
    (t_m : option FlambdaApplyContExpr.trap_action) : Prop :=
  match t, t_m with
  | None, None => True
  | Some (Simplify.decl.Trap_action.Push h),
    Some (FlambdaApplyContExpr.Push h_m) =>
    cont_of X h = h_m
  | Some (Simplify.decl.Trap_action.Pop h rk),
    Some (FlambdaApplyContExpr.Pop h_m rk_m) =>
    cont_of X h = h_m /\ option_map raise_kind_of rk = rk_m
  | _, _ => False
  end.

(* An [Apply_cont] as the model's: its continuation, its arguments, and its
   trap action with its raise kind. The reading ignores its debugging
   information. *)
Definition apply_cont_reads (R : readings) (X : expr_readings)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (ac_m : FlambdaApplyContExpr.apply_cont) : Prop :=
  let '(k, args, t) := ac_parts X ac in
  cont_of X k = FlambdaApplyContExpr.ac_continuation ac_m
  /\ Forall2 (simple_reads R) args (FlambdaApplyContExpr.ac_args ac_m)
  /\ trap_reads X t (FlambdaApplyContExpr.ac_trap_action ac_m).

(* ======================================================================== *)
(* 3. What is defined: the uses recorded for a continuation                 *)
(* ======================================================================== *)

(* The typing environment of a downward environment, as its text gives
   it. *)
Definition denv_typing_env (X : expr_readings)
    (denv : Simplify.decl.Downwards_env.t)
    : Simplify.decl.Flambda2_types.Typing_env.t :=
  Simplify.env.Downwards_env.typing_env (de_text X denv).

(* The argument types of a use as its arguments: each type has a reading that
   is an alias of the argument. *)
Definition arg_types_read (R : readings)
    (tys : list Simplify.decl.Flambda2_types.t)
    (args_m : list FlambdaIdentifiers.simple) : Prop :=
  Forall2
    (fun ty s_m =>
       exists ty_m : FlambdaTypeGrammar.flambda_type,
         type_reads R ty ty_m
         /\ FlambdaTypeGrammar.get_alias_opt ty_m = Some s_m)
    tys args_m.

(* A use as a typing environment and arguments of the model: a reading of
   the typing environment recorded with the use, and its argument types. *)
Definition use_reads (R : readings) (X : expr_readings)
    (u : Simplify.decl.One_continuation_use.t)
    (use_m : FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple)
    : Prop :=
  let t := ocu_text X u in
  env_reads R (denv_typing_env X (Simplify.env.One_continuation_use.env t))
    (fst use_m)
  /\ arg_types_read R (Simplify.env.One_continuation_use.arg_types t)
       (snd use_m).

(* The record of the uses of continuations in an accumulator. *)
Definition cue_of (X : expr_readings) (dacc : DA.t)
    : Simplify.env.Continuation_uses_env.t :=
  cue_text X (Simplify.env.Downwards_acc.continuation_uses_env
                (da_text X dacc)).

(* The uses recorded for [k] as the list [uses]: empty if the accumulator
   records no uses for [k], else one reading for each use, in the order in
   which [get_uses] (env/Continuation_uses.v) returns them, newest first.
   The join takes this list reversed. *)
Definition uses_read (R : readings) (X : expr_readings) (dacc : DA.t)
    (k : Simplify.decl.Continuation.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaIdentifiers.simple))
    : Prop :=
  match cmap_find X _
          (Simplify.env.Continuation_uses_env.continuation_uses
             (cue_of X dacc)) k with
  | None => uses = []
  | Some cu =>
    Forall2 (use_reads R X)
      (Simplify.env.Continuation_uses.uses (cu_text X cu)) uses
  end.

(* An arity as the kinds and subkinds of its components, where
   [unarized_components] returns them. *)
Definition arity_reads (X : expr_readings)
    (arity : Simplify.decl.Flambda_arity.t_Unarized)
    (kinds : list (FlambdaKind.flambda_kind
                   * FlambdaKind.param_subkind)) : Prop :=
  if_returns (Simplify.decl.Flambda_arity.unarized_components arity)
    (* CR-someday mshinwell: An arity has no reading if a component that
       [unarized_components] returns has none, as is meant for the subkinds
       that the model does not have (arrays, blocks of floats, some
       variants); a theorem that assumes such a reading leaves that
       continuation out. *)
    (fun ks => Forall2 (fun ks k_m => subkind_of X ks = Some k_m) ks kinds).

(* The arity recorded for [k] in the accumulator has the reading [kinds]. *)
Definition arity_recorded (X : expr_readings) (dacc : DA.t)
    (k : Simplify.decl.Continuation.t)
    (kinds : list (FlambdaKind.flambda_kind
                   * FlambdaKind.param_subkind)) : Prop :=
  exists arity : Simplify.decl.Flambda_arity.t_Unarized,
    cmap_find X _
      (Simplify.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc)) k
    = Some arity
    /\ arity_reads X arity kinds.

(* The arity recorded for [k] has as reading the kinds and subkinds of the
   parameters of a handler's metadata. Whether the handler is an exception
   handler plays no part. *)
Definition arity_recorded_as (X : expr_readings) (dacc : DA.t)
    (k : Simplify.decl.Continuation.t)
    (metadata : FlambdaTermLanguage.handler_metadata) : Prop :=
  exists kinds : list (FlambdaKind.flambda_kind
                       * FlambdaKind.param_subkind),
    arity_recorded X dacc k kinds
    /\ FlambdaTermLanguage.hm_params_kinds metadata = map fst kinds
    /\ FlambdaTermLanguage.hm_params_subkinds metadata = map snd kinds.

(* ======================================================================== *)
(* 4. What is defined: the data of the way down for an [Apply_cont]         *)
(* ======================================================================== *)

(* The simplified expression is an [Apply_cont] with nothing around it: the
   [Apply_cont] [ac], with the arguments [args] and the rewrite id [id]. *)
Definition is_simplified_apply_cont (X : expr_readings)
    (se : Simplify.decl.Simplified_expr.t)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (args : list Simplify.decl.Simple.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t) : Prop :=
  exists (sac : Simplify.decl.Simplified_expr.simplified_apply_cont_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (Simplify.decl.Simplified_expr.Simplified_terminator,
       Simplify.decl.Simplified_expr.Simplified_apply_cont sac, removed,
       is_cold)
    /\ sac_parts X sac = (ac, args, id).

(* What Simplify's data says of the [Apply_cont] [ac_m] under [tenv]: [ac]
   has the reading [ac_m], and each argument in [args] has a reading that is
   canonical for the corresponding argument of [ac_m] under [tenv], at the
   normal name mode ([canonical_in_terms], FlambdaTypingEnvRefinementSpec.v).
   The way up puts them in place of those arguments. *)
Definition apply_cont_described (R : readings) (X : expr_readings)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ac_m : FlambdaApplyContExpr.apply_cont)
    (ac : Simplify.decl.Apply_cont_expr.t)
    (args : list Simplify.decl.Simple.t) : Prop :=
  apply_cont_reads R X ac ac_m
  /\ exists args_m : list FlambdaIdentifiers.simple,
       Forall2 (simple_reads R) args args_m
       /\ Forall2
            (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
            (FlambdaApplyContExpr.ac_args ac_m) args_m.
