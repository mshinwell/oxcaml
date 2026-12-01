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


(* THE READINGS OF AN EXPRESSION, for the theorems about the functions of
   Simplify on expressions: of an [Apply_cont], of the uses of the
   continuations that a downwards accumulator has recorded, of what an
   upwards accumulator says that each continuation has become, and of a
   rebuilt term. They continue SimplifyReadingsSpec.v and change nothing
   of it.

   1. THE RECORD [expr_readings] holds what Rocq cannot define. The
      functions of Simplify that a function on expressions calls are, in
      the Rocq text of Simplify, DECLARED names: the accumulators and the
      environments (Downwards_acc, Upwards_env, ...), whose types are
      declared names there. The same modules have a Rocq text (env/) in
      which each type is a record. A field [*_text] reads a value of the
      declared type as the record of the text; a contract of
      SimplifyExprContractsSpec.v says that each declared function used
      runs as its text through these readings. The terms of the compiler
      ([Apply_cont.t], [Rebuilt_expr.t], [Simplified_expr.t]) and its
      maps of continuations are read by the fields [ac_parts],
      [rebuilt_of], [se_parts], [sac_parts] and [cmap_find]; the Rocq
      texts that two of them have (Rebuilt_expr.v, Simplified_expr.v)
      are not used here.
   2. DEFINED from it: the reading of an [Apply_cont], of a use, of the
      uses and the arity recorded for a continuation, and of what
      Simplify's data says of an [Apply_cont] ([apply_cont_described]).

   A field that reads nothing. Each field is a FUNCTION. A function
   reads a value as one thing at most, never as everything. Each field
   says below what follows if it reads too little. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env
  SimplifyPort.env.Continuation_uses_env SimplifyPort.env.Continuation_uses
  SimplifyPort.env.One_continuation_use SimplifyPort.env.Upwards_acc
  SimplifyPort.env.Upwards_env.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Continuation_uses Continuation_uses_env Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_arity Flambda_kind
  One_continuation_use Rebuilt_expr Removed_operations Simple
  Simplified_expr Trap_action Upwards_acc Upwards_env.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* The parts of an [Apply_cont] that the model has: the continuation,
   the arguments, the trap action. *)
Definition ac_parts_type : Type :=
  (SimplifyPort.decl.Continuation.t * list SimplifyPort.decl.Simple.t
   * option SimplifyPort.decl.Trap_action.t)%type.

(* The parts of a simplified expression, as its eliminator gives them. *)
Definition se_parts_type : Type :=
  (SimplifyPort.decl.Simplified_expr.simplified_lets_and_let_conts_
   * SimplifyPort.decl.Simplified_expr.simplified_terminator_
   * SimplifyPort.decl.Removed_operations.t * bool)%type.

Record expr_readings : Type := {
  (* A continuation, as the model's. If two read as one, the claim that
     no two do (SimplifyExprContractsSpec.v) is false. *)
  cont_of : SimplifyPort.decl.Continuation.t -> FlambdaModel.continuation;
  (* The parts of an [Apply_cont]. If they are wrong, the claims of the
     getters of [Apply_cont] are false. *)
  ac_parts : SimplifyPort.decl.Apply_cont_expr.t -> ac_parts_type;
  (* What a map of continuations holds for a continuation. If it holds
     nothing, the claims of [find_opt] and [update] are false. *)
  cmap_find :
    forall A : Type,
      SimplifyPort.decl.Continuation.Map.t A ->
      SimplifyPort.decl.Continuation.t -> option A;
  (* A subkind of the compiler, as the model's kind and the subkind of a
     parameter, if it reads. If none reads, no arity reads. MEANT: a
     subkind that the model has not (the arrays, a block of floats, a
     variant with a constructor whose shape is a record of floats or
     mixed) reads as none, so that an arity with one does not read and
     a theorem says nothing of that continuation. NOT the reading of
     the tests of the terms, which reads such a subkind as anything or
     as undetermined: of that reading the shared contracts of the
     unknown type of a subkind are false (a test compares them), and a
     theorem that takes them says nothing. *)
  subkind_of :
    SimplifyPort.decl.Flambda_kind.With_subkind.t ->
    option (FlambdaKindModel.flambda_kind * FlambdaKindModel.param_subkind);
  (* The declared accumulators and environments, as the records of their
     texts. If one is read wrongly, the claim that the declared functions
     run as their texts through it is false. *)
  da_text :
    SimplifyPort.decl.Downwards_acc.t -> SimplifyPort.env.Downwards_acc.t;
  de_text :
    SimplifyPort.decl.Downwards_env.t -> SimplifyPort.env.Downwards_env.t;
  cue_text :
    SimplifyPort.decl.Continuation_uses_env.t ->
    SimplifyPort.env.Continuation_uses_env.t;
  cu_text :
    SimplifyPort.decl.Continuation_uses.t ->
    SimplifyPort.env.Continuation_uses.t;
  ocu_text :
    SimplifyPort.decl.One_continuation_use.t ->
    SimplifyPort.env.One_continuation_use.t;
  ua_text :
    SimplifyPort.decl.Upwards_acc.t -> SimplifyPort.env.Upwards_acc.t;
  ue_text :
    SimplifyPort.decl.Upwards_env.t -> SimplifyPort.env.Upwards_env.t;
  (* The parts of a simplified expression, and of the [Apply_cont] of
     its terminator. If they are wrong, the claims of the eliminators
     are false. *)
  se_parts : SimplifyPort.decl.Simplified_expr.t -> se_parts_type;
  sac_parts :
    SimplifyPort.decl.Simplified_expr.simplified_apply_cont_ ->
    (SimplifyPort.decl.Apply_cont_expr.t * list SimplifyPort.decl.Simple.t
     * SimplifyPort.decl.Apply_cont_rewrite_id.t);
  (* A rebuilt term, as the model's term, if it reads. If none reads, no
     theorem of the way up has a conclusion that holds. *)
  rebuilt_of : SimplifyPort.decl.Rebuilt_expr.t -> option FlambdaModel.expr
}.

(* ======================================================================== *)
(* 2. What is defined: an [Apply_cont]                                      *)
(* ======================================================================== *)

(* A raise kind of the compiler as the model's: [Regular], [Reraise] and
   [No_trace] (terms/trap_action.ml, Raise_kind) as the model's
   constructors of the same names. *)
Definition raise_kind_of (k : SimplifyPort.decl.Trap_action.Raise_kind.t)
    : FlambdaModel.raise_kind :=
  match k with
  | SimplifyPort.decl.Trap_action.Raise_kind.Regular => FlambdaModel.Regular
  | SimplifyPort.decl.Trap_action.Raise_kind.Reraise => FlambdaModel.Reraise
  | SimplifyPort.decl.Trap_action.Raise_kind.No_trace =>
    FlambdaModel.No_trace
  end.

(* A trap action as the model's: a [Push] of its handler; a [Pop] of its
   handler and WITH ITS RAISE KIND (none as none), so that one trap
   action reads as one of the model. *)
Definition trap_reads (X : expr_readings)
    (t : option SimplifyPort.decl.Trap_action.t)
    (t_m : option FlambdaModel.trap_action) : Prop :=
  match t, t_m with
  | None, None => True
  | Some (SimplifyPort.decl.Trap_action.Push h),
    Some (FlambdaModel.Push h_m) =>
    cont_of X h = h_m
  | Some (SimplifyPort.decl.Trap_action.Pop h rk),
    Some (FlambdaModel.Pop h_m rk_m) =>
    cont_of X h = h_m /\ option_map raise_kind_of rk = rk_m
  | _, _ => False
  end.

(* An [Apply_cont] reads as the model's: its continuation, its arguments
   and its trap action, a raise kind with it. Its debugging information
   is not read. *)
Definition apply_cont_reads (R : readings) (X : expr_readings)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (ac_m : FlambdaModel.apply_cont) : Prop :=
  let '(k, args, t) := ac_parts X ac in
  cont_of X k = FlambdaModel.ac_continuation ac_m
  /\ Forall2 (simple_reads R) args (FlambdaModel.ac_args ac_m)
  /\ trap_reads X t (FlambdaModel.ac_trap_action ac_m).

(* ======================================================================== *)
(* 3. What is defined: the uses recorded for a continuation                 *)
(* ======================================================================== *)

(* The typing environment of a downwards environment, as its text has
   it. *)
Definition denv_typing_env (X : expr_readings)
    (denv : SimplifyPort.decl.Downwards_env.t)
    : SimplifyPort.decl.Flambda2_types.Typing_env.t :=
  SimplifyPort.env.Downwards_env.typing_env (de_text X denv).

(* The argument types of a use read as its arguments: each type reads as
   a type of the model that is an alias of the argument. (Simplify
   records, for each argument, the type that [type_simple_in_term_exn]
   answers, which is an alias of the canonical element.) *)
Definition arg_types_read (R : readings)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (args_m : list FlambdaModel.simple) : Prop :=
  Forall2
    (fun ty s_m =>
       exists ty_m : FlambdaTypeGrammar.flambda_type,
         type_reads R ty ty_m
         /\ FlambdaTypeGrammar.get_alias_opt ty_m = Some s_m)
    tys args_m.

(* A use reads as an environment and arguments of the model: the
   typing environment recorded with it, and its argument types. *)
Definition use_reads (R : readings) (X : expr_readings)
    (u : SimplifyPort.decl.One_continuation_use.t)
    (use_m : FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple)
    : Prop :=
  let t := ocu_text X u in
  env_reads R (denv_typing_env X (SimplifyPort.env.One_continuation_use.env t))
    (fst use_m)
  /\ arg_types_read R (SimplifyPort.env.One_continuation_use.arg_types t)
       (snd use_m).

(* The record of the uses in an accumulator. *)
Definition cue_of (X : expr_readings) (dacc : DA.t)
    : SimplifyPort.env.Continuation_uses_env.t :=
  cue_text X (SimplifyPort.env.Downwards_acc.continuation_uses_env
                (da_text X dacc)).

(* THE USES RECORDED FOR [k] read as the list [uses]: none if the
   accumulator has no uses for [k], else one for each use, IN THE ORDER
   IN WHICH [Continuation_uses.get_uses] RETURNS THEM: the field [uses]
   of the text (env/Continuation_uses.v, [get_uses]), to which
   [add_use] puts each new use in front. SO THE HEAD OF THE LIST IS THE
   NEWEST USE. (The join is given this list reversed.) This list is the
   list of [exits_shown]. *)
Definition uses_read (R : readings) (X : expr_readings) (dacc : DA.t)
    (k : SimplifyPort.decl.Continuation.t)
    (uses : list (FlambdaTypingEnv.Typing_env.t * list FlambdaModel.simple))
    : Prop :=
  match cmap_find X _
          (SimplifyPort.env.Continuation_uses_env.continuation_uses
             (cue_of X dacc)) k with
  | None => uses = []
  | Some cu =>
    Forall2 (use_reads R X)
      (SimplifyPort.env.Continuation_uses.uses (cu_text X cu)) uses
  end.

(* An arity reads as the kinds and the subkinds of its components. *)
Definition arity_reads (X : expr_readings)
    (arity : SimplifyPort.decl.Flambda_arity.t_Unarized)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)) : Prop :=
  if_returns (SimplifyPort.decl.Flambda_arity.unarized_components arity)
    (fun ks => Forall2 (fun ks k_m => subkind_of X ks = Some k_m) ks kinds).

(* THE ARITY RECORDED FOR [k] in the accumulator reads as [kinds]. *)
Definition arity_recorded (X : expr_readings) (dacc : DA.t)
    (k : SimplifyPort.decl.Continuation.t)
    (kinds : list (FlambdaKindModel.flambda_kind
                   * FlambdaKindModel.param_subkind)) : Prop :=
  exists arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
    cmap_find X _
      (SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc)) k
    = Some arity
    /\ arity_reads X arity kinds.

(* The arity recorded for [k] reads as the kinds and the subkinds of
   the parameters of a handler's metadata. Whether the handler is an
   exception handler is not read. *)
Definition arity_recorded_as (X : expr_readings) (dacc : DA.t)
    (k : SimplifyPort.decl.Continuation.t)
    (metadata : FlambdaModel.handler_metadata) : Prop :=
  exists kinds : list (FlambdaKindModel.flambda_kind
                       * FlambdaKindModel.param_subkind),
    arity_recorded X dacc k kinds
    /\ FlambdaModel.hm_params_kinds metadata = map fst kinds
    /\ FlambdaModel.hm_params_subkinds metadata = map snd kinds.

(* ======================================================================== *)
(* 4. What is defined: the data of the way down for an [Apply_cont]         *)
(* ======================================================================== *)

(* The simplified expression is an [Apply_cont] and nothing around it:
   the [Apply_cont] [ac], the arguments [args] and the rewrite id [id]. *)
Definition is_simplified_apply_cont (X : expr_readings)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t) : Prop :=
  exists (sac : SimplifyPort.decl.Simplified_expr.simplified_apply_cont_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se
    = (SimplifyPort.decl.Simplified_expr.Simplified_terminator,
       SimplifyPort.decl.Simplified_expr.Simplified_apply_cont sac, removed,
       is_cold)
    /\ sac_parts X sac = (ac, args, id).

(* WHAT SIMPLIFY'S DATA SAYS OF THE [Apply_cont] [ac_m] under [tenv]:
   its [Apply_cont] reads as [ac_m], and its arguments read as
   canonical elements of the arguments of [ac_m] under [tenv], which the
   way up puts in their place (the model's
   [apply_cont_canonical_statement] says that this is right). *)
Definition apply_cont_described (R : readings) (X : expr_readings)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ac_m : FlambdaModel.apply_cont)
    (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t) : Prop :=
  apply_cont_reads R X ac ac_m
  /\ exists args_m : list FlambdaModel.simple,
       Forall2 (simple_reads R) args args_m
       /\ Forall2
            (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
            (FlambdaModel.ac_args ac_m) args_m.
