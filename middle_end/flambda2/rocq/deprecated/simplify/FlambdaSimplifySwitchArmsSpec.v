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


(* Simplifying the arms of a [Switch] in the environment of each arm.

   This file is to be reviewed: the definitions and the statements,
   against [simplify_switch] and [simplify_arm] of
   middle_end/flambda2/simplify/simplify_switch_expr.ml. It builds on
   FlambdaSimplifySwitchSpec.v, which drops the arms whose meet is bottom.

   Simplify meets the type of the scrutinee with the type of the number of
   each arm. Where the meet answers an environment, the model rewrites the
   [Apply_cont] of the arm in it: in a [Switch] on [x], the arm [0 -> k x]
   may become [0 -> k 0]. The meet and the rewrite are parameters. An arm
   left alone stays an [Apply_cont]: the model does not transcribe what
   [Simplify_apply_cont_expr.simplify_apply_cont] may make of it besides,
   such as the inlining of its continuation.

   When [simplify_switch_arms] answers a term, the term refines the
   [Switch] ([expr_refines_under_valid]). The statement assumes
   [typing_env_fits] of the environment of the [Switch], that the
   scrutinee may occur in terms there, [apply_cont_rewrite_sound] of the
   rewrite, and [meet_sound] and [meet_keeps_terms] of the meet; at the
   transcribed meet, the contract of the join gives the last two. The
   functions commute with renaming if the meet and the rewrite do; at the
   transcribed meet, if the join and the rewrite do. The rewrite of
   FlambdaSimplifyPassSpec.v has both properties.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, contract, the transcribed meet and commutes with renaming.
   The proofs are in FlambdaSimplifySwitchArmsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaNominalSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeRenameSpec FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvExamplesSpec
  FlambdaTypingEnvRefinementSpec FlambdaEnvRenameSpec FlambdaMeetGrammar
  FlambdaExpandHead FlambdaMeetEnv FlambdaMeet FlambdaMeetSpec
  FlambdaMeetTermsSpec FlambdaMeetRenameSpec FlambdaSimplifySwitchSpec.
From OxCamlFlambda2Types Require FlambdaSimplifyPassSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* What an arm knows                                                        *)
(* ======================================================================== *)

(* If a state strictly satisfies the environment of a [Switch] and the
   scrutinee is the number of an arm, the state strictly satisfies the
   environment that the meet answers for that arm. *)
Definition arm_env_satisfied_statement : Prop :=
  ∀ (meet : meet_function) (tenv tenv' : Typing_env.t)
    (scrutinee canonical : simple) (scrutinee_ty ty : flambda_type) (i : Z)
    (statics : static_env) (vars : env),
    meet_sound meet ->
    meet_keeps_terms meet ->
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    meet tenv scrutinee_ty (this_naked_immediate i)
    = Some (Or_bottom.Ok (ty, tenv')) ->
    statics_valid statics ->
    env_satisfies_strictly tenv statics vars ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate i)) ->
    env_satisfies_strictly tenv' statics vars.

(* ======================================================================== *)
(* Arms replaced by arms that refine them                                   *)
(* ======================================================================== *)

(* [ac'] refines [ac] in the states in which the arm of a [Switch] for
   [i] is taken: those that strictly satisfy [tenv], whose static
   environment is valid, and in which the scrutinee is [i]. *)
Definition arm_refines_where_taken (tenv : Typing_env.t) (scrutinee : simple)
    (i : Z) (ac ac' : apply_cont) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    statics_valid statics ->
    env_satisfies_strictly tenv statics vars ->
    eval_simple vars scrutinee = Some (Value_const (Naked_immediate i)) ->
    refines (State (Apply_cont ac) vars conts statics hp rd)
      (State (Apply_cont ac') vars conts statics hp rd).

(* A [Switch] is refined by the [Switch] in which each arm is replaced by
   an arm for the same number that refines it where it is taken. *)
Definition switch_arms_refined_statement : Prop :=
  ∀ (tenv : Typing_env.t) (scrutinee : simple)
    (arms arms' : list (Z * apply_cont)),
    Forall2
      (fun arm arm' =>
         fst arm' = fst arm
         ∧ arm_refines_where_taken tenv scrutinee (fst arm) (snd arm)
             (snd arm'))
      arms arms' ->
    expr_refines_under_valid tenv (Switch scrutinee arms)
      (Switch scrutinee arms').

(* ======================================================================== *)
(* Simplify's function                                                      *)
(* ======================================================================== *)

(* A rewrite of the [Apply_cont] of an arm takes the environment of the
   arm. *)
Definition apply_cont_rewrite : Type :=
  Typing_env.t -> apply_cont -> apply_cont.

(* At every typing environment [tenv], the [Apply_cont] that the rewrite
   answers refines the one it is given, in the states that strictly
   satisfy [tenv] and whose static environment is valid. *)
Definition apply_cont_rewrite_sound (rewrite : apply_cont_rewrite) : Prop :=
  ∀ (tenv : Typing_env.t) (ac : apply_cont),
    expr_refines_under_valid tenv (Apply_cont ac)
      (Apply_cont (rewrite tenv ac)).

(* One arm, as in [simplify_switch] and [simplify_arm]: dropped where the
   meet is bottom, rewritten in the environment that the meet answers
   otherwise, and [None] where the meet answers nothing. *)
Definition simplify_arm (meet : meet_function) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee_ty : flambda_type) (i : Z)
    (ac : apply_cont) : option (option apply_cont) :=
  match meet tenv scrutinee_ty (this_naked_immediate i) with
  | Some Or_bottom.Bottom => Some None
  | Some (Or_bottom.Ok (_, tenv')) => Some (Some (rewrite tenv' ac))
  | None => None
  end.

(* [simplify_arms] simplifies each arm in turn and leaves out the arms
   dropped. *)
Fixpoint simplify_arms (meet : meet_function) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee_ty : flambda_type)
    (arms : list (Z * apply_cont)) : option (list (Z * apply_cont)) :=
  match arms with
  | [] => Some []
  | (i, ac) :: arms =>
    let* arm := simplify_arm meet rewrite tenv scrutinee_ty i ac in
    let* arms := simplify_arms meet rewrite tenv scrutinee_ty arms in
    Some
      match arm with
      | Some ac' => (i, ac') :: arms
      | None => arms
      end
  end.

(* The result is the term that [switch_of_arms]
   (FlambdaSimplifySwitchSpec.v) makes of the arms answered, with the
   canonical element of the scrutinee as the scrutinee. *)
Definition simplify_switch_arms (meet : meet_function)
    (rewrite : apply_cont_rewrite) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)) : option expr :=
  let* answer :=
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
  in
  let* '(scrutinee_ty, canonical) := answer in
  let* arms := simplify_arms meet rewrite tenv scrutinee_ty arms in
  Some (switch_of_arms canonical arms).

(* An arm that [simplify_arm] answers refines the arm where it is taken. *)
Definition simplify_arm_refines_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee canonical : simple)
    (scrutinee_ty : flambda_type) (i : Z) (ac ac' : apply_cont),
    meet_sound meet ->
    meet_keeps_terms meet ->
    apply_cont_rewrite_sound rewrite ->
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    simplify_arm meet rewrite tenv scrutinee_ty i ac = Some (Some ac') ->
    arm_refines_where_taken tenv scrutinee i ac ac'.

(* The [Switch] with the arms that [simplify_arms] answers refines the
   [Switch]. *)
Definition simplify_arms_refines_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee canonical : simple)
    (scrutinee_ty : flambda_type) (arms arms' : list (Z * apply_cont)),
    meet_sound meet ->
    meet_keeps_terms meet ->
    apply_cont_rewrite_sound rewrite ->
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    Typing_env.type_simple_in_term_exn tenv (Some Name_mode.normal) scrutinee
    = Some (Some (scrutinee_ty, canonical)) ->
    simplify_arms meet rewrite tenv scrutinee_ty arms = Some arms' ->
    expr_refines_under_valid tenv (Switch scrutinee arms)
      (Switch scrutinee arms').

(* What [simplify_switch_arms] answers refines the [Switch]. *)
Definition simplify_switch_arms_refines_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee : simple) (arms : list (Z * apply_cont))
    (e : expr),
    meet_sound meet ->
    meet_keeps_terms meet ->
    apply_cont_rewrite_sound rewrite ->
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    simplify_switch_arms meet rewrite tenv scrutinee arms = Some e ->
    expr_refines_under_valid tenv (Switch scrutinee arms) e.

(* The rewrite of FlambdaSimplifyPassSpec.v, which replaces the
   arguments of an [Apply_cont] by their canonical elements at the
   normal name mode, has [apply_cont_rewrite_sound]. *)
Definition simplify_apply_cont_sound_statement : Prop :=
  apply_cont_rewrite_sound FlambdaSimplifyPassSpec.simplify_apply_cont.

(* With the rewrite that changes nothing, [simplify_arms] is [prune_arms]
   and [simplify_switch_arms] is [simplify_switch]
   (FlambdaSimplifySwitchSpec.v). *)
Definition simplify_arms_identity_statement : Prop :=
  ∀ (meet : meet_function) (tenv : Typing_env.t) (scrutinee : simple)
    (scrutinee_ty : flambda_type) (arms : list (Z * apply_cont)),
    simplify_arms meet (fun _ ac => ac) tenv scrutinee_ty arms
    = prune_arms meet tenv scrutinee_ty arms
    ∧ simplify_switch_arms meet (fun _ ac => ac) tenv scrutinee arms
      = simplify_switch meet tenv scrutinee arms.

(* ======================================================================== *)
(* With the meet that the contract is proved of                             *)
(* ======================================================================== *)

(* This is [simplify_switch_arms_refines_statement] at the transcribed
   meet, where the contract of the join stands in the place of
   [meet_sound] and [meet_keeps_terms]. *)
Definition simplify_switch_arms_of_meet_to_prove_refines_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (rewrite : apply_cont_rewrite)
    (tenv : Typing_env.t) (scrutinee : simple) (arms : list (Z * apply_cont))
    (e : expr),
    join_scoped_envs_sound join ->
    apply_cont_rewrite_sound rewrite ->
    typing_env_fits tenv ->
    Typing_env.mem_simple (Some Name_mode.normal) tenv scrutinee = true ->
    simplify_switch_arms (meet_to_prove join fuel) rewrite tenv scrutinee arms
    = Some e ->
    expr_refines_under_valid tenv (Switch scrutinee arms) e.

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* The rewrite commutes with renaming: its result for the renamed
   environment and [Apply_cont] is its result renamed. *)
Definition apply_cont_rewrite_equivariant (rewrite : apply_cont_rewrite)
    : Prop :=
  ∀ (r : renaming) (tenv : Typing_env.t) (ac : apply_cont),
    rewrite (rename_typing_env r tenv) (rename_apply_cont r ac)
    = rename_apply_cont r (rewrite tenv ac).

Definition simplify_arm_rename_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite) (r : renaming)
    (tenv : Typing_env.t) (scrutinee_ty : flambda_type) (i : Z)
    (ac : apply_cont),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    simplify_arm meet rewrite (rename_typing_env r tenv)
      (rename_type r scrutinee_ty) i (rename_apply_cont r ac)
    = option_map (option_map (rename_apply_cont r))
        (simplify_arm meet rewrite tenv scrutinee_ty i ac).

Definition simplify_arms_rename_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite) (r : renaming)
    (tenv : Typing_env.t) (scrutinee_ty : flambda_type)
    (arms : list (Z * apply_cont)),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    simplify_arms meet rewrite (rename_typing_env r tenv)
      (rename_type r scrutinee_ty) (rename_arms r arms)
    = option_map (rename_arms r)
        (simplify_arms meet rewrite tenv scrutinee_ty arms).

Definition simplify_switch_arms_rename_statement : Prop :=
  ∀ (meet : meet_function) (rewrite : apply_cont_rewrite) (r : renaming)
    (tenv : Typing_env.t) (scrutinee : simple) (arms : list (Z * apply_cont)),
    meet_function_equivariant meet ->
    apply_cont_rewrite_equivariant rewrite ->
    simplify_switch_arms meet rewrite (rename_typing_env r tenv)
      (rename_simple r scrutinee) (rename_arms r arms)
    = option_map (rename_expr r)
        (simplify_switch_arms meet rewrite tenv scrutinee arms).

(* This is [simplify_switch_arms_rename_statement] at the transcribed
   meet, for a join that commutes with renaming
   ([meet_to_prove_equivariant_statement], FlambdaMeetRenameSpec.v). *)
Definition simplify_switch_arms_of_meet_to_prove_rename_statement : Prop :=
  ∀ (join : join_scoped_envs) (fuel : nat) (rewrite : apply_cont_rewrite)
    (r : renaming) (tenv : Typing_env.t) (scrutinee : simple)
    (arms : list (Z * apply_cont)),
    join_scoped_envs_equivariant join ->
    apply_cont_rewrite_equivariant rewrite ->
    simplify_switch_arms (meet_to_prove join fuel) rewrite
      (rename_typing_env r tenv) (rename_simple r scrutinee)
      (rename_arms r arms)
    = option_map (rename_expr r)
        (simplify_switch_arms (meet_to_prove join fuel) rewrite tenv scrutinee
           arms).

(* The rewrite of FlambdaSimplifyPassSpec.v commutes with renaming
   ([simplify_apply_cont_equivariant_statement],
   FlambdaSimplifyPassRenamingSpec.v). *)
Definition simplify_apply_cont_rewrite_equivariant_statement : Prop :=
  apply_cont_rewrite_equivariant FlambdaSimplifyPassSpec.simplify_apply_cont.

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* This is the term of [example_switch_comparison]
   (FlambdaSimplifySwitchSpec.v), with [i] passed to each continuation.
   What Simplify makes of it with [example_meet] and the rewrite of
   FlambdaSimplifyPassSpec.v drops the arm for 2 and passes the constants
   0 and 1 in the arms for 0 and 1. *)
Definition example_arm (k : continuation) (arg : simple) : apply_cont :=
  Apply_cont_expr k [arg] None.

Definition example_switch_arms_statement : Prop :=
  ∀ k0 k1 k2 : continuation,
    expr_refines_under_valid
      (Typing_env.add_variable_definition Typing_env.create example_x Value
         Name_mode.normal)
      (example_switch_comparison
         [(0, example_arm k0 (Var example_i));
          (1, example_arm k1 (Var example_i));
          (2, example_arm k2 (Var example_i))])
      (example_switch_comparison
         [(0, example_arm k0 (Const (Naked_immediate 0)));
          (1, example_arm k1 (Const (Naked_immediate 1)))]).
