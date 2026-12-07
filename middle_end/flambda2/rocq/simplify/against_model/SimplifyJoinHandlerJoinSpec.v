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

(* The theorem here, proved in SimplifyJoinHandlerJoinProofs.v, is about
   [compute_handler_env] (Join_points.v), which makes the environment of
   the handler of a continuation from the environment of the [Let_cont]
   (the fork) and the uses of the continuation. README.md explains the
   common terms and says which join and meet are meant.

   The theorem is about every case but the one inlinable use of a
   continuation that is not recursive ([not_one_inlinable]). With no use or
   one use, the compiler joins the environments of the uses. With two uses
   or more, it makes the join if the flag of the join at join points is
   set, and otherwise gives each parameter the unknown type of its kind and
   subkind.

   If the function returns, the typing environment of its environment for
   the handler has a reading [target]. Either there are two uses or more
   and [target] has [handler_made] (SimplifyJoinHandlerNoJoinSpec.v), or
   [joined] relates [target] to the fork's typing environment [tenv] with
   the parameters defined and to the environments made for the uses. The
   theorem assumes sixteen groups of contracts and [handler_asks]. With no
   use or one use, this asks the premises of the join. With two uses or
   more, at every fuel and from every state, it asks them wherever the call
   that reads the flag returns [true], and those with no join wherever it
   returns [false]. Where the premises of the join are asked, the join of
   typing environments answers no analysis wherever it returns
   ([join_answers]); the n-way join answers one at each return. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Join_points Simplify.env.Downwards_env
  Simplify.env.One_continuation_use.
From Simplify.decl Require Apply_cont_rewrite_id Bound_parameters
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda_features Lifted_constant_state One_continuation_use
  Replay_history Scope Target_system.
From SimplifyAgainstModel Require Export SimplifyJoinPointsJoinSpec
  SimplifyJoinHandlerJoinContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The case, and the premises about the calls                            *)
(* ======================================================================== *)

(* [not_one_inlinable] gives the case of the theorem (Join_points.v 551;
   simplify/join_points.ml 325). If there is one use, the continuation is
   recursive or the getter of the kind of the use, wherever it returns,
   returns [Non_inlinable]. *)
Definition not_one_inlinable (is_recursive : bool)
    (uses : list Simplify.decl.One_continuation_use.t) : Prop :=
  forall use : Simplify.decl.One_continuation_use.t,
    uses = [use] ->
    is_recursive = true
    \/ if_returns (Simplify.decl.One_continuation_use.use_kind use)
         (fun kind =>
            exists escapes : bool,
              kind
              = Simplify.decl.Continuation_use_kind.Non_inlinable escapes).

(* [flag_asks] says what is asked at the flag of the join at join points
   (Join_points.v 489; simplify/join_points.ml 400). With no use or one use,
   [with_join] is asked, since the compiler then joins whatever the flag.
   With two uses or more, at every fuel and from every state, [with_join] is
   asked where the call that reads the flag returns [true], and
   [without_join] where it returns [false]; nothing is assumed of the value
   of the flag. When not given explicitly, the flag is off with no
   optimisation level and at -Oclassic, and on at -O2, -O3 and -O4
   (driver/oxcaml_flags.ml 183 to 189, 207, 253, 274 to 296 and 303). *)
Definition flag_asks
    (uses : list Simplify.decl.One_continuation_use.t)
    (with_join without_join : Prop) : Prop :=
  (Datatypes.length uses <= 1 -> with_join)
  /\ (2 <= Datatypes.length uses ->
      if_returns (Simplify.decl.Flambda_features.join_points tt)
        (fun flag =>
           (flag = true -> with_join) /\ (flag = false -> without_join))).

(* The typing environments of the environments made for the uses have the
   readings [use_ms], one for one. *)
Definition use_envs_read (R : readings) (X : expr_readings)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (use_ms : list Typing_env.t) : Prop :=
  Forall2
    (fun u use_m =>
       match u with
       | T3 denv_use _ _ => env_reads R (denv_typing_env X denv_use) use_m
       end)
    use_envs use_ms.

(* [use_envs_ask] asks [asked] of the environments made for the uses. The
   text calls [compute_use_env_with_ids] on each use through a list function
   (Join_points.v 475; simplify/join_points.ml 387 to 389). Wherever the
   call on the first use returns, with no replay history, the same is asked
   of the uses after it, and [asked] of the list of what the calls return,
   in the order of the uses. *)
Fixpoint use_envs_ask (is_recursive : bool)
    (params' : Simplify.decl.Bound_parameters.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (asked :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t) ->
       Prop)
    {struct uses} : Prop :=
  match uses with
  | [] => asked []
  | use :: uses =>
    if_returns
      (Simplify.Join_points.compute_use_env_with_ids None is_recursive
         params' use)
      (fun u =>
         use_envs_ask is_recursive params' uses (fun us => asked (u :: us)))
  end.

(* Each use has its application as a reading ([use_reads]) and has the
   premises of the theorem about the environment of one use
   (SimplifyJoinUseEnvSpec.v), with no replay history. *)
Definition uses_fit (R : readings) (X : expr_readings) (J : join_readings)
    (params' : Simplify.decl.Bound_parameters.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (uses : list Simplify.decl.One_continuation_use.t)
    (applications : list (Typing_env.t * list simple)) : Prop :=
  Forall2
    (fun use application =>
       use_reads R X use application
       (* CR-someday mshinwell: This conjunct leaves out a recursive
          continuation with a use whose handler has parameters of its own:
          [params'] holds the invariant parameters only, and such a use
          also has argument types for the handler's own parameters. *)
       /\ use_inputs_fit R (fst application) params kinds (snd application)
            (Simplify.env.One_continuation_use.arg_types
               (ocu_text X use))
       /\ use_asks R X J None params' use)
    uses applications.

(* [join_side] is what is asked where the join is made (Join_points.v 503;
   simplify/join_points.ml 408): [uses_fit] and, wherever the definition of
   the parameters returns on the environment after the lifted constants,
   the premises of SimplifyJoinPointsJoinSpec.v on the calls of the join
   ([extra_args_ok], [cse_join_nothing], [join_answers]). Here
   [join_answers] requires a reading of the typing environment returned by
   the join to which [joined] relates every reading of the environment with
   the parameters defined and every list of readings of the environments
   made for the uses. *)
Definition join_side (R : readings) (X : expr_readings) (J : join_readings)
    (cut_after : option Simplify.decl.Scope.t)
    (denv2 : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (use_envs :
       list
         (tuple3 Simplify.decl.Downwards_env.t
            Simplify.decl.Apply_cont_rewrite_id.t
            Simplify.decl.Continuation_use_kind.t))
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined : Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
    : Prop :=
  uses_fit R X J params' params kinds uses applications
  /\ if_returns
       (Simplify.decl.Downwards_env.define_parameters false denv2
          params')
       (fun denv3 =>
          extra_args_ok extra use_envs
          /\ cse_join_nothing X denv3 use_envs params'
          /\ join_answers R X cut_after denv3 params' lifted use_envs extra
               (fun target =>
                  forall (source : Typing_env.t)
                    (use_ms : list Typing_env.t),
                    env_reads R (denv_typing_env X denv3) source ->
                    use_envs_read R X use_envs use_ms ->
                    joined source use_ms target)).

(* [no_join_side] is what is asked where no join is made, as in
   [no_join_asks] (SimplifyJoinHandlerNoJoinSpec.v). If there is a
   parameter, the machine width of the environment is 64 bits; and
   [unknown_types_asks] (SimplifyJoinUnknownTypesSpec.v) holds of the calls
   for the parameters. *)
Definition no_join_side (R : readings) (X : expr_readings)
    (J : join_readings) (denv2 : Simplify.decl.Downwards_env.t)
    (params' : Simplify.decl.Bound_parameters.t) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out runs on a machine whose
     width is not 64 bits, where the continuation has a parameter. *)
  (params_of J params' <> [] ->
   Simplify.env.Downwards_env.machine_width (de_text X denv2)
   = Simplify.decl.Target_system.Machine_width.mk_Sixty_four)
  /\ unknown_types_asks R X J denv2 params'.

(* [handler_asks] is the premise on the calls of [compute_handler_env]
   (Join_points.v 483 and 485; simplify/join_points.ml 397 and 398).
   Wherever the environments of the uses are made ([use_envs_ask]), and the
   calls that set the replay history of the environment of the fork and
   then add the lifted constants return, the typing environment after the
   addition has every reading of the one before it, and [flag_asks]
   determines which of [join_side] and [no_join_side] must hold. *)
Definition handler_asks (R : readings) (X : expr_readings)
    (J : join_readings)
    (replay : option (Simplify.decl.Replay_history.t * bool))
    (cut_after : option Simplify.decl.Scope.t) (is_recursive : bool)
    (env_at_fork : Simplify.decl.Downwards_env.t)
    (lifted : Simplify.decl.Lifted_constant_state.t)
    (params' : Simplify.decl.Bound_parameters.t)
    (extra : Simplify.decl.Continuation_extra_params_and_args.t)
    (uses : list Simplify.decl.One_continuation_use.t)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (applications : list (Typing_env.t * list simple))
    (joined : Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
    : Prop :=
  use_envs_ask is_recursive params' uses
    (fun use_envs =>
       if_returns
         (Simplify.decl.Downwards_env.with_replay_history replay
            env_at_fork)
         (fun denv1 =>
            if_returns
              (Simplify.decl.Downwards_env.add_lifted_constant_state None
                 denv1 lifted)
              (fun denv2 =>
                 (* CR-someday mshinwell: This conjunct leaves out runs
                    in which the addition of the constants lifted after
                    the fork loses a reading of the typing environment. *)
                 (forall tenv : Typing_env.t,
                    env_reads R (denv_typing_env X denv1) tenv ->
                    env_reads R (denv_typing_env X denv2) tenv)
                 /\ flag_asks uses
                      (join_side R X J cut_after denv2 lifted params' extra
                         uses use_envs params kinds applications joined)
                      (no_join_side R X J denv2 params')))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* [env_at_fork] is the environment of the fork, [lifted] the constants
   lifted after it, and [applications] a list of environments and arguments
   of the model that [join_side] matches to the uses. The theorem also
   assumes that [typing_env_fits] holds of [tenv], that the parameters are
   distinct and [tenv] does not bind them, and that a valuation that is
   [good] has [use_good]. *)
Definition compute_handler_env_at_fork_statement : Prop :=
  forall (R : readings) (X : expr_readings) (J : join_readings),
    environments R (name_of J) (subkind_of X) ->
    parameters R X J ->
    definitions R (name_of J) (var_of J) kind_of ->
    parameter_variables J ->
    denv_texts X ->
    folds ->
    use_texts X ->
    use_denv_texts X ->
    two_lists ->
    maps ->
    handler_texts X ->
    typing_env_texts X ->
    param_definitions J ->
    join_calls ->
    timed_calls ->
    unknown_types_texts X ->
    forall good : Typing_env.t -> static_env -> env -> Prop,
      (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
         good tenv statics valuation -> use_good tenv statics valuation) ->
      forall (joined :
                Typing_env.t -> list Typing_env.t -> Typing_env.t -> Prop)
        (replay : option (Simplify.decl.Replay_history.t * bool))
        (cut_after : option Simplify.decl.Scope.t)
        (uses : list Simplify.decl.One_continuation_use.t)
        (is_recursive : bool)
        (env_at_fork : Simplify.decl.Downwards_env.t)
        (lifted : Simplify.decl.Lifted_constant_state.t)
        (params' : Simplify.decl.Bound_parameters.t)
        (extra : Simplify.decl.Continuation_extra_params_and_args.t)
        (tenv : Typing_env.t) (params : list variable)
        (kinds : list (flambda_kind * param_subkind))
        (applications : list (Typing_env.t * list simple)),
        env_reads R (denv_typing_env X env_at_fork) tenv ->
        (* CR-someday mshinwell: This premise leaves out a parameter whose
           kind and subkind have no reading in the model. *)
        params_read X J params' params kinds ->
        typing_env_fits tenv ->
        NoDup params ->
        Forall (fun x => Typing_env.mem None tenv (Name_var x) = false)
          params ->
        not_one_inlinable is_recursive uses ->
        (* CR-someday mshinwell: This premise leaves out continuations with
           extra parameters. *)
        no_extra_params J extra ->
        handler_asks R X J replay cut_after is_recursive env_at_fork lifted
          params' extra uses params kinds applications joined ->
        if_returns
          (Simplify.Join_points.compute_handler_env replay cut_after uses
             is_recursive env_at_fork lifted params' extra)
          (fun result =>
             Simplify.Join_points.is_single_inlinable_use result = false
             /\ Simplify.Join_points.extra_params_and_args result = extra
             /\ exists target : Typing_env.t,
                  env_reads R
                    (denv_typing_env X
                       (Simplify.Join_points.handler_env result))
                    target
                  /\ ((2 <= Datatypes.length uses
                       /\ handler_made tenv params kinds target)
                      \/ exists (source : Typing_env.t)
                           (use_ms : list Typing_env.t),
                           params_defined tenv params (map fst kinds) source
                           /\ Forall2
                                (fun application use_m =>
                                   use_made good (fst application) params
                                     kinds (snd application) use_m)
                                applications use_ms
                           /\ joined source use_ms target)).
