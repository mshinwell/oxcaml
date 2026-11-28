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


(* THE WAY DOWN AND THE WAY UP OF AN [Apply_cont]: the statements of
   [simplify_apply_cont] and of [rebuild_apply_cont] of Simplify
   (Simplify_apply_cont_expr.v), in the form of a theorem about a
   function of Simplify on expressions.

   (D) THE WAY DOWN. Under the readings (SimplifyReadingsSpec.v,
   SimplifyExprReadingsSpec.v), the groups of contracts and ALL the
   premises that it shows: let the accumulator read as [tenv], the
   [Apply_cont] as the model's [ac_m] whose arguments may occur in
   terms, the uses that the accumulator has recorded as [old], and the
   arity recorded for the continuation as the metadata [metadata_of]
   gives for it. Let
   [down_to_up] give [Q] on return for every accumulator and data of
   this kind: for each continuation [k], the accumulator's uses of [k]
   read as [new ++ old k] for some list [new] that SHOWS THE EXITS of
   [ac_m] by [k] (FlambdaModelExitsSpec.exits_shown), and the data
   describe [ac_m] under [tenv] ([apply_cont_data]). Then
   [simplify_apply_cont] gives [Q] on return. Nothing says that
   [down_to_up] is called, nor anything of a run that fails or does
   not end; the number of new uses is not stated.
   [exits_shown] IS OF SOME EXITS ONLY: those of a run that starts
   under [tenv] with [good] (FlambdaModelExitsSpec.starts), with closed
   static code, IN RANGE (FlambdaModelExitsSpec.start_in_range: every
   number of the term, every value of the variables, of the symbols and
   of the heap is in range), and with values of the kinds and the
   subkinds that the metadata of [k] gives its parameters. So a reader
   of (D) gets nothing of a start out of range, and must give a start
   in range where it uses the uses shown.

   WHAT THE STATEMENT SHOWS beyond the readings and the groups, each
   NOT COVERED by a contract, each shutting out the runs where it is
   false:
   - the environment of the accumulator fits ([typing_env_fits]);
   - each argument of [ac_m], at the kind of its parameter, has a
     canonical element that may occur in terms and is of that kind
     ([args_of_kinds]); so ill-kinded code is shut out, and there are
     as many arguments as parameters;
   - the typing environment of the accumulator answers the 64-bit
     width ([use_width_is_64]);
   - [good] holds only of a valid static environment and of a
     valuation in which no name under a [Get_tag] relation holds an
     immediate ([good_meet_valued]), and the meets keep it
     ([good_kept_by_meets]);
   - THAT EACH ENVIRONMENT AFTER A MEET OF THE FOLD STILL FITS IS A
     PREMISE ABOUT THE RUN ([fold_meets_keep], made of [meet_keeps] of
     SimplifyTypingEnvContractsSpec.v for every meet of the fold): no
     field claims what a meet with the unknown type of a subkind keeps.
   NOT COVERED: a continuation with a parameter of a subkind that the
   model has not (an array, a block of floats, a variant with a
   constructor whose fields are not all values). THE INTENDED READING
   [subkind_of] reads none there (SimplifyExprReadingsSpec.v); the
   reading is a parameter of the statement, and nothing forces it. With
   it, the arity of such a continuation does not read and (D) says
   nothing of its [Apply_cont]s; of a reading that read those as a
   subkind that says less, the shared contracts of the unknown type of
   a subkind are false.
   THE PREMISES ON [good] ARE MET by [with_tags] of the property that
   the static environment is valid (shown by a check outside this
   tree). No instance of a whole run, in which every premise holds, is
   given.

   NOT SAID: that [simplify_apply_cont] returns. THE LIMITS of every
   theorem over the contracts are in the head of
   SimplifyContractsSpec.v.

   REACH: SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE
   STATED COVERAGE AND CONDITIONS: it assumes [type_simple_in_term] of
   [simples] (coverage and conditions: the simple that reads as the
   tagged 0 and the empty environment, with the outer kind of a type
   preserved); [equation_terms] of [environments] (coverage and
   conditions: the input environment, which fits, with its one variable
   in its own cache, the name and the type of the equation, and a
   faithful reading of the modes of the environment answered), which
   fail separately or cannot hold together, as specified in their
   respective entries (README.md, the section CLAIMS THAT DO NOT HOLD OF
   THE COMPILER). A reading outside an entry's coverage and conditions
   is not classified by that entry; another entry may still apply.

   ON RUNS: reach not shown (the test t47_witness_down, outside this
   tree, checks on states built by hand some clauses of the premises
   that a run decides, four of them in part only; it is not an instance
   of a whole run in which every premise holds). On runs of Simplify on
   the tree's test units, the premises that a run decides hold together
   on 4967 of 5458 checked calls (a count outside this tree: the
   tester's table of reach, version 7); [typing_env_fits], that the
   arguments are known at the normal name mode, and [args_of_kinds] are
   decided by no run on the 226 calls whose environment does not read,
   and [args_of_kinds] in part only on the others; [uses_read],
   [arity_recorded_as] and [fold_meets_keep] are decided in part only.
   [good_meet_valued], [good_kept_by_meets], what is asked of
   [down_to_up] and of [Q] for every state, and the claims of the
   groups of contracts are decided by no run.

   The proofs are in SimplifyApplyContProofs.v. This file follows no
   file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_apply_cont_expr.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Flambda2_types Flambda_kind Or_bottom Simple Simplified_expr
  Simplify_common Target_system.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec.
From SimplifyPortAgainstModel Require Export SimplifyExprContractsSpec
  SimplifySimpleSpec SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* A type of the compiler reads as an alias of the simple [s_m]. *)
Definition alias_read (R : readings) (ty : SimplifyPort.decl.Flambda2_types.t)
    (s_m : FlambdaModel.simple) : Prop :=
  exists ty_m : FlambdaTypeGrammar.flambda_type,
    type_reads R ty ty_m /\ FlambdaTypeGrammar.get_alias_opt ty_m = Some s_m.

(* THE ARGUMENTS ARE OF THE KINDS OF THE PARAMETERS. For each argument
   of [args] and the kind of [kinds] at its place, the canonical
   element that the model's environment answers for it at the normal
   name mode (as [simplify_simple] asks) may occur in terms and is of
   the kind, and so is the type answered. It constrains the answers of
   the model's lookup where it answers, not that it answers. So there
   are as many arguments as kinds. It shuts out ill-kinded code, on
   which the compiler's meet stops ("Kind mismatch upon meet"). *)
Definition args_of_kinds (tenv : FlambdaTypingEnv.Typing_env.t)
    (args : list FlambdaModel.simple)
    (kinds : list FlambdaKindModel.flambda_kind) : Prop :=
  Forall2
    (fun (arg_m : FlambdaModel.simple) (kind_m : FlambdaKindModel.flambda_kind)
     =>
       forall (ty : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.simple),
         FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
           (Some FlambdaBindingTime.Name_mode.normal) arg_m
         = Some (Some (ty, c)) ->
         FlambdaTypeGrammar.kind ty = kind_m
         /\ FlambdaTypingEnv.Typing_env.mem_simple
              (Some FlambdaBindingTime.Name_mode.normal) tenv c
            = true
         /\ FlambdaTypingEnvKindedSpec.simple_of_kind tenv c kind_m)
    args kinds.

(* THE MACHINE IS OF 64 BITS, FOR THIS RUN: the typing environment of the
   accumulator's environment, where the use is recorded, answers the
   64-bit width. Simplify asks that width once, of that environment, and
   gives it to every meet of the fold
   (env/Continuation_uses_env.v, [add_continuation_use]); the contracts
   of [T.unknown_with_subkind] are of that width only. A premise, and no
   contract: it is false of a 32-bit build, of which (D) then says
   nothing. (The interface's [width_is_64] reads the width that the
   accumulator's environment records, another field, which is not this
   one.) *)
Definition use_width_is_64 (X : expr_readings) (dacc : DA.t) : Prop :=
  if_returns
    (SimplifyPort.decl.Flambda2_types.Typing_env.machine_width
       (denv_typing_env X
          (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))))
    (fun w =>
       w = SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four).

(* [good] holds only where the claims of [T.meet] speak of the valuation
   (SimplifyTypingEnvContractsSpec.v, [meet_valued]): the static
   environment is valid, and no name under a [Get_tag] relation of the
   environment holds an immediate. *)
Definition good_meet_valued
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop) : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (statics : FlambdaValueSpec.static_env)
    (valuation : FlambdaSemanticsSpec.env),
    good tenv statics valuation ->
    FlambdaClosuresSpec.statics_valid statics
    /\ tags_of_blocks valuation tenv.

(* A meet keeps [good]: from [tenv] to [tenv'] and from [valuation] to
   [valuation'] where what the contracts of [T.meet] give holds
   (SimplifyTypingEnvContractsSpec.v, the premise [meet_keeps],
   [meet_terms], [meet_ok]): [tenv'] keeps [tenv], the same simples may
   occur in terms, [valuation'] agrees with [valuation] on what [tenv]
   knew, satisfies [tenv'] strictly, and no name under a [Get_tag]
   relation of [tenv'] holds an immediate in it. *)
Definition good_kept_by_meets
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsSpec.env -> Prop) : Prop :=
  forall (tenv tenv' : FlambdaTypingEnv.Typing_env.t)
    (statics : FlambdaValueSpec.static_env)
    (valuation valuation' : FlambdaSemanticsSpec.env),
    FlambdaMeetKeepsSpec.typing_env_kept tenv tenv' ->
    (forall s : FlambdaModel.simple,
       FlambdaTypingEnv.Typing_env.mem_simple
         (Some FlambdaBindingTime.Name_mode.normal) tenv' s
       = FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv s) ->
    FlambdaMeetSpec.extended_from tenv valuation valuation' ->
    FlambdaTypingEnvSpec.typing_env_satisfied_strictly statics valuation'
      tenv' ->
    tags_of_blocks valuation' tenv' ->
    good tenv statics valuation -> good tenv' statics valuation'.

(* THE MEETS OF THE FOLD KEEP: A PREMISE ABOUT THE RUN, NOT COVERED BY A
   CONTRACT. Simplify meets the type of each argument with the unknown
   type of the subkind of its parameter, one after the other, each in
   the environment that the one before answered. That the environment
   that each meet answers still fits (keeps the one given) is asked here
   of every meet of the fold ([meet_keeps],
   SimplifyTypingEnvContractsSpec.v, for that one call). No field
   claims it: [meet_kept] is of a meet with the type of one constant in
   an environment without extensions, and what a meet with the unknown
   type of a subkind keeps is covered by no field. *)
Fixpoint subkind_meets_keep (R : readings)
    (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
    (tys : list SimplifyPort.decl.Flambda2_types.t)
    (kss : list SimplifyPort.decl.Flambda_kind.With_subkind.t) : Prop :=
  match tys, kss with
  | ty :: tys', ks :: kss' =>
    if_returns
      (SimplifyPort.decl.Flambda2_types.unknown_with_subkind None
         SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (fun kind_ty =>
         meet_keeps R te ty kind_ty
         /\ if_returns (SimplifyPort.decl.Flambda2_types.meet te ty kind_ty)
              (fun r =>
                 match r with
                 | SimplifyPort.decl.Or_bottom.Bottom =>
                   subkind_meets_keep R te tys' kss'
                 | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                   subkind_meets_keep R te' tys' kss'
                 end))
  | _, _ => True
  end.

(* The same, for the run of (D): from the environment of the
   accumulator, with the types that [simplify_simples] gives the
   arguments of [ac] and the subkinds of the arity recorded for its
   continuation. *)
Definition fold_meets_keep (R : readings) (X : expr_readings) (dacc : DA.t)
    (ac : SimplifyPort.decl.Apply_cont_expr.t) : Prop :=
  forall arity : SimplifyPort.decl.Flambda_arity.t_Unarized,
    cmap_find X _
      (SimplifyPort.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc)) (fst (fst (ac_parts X ac)))
    = Some arity ->
    if_returns
      (SimplifyPort.decl.Simplify_simple.simplify_simples dacc
         (snd (fst (ac_parts X ac))))
      (fun r =>
         if_returns
           (SimplifyPort.decl.Flambda_arity.unarized_components arity)
           (fun kss =>
              subkind_meets_keep R
                (denv_typing_env X
                   (SimplifyPort.env.Downwards_acc.denv (da_text X dacc)))
                (SimplifyPort.decl.Simplify_simple.simple_tys r) kss)).

(* WHAT SIMPLIFY'S DATA SAYS OF THE [Apply_cont] [ac_m] UNDER [tenv]: the
   simplified expression is an [Apply_cont] whose parts describe [ac_m]
   (SimplifyExprReadingsSpec.v). *)
Definition apply_cont_data (R : readings) (X : expr_readings)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ac_m : FlambdaModel.apply_cont)
    (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  exists (ac : SimplifyPort.decl.Apply_cont_expr.t)
    (args : list SimplifyPort.decl.Simple.t)
    (id : SimplifyPort.decl.Apply_cont_rewrite_id.t),
    is_simplified_apply_cont X se ac args id
    /\ apply_cont_described R X tenv ac_m ac args.

(* (D). [metadata_of k] is the metadata of a handler of [k]; the
   statement reads the arity recorded for the continuation of the
   [Apply_cont] as it. [good] is any property of the valuation at the
   start that has what the claims of a meet ask and that a meet
   keeps. *)
Definition simplify_apply_cont_down_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    forall name_of : SimplifyPort.decl.Name.t -> option FlambdaTypeGrammar.name,
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : SimplifyPort.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (ac : SimplifyPort.decl.Apply_cont_expr.t)
        (ac_m : FlambdaModel.apply_cont)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : SimplifyPort.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaModel.simple))
        (metadata_of :
           SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
        (down_to_up :
           SimplifyPort.decl.Simplify_common.down_to_up
             SimplifyPort.decl.Simplified_expr.t),
        accumulator_reads R dacc tenv ->
        use_width_is_64 X dacc ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        apply_cont_reads R X ac ac_m ->
        Forall
          (fun arg_m =>
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true)
          (FlambdaModel.ac_args ac_m) ->
        (forall k, uses_read R X dacc k (old k)) ->
        arity_recorded_as X dacc (fst (fst (ac_parts X ac)))
          (metadata_of (fst (fst (ac_parts X ac)))) ->
        args_of_kinds tenv (FlambdaModel.ac_args ac_m)
          (FlambdaModel.hm_params_kinds
             (metadata_of (fst (fst (ac_parts X ac))))) ->
        fold_meets_keep R X dacc ac ->
        (forall (dacc' : DA.t) (se : SimplifyPort.decl.Simplified_expr.t),
           (forall k : SimplifyPort.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown good tenv
                     (FlambdaModel.Apply_cont ac_m) (cont_of X k)
                     (metadata_of k) new) ->
           apply_cont_data R X tenv ac_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (SimplifyPort.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
             down_to_up)
          Q.
