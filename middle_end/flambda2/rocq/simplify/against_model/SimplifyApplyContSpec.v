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


(* The theorem here, proved in SimplifyApplyContProofs.v, is about the way
   down of an [Apply_cont], [simplify_apply_cont] (Simplify_apply_cont_expr.v).
   README.md explains the terms reading, contract, accumulator, [if_returns],
   [good] and [exits_shown]. This file follows no file of the compiler.

   Let [tenv] be a reading of the accumulator [dacc] ([accumulator_reads]),
   [ac_m] a reading of the [Apply_cont] [ac], and [old k] a reading of the
   uses that [dacc] records for each continuation [k] ([uses_read]). Let
   [metadata_of k] be the handler metadata chosen for [k]; for the
   continuation of [ac], its parameters have the kinds and subkinds of the
   arity that [dacc] records ([arity_recorded_as]). Suppose that [Q] holds
   of what [down_to_up] returns, if it returns, for every accumulator in
   which the uses of each [k] have a reading [new ++ old k], where the
   exits covered by [exits_shown] for [ac_m] and [cont_of X k] are among
   [new], and for every simplified expression that describes [ac_m] under
   [tenv] ([apply_cont_data]). Then [Q] holds of what
   [simplify_apply_cont] returns, if it returns.

   The theorem assumes eight groups of contracts. It also assumes that
   [tenv] satisfies [typing_env_fits] and knows each argument of [ac_m] at
   the normal name mode, that the arguments have the kinds of the
   parameters ([args_of_kinds]), that the accumulator gives the 64-bit
   width ([use_width_is_64]), and that the meets of [add_continuation_use]
   keep the environment ([fold_meets_keep]). Last, it assumes
   [good_meet_valued] and [good_kept_by_meets] of [good]. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaSubkindSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaBindingTime FlambdaTypingEnvRefinementSpec
  FlambdaTypingEnvKindedSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_apply_cont_expr.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Continuation Flambda2_types Flambda_kind Or_bottom Simple Simplified_expr
  Simplify_common Target_system.
From SimplifyAgainstModel Require FlambdaModelExitsSpec.
From SimplifyAgainstModel Require Export SimplifyExprContractsSpec
  SimplifySimpleSpec SimplifyTypingEnvContractsSpec.
Import ListNotations.

(* A type of the compiler has a reading that is an alias of the simple
   [s_m]. *)
Definition alias_read (R : readings) (ty : Simplify.decl.Flambda2_types.t)
    (s_m : FlambdaIdentifiers.simple) : Prop :=
  exists ty_m : FlambdaTypeGrammar.flambda_type,
    type_reads R ty ty_m /\ FlambdaTypeGrammar.get_alias_opt ty_m = Some s_m.

(* Each argument in [args] has the kind at its place in [kinds]: where the
   model's environment answers a type and a canonical element for it at the
   normal name mode, as [simplify_simple] asks, both are of that kind and
   the element is known at that mode. The compiler's meet stops on types
   of different kinds ("Kind mismatch upon meet"). *)
Definition args_of_kinds (tenv : FlambdaTypingEnv.Typing_env.t)
    (args : list FlambdaIdentifiers.simple)
    (kinds : list FlambdaKind.flambda_kind) : Prop :=
  Forall2
    (fun (arg_m : FlambdaIdentifiers.simple) (kind_m : FlambdaKind.flambda_kind)
     =>
       forall (ty : FlambdaTypeGrammar.flambda_type) (c : FlambdaIdentifiers.simple),
         FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
           (Some FlambdaBindingTime.Name_mode.normal) arg_m
         = Some (Some (ty, c)) ->
         FlambdaTypeGrammar.kind ty = kind_m
         /\ FlambdaTypingEnv.Typing_env.mem_simple
              (Some FlambdaBindingTime.Name_mode.normal) tenv c
            = true
         /\ FlambdaTypingEnvKindedSpec.simple_of_kind tenv c kind_m)
    args kinds.

(* If the accumulator's typing environment returns its machine width, the
   width is 64 bits. [add_continuation_use] (env/Continuation_uses_env.v)
   makes the second type of each meet with [T.unknown_with_subkind] at that
   width, and the contracts of [T.unknown_with_subkind] cover 64 bits only. *)
Definition use_width_is_64 (X : expr_readings) (dacc : DA.t) : Prop :=
  if_returns
    (Simplify.decl.Flambda2_types.Typing_env.machine_width
       (denv_typing_env X
          (Simplify.env.Downwards_acc.denv (da_text X dacc))))
    (fun w =>
       w = Simplify.decl.Target_system.Machine_width.mk_Sixty_four).

(* [good] implies two of the conditions of [meet_valued]
   (SimplifyTypingEnvContractsSpec.v): the static environment is valid, and
   [tags_of_blocks] holds of the valuation and the environment. *)
Definition good_meet_valued
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop) : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (statics : FlambdaValueSpec.static_env)
    (valuation : FlambdaSemanticsStateSpec.env),
    good tenv statics valuation ->
    FlambdaClosuresSpec.statics_valid statics
    (* CR-someday mshinwell: [tags_of_blocks] leaves out the starts in which a
       name under a [Get_tag] relation of the environment holds an immediate. *)
    /\ tags_of_blocks valuation tenv.

(* [good] is kept from [tenv] to [tenv'] if [typing_env_kept] holds, the
   membership at the normal name mode is unchanged, and [valuation'] agrees
   with [valuation] on what [tenv] knows, satisfies [tenv'] strictly and
   satisfies [tags_of_blocks] there. *)
Definition good_kept_by_meets
    (good : FlambdaTypingEnv.Typing_env.t -> FlambdaValueSpec.static_env ->
            FlambdaSemanticsStateSpec.env -> Prop) : Prop :=
  forall (tenv tenv' : FlambdaTypingEnv.Typing_env.t)
    (statics : FlambdaValueSpec.static_env)
    (valuation valuation' : FlambdaSemanticsStateSpec.env),
    FlambdaMeetKeepsSpec.typing_env_kept tenv tenv' ->
    (forall s : FlambdaIdentifiers.simple,
       FlambdaTypingEnv.Typing_env.mem_simple
         (Some FlambdaBindingTime.Name_mode.normal) tenv' s
       = FlambdaTypingEnv.Typing_env.mem_simple
           (Some FlambdaBindingTime.Name_mode.normal) tenv s) ->
    FlambdaMeetSpec.extended_from tenv valuation valuation' ->
    FlambdaTypingEnvSpec.typing_env_satisfied_strictly statics valuation'
      tenv' ->
    tags_of_blocks valuation' tenv' ->
    good tenv statics valuation -> good tenv' statics valuation'.

(* Simplify meets the type of each argument with the unknown type of the
   subkind of its parameter, in the environment that the meet before
   answers if it is [Ok], or in the same one after [Bottom]. This asks
   [meet_keeps] of each of these meets. *)
Fixpoint subkind_meets_keep (R : readings)
    (te : Simplify.decl.Flambda2_types.Typing_env.t)
    (tys : list Simplify.decl.Flambda2_types.t)
    (kss : list Simplify.decl.Flambda_kind.With_subkind.t) : Prop :=
  match tys, kss with
  | ty :: tys', ks :: kss' =>
    if_returns
      (Simplify.decl.Flambda2_types.unknown_with_subkind None
         Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (fun kind_ty =>
         meet_keeps R te ty kind_ty
         /\ if_returns (Simplify.decl.Flambda2_types.meet te ty kind_ty)
              (fun r =>
                 match r with
                 | Simplify.decl.Or_bottom.Bottom =>
                   subkind_meets_keep R te tys' kss'
                 | Simplify.decl.Or_bottom.Ok (_, te') =>
                   subkind_meets_keep R te' tys' kss'
                 end))
  | _, _ => True
  end.

(* This is [subkind_meets_keep] for the way down, from the typing
   environment of the accumulator, at the types that [simplify_simples]
   gives the arguments of [ac] and the subkinds of the arity recorded for
   its continuation. *)
Definition fold_meets_keep (R : readings) (X : expr_readings) (dacc : DA.t)
    (ac : Simplify.decl.Apply_cont_expr.t) : Prop :=
  forall arity : Simplify.decl.Flambda_arity.t_Unarized,
    cmap_find X _
      (Simplify.env.Continuation_uses_env.continuation_arities
         (cue_of X dacc)) (fst (fst (ac_parts X ac)))
    = Some arity ->
    if_returns
      (Simplify.decl.Simplify_simple.simplify_simples dacc
         (snd (fst (ac_parts X ac))))
      (fun r =>
         if_returns
           (Simplify.decl.Flambda_arity.unarized_components arity)
           (fun kss =>
              subkind_meets_keep R
                (denv_typing_env X
                   (Simplify.env.Downwards_acc.denv (da_text X dacc)))
                (Simplify.decl.Simplify_simple.simple_tys r) kss)).

(* The simplified expression [se] is an [Apply_cont] whose parts describe
   [ac_m] under [tenv] ([apply_cont_described],
   SimplifyExprReadingsSpec.v). *)
Definition apply_cont_data (R : readings) (X : expr_readings)
    (tenv : FlambdaTypingEnv.Typing_env.t) (ac_m : FlambdaApplyContExpr.apply_cont)
    (se : Simplify.decl.Simplified_expr.t) : Prop :=
  exists (ac : Simplify.decl.Apply_cont_expr.t)
    (args : list Simplify.decl.Simple.t)
    (id : Simplify.decl.Apply_cont_rewrite_id.t),
    is_simplified_apply_cont X se ac args id
    /\ apply_cont_described R X tenv ac_m ac args.

(* [metadata_of k] is the handler metadata chosen for [k]. *)
Definition simplify_apply_cont_down_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    forall name_of : Simplify.decl.Name.t -> option FlambdaTypeGrammar.name,
    texts X -> cmaps X -> apply_conts X -> simplified X -> accumulator R ->
    simples R -> library -> environments R name_of (subkind_of X) ->
    forall (good : FlambdaTypingEnv.Typing_env.t ->
                   FlambdaValueSpec.static_env -> FlambdaSemanticsStateSpec.env ->
                   Prop),
      good_meet_valued good -> good_kept_by_meets good ->
      forall (Q : Simplify.decl.Simplified_expr.t * DA.t -> Prop)
        (dacc : DA.t) (ac : Simplify.decl.Apply_cont_expr.t)
        (ac_m : FlambdaApplyContExpr.apply_cont)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (old : Simplify.decl.Continuation.t ->
               list (FlambdaTypingEnv.Typing_env.t
                     * list FlambdaIdentifiers.simple))
        (metadata_of :
           Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
        (down_to_up :
           Simplify.decl.Simplify_common.down_to_up
             Simplify.decl.Simplified_expr.t),
        accumulator_reads R dacc tenv ->
        (* CR-someday mshinwell: This premise leaves out 32-bit builds. *)
        use_width_is_64 X dacc ->
        FlambdaMeetSpec.typing_env_fits tenv ->
        apply_cont_reads R X ac ac_m ->
        Forall
          (fun arg_m =>
             FlambdaTypingEnv.Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
             = true)
          (FlambdaApplyContExpr.ac_args ac_m) ->
        (forall k, uses_read R X dacc k (old k)) ->
        (* CR-someday mshinwell: Under the intended [subkind_of]
           (SimplifyExprReadingsSpec.v), this premise leaves out a
           continuation with a parameter of a subkind that the model does not
           have (an array, a block of floats, a variant with a constructor
           whose fields are not all values): its arity has no reading. *)
        arity_recorded_as X dacc (fst (fst (ac_parts X ac)))
          (metadata_of (fst (fst (ac_parts X ac)))) ->
        args_of_kinds tenv (FlambdaApplyContExpr.ac_args ac_m)
          (FlambdaTermLanguage.hm_params_kinds
             (metadata_of (fst (fst (ac_parts X ac))))) ->
        (* CR-someday mshinwell: This premise leaves out runs in which a meet
           of the fold does not keep the environment. No contract gives it:
           [meet_kept] is of a meet with the type of one constant in an
           environment without extensions. *)
        fold_meets_keep R X dacc ac ->
        (forall (dacc' : DA.t) (se : Simplify.decl.Simplified_expr.t),
           (forall k : Simplify.decl.Continuation.t,
              exists new,
                uses_read R X dacc' k (new ++ old k)
                /\ FlambdaModelExitsSpec.exits_shown good tenv
                     (FlambdaTermLanguage.Apply_cont ac_m) (cont_of X k)
                     (metadata_of k) new) ->
           apply_cont_data R X tenv ac_m se ->
           if_returns (down_to_up dacc' se) Q) ->
        if_returns
          (Simplify.Simplify_apply_cont_expr.simplify_apply_cont dacc ac
             down_to_up)
          Q.
