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


(* This file declares the contracts of a meet ([T.meet]) and of the unknown
   type of a subkind ([T.unknown_with_subkind]) in the form of the states, at
   the machine of the text. README.md explains the terms contract, reading,
   model, the form of the states, over a machine and the machine of the text.

   The three groups are [meet_claims], [meet_kept_claims] and
   [subkind_claims]; their fields are unproved claims. Each field is asked
   from a state with [ok] that holds the inputs of the call
   ([if_returns_ok]). The four fields on the meet take [meet_asked] at the
   readings of the state of the call. Three fields say that some reading of
   the answer at the state after has their properties, not every reading;
   the readings given by [meet_kept_witness_ok] and [meet_witness_ok] may
   differ.

   [port_meet_claims], [port_meet_kept_claims] and [port_subkind_claims] are
   the groups over a machine of SimplifyEnvironmentsMachineSpec.v at
   [port_machine]. The three statements whose names end in _iff_statement,
   proved in SimplifyEnvironmentsPortProofs.v, say that each is equivalent
   to the group of this file.

   The statements about [add_equations_on_params]
   (SimplifyJoinEquationsStatementsSpec.v) take [meet_claims] and
   [subkind_claims], and [fold_meets_states_statement]
   (SimplifyFoldMeetsStatesSpec.v) takes the three groups. The file follows
   no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Alloc_mode Flambda2_types Flambda_kind
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims of a meet                                                  *)
(* ======================================================================== *)

(* This group holds the two claims of a meet that the proofs of the
   statements about [add_equations_on_params] use. Each takes [meet_asked]
   (SimplifyTypingEnvContractsSpec.v) at the readings of the state of the
   call. *)
Record meet_claims (St : states) (Rs : ocaml_state -> readings) : Prop := {
  (* Where the meet answers a type [ty] and an environment [te'], the type
     has a reading [t] and the environment a reading [tenv'] at the state
     after such that the meet loses no value: for a valuation with
     [meet_valued] (SimplifyTypingEnvContractsSpec.v) and a value [v] of both
     types [t1] and [t2], some valuation agrees with it on the variables that
     [tenv] binds ([extended_from]), satisfies [tenv'] strictly and gives [v]
     the type [t]. In that valuation no name under a [Get_tag] relation of
     [tenv'] or [t] holds an immediate ([tags_of_blocks],
     [type_tags_of_blocks]). *)
  (* Evidence: that of [meet_answer_reads] and [meet_ok] of [environments]
     (SimplifyTypingEnvContractsSpec.v); [meet_ok] records none for the clause
     on the tags. A case is known where the model's [model_meet_expanded_head]
     with the compiler's choices fails [meet_expanded_head_sound]
     ([model_meet_not_sound_in_range_statement],
     rocq/types/join/FlambdaJoinMeetCarriedSpec.v). *)
  (* CR-someday mshinwell: [meet_witness_ok]: the case above is of the meet
     of expanded heads. No statement of this folder shows that [model_meet]
     loses a value on those inputs, or that a call of the compiler matches
     that case. *)
  meet_witness_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer s' =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (ty : T.t) (te' : T.Typing_env.t),
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             exists (tenv' : Typing_env.t) (t : flambda_type),
               env_reads (Rs s') te' tenv'
               /\ type_reads (Rs s') ty t
               /\ forall (statics : static_env) (valuation : env)
                    (v : value),
                    meet_valued statics valuation tenv t1 t2 ->
                    type_satisfied statics valuation v t1 ->
                    type_satisfied statics valuation v t2 ->
                    exists valuation' : env,
                      extended_from tenv valuation valuation'
                      /\ typing_env_satisfied_strictly statics valuation'
                           tenv'
                      /\ type_satisfied statics valuation' v t
                      /\ tags_of_blocks valuation' tenv'
                      /\ type_tags_of_blocks valuation' t);
  (* Where the meet answers [Bottom], no value has both types under a
     valuation with [meet_valued]. Only the inputs need readings. *)
  (* Evidence: that of [meet_bottom] of [environments]. *)
  meet_bottom_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer _ =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           answer = Simplify.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2))
}.

(* This group holds the two claims of a meet that the statements about
   [add_equations_on_params] do not take. [fold_meets_states_statement]
   (SimplifyFoldMeetsStatesSpec.v) takes this group. *)
Record meet_kept_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* Where [t1], the reading of the first type, is an alias of a simple that
     [tenv] has at the normal name mode, a type that the meet answers is the
     first type given: [ty = ty1], an equality of the compiler's values. *)
  (* Evidence: the compiler lines named at [g_meet_alias_left]
     (SimplifyEnvironmentsMachineSpec.v), which show less than the field. One
     call of the meet is at
     middle_end/flambda2/simplify/env/continuation_uses_env.ml line 83. *)
  meet_alias_left_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer _ =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (s_m : simple) (ty : T.t) (te' : T.Typing_env.t),
             get_alias_opt t1 = Some s_m ->
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
             = true ->
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1);
  (* Where the meet answers a type and an environment, the type has a reading
     [t] and the environment a reading [tenv'] at the state after. If no type
     of [tenv], [t1] or [t2] has an extension with an equation, and [t1] or
     [t2] is an alias of a constant ([one_constant]), [tenv'] keeps [tenv]
     ([typing_env_kept]), and [t] fits [tenv'] and has the kind of [t1]. *)
  (* Evidence: that of [meet_answer_reads] and [meet_kept] of
     [environments]. [meet_answer_reads] says that some reading exists, and
     [meet_kept] is of every reading. *)
  meet_kept_witness_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer s' =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (ty : T.t) (te' : T.Typing_env.t),
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             exists (tenv' : Typing_env.t) (t : flambda_type),
               env_reads (Rs s') te' tenv'
               /\ type_reads (Rs s') ty t
               /\ (no_extensions tenv ->
                   equation_names_with_kinds t1 = [] ->
                   equation_names_with_kinds t2 = [] ->
                   one_constant t1 \/ one_constant t2 ->
                   typing_env_kept tenv tenv' /\ type_fits tenv' t
                   /\ kind t = kind t1))
}.

(* These are the groups over a machine [gmeet_claims] and
   [gmeet_kept_claims] at [port_machine] and the declared [T.meet]. *)
Definition port_meet_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gmeet_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet.

Definition port_meet_kept_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gmeet_kept_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet.

(* At [port_machine], each group over a machine is equivalent to its group in
   the form of the states. *)
Definition port_meet_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_meet_claims St Rs <-> meet_claims St Rs.

Definition port_meet_kept_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_meet_kept_claims St Rs <-> meet_kept_claims St Rs.

(* ======================================================================== *)
(* 2. The claims of the unknown type of a subkind                           *)
(* ======================================================================== *)

(* [subkind_of] is the reading of kinds with subkinds that the group
   [environments] takes, and it does not depend on the state. The head of
   [environments] says that it is meant to give nothing for a subkind that the
   model does not have; the field does not ask that. The claim is at the
   64-bit width only. *)
Record subkind_claims (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop := {
  (* The unknown type of a subkind holds of the values of the subkind: the
     type answered has a reading at the state after that has the kind [k], is
     not an alias, names nothing ([names_nothing]), is well formed, and is
     satisfied, under every valuation, by every value of kind [k] that is of
     the subkind [sk] in the model ([value_at]). *)
  (* Evidence: that of [subkind_type_reads] and [subkind_type_ok] of
     [environments]. *)
  subkind_type_witness_ok :
    forall (alloc_mode : option Simplify.decl.Alloc_mode.For_types.t)
      (ks : K.With_subkind.t) (k : flambda_kind) (sk : param_subkind),
      subkind_of ks = Some (k, sk) ->
      if_returns_ok St
        (alloc_mode,
         Simplify.decl.Target_system.Machine_width.mk_Sixty_four, ks)
        (T.unknown_with_subkind alloc_mode
           Simplify.decl.Target_system.Machine_width.mk_Sixty_four ks)
        (fun _ ty s' =>
           exists t : flambda_type,
             type_reads (Rs s') ty t
             /\ kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
}.

(* This is the group over a machine [gsubkind_claims] at [port_machine] and
   the declared [T.unknown_with_subkind]. *)
Definition port_subkind_claims (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop :=
  gsubkind_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Alloc_mode.For_types.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of K.With_subkind.t) (fun s => port_readings (Rs s)) subkind_of
    Simplify.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind.

(* At [port_machine], the group over a machine is equivalent to
   [subkind_claims]. *)
Definition port_subkind_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    port_subkind_claims St Rs subkind_of <-> subkind_claims St Rs subkind_of.
