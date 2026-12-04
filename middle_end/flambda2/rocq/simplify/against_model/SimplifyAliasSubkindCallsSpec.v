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


(* The fields [g_meet_alias_left] of [gmeet_kept_claims] and
   [g_subkind_type_ok] of [gsubkind_claims]
   (SimplifyEnvironmentsMachineSpec.v) constrain what a meet and
   [unknown_with_subkind] return. Each is a claim about every call; this
   file states each as a premise on one call, which a theorem may assume
   of the calls that it makes only. README.md explains the terms reading,
   contract and Rocq text of Simplify.

   The definitions are over a machine [MC] of SimplifyMachineSpec.v, whose
   values have types given by codes through [El], and over a record of
   states [St] of SimplifyCodesSpec.v. A premise on one call has the form
   [glater_ok]: for every fuel and every state [s] that holds the inputs,
   with [gok St s] and [gstays St s0 s], if the call from [s] returns, its
   answer has the property. In a nest of calls, [s0] is the state at which
   the call before returned.

   Two statements say that each group gives its premise, for every call
   and every [s0]. Two converses assume that [gstays St] is reflexive and
   that the premise holds for every call and every [s0]; they conclude
   the field [g_meet_alias_left] and the group [gsubkind_claims], whose
   one field is [g_subkind_type_ok]. The proofs are in
   SimplifyAliasSubkindCallsProofs.v and the forms at the machine of the
   Rocq text of Simplify in SimplifyAliasSubkindCallsPortSpec.v. The form
   of the file follows SimplifyMeetClaimsCallsSpec.v, and no function of
   the compiler is transcribed here. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The meet of an alias, at one call                                     *)
(* ======================================================================== *)

(* The body of the field [g_meet_alias_left], at one return of the meet
   from [s]. Let [tenv], [t1] and [t2] be readings at [s] of the inputs,
   with [meet_inputs_well_formed] ([gmeet_asked]). If [t1] is an alias of a
   simple of which [Typing_env.mem_simple] holds at the normal name mode,
   and the answer is [Ok] of [ty] and an environment, then [ty] is [ty1]. *)
Definition gmeet_alias_left_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s : m_state MC)
    (answer :
       Simplify.decl.Or_bottom.t
         (El El_o El_o1 ty_c * El El_o El_o1 te_c))
    (s' : m_state MC) : Prop :=
  forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
    forall (s_m : simple) (ty : El El_o El_o1 ty_c)
      (te' : El El_o El_o1 te_c),
      get_alias_opt t1 = Some s_m ->
      Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
        s_m
      = true ->
      answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
      ty = ty1.

(* The premise on one call [meet te ty1 ty2] is [gmeet_alias_left_guarded]
   in the form [glater_ok] from [s0]. It is a premise of statements, not a
   field of a group. *)
Definition gmeet_alias_left_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_alias_left_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. The unknown type of a subkind, at one call                            *)
(* ======================================================================== *)

(* The body of the field [g_subkind_type_ok], at one return at [s'], with
   [gsubkind_type_answers] written out. If [subkind_of] gives [ks] the kind
   [k] and the subkind [sk], the type answered has a well-formed reading at
   [s'] of kind [k] that is no alias, names nothing, and holds of every
   value of kind [k] that is of the subkind [sk] ([value_at]). *)
Definition gsubkind_type_witness_guarded {O : Type} {El_o : O -> Type}
    {O1 : Type} {El_o1 : O1 -> Type -> Type} {MC : machine}
    (ks_c : code O O1) {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (ks : El El_o El_o1 ks_c) (s : m_state MC) (ty : Ty) (s' : m_state MC)
    : Prop :=
  forall (k : flambda_kind) (sk : param_subkind),
    subkind_of ks = Some (k, sk) ->
    exists t : flambda_type,
      r_type (Rs s') ty = Some t
      /\ FlambdaTypeGrammar.kind t = k
      /\ get_alias_opt t = None
      /\ names_nothing t
      /\ type_well_formed t = true
      /\ forall (statics : static_env) (valuation : env) (v : value),
           kind_of_value v = k ->
           value_at statics sk v = true ->
           type_satisfied statics valuation v t.

(* The premise on one call [unknown_with_subkind alloc_mode mw64 ks] is
   [gsubkind_type_witness_guarded] in the form [glater_ok] from [s0]. It is
   a premise of statements, not a field of a group. *)
Definition gsubkind_type_witness_calls (O : Type) (El_o : O -> Type)
    (O1 : Type) (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty)
    (alloc_mode : option (El El_o El_o1 am_c)) (ks : El El_o El_o1 ks_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (alloc_mode, mw64, ks)
    (unknown_with_subkind alloc_mode mw64 ks)
    (gsubkind_type_witness_guarded ks_c Rs subkind_of ks).

(* ======================================================================== *)
(* 3. What is proved of the premises                                        *)
(* ======================================================================== *)

(* The group [gmeet_kept_claims] gives [gmeet_alias_left_calls] for every
   call and every [s0]. *)
Definition gmeet_kept_claims_give_alias_left_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    gmeet_kept_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_alias_left_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
        ty2 s0.

(* The converse, assuming that [gstays St] is reflexive:
   [gmeet_alias_left_calls] for every call and every [s0] gives the field
   [g_meet_alias_left]. *)
Definition gmeet_alias_left_calls_give_field_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    (forall s : m_state MC, gstays St s s) ->
    (forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
       (s0 : m_state MC),
       gmeet_alias_left_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
         ty2 s0) ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (tenv : Typing_env.t) (t1 t2 : flambda_type),
      gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
        (fun s answer _ =>
           gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (s_m : simple) (ty : El El_o El_o1 ty_c)
             (te' : El El_o El_o1 te_c),
             get_alias_opt t1 = Some s_m ->
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
             = true ->
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1).

(* The group [gsubkind_claims] gives [gsubkind_type_witness_calls] for
   every call and every [s0]. *)
Definition gsubkind_claims_give_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty),
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind ->
    forall (alloc_mode : option (El El_o El_o1 am_c))
      (ks : El El_o El_o1 ks_c) (s0 : m_state MC),
      gsubkind_type_witness_calls O El_o O1 El_o1 MC St am_c mw_c ks_c Rs
        subkind_of mw64 unknown_with_subkind alloc_mode ks s0.

(* The converse, assuming that [gstays St] is reflexive:
   [gsubkind_type_witness_calls] for every call and every [s0] gives the
   group [gsubkind_claims]. *)
Definition gsubkind_calls_give_claims_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty),
    (forall s : m_state MC, gstays St s s) ->
    (forall (alloc_mode : option (El El_o El_o1 am_c))
       (ks : El El_o El_o1 ks_c) (s0 : m_state MC),
       gsubkind_type_witness_calls O El_o O1 El_o1 MC St am_c mw_c ks_c Rs
         subkind_of mw64 unknown_with_subkind alloc_mode ks s0) ->
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind.
