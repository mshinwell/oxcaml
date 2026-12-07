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


(* This file states three groups of contracts about the typing environment,
   over a machine (SimplifyMachineSpec.v), with codes (SimplifyCodesSpec.v)
   and the readings of SimplifyMachineReadingsSpec.v. Their fields are
   unproved claims. README.md explains the terms over a machine, codes,
   held, reading and contract. The file follows no file of the compiler.
   - [gmeet_claims]: two claims about a meet, which the statements about the
     equations on the parameters of a continuation use
     (SimplifyJoinEquationsPremiseSpec.v).
   - [gmeet_kept_claims]: the two other claims about a meet.
   - [gsubkind_claims]: a claim about the unknown type of a subkind.
   Each field says what holds if a call returns from a state with [gok] that
   holds its inputs. The meet claims take input readings at the call. When a
   claim uses a reading of the answer, it uses the reading at the state
   after. [g_meet_ok], [g_meet_kept] and [g_subkind_type_ok] say that
   some reading of the answer has a property. The claim about adding an
   equation is [gequation_claims] (SimplifyEquationClaimsSpec.v), which this
   file exports.

   [gmeet_every_claims] and [gsubkind_every_claims] require those properties
   of every reading of the answer. Section 4 states, and
   SimplifyEnvironmentsMachineProofs.v proves, that these two records imply
   the three groups of contracts. The premise [gmeet_terms_calls]
   (SimplifyTermsCallsSpec.v) requires an individual meet call to preserve
   membership at the normal name mode. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims about a meet                                               *)
(* ======================================================================== *)

(* The premises of every claim about a meet, at the readings of one state:
   the environment and the two types have the readings [tenv], [t1] and
   [t2], and these satisfy [meet_inputs_well_formed] (FlambdaMeetSpec.v). *)
Definition gmeet_asked {Dacc Te Ty Smp BVar : Type}
    (R : greadings Dacc Te Ty Smp BVar) (te : Te) (ty1 ty2 : Ty)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  r_env R te tenv
  /\ r_type R ty1 = Some t1
  /\ r_type R ty2 = Some t2
  /\ meet_inputs_well_formed tenv t1 t2.

Section Environment_claims.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* If the meet returns from a state with [gok] that holds its inputs, and
     the inputs satisfy [gmeet_asked] at that state, [holds] holds of the
     answer at the state after. *)
  Definition gmeet_answers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type ->
         Simplify.decl.Or_bottom.t (El ty_c * El te_c) -> m_state MC ->
         Prop)
      : Prop :=
    forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
        (fun s answer s' =>
           gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           holds tenv t1 t2 answer s').

  (* Where the meet answers a type and an environment, some reading of the
     two at the state after satisfies [holds]. *)
  Definition gok_answers_one (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
         flambda_type -> Prop)
      : Prop :=
    gmeet_answers St te_c ty_c Rs meet
      (fun tenv t1 t2 answer s' =>
         forall (ty : El ty_c) (te' : El te_c),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           exists (tenv' : Typing_env.t) (t : flambda_type),
             r_env (Rs s') te' tenv'
             /\ r_type (Rs s') ty = Some t
             /\ holds tenv t1 t2 tenv' t).

  (* The two claims about a meet that the statements about the equations on
     the parameters of a continuation use. *)
  Record gmeet_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    (* Where the meet answers a type and an environment, one reading
       [tenv'] and [t] of the two at the state after loses no value: for a
       valuation that satisfies [meet_valued] and a value of both types
       under it, some
       valuation agrees with the first on the variables of [tenv]
       ([extended_from]), satisfies [tenv'] strictly, gives the value the
       type [t], and has no immediate under a [Get_tag] relation of [tenv']
       or [t] ([tags_of_blocks], [type_tags_of_blocks]). The evidence is
       that of [meet_answer_reads] and [meet_ok] of [environments]
       (SimplifyTypingEnvContractsSpec.v), and [meet_ok] records none for
       the tags. *)
    g_meet_ok :
      gok_answers_one St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t
               /\ tags_of_blocks valuation' tenv'
               /\ type_tags_of_blocks valuation' t);
    (* Where the meet answers [Bottom], no value has both types under a
       valuation that satisfies [meet_valued]. The evidence is that of
       [meet_bottom] of [environments]. *)
    g_meet_bottom :
      gmeet_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 answer _ =>
           answer = Simplify.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2))
  }.

  (* The two other claims about a meet. Their form at the machine of the
     text, [meet_kept_claims] (SimplifyEnvironmentsPortSpec.v), is a premise
     of [fold_meets_states_statement] (SimplifyFoldMeetsStatesSpec.v). *)
  Record gmeet_kept_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    (* Where the reading of the first type is an alias of a simple that
       [tenv] has at the normal name mode, the type answered is the first
       type given, as a value of the machine. The evidence is
       types/env/meet_env.ml 494 to 526, types/meet_and_join.ml 64 to 69
       and 2509 to 2521, and types/meet_and_n_way_join.ml 60 to 65 and 3148
       to 3160. These lines show it only where the compiler finds a
       canonical simple of the first type at the name mode of types
       (meet_env.ml 452 to 459). *)
    g_meet_alias_left :
      forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
        (t1 t2 : flambda_type),
        gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
          (fun s answer _ =>
             gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
             forall (s_m : simple) (ty : El ty_c) (te' : El te_c),
               get_alias_opt t1 = Some s_m ->
               Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
               = true ->
               answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
               ty = ty1);
    (* Where the meet answers a type and an environment, one reading
       [tenv'] and [t] of the two exists at the state after. If no type of
       [tenv] has an extension with an equation ([no_extensions]), neither
       type met has one, and one of them is an alias of a constant
       ([one_constant]), then [typing_env_kept tenv tenv'] and
       [type_fits tenv' t] hold and [t] has the kind of the first type. The
       evidence is that of [meet_answer_reads] and [meet_kept] of
       [environments]. *)
    g_meet_kept :
      gok_answers_one St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1)
  }.

  (* ====================================================================== *)
  (* 2. Meet claims for every reading                                       *)
  (* ====================================================================== *)

  (* Where the meet answers a type and an environment, every reading of the
     two at the state after satisfies [holds]. *)
  Definition gok_answers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
         flambda_type -> Prop)
      : Prop :=
    gmeet_answers St te_c ty_c Rs meet
      (fun tenv t1 t2 answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s') te' tenv' ->
           r_type (Rs s') ty = Some t ->
           holds tenv t1 t2 tenv' t).

  (* Of the six fields, one asks that readings of an [Ok] answer exist, and
     three constrain every such reading. This record is the premise of the
     first two statements of section 4. *)
  Record gmeet_every_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    ge_meet_answer_reads :
      gmeet_answers St te_c ty_c Rs meet
        (fun _ _ _ answer s' =>
           forall (ty : El ty_c) (te' : El te_c),
             answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
             (exists t : flambda_type, r_type (Rs s') ty = Some t)
             /\ exists tenv' : Typing_env.t, r_env (Rs s') te' tenv');
    ge_meet_ok :
      gok_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t
               /\ tags_of_blocks valuation' tenv'
               /\ type_tags_of_blocks valuation' t);
    ge_meet_bottom :
      gmeet_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 answer _ =>
           answer = Simplify.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2));
    (* Every reading of an [Ok] answer has the same simples at the normal
       name mode as [tenv]. Where a meet replaces the equation of a
       variable of another unit than the current one, the compiler gives
       that variable the name mode of types (types/env/typing_env.ml 794 to
       807). *)
    ge_meet_terms :
      gok_answers St te_c ty_c Rs meet
        (fun tenv _ _ tenv' _ =>
           forall s : simple,
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv' s
             = Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s);
    ge_meet_alias_left :
      forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
        (t1 t2 : flambda_type),
        gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
          (fun s answer _ =>
             gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
             forall (s_m : simple) (ty : El ty_c) (te' : El te_c),
               get_alias_opt t1 = Some s_m ->
               Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
               = true ->
               answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
               ty = ty1);
    ge_meet_kept :
      gok_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1)
  }.

  (* ====================================================================== *)
  (* 3. The claim about the unknown type of a subkind                       *)
  (* ====================================================================== *)

  (* Where [subkind_of] gives the kind [k] and the subkind [sk], if the call
     of the unknown type of the subkind at the width [mw64] returns from a
     state with [gok] that holds its inputs, [holds] holds of [k], [sk], the
     answer and the state after. *)
  Definition gsubkind_type_answers (St : gstates) (am_c mw_c ks_c : code)
      {Ty : Type}
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      (holds : flambda_kind -> param_subkind -> Ty -> m_state MC -> Prop)
      : Prop :=
    forall (alloc_mode : option (El am_c)) (ks : El ks_c) (k : flambda_kind)
      (sk : param_subkind),
      subkind_of ks = Some (k, sk) ->
      gif_returns_ok St (alloc_mode, mw64, ks)
        (unknown_with_subkind alloc_mode mw64 ks)
        (fun _ ty s' => holds k sk ty s').

  (* The claim about the unknown type of a subkind. [subkind_of] does not
     depend on the state: a kind with a subkind holds numbers and tags, and
     no identifier. *)
  Record gsubkind_claims (St : gstates) (am_c mw_c ks_c : code)
      {Dacc Te Ty Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      : Prop := {
    (* One reading of the type answered exists at the state after: it has
       the kind [k], is no alias, satisfies [names_nothing], is well formed,
       and every value of the kind [k] and the subkind [sk] ([value_at]) has
       it. The evidence is that of [subkind_type_reads] and
       [subkind_type_ok] of [environments]. *)
    g_subkind_type_ok :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun k sk ty s' =>
           exists t : flambda_type,
             r_type (Rs s') ty = Some t
             /\ kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
  }.

  (* A reading of the answer exists, and every reading has the properties
     of [g_subkind_type_ok]. As a type has at most one reading at a state,
     this record says the same as [gsubkind_claims]. *)
  Record gsubkind_every_claims (St : gstates) (am_c mw_c ks_c : code)
      {Dacc Te Ty Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      : Prop := {
    ge_subkind_type_reads :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun _ _ ty s' =>
           exists t : flambda_type, r_type (Rs s') ty = Some t);
    ge_subkind_type_ok :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun k sk ty s' =>
           forall t : flambda_type,
             r_type (Rs s') ty = Some t ->
             kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
  }.

End Environment_claims.


(* ======================================================================== *)
(* 4. Implications between the groups of claims                             *)
(* ======================================================================== *)

(* [gmeet_every_claims] gives [gmeet_claims]. *)
Definition gmeet_every_gives_one_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (te_c ty_c : SimplifyCodesSpec.code O O1) (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (SimplifyCodesSpec.El El_o El_o1 te_c)
         (SimplifyCodesSpec.El El_o El_o1 ty_c) Smp BVar)
    (meet :
       SimplifyCodesSpec.El El_o El_o1 te_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (SimplifyCodesSpec.El El_o El_o1 ty_c
             * SimplifyCodesSpec.El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.

(* [gmeet_every_claims] gives [gmeet_kept_claims]. *)
Definition gmeet_every_gives_kept_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (te_c ty_c : SimplifyCodesSpec.code O O1) (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (SimplifyCodesSpec.El El_o El_o1 te_c)
         (SimplifyCodesSpec.El El_o El_o1 ty_c) Smp BVar)
    (meet :
       SimplifyCodesSpec.El El_o El_o1 te_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       m_comp MC
         (Simplify.decl.Or_bottom.t
            (SimplifyCodesSpec.El El_o El_o1 ty_c
             * SimplifyCodesSpec.El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    gmeet_kept_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.

(* [gsubkind_every_claims] gives [gsubkind_claims]. *)
Definition gsubkind_every_gives_one_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (am_c mw_c ks_c : SimplifyCodesSpec.code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       SimplifyCodesSpec.El El_o El_o1 ks_c ->
       option (flambda_kind * param_subkind))
    (mw64 : SimplifyCodesSpec.El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (SimplifyCodesSpec.El El_o El_o1 am_c) ->
       SimplifyCodesSpec.El El_o El_o1 mw_c ->
       SimplifyCodesSpec.El El_o El_o1 ks_c -> m_comp MC Ty),
    gsubkind_every_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of
      mw64 unknown_with_subkind ->
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind.
