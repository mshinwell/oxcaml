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


(* Premises on one call of [T.Typing_env.add_equation] or of [T.meet]: every
   reading of the environment given has the same simples at the normal name
   mode as every reading of the environment answered at the state after
   ([same_terms]). Only readings of the inputs that meet the call's premises
   count: [typing_env_fits] and [type_fits] for an equation, [gmeet_asked]
   and a reading of the type answered for a meet. They are anchored premises
   over a machine ([glater_ok]), with the binders of [gequation_keeps_calls]
   (SimplifyEquationClaimsSpec.v) and [gmeet_keeps_calls]
   (SimplifyJoinEquationsMachineSpec.v). README.md explains the terms
   reading, over a machine, anchored and [ok].

   [gequation_sound_claims] is a group of one unproved claim, [g_equation_ok]
   without its part on these simples. SimplifyTermsCallsProofs.v proves:
   - [gequation_claims_give_sound_statement]: [gequation_claims] gives
     [gequation_sound_claims].
   - [gequation_sound_at_call_statement]: with the premise on a call, it
     gives the three parts of [g_equation_ok] after an anchor.
   - [gequation_terms_all_give_calls_statement] and
     [gmeet_all_give_terms_calls_statement]: the property for each reading,
     at every state with [ok], gives the premise at every anchor.
   - [gequation_claims_give_terms_calls_statement] and
     [gmeet_one_terms_gives_calls_statement]: the property for one reading
     gives the premise if any two readings of an environment at one state
     have the same simples ([greadings_same_terms]) and, for an equation,
     the name has a reading at every state after the anchor. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec.

(* ======================================================================== *)
(* 1. Two parts of the claim of an equation                                 *)
(* ======================================================================== *)

(* [tenv'] has the same simples as [tenv] at the normal name mode: the
   third part of [g_equation_ok]. It has the body of [terms_same]
   (SimplifyJoinEquationsProofs.v). *)
Definition same_terms (tenv tenv' : Typing_env.t) : Prop :=
  forall x : simple,
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' x
    = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
        x.

(* The second part of [g_equation_ok]: [tenv'] loses no valuation of [tenv]
   in which [n] has a value of type [t]. Under valid statics and the tag
   conditions [tags_of_blocks] and [type_tags_of_blocks], such a valuation
   that satisfies [tenv] strictly gives one that agrees with it on the
   variables that [tenv] binds ([extended_from]), satisfies [tenv']
   strictly and meets [tags_of_blocks] for [tenv']. *)
Definition equation_loses_none (tenv : Typing_env.t) (n : name)
    (t : flambda_type) (tenv' : Typing_env.t) : Prop :=
  forall (statics : static_env) (valuation : env) (w : value),
    statics_valid statics ->
    typing_env_satisfied_strictly statics valuation tenv ->
    tags_of_blocks valuation tenv ->
    type_tags_of_blocks valuation t ->
    value_of_name valuation n = Some w ->
    type_satisfied statics valuation w t ->
    exists valuation' : env,
      extended_from tenv valuation valuation'
      /\ typing_env_satisfied_strictly statics valuation' tenv'
      /\ tags_of_blocks valuation' tenv'.

(* ======================================================================== *)
(* 2. The premise on one call                                               *)
(* ======================================================================== *)

(* This is the condition on one return of an equation, from the state [s] to
   [s']: if the
   environment given and the type have readings [tenv] and [t] at [s], with
   [typing_env_fits] of [tenv] and [type_fits] of [t] in it, each reading at
   [s'] of the environment answered has the simples of [tenv]. Nothing is
   asked of the name. *)
Definition gequation_terms_kept {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty : El El_o El_o1 ty_c) (s : m_state MC)
    (te' : El El_o El_o1 te_c) (s' : m_state MC) : Prop :=
  forall (tenv tenv' : Typing_env.t) (t : flambda_type),
    r_env (Rs s) te tenv ->
    r_type (Rs s) ty = Some t ->
    typing_env_fits tenv ->
    type_fits tenv t ->
    r_env (Rs s') te' tenv' ->
    same_terms tenv tenv'.

(* This is the premise that this call of an equation keeps the simples at
   the normal name mode, asked from the states with [ok] that come after [s0]
   and hold the inputs. It is a premise of a statement, not a claim of a
   group; its arguments are those of [gequation_keeps_calls]. The statements
   here derive this premise for a call of the compiler only under further
   assumptions. *)
Definition gequation_terms_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c))
    (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
    (ty : El El_o El_o1 ty_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
    (gequation_terms_kept te_c ty_c Rs te ty).

(* This is the condition on one return of a meet from [s] to [s'] in
   [ge_meet_terms] (SimplifyEnvironmentsMachineSpec.v): if the inputs have
   readings [tenv], [t1] and [t2] at [s] that satisfy [gmeet_asked], and the
   meet answers a type and an environment, each reading at [s'] of that
   environment, where the type also has a reading, has the simples of
   [tenv]. *)
Definition gmeet_terms_kept {O : Type} {El_o : O -> Type} {O1 : Type}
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
    forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c)
      (tenv' : Typing_env.t) (t : flambda_type),
      answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
      r_env (Rs s') te' tenv' ->
      r_type (Rs s') ty = Some t ->
      same_terms tenv tenv'.

(* This is the premise that this meet keeps the simples at the normal name
   mode, asked from the states with [ok] that come after [s0] and hold the
   inputs. It is a premise of a statement, not a claim of a group; its
   arguments are those of [gmeet_keeps_calls]. The statements here derive
   this premise for a call of the compiler only under further assumptions. *)
Definition gmeet_terms_calls (O : Type) (El_o : O -> Type) (O1 : Type)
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
    (gmeet_terms_kept te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 3. The claim of an equation without the simples                          *)
(* ======================================================================== *)

(* This group holds the claim of an equation without its part on the
   simples. *)
Record gequation_sound_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    {Dacc Smp BVar D : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c))
    : Prop := {
  (* Where the call returns from a state with [ok] that holds the inputs,
     and the inputs satisfy [gequation_asked] there for [tenv], [n] and
     [t], some reading of the environment answered at the state after
     satisfies [equation_loses_none]. The part on the simples is asked at a
     call instead, by [gequation_terms_calls]. *)
  g_equation_sound :
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (tenv : Typing_env.t) (n : name)
      (t : flambda_type),
      gif_returns_ok St (te, nm, ty) (add_equation te nm ty)
        (fun s te' s' =>
           gequation_asked Rs tn nr s te nm ty tenv n t ->
           exists tenv' : Typing_env.t,
             r_env (Rs s') te' tenv' /\ equation_loses_none tenv n t tenv')
}.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* [gequation_claims] gives [gequation_sound_claims]. *)
Definition gequation_claims_give_sound_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation.

(* With [gequation_terms_calls] at an anchor [s0], [gequation_sound_claims]
   gives what [g_equation_ok] says of the calls after [s0]: on inputs that
   satisfy [gequation_asked], one reading of the environment answered
   satisfies both [equation_loses_none] and [same_terms]. *)
Definition gequation_sound_at_call_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_sound_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (tenv : Typing_env.t) (n : name)
      (t : flambda_type) (s0 : m_state MC),
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0 ->
      glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
        (fun s te' s' =>
           gequation_asked Rs tn nr s te nm ty tenv n t ->
           exists tenv' : Typing_env.t,
             r_env (Rs s') te' tenv'
             /\ equation_loses_none tenv n t tenv'
             /\ same_terms tenv tenv').

(* If every return of the equation from a state with [ok] that holds the
   inputs satisfies [gequation_terms_kept], then [gequation_terms_calls]
   holds at every anchor. *)
Definition gequation_terms_all_give_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    (forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
       (ty : El El_o El_o1 ty_c),
       gif_returns_ok St (te, nm, ty) (add_equation te nm ty)
         (gequation_terms_kept te_c ty_c Rs te ty)) ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (s0 : m_state MC),
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0.

(* The same for a meet: [gmeet_every_claims], by its field
   [ge_meet_terms], gives [gmeet_terms_calls] at every anchor. *)
Definition gmeet_all_give_terms_calls_statement : Prop :=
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
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_terms_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.

(* Two readings of one environment at one state have the same simples at
   the normal name mode. It holds of a reading of environments that is a
   function. *)
Definition greadings_same_terms {MC : machine} {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar) : Prop :=
  forall (s : m_state MC) (te : Te) (tenv1 tenv2 : Typing_env.t),
    r_env (Rs s) te tenv1 -> r_env (Rs s) te tenv2 ->
    same_terms tenv1 tenv2.

(* [gequation_claims] gives [gequation_terms_calls] at an anchor [s0],
   under [greadings_same_terms] and if the name has a reading at every
   state that comes after [s0]. *)
Definition gequation_claims_give_terms_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c nm_c ty_c : code O O1)
    (Dacc Smp BVar D : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (tn : gtable_view MC (El El_o El_o1 nm_c) D) (nr : D -> name -> Prop)
    (add_equation :
       El El_o El_o1 te_c -> El El_o El_o1 nm_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tn nr
      add_equation ->
    greadings_same_terms Rs ->
    forall (te : El El_o El_o1 te_c) (nm : El El_o El_o1 nm_c)
      (ty : El El_o El_o1 ty_c) (s0 : m_state MC),
      (* CR-someday mshinwell: This premise leaves out an anchor after which
         the name has no reading at some state. *)
      (forall s : m_state MC,
         gstays St s0 s -> exists n : name, greads_at tn nr s nm n) ->
      gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
        add_equation te nm ty s0.

(* Where a meet returns from a state with [ok] that holds the inputs, on
   inputs that satisfy [gmeet_asked], and answers a type and an environment,
   one reading of the environment answered at the state after, with a
   reading of the type answered, has the simples of the environment given.
   It is [gok_answers_one]
   (SimplifyEnvironmentsMachineSpec.v) written out at [same_terms], and it
   says of one reading what the field [meet_terms] of [environments] says of
   each reading. A statement that takes it states it as a premise. *)
Definition gmeet_one_terms (O : Type) (El_o : O -> Type) (O1 : Type)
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
    : Prop :=
  forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
         forall (ty : El El_o El_o1 ty_c) (te' : El El_o El_o1 te_c),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           exists (tenv' : Typing_env.t) (t : flambda_type),
             r_env (Rs s') te' tenv'
             /\ r_type (Rs s') ty = Some t
             /\ same_terms tenv tenv').

(* [gmeet_one_terms] gives [gmeet_terms_calls] at every anchor, under
   [greadings_same_terms]. *)
Definition gmeet_one_terms_gives_calls_statement : Prop :=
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
    gmeet_one_terms O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    greadings_same_terms Rs ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_terms_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1 ty2
        s0.
