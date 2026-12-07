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

(* CR mshinwell: [gloop_asks_calls] and [gloop_adds_no_name_calls] ask
   the calls of the loop of [add_equations_on_params] in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)


(* This file defines, over a machine and over codes, the premises that the two
   statements of SimplifyJoinEquationsStatementsSpec.v take on the calls of
   the loop of [add_equations_on_params] (Join_points.v lines 389 to 437,
   which follow simplify/join_points.ml lines 267 to 301). The proofs are in
   SimplifyJoinEquationsStatementsProofs.v, and the instances of these
   definitions at the machine of the text are in
   SimplifyJoinEquationsStatesSpec.v. README.md explains the terms model, nest
   of premises on calls, anchored, and over a machine.

   Both statements take the nest [gloop_asks_calls], and the second also
   takes [gloop_adds_no_name_calls]; they are premises, not contracts. Each
   call is asked by [glater_ok] (SimplifyCodesSpec.v) from the states with
   [gok] that come after the state where the call before returned and that
   hold its inputs. The first call is asked from the states that come after
   [s0], the state at which the function is called. Where the subkind of a
   parameter says something, the first nest asks that the width answered be
   [mw64]. It asks what each meet and each equation keeps and, under the
   guards of SimplifyTermsCallsSpec.v, that it keep the same members at the
   normal name mode. The second nest asks that each meet and each equation
   add no name. These premises speak of every reading of the environment
   given, at the state of the call, and of every reading of the answer, at
   the state after. The inputs of the calls have types [El] of codes that the
   nests take, or options or pairs of those. This file follows no file of the
   compiler. README.md says which join and which meet are meant. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import SimplifyJoinUseEnvSpec.
From SimplifyAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyTermsCallsSpec.
Import ListNotations.

Section Loop_nests.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables Dacc Smp BVar : Type.
  Variable Rs :
    m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar.
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable has_useful_subkind_info : El ks_c -> m_comp MC bool.
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable machine_width : El te_c -> m_comp MC (El mw_c).
  Variable mw64 : El mw_c.
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable meet :
    El te_c -> El ty_c -> El ty_c ->
    m_comp MC (Simplify.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. What a meet and an equation keep                                    *)
  (* ====================================================================== *)

  (* Where the meet answers [Ok], for readings of the environment and of [ty1]
     at the state of the call and of the answer at the state after,
     [typing_env_kept] holds, and the type answered fits the environment
     answered and has the kind of [ty1]. *)
  Definition gmeet_keeps_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t)
           (t1 t : flambda_type),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           r_type (Rs s) ty1 = Some t1 ->
           r_type (Rs s') ty = Some t ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ FlambdaTypeGrammar.kind t = FlambdaTypeGrammar.kind t1).

  (* [gequation_keeps_calls] (SimplifyEquationClaimsSpec.v) asks
     [typing_env_kept] of an equation. SimplifyTermsCallsSpec.v defines
     [gmeet_terms_calls] and [gequation_terms_calls]. *)

  (* ====================================================================== *)
  (* 2. The nest of the first statement                                     *)
  (* ====================================================================== *)

  (* The nest of the first statement. Where the subkind of a parameter says
     something, the equation is at the type that the meet answers or at the
     bottom type; elsewhere it is at the type of the argument. The rest of the
     loop is asked from the environment that the equation answers. At the
     calls of the loop in a run of the compiler, that each meet and each
     equation keeps the simples at the normal name mode is assumed, not
     proved. *)
  Fixpoint gloop_asks_calls (te : El te_c) (params : list (El bp_c))
      (tys : list (El ty_c)) (s0 : m_state MC) {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_keeps_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
            add_equation te1 nm ty1 sa
          /\ gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
               add_equation te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_asks_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 (* CR-someday mshinwell: Where the subkind of a
                                    parameter says something, this conjunct
                                    leaves out runs in which the width answered
                                    is not [mw64]. *)
                                 width = mw64
                                 /\ glater_ok St s5
                                      (@None (El am_c), width, ks)
                                      (unknown_with_subkind None width ks)
                                      (fun _ ty_kind s6 =>
                                         gmeet_keeps_calls te ty_kind ty s6
                                         /\ gmeet_terms_calls O El_o O1
                                              El_o1 MC St te_c ty_c Rs meet
                                              te ty_kind ty s6
                                         /\ glater_ok St s6 (te, ty_kind, ty)
                                              (meet te ty_kind ty)
                                              (fun _ answer s7 =>
                                                 match answer with
                                                 | Simplify.decl.Or_bottom
                                                   .Bottom =>
                                                   glater_ok St s7 raw_kind
                                                     (bottom raw_kind)
                                                     (fun _ ty_bottom s8 =>
                                                        step te nm ty_bottom
                                                          s8)
                                                 | Simplify.decl.Or_bottom
                                                   .Ok (meet_ty, te1) =>
                                                   step te1 nm meet_ty s7
                                                 end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

  (* ====================================================================== *)
  (* 3. The nest of the second statement: no name is added                  *)
  (* ====================================================================== *)

  (* The premise that a meet adds no name ([no_new_name]), asked from the
     states that come after [s0] and hold its three inputs, of every reading
     before the call and every reading after. *)
  (* CR-someday mshinwell: This premise leaves out runs with a meet that adds
     a name, as a meet of several cases can do under the n-way join
     (SimplifyTypingEnvContractsSpec.v, item 2 (d) of its head comment). *)
  Definition gmeet_adds_no_name_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t),
           answer = Simplify.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* The same premise for an equation. *)
  (* CR-someday mshinwell: This premise leaves out an equation whose type is
     the first to name a symbol of another compilation unit, at a reading of
     the environment answered that has the symbol and a reading of the
     environment given that does not. *)
  Definition gequation_adds_no_name_calls (te : El te_c) (nm : El nm_c)
      (ty : El ty_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
      (fun s te' s' =>
         forall tenv tenv' : Typing_env.t,
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* The nest of the second statement: the calls of [gloop_asks_calls], in the
     same order and at the same anchors, where each meet and each equation is
     asked to add no name. It does not test the width answered. *)
  Fixpoint gloop_adds_no_name_calls (te : El te_c)
      (params : list (El bp_c)) (tys : list (El ty_c)) (s0 : m_state MC)
      {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_adds_no_name_calls te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_adds_no_name_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 glater_ok St s5
                                   (@None (El am_c), width, ks)
                                   (unknown_with_subkind None width ks)
                                   (fun _ ty_kind s6 =>
                                      gmeet_adds_no_name_calls te ty_kind ty
                                        s6
                                      /\ glater_ok St s6 (te, ty_kind, ty)
                                           (meet te ty_kind ty)
                                           (fun _ answer s7 =>
                                              match answer with
                                              | Simplify.decl.Or_bottom
                                                .Bottom =>
                                                glater_ok St s7 raw_kind
                                                  (bottom raw_kind)
                                                  (fun _ ty_bottom s8 =>
                                                     step te nm ty_bottom s8)
                                              | Simplify.decl.Or_bottom
                                                .Ok (meet_ty, te1) =>
                                                step te1 nm meet_ty s7
                                              end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

End Loop_nests.
