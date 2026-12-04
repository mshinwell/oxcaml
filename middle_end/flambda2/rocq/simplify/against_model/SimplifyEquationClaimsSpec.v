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

(* THE ONE FORM OF THE CLAIM OF THE ADDING OF AN
   EQUATION ([T.Typing_env.add_equation]) OVER A MACHINE, for every
   unit that takes it. ONE FIELD, ONE WITNESS: where the call returns
   and what is asked holds at the state of the call, THERE IS ONE
   reading of the environment answered, at the state after, that
   loses no valuation AND keeps the membership of every simple at the
   normal name mode.
   - [gequation_asked]: what is asked at the state of the call: the
     environment reads; the name reads THROUGH THE VIEW OF THE NAMES;
     the type reads; the environment fits; the type fits it.
   - [gequation_claims]: the group, of one field.
   - [gequation_keeps_calls]: THE PREMISE "THIS EQUATION KEEPS", in
     the form of a call after another, for every unit that takes
     it. It is a premise on the calls of a statement, and no claim
     of the group.
   IT IS A CLAIM OF A RETURN ONLY. What else a statement needs of the
   environment answered (that it is kept, that no name is added) is a
   premise on the calls of that statement, of EVERY reading after:
   the one witness of this field does not give such a premise.
   A NAME IS READ THROUGH A VIEW. [greads_at tn nr s nm n] says that
   the view gives the name [nm] a description at the state [s] and
   that [nr] relates that description to [n]. [nr] IS A RELATION: a
   description may be related to several names of the model, or to
   none, and the field speaks of EVERY name that is related. At the
   view made of a reading that answers at most one name
   ([gnames_view Ns]), with the equality of names for [nr], it is
   [Ns s nm = Some n] ([gnames_view_reads_statement], proved in
   SimplifyEquationClaimsProofs.v).
   OF A VARIABLE OF ANOTHER UNIT. The compiler's [replace_equation]
   gives a variable whose unit is not the current unit a binding at
   the name mode of types (types/env/typing_env.ml 794 to 807). WHERE
   a call of the adding of an equation returns through that branch,
   on a variable that the environment given binds at the normal mode,
   from a state at which the inputs read as [gequation_asked] says
   with its two conditions of fit, AND WHERE THE READING OF THE
   ENVIRONMENT GIVEN HAS THE MODEL'S VARIABLE THAT CORRESPONDS TO IT
   AT THE NORMAL MODE (the compiler's binding at the normal mode
   does not give this by itself: a reading of an environment need
   not keep the compiler's name modes): a reading of the environment
   answered that keeps the compiler's name modes has not that
   variable at the normal mode; it does not keep the membership of
   that variable, and is no witness of this field. IF EVERY reading
   of the environment answered that the readings allow loses that
   membership, the field has no witness there; whether that is so is
   not shown. This says when the modes leave no witness, and not
   when the field holds: a reading that does not keep the modes may
   fail the field in another way. That a state of a record of states
   holds such inputs is not shown either. The field is meant for the
   states at which there is a witness. Nothing is proved in this
   file.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* THE VIEW MADE OF A READING OF NAMES THAT ANSWERS AT MOST ONE NAME:
   the description of a name is the name that the reading answers. *)
Definition gnames_view {MC : machine} {Nm : Type}
    (Ns : m_state MC -> Nm -> option name) : gtable_view MC Nm name :=
  Build_gtable_view MC Nm name Ns.

(* Through that view, with the equality of names, a name reads as
   [n] exactly where the reading answers [n]. *)
Definition gnames_view_reads_statement : Prop :=
  forall (MC : machine) (Nm : Type) (Ns : m_state MC -> Nm -> option name)
    (s : m_state MC) (nm : Nm) (n : name),
    greads_at (gnames_view Ns) (@eq name) s nm n <-> Ns s nm = Some n.

(* WHAT IS ASKED at the state [s] of the call. *)
Definition gequation_asked {MC : machine} {Dacc Te Ty Smp BVar Nm D : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (tn : gtable_view MC Nm D) (nr : D -> name -> Prop) (s : m_state MC)
    (te : Te) (nm : Nm) (ty : Ty) (tenv : Typing_env.t) (n : name)
    (t : flambda_type) : Prop :=
  r_env (Rs s) te tenv
  /\ greads_at tn nr s nm n
  /\ r_type (Rs s) ty = Some t
  /\ typing_env_fits tenv
  /\ type_fits tenv t.

Section Equation_claims.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).

  Record gequation_claims (St : gstates MC) (te_c nm_c ty_c : code)
      {Dacc Smp BVar D : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (tn : gtable_view MC (El nm_c) D) (nr : D -> name -> Prop)
      (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c))
      : Prop := {
    g_equation_ok :
      forall (te : El te_c) (nm : El nm_c) (ty : El ty_c)
        (tenv : Typing_env.t) (n : name) (t : flambda_type),
        gif_returns_ok St (te, nm, ty) (add_equation te nm ty)
          (fun s te' s' =>
             gequation_asked Rs tn nr s te nm ty tenv n t ->
             exists tenv' : Typing_env.t,
               r_env (Rs s') te' tenv'
               /\ (forall (statics : static_env) (valuation : env)
                     (w : value),
                     statics_valid statics ->
                     typing_env_satisfied_strictly statics valuation tenv ->
                     tags_of_blocks valuation tenv ->
                     type_tags_of_blocks valuation t ->
                     value_of_name valuation n = Some w ->
                     type_satisfied statics valuation w t ->
                     exists valuation' : env,
                       extended_from tenv valuation valuation'
                       /\ typing_env_satisfied_strictly statics valuation'
                            tenv'
                       /\ tags_of_blocks valuation' tenv')
               /\ forall s0 : simple,
                    Typing_env.mem_simple
                      (Some FlambdaBindingTime.Name_mode.normal) tenv' s0
                    = Typing_env.mem_simple
                        (Some FlambdaBindingTime.Name_mode.normal) tenv s0)
  }.

  (* THE PREMISE "THIS EQUATION KEEPS": asked from the states that
     follow [s0]. The environment given is read at the state of the
     call, the one answered at the state after. A PREMISE, OF EVERY
     READING BEFORE AND OF EVERY READING AFTER: where a reading
     after is not kept, the premise is not met and a theorem that
     takes it says nothing. *)
  Definition gequation_keeps_calls (St : gstates MC)
      (te_c nm_c ty_c : code) {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c))
      (te : El te_c) (nm : El nm_c) (ty : El ty_c) (s0 : m_state MC)
      : Prop :=
    glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
      (fun s te' s' =>
         forall tenv tenv' : Typing_env.t,
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           typing_env_kept tenv tenv').

End Equation_claims.
