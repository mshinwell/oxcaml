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

(* This file declares, over a machine, the contract on
   [T.Typing_env.add_equation], which adds an equation on a name to a typing
   environment. README.md explains the terms contract, reading, over a
   machine and the form of the states. The one field of [gequation_claims],
   [g_equation_ok], is an unproved claim.

   - [gequation_asked]: what the field asks at the state of the call.
   - [g_equation_ok]: if the call returns from a state with [ok] that holds
     its inputs and at which [gequation_asked] holds, the environment
     answered has, at the state after, a reading [tenv'] with the same
     members at the normal name mode as [tenv], the reading of the
     environment given, and into which valuations of [tenv] extend under
     the conditions that the field states. It promises no return. For a
     variable of another unit, the compiler's [replace_equation] binds the
     variable at the name mode of types (types/env/typing_env.ml 794 to 807).
   - [gequation_keeps_calls]: the premise that the equation keeps the
     environment, for every reading before and after the call. Statements
     take it as a premise on their calls; the field does not imply it.

   A name has a reading through a view ([greads_at tn nr s nm n]) when the
   view [tn] gives [nm] a description at [s] and the relation [nr] relates
   it to [n]; a description may be related to several names or to none.
   [gnames_view_reads_statement], proved in SimplifyEquationClaimsProofs.v,
   says what [greads_at] is at the view [gnames_view]. *)

From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* The view made of a reading of names that answers at most one name: the
   description of a name is the name that the reading answers. *)
Definition gnames_view {MC : machine} {Nm : Type}
    (Ns : m_state MC -> Nm -> option name) : gtable_view MC Nm name :=
  Build_gtable_view MC Nm name Ns.

(* Through that view, with the equality of names as the relation, [nm] has
   the reading [n] exactly where [Ns] answers [n] for it. *)
Definition gnames_view_reads_statement : Prop :=
  forall (MC : machine) (Nm : Type) (Ns : m_state MC -> Nm -> option name)
    (s : m_state MC) (nm : Nm) (n : name),
    greads_at (gnames_view Ns) (@eq name) s nm n <-> Ns s nm = Some n.

(* What [g_equation_ok] asks at the state [s] of the call: [tenv] is a
   reading of [te], [nm] has the reading [n] through [tn] and [nr], [ty] has
   the reading [t], and [typing_env_fits tenv] and [type_fits tenv t] hold. *)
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
    (* The reading [tenv'] of the environment answered has the same members
       at the normal name mode as [tenv]. With valid statics, a valuation that
       satisfies [tenv] strictly, gives [n] a value of type [t] and meets
       [tags_of_blocks] and [type_tags_of_blocks] agrees, on the variables
       that [tenv] binds, with one that satisfies [tenv'] strictly and meets
       [tags_of_blocks]. The field has no witness where a variable of another
       unit is in [tenv] at the normal mode but in no reading of the answer
       at that mode. *)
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

  (* Where the call returns from a state that comes after [s0], has [ok] and
     holds the inputs, [typing_env_kept] relates every reading of the
     environment given, at that state, to every reading of the environment
     answered, at the state after. *)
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
