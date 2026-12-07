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

(* This file defines, over a machine, the premise of each of the two
   statements about [simplify_opaque_identity] (Simplify_unary_primitive.v
   1193 to 1196), as one conjunction: [gopaque_identity_binds_premise] for
   the statement about the [Let] that binds the result variable, and
   [gopaque_identity_correct_premise] for the statement that the result is
   correct. The statements are in SimplifyOpaqueIdentityStatesSpec.v and
   are proved in SimplifyOpaqueIdentityStatesProofs.v. README.md explains
   the terms reading, contract, model, Rocq text of Simplify, over a
   machine, claim of text, held and the form of the states.

   The function makes one call, of the declared [SPR.create_unknown], and
   ignores the argument and its type. The text of that call
   (Simplify_primitive_result.v 91 to 95) makes the unknown type of the
   kind, adds the result variable with that type to the accumulator
   ([DA.add_variable]) and makes a result of the term given, with the flag
   false.

   The premise about the [Let] has the form of [gneed_meet_binds_premise]
   (SimplifyUnaryArithBindsFullMachineSpec.v), whose last call is the same,
   without the claim about [to_kind] and the parts about the prover. The
   fields of [gopaque_binds_claims] and [gopaque_correct_claims] are
   unproved claims about the declared calls. Each speaks only of the runs
   from a state with [gok] that holds the inputs that its [gif_returns_ok]
   names. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* What the statement about the [Let] asks of the model alone:
   [binds_premises] (SimplifyResultBindsSpec.v) without the reading of the
   result variable and without [binding_keeps]. For the model's opaque
   identity of a kind applied to a simple, these five give the nine
   premises of [binding_model_premises] (SimplifyBindingMachineSpec.v) at
   the unknown type of that kind
   ([opaque_model_premises_give_nine_statement]). *)
Definition opaque_model_premises
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind)
    (d : named) : Prop :=
  (* CR-someday mshinwell: This conjunct leaves out typing environments that
     already bind the result variable [x_m]. *)
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m kind d.

(* ======================================================================== *)
(* 2. The claims and the two whole premises                                 *)
(* ======================================================================== *)

Section Opaque_identity_premises.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of the readings, of a kind, of what the binding adds (a
     name, a variable, a bound name, an environment, and the texts of an
     accumulator and of an environment), and of a term. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c named_c : code).
  (* [Res] is the type of the results of the declared function. *)
  Context (ND Mode Res : Type).
  (* The readings and the view of the names. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The texts of an accumulator and of an environment at a state; the
     environment of the text of an accumulator; and the typing environment
     of an environment, taken through its text, at a state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The calls of the claims of text of the binding, and the two texts of
     adding a variable. *)
  Context (da_denv : El dacc_c -> m_comp MC (El denv_c))
    (de_typing_env : El denv_c -> m_comp MC (El te_c))
    (da_add_variable :
       El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
    (da_add_variable_text :
       El dat_c -> El bvar_c -> El ty_c -> m_comp MC (El dat_c))
    (de_add_variable :
       El denv_c -> El bvar_c -> El ty_c -> m_comp MC (El denv_c))
    (de_add_variable_text :
       El det_c -> El bvar_c -> El ty_c -> m_comp MC (El det_c)).
  (* The calls of the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).
  (* For this function: the reading of a kind in the claims on the calls,
     which need not be [kind_of], the reading of a kind in the claims of
     the binding; when a result is of a term and an accumulator; what the
     flag of a result is; a reading of a term at a state; that a term is a
     primitive; and the calls: the unknown type of a kind, that type
     followed by adding the variable, and the declared function that makes
     the result. *)
  Context (kind_reads : El kd_c -> flambda_kind)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (term_reads : m_state MC -> El named_c -> named -> Prop)
    (is_prim : El named_c -> Prop)
    (unknown : El kd_c -> m_comp MC (El ty_c))
    (unknown_then_add :
       El dacc_c -> El bvar_c -> El kd_c -> m_comp MC (El dacc_c))
    (create_unknown :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC Res).

  (* The three claims of the statement about the [Let]. They are the texts
     of [gnb_type_unknown], [gnb_create_unknown_adds] and [gnb_flag] of
     [gneed_meet_binds_claims] (SimplifyUnaryArithBindsFullMachineSpec.v);
     the function does not call [to_kind]. *)
  Record gopaque_binds_claims : Prop := {
    (* If the call that makes the unknown type of a kind returns, the
       reading of the type at the state after is the model's unknown type
       of the kind's reading. *)
    gob_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* Every property that [gif_returns_ok] gives of [unknown_then_add]
       holds, if [create_unknown] returns, of some accumulator of which its
       result is a result of the term given, between the state of the call
       and the state after. *)
    gob_create_unknown_adds :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c)
        (Q : m_state MC -> El dacc_c -> m_state MC -> Prop),
        gif_returns_ok St (dacc, x, k, term) (unknown_then_add dacc x k) Q ->
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun s r s' =>
             exists dacc' : El dacc_c, result_is r term dacc' /\ Q s dacc' s');
    (* If the declared function returns, [flag_is] holds of its result at
       false. At the Rocq text, [flag_is] is [result_flag_is], which is
       [True] of a [Rewritten] result. *)
    gob_flag :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r _ => flag_is r false)
  }.

  (* The one claim of the statement that the result is correct. It is the
     text of [guc_unknown] of [gunary_arith_claims]
     (SimplifyUnaryArithPremisesMachineSpec.v), with the typing environment
     of an accumulator taken through its text ([gaccumulator_te]). *)
  Record gopaque_correct_claims : Prop := {
    (* If the declared function returns, from a state where [tenv] is a
       reading of the typing environment of the accumulator, [tenv] is not
       bottom and the reading gives the variable no type in the
       accumulator, then its result is of the term and of an accumulator
       that gives the variable, at the state after, a type whose reading is
       the model's unknown type of the kind's reading. *)
    gor_unknown :
      forall (dacc : El dacc_c) (tenv : Typing_env.t) (x : El bvar_c)
        (k : El kd_c) (term : El named_c),
        gif_returns_ok St (dacc, x, term) (create_unknown dacc x k term)
          (fun s r s' =>
             r_env (Rs s)
               (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c
                  da_text text_denv de_te s dacc)
               tenv ->
             Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             exists (dacc' : El dacc_c) (ty : El ty_c),
               result_is r term dacc'
               /\ r_type_of_variable (Rs s') dacc' x = Some ty
               /\ r_type (Rs s') ty
                  = Some (FlambdaTypeGrammar.unknown (kind_reads k)))
  }.

  (* The premise of the statement about the [Let], of the inputs of a call
     of the text and of its state [s]. [d] is the defining expression of
     the [Let], whose kind is the reading of the kind given. *)
  Definition gopaque_identity_binds_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (kind : El kd_c) (term : El named_c)
      (x : El bvar_c) (tenv : Typing_env.t) (x_m : variable) (d : named)
      (s : m_state MC) : Prop :=
    (* the laws *)
    gtype_env_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St dacc_c dat_c da_text
    /\ creading_held St denv_c det_c de_text
    (* the claims of text of the binding *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ gbinding_text_claims MC da_text de_text da_add_variable
         da_add_variable_text de_add_variable de_add_variable_text
    (* the claims of the binding *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the calls of the function *)
    /\ gopaque_binds_claims
    (* the model's values *)
    /\ opaque_model_premises good good' tenv x_m (kind_reads kind) d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, kind, term, x)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' dacc ->
          r_env (Rs s')
            (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c
               da_text text_denv de_te s' dacc) tenv)
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' term ->
          term_reads s' term d)
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m.

  (* The premise of the statement that the result is correct, of the
     inputs of a call of the text and of its state [s]. *)
  Definition gopaque_identity_correct_premise (dacc : El dacc_c)
      (term : El named_c) (x : El bvar_c) (tenv : Typing_env.t)
      (s : m_state MC) : Prop :=
    (* the call of the function *)
    gopaque_correct_claims
    (* CR-someday mshinwell: The next conjunct leaves out calls whose term
       is not a primitive. *)
    /\ is_prim term
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, x)
    /\ r_env (Rs s)
         (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c da_text
            text_denv de_te s dacc) tenv
    (* CR-someday mshinwell: The next two conjuncts leave out calls where
       [tenv] is bottom and calls where the reading already gives the result
       variable a type in the accumulator. *)
    /\ Typing_env.is_bottom tenv = false
    /\ r_type_of_variable (Rs s) dacc x = None.

End Opaque_identity_premises.
