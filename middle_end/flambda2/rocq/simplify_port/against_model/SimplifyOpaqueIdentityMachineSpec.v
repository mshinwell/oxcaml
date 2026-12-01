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

(* THE OPAQUE IDENTITY
   ([simplify_opaque_identity] of Simplify, Simplify_unary_primitive.v
   1193 to 1196): THE WHOLE PREMISE OF EACH OF ITS TWO STATEMENTS, OVER
   A MACHINE AND OVER CODES, AS ONE CONJUNCTION
   ([gopaque_identity_binds_premise], of the statement of the [Let];
   [gopaque_identity_correct_premise], of the statement of the right
   decision). NOTHING IS PROVED HERE, AND NO STATEMENT IS IN THIS
   FILE: the statements are of Simplify's Rocq text
   (SimplifyOpaqueIdentityStatesSpec.v); they are proved in
   SimplifyOpaqueIdentityStatesProofs.v.

   THE FUNCTION. Its text is one call: the declared
   [SPR.create_unknown] of the accumulator, the variable of the
   result, the kind given and the term given. It does not look at the
   argument nor at the type of the argument. The text of that call
   (Simplify_primitive_result.v 91 to 95) makes the unknown type of
   the kind, gives the variable that type ([DA.add_variable]), and
   makes the result of the term given with the flag false.

   THE FORM IS THAT OF THE UNARY WRITER'S UNIT OF THE BRANCH OF
   [Need_meet] OF THE UNARY ARITHMETIC ([gneed_meet_binds_premise],
   SimplifyUnaryArithBindsFullMachineSpec.v, carried here by bytes),
   whose last call is the same declared [SPR.create_unknown]: the
   same laws, the same claims of text, the same claims of the
   binding, the same claims of that call. WHAT THAT FORM HAS AND THESE
   HAVE NOT: the claim of [to_kind], the premise that a prover keeps
   the states, and the nest of the prover (the function calls none
   of them); AND FOUR OF ITS NINE PREMISES OF THE MODEL'S VALUES
   (section 1: the conjunction of the [Let] has five).

   THE CONJUNCTION OF THE [Let] ([gopaque_identity_binds_premise]) HAS
    - the two laws that a type and an environment read follow the
      states ([gtype_env_follow]), and the two laws that the text of
      a value held is held ([creading_held], of an accumulator and
      of an environment). EACH IS ASSUMED;
    - the claims of text of the binding: of a value
      ([gvalue_text_claims]), of the adding of a variable
      ([gbinding_text_claims]). NOT CHANGED;
    - the claims of the binding: the name of a variable and the kind
      of a type ([gname_kind_claims]), the definition
      ([gdefinition_joined]), the equation ([gequation_claims]). NOT
      CHANGED;
    - THREE CLAIMS ON THE CALLS ([gopaque_binds_claims], here), EACH
      ASSUMED, each the text of a field of [gneed_meet_binds_claims]:
      1. [gob_type_unknown]: the call that makes the unknown type of
         a kind, IF IT RETURNS, returns a type that reads, at the
         state after, as the model's unknown type of what the kind
         reads as;
      2. [gob_create_unknown_adds]: THE CLAIM TRANSFERS EVERY GUARDED
         NORMAL-RETURN ENDPOINT PROPERTY OF THE COMPOSITE (the unknown
         type, then the adding of the variable) TO THE ACCUMULATOR OF
         WHAT THE DECLARED [SPR.create_unknown] RETURNS, a result of
         the term given; IT DOES NOT ASSERT SAME-FUEL EXECUTION
         EQUALITY OR AN OBSERVED TRACE OF THE COMPOSITE, nor that
         either returns;
      3. [gob_flag]: of what the declared [SPR.create_unknown]
         returns, IF IT RETURNS, [flag_is] at false. At the instance
         of the text that constrains the flag of a Simplified result
         and is True of a Rewritten one;
    - what is asked of the model's values alone
      ([opaque_model_premises]: five);
    - the state of the call: it has [gok] and holds the accumulator,
      the kind, the term and the variable; AT EVERY LATER STATE WITH
      [gok] THAT HOLDS THE ACCUMULATOR the typing environment of the
      text of the accumulator reads as the environment; AT EVERY
      LATER STATE WITH [gok] THAT HOLDS THE TERM the term reads as
      the defining expression; the variable of the result reads,
      from the states after it, as the model's variable at the
      normal mode ([gbound_variable_reads]).

   THE CONJUNCTION OF THE RIGHT DECISION
   ([gopaque_identity_correct_premise]) HAS
    - ONE CLAIM ([gopaque_correct_claims], here), ASSUMED, the text of
      the second field of [gunary_arith_claims]
      (SimplifyUnaryArithPremisesMachineSpec.v) with the accumulator
      read through its text: from a state where the typing
      environment of the text of the accumulator reads as an
      environment that is not bottom and the accumulator has no type
      for the variable, the declared [SPR.create_unknown], IF IT
      RETURNS, returns a result of the term given whose accumulator
      has for the variable, at the state after, a type that reads as
      the model's unknown type of what the kind reads as;
    - that the term is a primitive (a premise of no state);
    - the state of the call: it has [gok] and holds the accumulator,
      the term and the variable; AT THAT STATE the typing environment
      of the text of the accumulator reads as the environment; the
      environment is not bottom; the accumulator has no type for the
      variable at that state.
   NO LAW OF THE STATES IS IN IT: the text is the one call, and its
   claim reads at the state of the call.

   WHAT IS NOT IN THEM: a claim on the adding of a variable (in the
   first, the claims of the binding are in its place; in the second,
   the one claim reads the type of the variable back); a claim on the
   declared [SPR.create]; three of the five laws that the readings
   follow the states ([greadings_follow],
   SimplifyStateLawsMachineSpec.v: of a simple, of the type that an
   accumulator has for a variable, and that such a type is held); the
   two others, of a type and of an environment, are in the first
   only.

   NOT IN THIS FILE: the instances at Simplify's Rocq text and the
   statements (SimplifyOpaqueIdentityStatesSpec.v); an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* The five premises of the statement of the [Let] that are of the
   model alone: of the environment [tenv] of the [Let], the variable
   [x_m] that the [Let] binds, its kind [kind] and its defining
   expression [d]. The variable is not in the environment; the
   environment is well formed and fits; the two properties of the
   valuations ([good_valid], [good_kept_by_binding] at the kind). They
   are the landed [binds_premises] (SimplifyResultBindsSpec.v) without
   the reading of the bound variable and without [binding_keeps].
   FOUR OF THE NINE OF THE THEOREM OF THE BINDING
   ([binding_model_premises], SimplifyBindingMachineSpec.v) ARE NOT
   HERE: that the type fits, that its free variables are in scope,
   that the defining expression runs typed at it, and
   [type_tags_hold]. At the unknown type of the kind of the result of
   a primitive they are facts of the model (the landed lemmas
   [unknown_fits], [free_variables_unknown], [unknown_tags_hold] of
   SimplifyUnaryBindsProofs.v and [unknown_kind_correct] of
   SimplifyUnaryKindsProofs.v):
   [opaque_model_premises_give_nine_statement] of
   SimplifyOpaqueIdentityStatesSpec.v. *)
Definition opaque_model_premises
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (kind : flambda_kind)
    (d : named) : Prop :=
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
  (* The codes: those of the readings; a kind; those that the binding
     adds (a name, a variable and a bound name; an environment; the
     texts of an accumulator and of an environment); a term. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c nm_c vr_c bname_c denv_c dat_c
       det_c named_c : code).
  (* [Res] is the type of a result of the declared function. *)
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
  (* The texts: of an accumulator and of an environment, read at a
     state; the environment of the text of an accumulator; the typing
     environment of an environment, read through its text at a
     state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* The calls of the claims of text of the binding, and the two texts
     of the adding of a variable. *)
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
  (* The unit's: the reading of a kind (that of the claims on the
     calls, which need not be [kind_of], the reading of a kind of the
     claims of the binding); what a result is, of a term and an
     accumulator; what the flag of a result is; the reading of a term
     at a state; that a term is a primitive; the calls: the unknown
     type of a kind, the composite of it and of the adding of the
     variable, the declared function that makes the result with the
     unknown type. *)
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

  (* THE THREE CLAIMS OF THE STATEMENT OF THE [Let]. EACH IS ASSUMED.
     Each is the text of the field of that place of
     [gneed_meet_binds_claims]
     (SimplifyUnaryArithBindsFullMachineSpec.v: [gnb_type_unknown],
     [gnb_create_unknown_adds], [gnb_flag]); its first field
     ([gnb_to_kind]) is not taken: the function does not call
     [to_kind]. *)
  Record gopaque_binds_claims : Prop := {
    (* THE UNKNOWN TYPE OF A KIND: the call, IF IT RETURNS, returns a
       type that reads, at the state after, as the model's unknown
       type of what the kind reads as. *)
    gob_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* THE CLAIM TRANSFERS EVERY GUARDED NORMAL-RETURN ENDPOINT PROPERTY
       OF THE COMPOSITE TO THE ACCUMULATOR THAT THE DECLARED FUNCTION
       RETURNS. What is claimed, by [gif_returns_ok], of the composite
       from the states with [gok] that hold the accumulator, the
       variable, the kind and the term, holds, from such a state, of
       the declared function: IF IT RETURNS, the result is of the
       term given and of an accumulator of which the claim holds,
       between the state of the call and the state after. IT DOES NOT
       ASSERT SAME-FUEL EXECUTION EQUALITY OR AN OBSERVED TRACE OF THE
       COMPOSITE. *)
    gob_create_unknown_adds :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c)
        (Q : m_state MC -> El dacc_c -> m_state MC -> Prop),
        gif_returns_ok St (dacc, x, k, term) (unknown_then_add dacc x k) Q ->
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun s r s' =>
             exists dacc' : El dacc_c, result_is r term dacc' /\ Q s dacc' s');
    (* [flag_is] at false, of what the declared function returns, IF
       IT RETURNS. At the instance of the text ([result_flag_is]) it
       constrains the flag of a Simplified result and is True of a
       Rewritten one. *)
    gob_flag :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r _ => flag_is r false)
  }.

  (* THE ONE CLAIM OF THE STATEMENT OF THE RIGHT DECISION. ASSUMED. It
     is the text of [guc_unknown] of [gunary_arith_claims]
     (SimplifyUnaryArithPremisesMachineSpec.v), with the environment
     of an accumulator at a state the typing environment of its text
     ([gaccumulator_te]); the first field of that group ([guc_to_kind])
     is not taken. The kind holds no identifier: the state is asked to
     hold the accumulator, the variable and the term. *)
  Record gopaque_correct_claims : Prop := {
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

  (* THE WHOLE PREMISE OF THE STATEMENT OF THE [Let], of the inputs of a
     call of the text and of the state [s] of that call. [d] is the
     defining expression of the [Let]; the kind of the [Let] is what
     the kind given reads as. *)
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

  (* THE WHOLE PREMISE OF THE STATEMENT OF THE RIGHT DECISION, of the
     inputs of a call of the text and of the state [s] of that
     call. *)
  Definition gopaque_identity_correct_premise (dacc : El dacc_c)
      (term : El named_c) (x : El bvar_c) (tenv : Typing_env.t)
      (s : m_state MC) : Prop :=
    (* the call of the function *)
    gopaque_correct_claims
    (* the term *)
    /\ is_prim term
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, x)
    /\ r_env (Rs s)
         (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c da_text
            text_denv de_te s dacc) tenv
    /\ Typing_env.is_bottom tenv = false
    /\ r_type_of_variable (Rs s) dacc x = None.

End Opaque_identity_premises.
