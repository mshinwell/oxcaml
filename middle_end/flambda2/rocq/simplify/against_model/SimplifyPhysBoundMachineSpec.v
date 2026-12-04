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

(* CR mshinwell: [g_bound_type_this_bool] asks the two calls of the
   branch Proved of [simplify_phys_equal] in the order of the compiler's
   text. It is a predicate of these proofs, and not a transcription of
   that text as a function (PROVENANCE.md has the row). This file has
   the MIT header of an original file: are more credits owed? *)


(* PHYSICAL EQUALITY WITH ITS RESULT BOUND: THE WHOLE PREMISE OF THE
   THEOREM, OVER A MACHINE AND OVER CODES, AS ONE CONJUNCTION. NOTHING
   IS PROVED HERE. The theorem ([phys_equal_bound],
   SimplifyPhysBoundStatesSpec.v) is about the function of Simplify's
   Rocq text that simplifies the physical equality of two values;
   that function gives the variable of the result its type
   ([DA.add_variable]) before it makes the result, so the theorem is
   physical equality (SimplifyPhysEqualStatesSpec.v) with the binding
   of the variable (SimplifyBindingStatesSpec.v) at its two ends. Its
   statement over a machine takes ONE PREMISE, [gphys_bound_premise]
   at the machine of the text.

   WHAT THE CONJUNCTION HAS
    - THE FIVE LAWS THAT THE READINGS FOLLOW THE STATES
      ([greadings_follow], SimplifyStateLawsMachineSpec.v), and the
      two laws that the text of a value held is held
      ([creading_held], of an accumulator and of an environment);
    - the claims of text: of a value ([gvalue_text_claims]), of the
      adding of a variable ([gbinding_text_claims]);
    - THE EIGHT CLAIMS ON THE CALLS OF THE WALK AND OF THE ENDS
      ([gphys_bound_claims], here). SIX ARE FIELDS OF THE GROUP OF
      PHYSICAL EQUALITY ([gphys_equal_claims],
      SimplifyPhysEqualMachineSpec.v), AS THEY ARE THERE: the typing
      environment of an accumulator, the prover, the simple of the
      constant of a boolean, the type of the two booleans, the term
      of a simple, the result made of a term. THE SEVENTH FIELD OF
      THAT GROUP, ON THE ADDING OF A VARIABLE, IS NOT TAKEN: the claims
      of the binding are in its place. TWO ARE NOT OF THAT GROUP: the
      flag of the result made of a term (the first field of the
      group of the flags, [gresult_flags_claims],
      SimplifyDefinitionsMachineSpec.v); and THE TYPE OF ONE BOOLEAN,
      two calls, the second asked from the states after the state
      where the first ended (the field [type_this_bool] of
      [unary_makers], SimplifyUnaryContractsSpec.v);
    - the claims of the binding: the name of a variable and the kind
      of a type ([gname_kind_claims]), the definition
      ([gdefinition_joined]), the equation ([gequation_claims]);
    - what is asked of the model's values alone
      ([phys_bound_model_premises]);
    - the state of the call: it has [gok] and holds the five inputs;
      the inputs read there, with the typing environment of the
      accumulator read through its text ([gphys_bound_inputs_read]);
      the variable of the result reads, from the states after it, as
      the model's variable at the normal mode
      ([gbound_variable_reads]).

   WHAT IS NOT IN IT, and is in the conjunction of physical equality
   alone ([gphys_equal_premise]): the claim on the adding of a
   variable; that the variable has no type in the accumulator; that
   the environment is not bottom. The binding does not need them.
   AND TEN OF THE FIFTEEN LAWS OF THE STATES ([gstate_laws]): the five
   above are the first five fields of that record; the law of the
   reading in the tree of an accumulator, the laws of the numbers and the
   laws of the tables are not asked. Of the five, the two of the
   type of a variable in an accumulator are not used by the proof:
   they come with the group.

   NOTHING HERE IS PROVED OF THE COMPILER. THE INSTANCE AT SIMPLIFY'S
   ROCQ TEXT is in SimplifyPhysBoundStatesSpec.v.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Import FlambdaModelPrimitiveRunsSpec
  SimplifyPhysEqualContractsSpec SimplifyBindingSpec SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyValueTextsMachineSpec
  SimplifyNameKindMachineSpec SimplifyDefinitionsMachineSpec
  SimplifyEquationClaimsSpec SimplifyBindingMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* The ten premises of the theorem that are of the model alone: of
   the environment [tenv] of the [Let], the two arguments and their
   types, the variable [x_m] that the [Let] binds and its defining
   expression [d]. Each argument has its type, as Simplify has it
   ([argument_typed], FlambdaModelPrimitiveRunsSpec.v); each type is a
   well formed input of the model's prover; the two types are not the
   alias types of the poison constant of one kind; the variable is
   not in the environment; the environment is well formed and fits;
   the two properties of the valuations ([good_valid],
   [good_kept_by_binding] at the kind of the naked immediates). Each
   is a definition of the model or of other files of this folder, used as it
   is. *)
Definition phys_bound_model_premises
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
    (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable) (d : named)
    : Prop :=
  argument_typed tenv arg1_m ty1_m
  /\ argument_typed tenv arg2_m ty2_m
  /\ FlambdaProversSpec.well_formed_input tenv ty1_m
  /\ FlambdaProversSpec.well_formed_input tenv ty2_m
  /\ ~ two_poisons_of_one_kind ty1_m ty2_m
  /\ Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m
       (Naked_number Kind_naked_immediate) d.

(* ======================================================================== *)
(* 2. The claims, the inputs, and the whole premise                         *)
(* ======================================================================== *)

Section Phys_bound_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes: those of the readings; a kind; the width of the
     machine, a set of booleans, a number, the answer of the prover
     and a term; and those that the binding adds (a name, a variable
     and a bound name; an environment; the texts of an accumulator
     and of an environment). *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c bools_c imm_c proof_c named_c
       nm_c vr_c bname_c denv_c dat_c det_c : code).
  Context (ND Res Mode : Type).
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
  (* The pieces of structure: the answer Proved of the prover; the
     term of a simple; what a result made of a term is, and what its
     flag is; what the term of a physical equality of two simples
     is. *)
  Context (proved : bool -> El proof_c)
    (named_simple : El smp_c -> El named_c)
    (result_is : Res -> El named_c -> El dacc_c -> Prop)
    (flag_is : Res -> bool -> Prop)
    (prim_args : El named_c -> El smp_c -> El smp_c -> Prop).
  (* The calls of the claims of text, and the two texts of the adding
     of a variable. *)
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
  (* The calls of the walk and of the ends. *)
  Context (typing_env : El dacc_c -> m_comp MC (El te_c))
    (prove : El te_c -> El ty_c -> El ty_c -> m_comp MC (El proof_c))
    (untagged_const_bool : El mw_c -> bool -> m_comp MC (El smp_c))
    (all_bools : El mw_c -> m_comp MC (El bools_c))
    (these_naked_immediates : El bools_c -> m_comp MC (El ty_c))
    (bool_number : El mw_c -> bool -> m_comp MC (El imm_c))
    (type_of_number : El imm_c -> m_comp MC (El ty_c))
    (create_simple : El smp_c -> m_comp MC (El named_c))
    (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res).
  (* The calls of the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* THE EIGHT CLAIMS ON THE CALLS OF THE WALK AND OF THE ENDS. *)
  Record gphys_bound_claims : Prop := {
    (* The typing environment of an accumulator. The field
       [g_typing_env_ok] of the group of physical equality. *)
    g_bound_typing_env :
      forall (dacc : El dacc_c) (tenv : Typing_env.t),
        gif_returns_ok St dacc (typing_env dacc)
          (fun s te s' =>
             r_accumulator (Rs s) dacc tenv -> r_env (Rs s') te tenv);
    (* The prover. The field [g_prover_ok]. *)
    g_bound_prover :
      forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
        (ty1_m ty2_m : flambda_type),
        gif_returns_ok St (te, ty1, ty2) (prove te ty1 ty2)
          (fun s answer _ =>
             r_env (Rs s) te tenv ->
             r_type (Rs s) ty1 = Some ty1_m ->
             r_type (Rs s) ty2 = Some ty2_m ->
             FlambdaProversSpec.well_formed_input tenv ty1_m ->
             FlambdaProversSpec.well_formed_input tenv ty2_m ->
             ~ two_poisons_of_one_kind ty1_m ty2_m ->
             forall b : bool,
               answer = proved b ->
               FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
               = Some (FlambdaProvers.Proof_of_property.Proved b));
    (* The simple of the constant of a boolean. The field
       [g_make_bool_constant_ok]. *)
    g_bound_bool_constant :
      forall (mw : El mw_c) (b : bool),
        gif_returns_ok St (mw, b) (untagged_const_bool mw b)
          (fun _ v s' =>
             r_simple (Rs s') v
             = Some (FlambdaSimplifyPassSpec.naked_bool_const b));
    (* The type of the two booleans: the second call is asked from the
       states after the end of the first. The field
       [g_all_bools_ok]. *)
    g_bound_all_bools :
      forall mw : El mw_c,
        gif_returns_ok St mw (all_bools mw)
          (fun _ bools s' =>
             glater_ok St s' bools (these_naked_immediates bools)
               (fun _ ty s'' => r_type (Rs s'') ty = Some any_naked_bool));
    (* The term of a simple. The field [g_make_simple_ok]. *)
    g_bound_term_of_simple :
      forall v : El smp_c,
        gif_returns_ok St v (create_simple v)
          (fun _ named _ => named = named_simple v);
    (* The result made of a term. The field [g_make_result_ok]. *)
    g_bound_result_of_term :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => result_is r term dacc);
    (* The flag of the result made of a term is the flag given. The
       field [g_flag_of_create] of the flags. *)
    g_bound_flag_of_result :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => flag_is r try_reify);
    (* THE TYPE OF ONE BOOLEAN: the number of a boolean at a width, and
       the type of one number. The second call is asked from the
       states after the end of the first; the type reads, at the
       state after the second, as the model's type of the one naked
       immediate 1 or 0. *)
    g_bound_type_this_bool :
      forall (mw : El mw_c) (b : bool),
        gif_returns_ok St (mw, b) (bool_number mw b)
          (fun _ i s' =>
             glater_ok St s' i (type_of_number i)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty
                  = Some (this_naked_immediate (if b then 1%Z else 0%Z))))
  }.

  (* THE INPUTS READ, at one reading: [acc_te] is the typing environment
     that is read of an accumulator. The typing environment of the
     accumulator reads as the environment; the two arguments and
     their types read; the term is the physical equality of two
     simples that read as the two arguments. It is the start of
     physical equality ([gphys_equal_start]) with the accumulator read
     through [acc_te], and without its last part (that the variable
     has no type). *)
  Definition gphys_bound_inputs_read
      (R : greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (acc_te : El dacc_c -> El te_c) (dacc : El dacc_c) (term : El named_c)
      (arg1 : El smp_c) (arg1_ty : El ty_c) (arg2 : El smp_c)
      (arg2_ty : El ty_c) (tenv : Typing_env.t) (arg1_m : simple)
      (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
      : Prop :=
    r_env R (acc_te dacc) tenv
    /\ r_simple R arg1 = Some arg1_m
    /\ r_type R arg1_ty = Some ty1_m
    /\ r_simple R arg2 = Some arg2_m
    /\ r_type R arg2_ty = Some ty2_m
    /\ (exists a1 a2 : El smp_c,
          prim_args term a1 a2
          /\ r_simple R a1 = Some arg1_m
          /\ r_simple R a2 = Some arg2_m).

  (* THE WHOLE PREMISE OF THE THEOREM, of the inputs of a call of the
     text and of the state [s] of that call. [d] is the defining
     expression of the [Let]: at the text, the model's physical
     equality of the two arguments. *)
  Definition gphys_bound_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (arg1 : El smp_c)
      (arg1_ty : El ty_c) (arg2 : El smp_c) (arg2_ty : El ty_c)
      (x : El bvar_c) (tenv : Typing_env.t) (arg1_m : simple)
      (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
      (x_m : variable) (d : named) (s : m_state MC) : Prop :=
    (* the laws *)
    greadings_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St dacc_c dat_c da_text
    /\ creading_held St denv_c det_c de_text
    (* the claims of text *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ gbinding_text_claims MC da_text de_text da_add_variable
         da_add_variable_text de_add_variable de_add_variable_text
    (* the calls of the walk and of the ends *)
    /\ gphys_bound_claims
    (* the claims of the binding *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the model's values *)
    /\ phys_bound_model_premises good good' tenv arg1_m ty1_m arg2_m ty2_m
         x_m d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, arg1_ty, arg2_ty, x)
    /\ gphys_bound_inputs_read (Rs s)
         (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c da_text
            text_denv de_te s)
         dacc term arg1 arg1_ty arg2 arg2_ty tenv arg1_m ty1_m arg2_m ty2_m
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m.

End Phys_bound_premise.
