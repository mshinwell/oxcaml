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

(* CR mshinwell: one field of the group [gblock_set_claims] asks two
   calls, the number 0 at a width and then the type of one tagged
   immediate, in the order in which the compiler's text of the unit
   result makes them. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* A STORE TO A FIELD OF A BLOCK
   WITH ITS RESULT BOUND ([simplify_block_set] of Simplify,
   Simplify_binary_primitive.v): THE WHOLE PREMISE OF THE STATEMENT,
   OVER A MACHINE AND OVER CODES, AS ONE CONJUNCTION
   ([gblock_set_bound_premise]). NOTHING IS PROVED HERE, AND NO
   STATEMENT IS IN THIS FILE: the statement is of Simplify's Rocq text
   (SimplifyBlockSetBoundStatesSpec.v), and it is proved in
   SimplifyBlockSetBoundStatesProofs.v.

   THE FUNCTION. It looks at nothing of the store: it is ONE DECLARED
   CALL, [SPR.create_unit], on the accumulator, the variable of the
   result and the term given. The text of that call
   (Simplify_primitive_result.v 77 to 88, with 46 to 57) asks the
   environment of the accumulator for the width of the machine,
   makes the number 0 at that width and the type of that one tagged
   immediate, GIVES THE VARIABLE THAT TYPE ([DA.add_variable]), and
   makes the result of the term given with the flag false (the
   width again, and the declared [Simplified_named.create]).

   THE FORM IS THAT OF PHYSICAL EQUALITY WITH ITS RESULT BOUND
   ([gphys_bound_premise], SimplifyPhysBoundMachineSpec.v, of
   another writer's unit, which is not among the files of this
   one): the binding of the variable (SimplifyBindingMachineSpec.v)
   at the one end of the walk.

   WHAT THE CONJUNCTION HAS
    - THE FIVE LAWS THAT THE READINGS FOLLOW THE STATES
      ([greadings_follow], SimplifyStateLawsMachineSpec.v), and the
      two laws that the text of a value held is held
      ([creading_held], of an accumulator and of an environment).
      EACH IS ASSUMED. Of the five, the two of the type of a variable
      in an accumulator are not used by the proof: they come with
      the group;
    - the claims of text of the binding: of a value
      ([gvalue_text_claims]), of the adding of a variable
      ([gbinding_text_claims]). NOT CHANGED;
    - THREE CLAIMS ON THE CALLS OF THE WALK ([gblock_set_claims], here),
      EACH ASSUMED:
      1. [g_create_unit_as_text]: THE DECLARED [SPR.create_unit]
         RETURNS AS ITS TEXT, at the same state, with the same fuel,
         the result read as the record of the text. One way, of a
         return only ([greturns_as_text],
         SimplifyReturnsAsTextSpec.v). IT GIVES MATCHING ENDPOINTS OF
         A RUN OF THE TEXT; it does not identify what the declared
         call does between its two states;
      2. [g_type_tagged_zero]: THE TYPE OF THE ONE TAGGED IMMEDIATE 0,
         two calls, the second asked from the states after the
         state where the first ended;
      3. [g_named_of_term]: the declared [Simplified_named.create]
         answers a record whose term is the term given, where that
         term is a simple or a primitive;
    - the claims of the binding: the name of a variable and the kind
      of a type ([gname_kind_claims]), the definition
      ([gdefinition_joined]), the equation ([gequation_claims]). NOT
      CHANGED;
    - what is asked of the model's values alone
      ([block_set_model_premises]: five);
    - the state of the call: it has [gok] and holds the accumulator,
      the term and the variable; the inputs read there, with the
      typing environment of the accumulator read through its text
      ([gblock_set_inputs_read]); the variable of the result reads,
      from the states after it, as the model's variable at the
      normal mode ([gbound_variable_reads]).

   WHAT IS NOT IN IT: a claim on the adding of a variable (the
   claims of the binding are in its place); ten of the fifteen laws
   of the states ([gstate_laws]); a claim of the two declared calls
   that give the width of the machine (the walk needs of them only
   that each keeps the states of record, which is of the list of
   record and no part of a premise over a machine).

   NOT IN THIS FILE: the instance at Simplify's Rocq text and the
   statement (SimplifyBlockSetBoundStatesSpec.v); an Example.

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
  SimplifyBindingMachineSpec SimplifyReturnsAsTextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is asked of the model's values alone                             *)
(* ======================================================================== *)

(* The five premises of the statement that are of the model alone: of
   the environment [tenv] of the [Let], the variable [x_m] that the
   [Let] binds and its defining expression [d]. The variable is not
   in the environment; the environment is well formed and fits; the
   two properties of the valuations ([good_valid],
   [good_kept_by_binding] at the kind of the values). Each is a
   definition of the model or of the landed files, used as it is.
   They are the landed [binds_premises] (SimplifyResultBindsSpec.v)
   without the reading of the bound variable and without
   [binding_keeps]. *)
Definition block_set_model_premises
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named) : Prop :=
  Typing_env.mem None tenv (Name_var x_m) = false
  /\ typing_env_well_formed tenv = true
  /\ typing_env_fits tenv
  /\ good_valid good
  /\ good_kept_by_binding good good' tenv x_m Value d.

(* ======================================================================== *)
(* 2. The claims, the inputs, and the whole premise                         *)
(* ======================================================================== *)

Section Block_set_bound_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes: those of the readings; a kind; the width of the
     machine, a number, a term and the record of a term; and those
     that the binding adds (a name, a variable and a bound name; an
     environment; the texts of an accumulator and of an
     environment). *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c imm_c named_c sn_c nm_c vr_c
       bname_c denv_c dat_c det_c : code).
  (* [Res] is the type of a result of the declared function; [ResT]
     the type of a result as the text has it. *)
  Context (ND Res ResT Mode : Type).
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
  (* The pieces of structure: a result of the declared function, as
     the text has it; the term of the record of a term is a term
     given; the term given is a store on two simples and, where they
     read as two simples of the model, it reads as a defining
     expression of the model. *)
  Context (result_text : Res -> ResT)
    (is_term : El named_c -> El sn_c -> Prop)
    (store_reads :
       El named_c -> El smp_c -> El smp_c -> simple -> simple -> named ->
       Prop).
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
  (* The calls of the walk: the declared function and its text; the
     number 0 at a width; the type of one tagged immediate; the
     record of a term. *)
  Context
    (create_unit : El dacc_c -> El bvar_c -> El named_c -> m_comp MC Res)
    (create_unit_text :
       El dacc_c -> El bvar_c -> El named_c -> m_comp MC ResT)
    (zero : El mw_c -> m_comp MC (El imm_c))
    (type_of_tagged : El imm_c -> m_comp MC (El ty_c))
    (sn_create : El mw_c -> El named_c -> m_comp MC (El sn_c)).
  (* The calls of the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* THE THREE CLAIMS ON THE CALLS OF THE WALK. EACH IS ASSUMED. *)
  Record gblock_set_claims : Prop := {
    (* THE DECLARED FUNCTION RETURNS AS ITS TEXT. From a state with
       [gok] that holds the accumulator, the variable and the term:
       where the declared function returns a result at a state, the
       text returns, from the same state, WITH THE SAME FUEL, at that
       state, that result as the text has it. ONE WAY, OF A RETURN
       ONLY. *)
    g_create_unit_as_text :
      forall (dacc : El dacc_c) (x : El bvar_c) (term : El named_c),
        greturns_as_text St (dacc, x, term) (create_unit dacc x term)
          (fun _ r => result_text r)
          (fun _ => create_unit_text dacc x term);
    (* THE TYPE OF THE ONE TAGGED IMMEDIATE 0: the number 0 at a width,
       and the type of one tagged immediate. The second call is
       asked from the states after the end of the first; the type
       reads, at the state after the second, as the model's type of
       the one tagged immediate 0. *)
    g_type_tagged_zero :
      forall mw : El mw_c,
        gif_returns_ok St mw (zero mw)
          (fun _ i s' =>
             glater_ok St s' i (type_of_tagged i)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty = Some (this_tagged_immediate 0%Z)));
    (* The record of a term: its term is the term given. *)
    g_named_of_term :
      forall (mw : El mw_c) (term : El named_c),
        gif_returns_ok St (mw, term) (sn_create mw term)
          (fun _ sn _ => is_term term sn)
  }.

  (* THE INPUTS READ, at one reading: [acc_te] is the typing environment
     that is read of an accumulator. The typing environment of the
     accumulator reads as the environment; the term is a store on
     two simples that read, and it reads as the defining expression
     [d]. *)
  Definition gblock_set_inputs_read
      (R : greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (acc_te : El dacc_c -> El te_c) (dacc : El dacc_c) (term : El named_c)
      (tenv : Typing_env.t) (d : named) : Prop :=
    r_env R (acc_te dacc) tenv
    /\ (exists (block new : El smp_c) (block_m new_m : simple),
          store_reads term block new block_m new_m d
          /\ r_simple R block = Some block_m
          /\ r_simple R new = Some new_m).

  (* THE WHOLE PREMISE OF THE STATEMENT, of the inputs of a call of the
     text and of the state [s] of that call. [d] is the defining
     expression of the [Let]: the model's store that the term reads
     as. *)
  Definition gblock_set_bound_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (x : El bvar_c)
      (tenv : Typing_env.t) (x_m : variable) (d : named) (s : m_state MC)
      : Prop :=
    (* the laws *)
    greadings_follow O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c St Rs
    /\ creading_held St dacc_c dat_c da_text
    /\ creading_held St denv_c det_c de_text
    (* the claims of text of the binding *)
    /\ gvalue_text_claims MC da_text text_denv de_te da_denv de_typing_env
    /\ gbinding_text_claims MC da_text de_text da_add_variable
         da_add_variable_text de_add_variable de_add_variable_text
    (* the calls of the walk *)
    /\ gblock_set_claims
    (* the claims of the binding *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the model's values *)
    /\ block_set_model_premises good good' tenv x_m d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, x)
    /\ gblock_set_inputs_read (Rs s)
         (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c da_text
            text_denv de_te s)
         dacc term tenv d
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m.

End Block_set_bound_premise.
