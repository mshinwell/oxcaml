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

(* A LOAD MARKED MUTABLE WITH ITS
   RESULT BOUND ([simplify_mutable_block_load] of Simplify,
   Simplify_unary_primitive.v): THE WHOLE PREMISE OF THE STATEMENT,
   OVER A MACHINE AND OVER CODES, AS ONE CONJUNCTION
   ([gmutable_load_bound_premise]). NOTHING IS PROVED HERE, AND NO
   STATEMENT IS IN THIS FILE: the statement is of Simplify's Rocq text
   (SimplifyMutableLoadBoundStatesSpec.v), and it is proved in
   SimplifyMutableLoadBoundStatesProofs.v.

   THE FUNCTION. It asks whether the argument is a constant
   ([Simple.is_const]). If it is, the result is the declared
   [SPR.create_invalid] of the accumulator. If not, it asks the kind
   of the result of the primitive ([P.result_kind']) and calls the
   declared [SPR.create_unknown] on the accumulator, the variable of
   the result, that kind and the term given. The text of that call
   (Simplify_primitive_result.v 91 to 95, with 46 to 57) makes the
   unknown type of the kind, GIVES THE VARIABLE THAT TYPE
   ([DA.add_variable]), and makes the result of the term given with
   the flag false (the environment of the accumulator, the width of
   the machine, and the declared [Simplified_named.create]).

   THE FORM IS THAT OF THE STORE TO A FIELD OF A BLOCK WITH ITS RESULT
   BOUND ([gblock_set_bound_premise],
   SimplifyBlockSetBoundMachineSpec.v, the unit before this one):
   the binding of the variable (SimplifyBindingMachineSpec.v) at the
   one end of the walk.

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
    - SIX CLAIMS ON THE CALLS OF THE WALK ([gmutable_load_claims], here),
      EACH ASSUMED:
      1. [g_constant_is_constant]: IF THE SIMPLE HAS A READING AT THE
         STATE OF THE CALL, the answer yes of [Simple.is_const] forces
         that reading to be a constant. The answer yes alone gives
         no reading, and of the answer no the claim says nothing;
      2. [g_create_invalid_is_invalid]: what the declared
         [SPR.create_invalid] returns is Invalid;
      3. [g_result_kind_of_load]: the kind of the result of a load
         with an access kind of values READS AS the kind of the
         values;
      4. [g_type_unknown]: the unknown type of a kind reads, at the
         state after, as the model's unknown type of what the kind
         reads as;
      5. [g_create_unknown_as_text]: THE DECLARED [SPR.create_unknown]
         RETURNS AS ITS TEXT, at the same state, with the same fuel,
         the result read as the record of the text. One way, of a
         return only ([greturns_as_text],
         SimplifyReturnsAsTextSpec.v). IT GIVES MATCHING ENDPOINTS OF
         A RUN OF THE TEXT; it does not identify what the declared
         call does between its two states;
      6. [g_named_of_term]: the declared [Simplified_named.create]
         answers a record whose term is the term given, where that
         term is a simple or a primitive (as the third claim of the
         unit before);
    - the claims of the binding: the name of a variable and the kind
      of a type ([gname_kind_claims]), the definition
      ([gdefinition_joined]), the equation ([gequation_claims]). NOT
      CHANGED;
    - what is asked of the model's values alone
      ([mutable_load_model_premises]: five);
    - the state of the call: it has [gok] and holds the accumulator,
      the term, the argument and the variable; the inputs read
      there, with the typing environment of the accumulator read
      through its text ([gload_inputs_read]); the variable of the
      result reads, from the states after it, as the model's
      variable at the normal mode ([gbound_variable_reads]).

   ONE READING OF A KIND. The claims 3 and 4 and the claims of the
   binding take the SAME reading of a kind ([kind_of]), which is a
   variable of the premise. THE LANDED CLAIM THAT 3 STANDS FOR says
   that the kind IS [K.Value], and takes no reading of a kind; THE
   LANDED CLAIM THAT 4 STANDS FOR takes the fixed function
   [kind_of_compiler]. At that function the two give these
   (SimplifyMutableLoadBoundStatesSpec.v,
   [landed_give_load_claims_statement]); at another reading of a
   kind no theorem here gives them.

   WHAT IS NOT IN IT: that the state of the call holds the primitive
   given (it is a part of the term, and the proof shows that it is
   held where the term is); a claim on the adding of a variable
   (the claims of the binding are in its place); ten of the fifteen
   laws of the states ([gstate_laws]); a claim of the two declared
   calls that give the width of the machine.

   NOT IN THIS FILE: the instance at Simplify's Rocq text and the
   statement (SimplifyMutableLoadBoundStatesSpec.v); an Example.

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
   [good_kept_by_binding] at the kind of the values). They are the
   landed [binds_premises] (SimplifyResultBindsSpec.v) without the
   reading of the bound variable and without [binding_keeps]. (The
   same five as [block_set_model_premises] of the unit before.) *)
Definition mutable_load_model_premises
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

Section Mutable_load_bound_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes: those of the readings; a kind; the width of the
     machine, a primitive, a term and the record of a term; and those
     that the binding adds (a name, a variable and a bound name; an
     environment; the texts of an accumulator and of an
     environment). *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c prim_c named_c sn_c nm_c vr_c
       bname_c denv_c dat_c det_c : code).
  (* [Res] is the type of a result of the declared functions; [ResT]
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
  (* The pieces of structure: a result of the declared functions, as
     the text has it; a result is Invalid; the term of the record of
     a term is a term given; a primitive is a load with an access
     kind of values; the term given is a load, by the primitive
     given, of a simple, and where that simple reads as a simple of
     the model the term reads as a defining expression of the
     model. *)
  Context (result_text : Res -> ResT) (is_invalid : Res -> Prop)
    (is_term : El named_c -> El sn_c -> Prop)
    (load_of_values : El prim_c -> Prop)
    (load_reads :
       El named_c -> El prim_c -> El smp_c -> simple -> named -> Prop).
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
  (* The calls of the walk: whether a simple is a constant; the
     Invalid result; the kind of the result of a primitive; the
     unknown type of a kind; the declared function that makes the
     result with the unknown type, and its text; the record of a
     term. *)
  Context (is_const : El smp_c -> m_comp MC bool)
    (create_invalid : El dacc_c -> m_comp MC Res)
    (result_kind : El prim_c -> m_comp MC (El kd_c))
    (ty_unknown : El kd_c -> m_comp MC (El ty_c))
    (create_unknown :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC Res)
    (create_unknown_text :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC ResT)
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

  (* THE SIX CLAIMS ON THE CALLS OF THE WALK. EACH IS ASSUMED. *)
  Record gmutable_load_claims : Prop := {
    (* WHETHER A SIMPLE IS A CONSTANT: if the simple has a reading AT
       THE STATE OF THE CALL, the answer yes forces that reading to be
       a constant. The answer yes alone gives no reading. Nothing of
       the answer no. *)
    g_constant_is_constant :
      forall v : El smp_c,
        gif_returns_ok St v (is_const v)
          (fun s b _ =>
             forall v_m : simple,
               r_simple (Rs s) v = Some v_m ->
               b = true -> exists c : const, v_m = Const c);
    (* The Invalid result is Invalid. *)
    g_create_invalid_is_invalid :
      forall dacc : El dacc_c,
        gif_returns_ok St dacc (create_invalid dacc)
          (fun _ r _ => is_invalid r);
    (* THE KIND OF THE RESULT OF A LOAD with an access kind of values
       reads as the kind of the values. *)
    g_result_kind_of_load :
      forall p : El prim_c,
        load_of_values p ->
        gif_returns_ok St p (result_kind p)
          (fun _ k _ => kind_of k = Value);
    (* THE UNKNOWN TYPE OF A KIND reads, at the state after, as the
       model's unknown type of what the kind reads as. *)
    g_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (ty_unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty = Some (FlambdaTypeGrammar.unknown (kind_of k)));
    (* THE DECLARED FUNCTION RETURNS AS ITS TEXT. From a state with
       [gok] that holds the accumulator, the variable, the kind and
       the term: where the declared function returns a result at a
       state, the text returns, from the same state, WITH THE SAME
       FUEL, at that state, that result as the text has it. ONE WAY,
       OF A RETURN ONLY. *)
    g_create_unknown_as_text :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        greturns_as_text St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r => result_text r)
          (fun _ => create_unknown_text dacc x k term);
    (* The record of a term: its term is the term given. *)
    g_named_of_term :
      forall (mw : El mw_c) (term : El named_c),
        gif_returns_ok St (mw, term) (sn_create mw term)
          (fun _ sn _ => is_term term sn)
  }.

  (* THE INPUTS READ, at one reading: [acc_te] is the typing environment
     that is read of an accumulator. The typing environment of the
     accumulator reads as the environment; the argument reads as
     [arg_m]; the term is a load, by the primitive given, of a simple
     that reads as [arg_m], and it reads as the defining expression
     [d]. *)
  Definition gload_inputs_read
      (R : greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (acc_te : El dacc_c -> El te_c) (dacc : El dacc_c) (term : El named_c)
      (prim : El prim_c) (arg : El smp_c) (tenv : Typing_env.t)
      (arg_m : simple) (d : named) : Prop :=
    r_env R (acc_te dacc) tenv
    /\ r_simple R arg = Some arg_m
    /\ (exists a : El smp_c,
          load_reads term prim a arg_m d /\ r_simple R a = Some arg_m).

  (* THE WHOLE PREMISE OF THE STATEMENT, of the inputs of a call of the
     text and of the state [s] of that call. [d] is the defining
     expression of the [Let]: the model's load that the term reads
     as. *)
  Definition gmutable_load_bound_premise
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : El dacc_c) (term : El named_c) (prim : El prim_c)
      (arg : El smp_c) (x : El bvar_c) (tenv : Typing_env.t)
      (x_m : variable) (arg_m : simple) (d : named) (s : m_state MC)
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
    /\ gmutable_load_claims
    (* the claims of the binding *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the model's values *)
    /\ mutable_load_model_premises good good' tenv x_m d
    (* the state of the call *)
    /\ gok St s
    /\ gheld St s (dacc, term, arg, x)
    /\ gload_inputs_read (Rs s)
         (gaccumulator_te O El_o O1 El_o1 MC dacc_c te_c denv_c dat_c da_text
            text_denv de_te s)
         dacc term prim arg tenv arg_m d
    /\ gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
         bv_name_mode s x x_m.

End Mutable_load_bound_premise.
