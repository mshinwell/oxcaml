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

(* CR mshinwell: The field [g_type_tagged_zero] of [gblock_set_claims]
   asks for two calls, the number 0 at a width and then the type of one
   tagged immediate, in the order in which the compiler's text of
   [SPR.create_unit] makes them. It is a predicate written for these
   proofs, not a transcription of that text as a function (PROVENANCE.md
   has the row). This file has the MIT header of an original file: are
   more credits owed? *)

(* This file defines [gblock_set_bound_premise]: the whole premise, as one
   conjunction, of the theorem about [simplify_block_set]
   (Simplify_binary_primitive.v), a store to a field of a block, with its
   result variable bound. The statement of the theorem, and the premise at
   the Rocq text of Simplify, are in SimplifyBlockSetBoundStatesSpec.v.
   Here the premise is stated over a machine (SimplifyMachineSpec.v) whose
   values have types given by codes (SimplifyCodesSpec.v); the record of
   states [St] says which states have [gok], which values a state holds,
   and which states come after another. README.md explains the terms
   reading, contract, model and Rocq text of Simplify.

   [simplify_block_set] makes one declared call, [SPR.create_unit]. Its text,
   a Rocq definition (Simplify_primitive_result.v lines 77 to 88, and 46 to
   57), makes the number 0 at the machine width and the type of that tagged
   immediate, gives the result variable that type with [DA.add_variable], and
   makes the result of the term with [try_reify] false.

   The premise has the same form as [gphys_bound_premise]
   (SimplifyPhysBoundMachineSpec.v). It contains the laws by which
   readings follow the states; the laws that a state with [gok] that holds
   an accumulator or an environment holds its text; the claims that the
   binding of the result variable takes, as in [gbinding_premise]
   (SimplifyBindingMachineSpec.v); the three unproved claims of
   [gblock_set_claims]; premises on the model alone; and conditions on the
   state of the call. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsMachineSpec
  SimplifyValueTextsMachineSpec SimplifyNameKindMachineSpec
  SimplifyDefinitionsMachineSpec SimplifyEquationClaimsSpec
  SimplifyBindingMachineSpec SimplifyReturnsAsTextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises on the model alone                                      *)
(* ======================================================================== *)

(* The premises of the theorem on the model alone, for the environment
   [tenv] of the [Let] and the variable [x_m] that it binds to [d]. They
   are [binds_premises] (SimplifyResultBindsSpec.v) at the kind [Value],
   without the reading of the result variable and without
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
(* 2. The claims, the inputs and the whole premise                         *)
(* ======================================================================== *)

Section Block_set_bound_premise.

  Context (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine).

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Context (St : gstates).
  (* The codes of the readings; of a kind; of the machine width, a number,
     a term and the result of [Simplified_named.create]; and those that the
     binding needs: a name, a variable, a bound name, an environment, and
     the texts of an accumulator and of an environment. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c imm_c named_c sn_c nm_c vr_c
       bname_c denv_c dat_c det_c : code).
  (* [Res] is the type of the results of the declared function, and [ResT]
     that of the results of its text. *)
  Context (ND Res ResT Mode : Type).
  (* The readings at each state, and the view of the names. *)
  Context
    (Rs : m_state MC ->
          greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
    (tnm : gtable_view MC (El nm_c) ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El vr_c -> variable)
    (kind_of : El kd_c -> flambda_kind).
  (* The normal name mode. *)
  Context (normal : Mode).
  (* The texts, Rocq values, of an accumulator and of an environment at a
     state; the environment of the text of an accumulator; and the typing
     environment of an environment, through its text at a state. *)
  Context (da_text : m_state MC -> El dacc_c -> El dat_c)
    (de_text : m_state MC -> El denv_c -> El det_c)
    (text_denv : El dat_c -> El denv_c)
    (de_te : m_state MC -> El denv_c -> El te_c).
  (* [result_text] gives a result of the declared function as its text has
     it. [is_term] relates a term to a result of [Simplified_named.create];
     at the Rocq text of Simplify it is [port_is_term]. [store_reads] says
     that a term is a store on two simples and, where these have the given
     readings, that it has the given defining expression as a reading. *)
  Context (result_text : Res -> ResT)
    (is_term : El named_c -> El sn_c -> Prop)
    (store_reads :
       El named_c -> El smp_c -> El smp_c -> simple -> simple -> named ->
       Prop).
  (* The calls named by the claims of text of the binding, and the texts
     of [DA.add_variable] and [DE.add_variable]. *)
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
  (* The declared function and its text, and the calls that the text
     makes: the number 0 at a width, the type of one tagged immediate, and
     [Simplified_named.create]. *)
  Context
    (create_unit : El dacc_c -> El bvar_c -> El named_c -> m_comp MC Res)
    (create_unit_text :
       El dacc_c -> El bvar_c -> El named_c -> m_comp MC ResT)
    (zero : El mw_c -> m_comp MC (El imm_c))
    (type_of_tagged : El imm_c -> m_comp MC (El ty_c))
    (sn_create : El mw_c -> El named_c -> m_comp MC (El sn_c)).
  (* The calls named by the claims of the binding. *)
  Context (name_var : El vr_c -> m_comp MC (El nm_c))
    (type_kind : El ty_c -> m_comp MC (El kd_c))
    (bv_var : El bvar_c -> m_comp MC (El vr_c))
    (bv_name_mode : El bvar_c -> m_comp MC Mode)
    (create_var : El bvar_c -> m_comp MC (El bname_c))
    (add_definition :
       El te_c -> El bname_c -> El kd_c -> m_comp MC (El te_c))
    (add_equation : El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c)).

  (* The claims about the calls of [create_unit] and of its text. *)
  Record gblock_set_claims : Prop := {
    (* If the declared function returns a result at a state [s'] from a
       state with [gok] that holds the accumulator, the variable and the
       term, its text returns that result as the text has it at [s'], from
       the same state with the same fuel ([greturns_as_text]). *)
    g_create_unit_as_text :
      forall (dacc : El dacc_c) (x : El bvar_c) (term : El named_c),
        greturns_as_text St (dacc, x, term) (create_unit dacc x term)
          (fun _ r => result_text r)
          (fun _ => create_unit_text dacc x term);
    (* From a state with [gok] that holds [mw], if [zero mw] returns [i] at
       a state [s'], then from each state with [gok] after [s'] that holds
       [i], if [type_of_tagged i] returns a type, that type has the reading
       [this_tagged_immediate 0] at the state where it returns. *)
    g_type_tagged_zero :
      forall mw : El mw_c,
        gif_returns_ok St mw (zero mw)
          (fun _ i s' =>
             glater_ok St s' i (type_of_tagged i)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty = Some (this_tagged_immediate 0%Z)));
    (* From a state with [gok] that holds the width and the term, if
       [sn_create] returns [sn], then [is_term term sn] holds. *)
    g_named_of_term :
      forall (mw : El mw_c) (term : El named_c),
        gif_returns_ok St (mw, term) (sn_create mw term)
          (fun _ sn _ => is_term term sn)
  }.

  (* The inputs have readings under [R]: the typing environment that
     [acc_te] gives the accumulator has [tenv] as a reading, and [term] has
     [d] as a reading and is a store on two simples with readings. *)
  Definition gblock_set_inputs_read
      (R : greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (acc_te : El dacc_c -> El te_c) (dacc : El dacc_c) (term : El named_c)
      (tenv : Typing_env.t) (d : named) : Prop :=
    r_env R (acc_te dacc) tenv
    /\ (exists (block new : El smp_c) (block_m new_m : simple),
          store_reads term block new block_m new_m d
          /\ r_simple R block = Some block_m
          /\ r_simple R new = Some new_m).

  (* The whole premise of the theorem, for the inputs of a call of the
     text and the state [s] of that call. [d] is the defining expression of
     the [Let]: the model's store, which is a reading of the term. *)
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
    (* the claims about [create_unit] *)
    /\ gblock_set_claims
    (* the claims of the binding *)
    /\ gname_kind_claims O El_o O1 El_o1 MC St ty_c vr_c kd_c Rs tnm nmr Vs
         kind_of name_var type_kind
    /\ gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs
         Vs kind_of normal bv_var bv_name_mode create_var add_definition
         definition_holds
    /\ gequation_claims O El_o O1 El_o1 MC St te_c nm_c ty_c Rs tnm nmr
         add_equation
    (* the model alone *)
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
