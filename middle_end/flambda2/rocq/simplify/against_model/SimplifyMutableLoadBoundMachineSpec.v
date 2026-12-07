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

(* This file defines [gmutable_load_bound_premise]: the whole premise, as
   one conjunction, of the theorem about [simplify_mutable_block_load]
   (Simplify_unary_primitive.v), a load from a field of a block, with its
   result variable bound. The statement of the theorem, and the premise at
   the Rocq text of Simplify, are in SimplifyMutableLoadBoundStatesSpec.v.
   The premise takes a machine and codes for the types of values that a
   state can hold. README.md explains the terms reading, contract, model
   and Rocq text of Simplify.

   If [Simple.is_const] returns [true], the function calls
   [SPR.create_invalid] on the accumulator. If it returns [false], the
   function calls [P.result_kind'] on the primitive and passes the kind it
   returns to [SPR.create_unknown]. Its text, a Rocq definition
   (Simplify_primitive_result.v lines 91 to 95, and 46 to 57), gives the
   result variable the unknown type of that kind with [DA.add_variable],
   and makes the result of the term with [try_reify] false.

   The premise has the same form as [gblock_set_bound_premise]
   (SimplifyBlockSetBoundMachineSpec.v), with the six unproved claims of
   [gmutable_load_claims] about the calls of the walk. The claims about
   kinds take one reading of a kind, [kind_of]. At [kind_of_compiler], the
   groups [makers] and [block_access] for one reading give the six claims
   with that same reading at every state
   ([landed_give_load_claims_statement]). This file follows no file of the
   compiler. *)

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
  SimplifyBindingMachineSpec SimplifyReturnsAsTextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premises on the model alone                                      *)
(* ======================================================================== *)

(* These are the premises of the theorem on the model alone, for the
   environment [tenv] of the [Let] and the variable [x_m] that it binds to
   [d]: [binds_premises] (SimplifyResultBindsSpec.v) at the kind [Value],
   without the reading of the result variable and without [binding_keeps]. *)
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
  (* The codes of the readings; of a kind; of the machine width, a
     primitive, a term and the result of [Simplified_named.create]; and
     those that the binding needs: a name, a variable, a bound name, an
     environment, and the texts of an accumulator and of an environment. *)
  Context
    (dacc_c te_c ty_c smp_c bvar_c kd_c mw_c prim_c named_c sn_c nm_c vr_c
       bname_c denv_c dat_c det_c : code).
  (* [Res] is the type of the results of the declared functions, and [ResT]
     that of the results of the text of [SPR.create_unknown]. *)
  Context (ND Res ResT Mode : Type).
  (* The readings at each state, the view of the names, and the reading
     [kind_of] of a kind. *)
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
  (* [result_text] gives a result of the declared functions as the text has
     it, and [is_invalid] says that a result is Invalid. [is_term] relates a
     term to a result of [Simplified_named.create]; at the Rocq text of
     Simplify it is [port_is_term]. [load_of_values] says that a primitive
     is a load with an access kind of values. [load_reads term prim a a_m d]
     says that the term is a load of [a] by [prim] and, where [a] has the
     reading [a_m], that the term has the reading [d]. *)
  Context (result_text : Res -> ResT) (is_invalid : Res -> Prop)
    (is_term : El named_c -> El sn_c -> Prop)
    (load_of_values : El prim_c -> Prop)
    (load_reads :
       El named_c -> El prim_c -> El smp_c -> simple -> named -> Prop).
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
  (* The calls of the walk: whether a simple is a constant; the Invalid
     result; the kind of the result of a primitive; the unknown type of a
     kind; the declared function that makes the result with the unknown
     type, and its text; and [Simplified_named.create]. *)
  Context (is_const : El smp_c -> m_comp MC bool)
    (create_invalid : El dacc_c -> m_comp MC Res)
    (result_kind : El prim_c -> m_comp MC (El kd_c))
    (ty_unknown : El kd_c -> m_comp MC (El ty_c))
    (create_unknown :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC Res)
    (create_unknown_text :
       El dacc_c -> El bvar_c -> El kd_c -> El named_c -> m_comp MC ResT)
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

  (* The claims about the calls of the walk. *)
  Record gmutable_load_claims : Prop := {
    (* From a state with [gok] that holds [v], if [is_const v] returns
       [true] and [v] has a reading at that state, the reading is a
       constant. *)
    g_constant_is_constant :
      forall v : El smp_c,
        gif_returns_ok St v (is_const v)
          (fun s b _ =>
             forall v_m : simple,
               r_simple (Rs s) v = Some v_m ->
               b = true -> exists c : const, v_m = Const c);
    (* From a state with [gok] that holds the accumulator, if
       [create_invalid] returns a result, the result is Invalid. *)
    g_create_invalid_is_invalid :
      forall dacc : El dacc_c,
        gif_returns_ok St dacc (create_invalid dacc)
          (fun _ r _ => is_invalid r);
    (* From a state with [gok] that holds a load [p] with an access kind of
       values, if [result_kind p] returns a kind, its reading is [Value]. *)
    g_result_kind_of_load :
      forall p : El prim_c,
        load_of_values p ->
        gif_returns_ok St p (result_kind p)
          (fun _ k _ => kind_of k = Value);
    (* From a state with [gok] that holds [k], if [ty_unknown k] returns a
       type, the type has, at the state where it returns, the reading
       [FlambdaTypeGrammar.unknown (kind_of k)]. *)
    g_type_unknown :
      forall k : El kd_c,
        gif_returns_ok St k (ty_unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty = Some (FlambdaTypeGrammar.unknown (kind_of k)));
    (* If the declared function returns a result at a state [s'] from a
       state with [gok] that holds the accumulator, the variable, the kind
       and the term, its text returns that result as the text has it at
       [s'], from the same state with the same fuel ([greturns_as_text]). *)
    g_create_unknown_as_text :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kd_c)
        (term : El named_c),
        greturns_as_text St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun _ r => result_text r)
          (fun _ => create_unknown_text dacc x k term);
    (* From a state with [gok] that holds the width and the term, if
       [sn_create] returns [sn], then [is_term term sn] holds. *)
    g_named_of_term :
      forall (mw : El mw_c) (term : El named_c),
        gif_returns_ok St (mw, term) (sn_create mw term)
          (fun _ sn _ => is_term term sn)
  }.

  (* The inputs have readings under [R]: the typing environment that
     [acc_te] gives the accumulator has [tenv] as a reading, the argument
     has the reading [arg_m], and [load_reads term prim a arg_m d] holds for
     some simple [a] with the reading [arg_m]. *)
  Definition gload_inputs_read
      (R : greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      (acc_te : El dacc_c -> El te_c) (dacc : El dacc_c) (term : El named_c)
      (prim : El prim_c) (arg : El smp_c) (tenv : Typing_env.t)
      (arg_m : simple) (d : named) : Prop :=
    r_env R (acc_te dacc) tenv
    /\ r_simple R arg = Some arg_m
    /\ (exists a : El smp_c,
          load_reads term prim a arg_m d /\ r_simple R a = Some arg_m).

  (* The whole premise of the theorem, for the inputs of a call of the
     text and the state [s] of that call. [d] is the defining expression of
     the [Let]: the model's load, which is a reading of the term. *)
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
    (* the model alone *)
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
