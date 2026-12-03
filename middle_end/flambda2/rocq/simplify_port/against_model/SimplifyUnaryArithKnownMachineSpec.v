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

(* CR mshinwell: [ganswered_with] asks two calls, the typing environment
   of the accumulator and then the prover, in the order of the
   compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* THE PREMISES OF THE BRANCH OF [Known_result] OF THE UNARY ARITHMETIC
   (of [Unary_int_arith.simplify], at the tagged
   immediates) OVER A MACHINE AND OVER CODES, so that its joint Example
   can give them on a toy (SimplifyUnaryArithKnownJointExample.v). The
   instances at the machine of the text and what ties them to the
   unit's premises are in SimplifyUnaryArithKnownStatesSpec.v.
   - [ganswered_with]: THE NEST, for an answer that has a property
     ([known]): the call of the typing environment from the states
     after [s0], the prover from the states after the state at the end
     of that call, and its answer has the property. (The nest of
     the branch of [Need_meet] is the case of the property of being one
     given answer.)
   - [gknown_start]: THE START CONDITION, of the state [s] of the call:
     the environment [tenv] of the model is not bottom; the accumulator
     has no type for the variable at [s]; AT EVERY STATE WITH [gok]
     THAT COMES AFTER [s] AND HOLDS THE ACCUMULATOR, the environment
     that [acc_te] gives of the accumulator there reads as [tenv]; and
     the nest. THE THIRD IS ASKED OF EVERY LATER STATE (as the claims
     of the adding of a variable read it at the state of their call),
     not carried by a law.
   - [gmap_keeps]: THE MAP OF A SET KEEPS THE STATES where its function
     keeps them: the map of the text is a declared call that takes a
     function, and no such call is in the list of record.
   - [gknown_laws]: three of the laws of the states ([gstate_laws]):
     the type of a variable follows the states, the reading of a type
     follows the states, a type that an accumulator has for a variable
     held at a state with [gok] is held.
   - [gknown_claims]: five claims: the result made of a term and its
     flag ([g_make_result] of [gmakers_claims], [g_flag_of_create] of
     [gresult_flags_claims]); the type of the numbers of a set
     ([g_type_these]); the two claims of the adding of a variable
     ([g_make_variable], [g_make_variable_of_one_constant]). Each keeps
     the text of the field of which it is a copy.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyMakersMachineSpec.
Import ListNotations.

Section Unary_arith_known_premises.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Definition ganswered_with (St : gstates) (dacc_c te_c ty_c : code)
      {Answer : Type}
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (known : Answer -> Prop) (dacc : El dacc_c) (arg_ty : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 dacc (typing_env dacc)
      (fun _ te s1 =>
         glater_ok St s1 (te, arg_ty) (prover te arg_ty)
           (fun _ answer _ => known answer)).

  Definition gknown_start (St : gstates) (dacc_c te_c ty_c bvar_c : code)
      {Smp Answer : Type}
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) Smp (El bvar_c))
      (acc_te : m_state MC -> El dacc_c -> El te_c)
      (typing_env : El dacc_c -> m_comp MC (El te_c))
      (prover : El te_c -> El ty_c -> m_comp MC Answer)
      (known : Answer -> Prop) (dacc : El dacc_c) (arg_ty : El ty_c)
      (x : El bvar_c) (tenv : FlambdaTypingEnv.Typing_env.t)
      (s : m_state MC) : Prop :=
    FlambdaTypingEnv.Typing_env.is_bottom tenv = false
    /\ r_type_of_variable (Rs s) dacc x = None
    /\ (forall s' : m_state MC,
          gok St s' -> gstays St s s' -> gheld St s' dacc ->
          r_env (Rs s') (acc_te s' dacc) tenv)
    /\ ganswered_with St dacc_c te_c ty_c typing_env prover known dacc
         arg_ty s.

  Definition gmap_keeps (St : gstates) (num_c set_c : code)
      (map : (El num_c -> m_comp MC (El num_c)) -> El set_c ->
             m_comp MC (El set_c)) : Prop :=
    forall (g : El num_c -> m_comp MC (El num_c)) (set : El set_c),
      (forall a : El num_c, gcall_keeps St a (g a)) ->
      gcall_keeps St set (map g set).

  Record gknown_laws (St : gstates) (dacc_c te_c ty_c smp_c bvar_c : code)
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      : Prop := {
    gkl_variable_follows :
      forall (s s' : m_state MC) (dacc : El dacc_c) (x : El bvar_c),
        gstays St s s' -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s') dacc x = r_type_of_variable (Rs s) dacc x;
    gkl_type_follows :
      forall (s s' : m_state MC) (t : El ty_c),
        gstays St s s' -> gheld St s t -> r_type (Rs s') t = r_type (Rs s) t;
    gkl_variable_type_held :
      forall (s : m_state MC) (dacc : El dacc_c) (x : El bvar_c)
        (ty : El ty_c),
        gok St s -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s) dacc x = Some ty -> gheld St s ty
  }.

  Record gknown_claims (St : gstates)
      (dacc_c te_c ty_c bvar_c named_c num_c set_c : code)
      {Smp Res : Type}
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) Smp (El bvar_c))
      (Ns : m_state MC -> gnumber_readings (El num_c) (El set_c))
      (acc_te : m_state MC -> El dacc_c -> El te_c)
      (result_is : Res -> El named_c -> El dacc_c -> Prop)
      (flag_is : Res -> bool -> Prop)
      (spr_create : El named_c -> bool -> El dacc_c -> m_comp MC Res)
      (these : El set_c -> m_comp MC (El ty_c))
      (add_variable :
         El dacc_c -> El bvar_c -> El ty_c -> m_comp MC (El dacc_c))
      : Prop := {
    gkc_result :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => result_is r term dacc);
    gkc_flag :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => flag_is r try_reify);
    gkc_these :
      forall set : El set_c,
        gif_returns_ok St set (these set)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some
                 (FlambdaTypeGrammar.these_tagged_immediates
                    (map (n_value (Ns s')) (n_contents (Ns s') set))));
    gkc_variable :
      forall (dacc : El dacc_c) (x : El bvar_c) (ty : El ty_c)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
          (fun s dacc' s' =>
             r_env (Rs s) (acc_te s dacc) tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaTypeGrammar.get_alias_opt ty_m = None ->
             FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
             exists ty' : El ty_c,
               r_type_of_variable (Rs s') dacc' x = Some ty'
               /\ r_type (Rs s') ty' = Some ty_m);
    gkc_variable_one :
      forall (dacc : El dacc_c) (x : El bvar_c) (ty : El ty_c)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.const),
        gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
          (fun s dacc' s' =>
             r_env (Rs s) (acc_te s dacc) tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaTypeGrammar.get_alias_opt ty_m = None ->
             FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
             exists ty' : El ty_c,
               r_type_of_variable (Rs s') dacc' x = Some ty'
               /\ r_type (Rs s') ty' = Some (FlambdaTypeGrammar.this_const c))
  }.

End Unary_arith_known_premises.
