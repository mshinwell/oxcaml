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

(* This file defines, over a machine and over codes, the premises of the
   branch [Known_result] of [Unary_int_arith.simplify]
   (Simplify_unary_primitive.v) at the tagged immediates.
   SimplifyUnaryArithKnownJointExample.v gives them on a toy machine, and
   SimplifyUnaryArithKnownStatesSpec.v holds their instances at the machine
   of the text, with statements that relate them to the premises of its
   theorems. README.md explains the terms reading, Rocq text of Simplify,
   over a machine, codes, nest of premises on calls, keeps the states and
   list of record.

   [ganswered_with] and [gknown_start] are the premises on the calls and on
   the state of the call. [gmap_keeps] is the premise on the map of a set.
   [gknown_laws] and [gknown_claims] group unproved assumptions that the
   statements take: three laws of the states and five claims about declared
   calls, each with the text of the field of which it is a copy.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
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

  (* The nest for an answer with the property [known]: [typing_env] is asked
     from the states after [s0] with [gok] that hold [dacc], then [prover]
     from those after the end of that call that hold its inputs. *)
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

  (* At each state after [s] with [gok] that holds [dacc], [tenv] must be a
     reading of what [acc_te] gives: the claims about adding a variable take
     that reading at the state of their call. *)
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

  (* If [g] keeps the states for every number, [map g] keeps them for every
     set. It is a premise because the map of the text is a declared call
     that takes a function, and the list of record has no such call. *)
  Definition gmap_keeps (St : gstates) (num_c set_c : code)
      (map : (El num_c -> m_comp MC (El num_c)) -> El set_c ->
             m_comp MC (El set_c)) : Prop :=
    forall (g : El num_c -> m_comp MC (El num_c)) (set : El set_c),
      (forall a : El num_c, gcall_keeps St a (g a)) ->
      gcall_keeps St set (map g set).

  (* Three of the laws of the states [gstate_laws]
     (SimplifyStateLawsMachineSpec.v), for the readings [Rs]. *)
  Record gknown_laws (St : gstates) (dacc_c te_c ty_c smp_c bvar_c : code)
      (Rs : m_state MC ->
            greadings (El dacc_c) (El te_c) (El ty_c) (El smp_c) (El bvar_c))
      : Prop := {
    (* If a state holds the accumulator and the variable, the lookup of the
       variable's type gives the same answer at a later state. *)
    gkl_variable_follows :
      forall (s s' : m_state MC) (dacc : El dacc_c) (x : El bvar_c),
        gstays St s s' -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s') dacc x = r_type_of_variable (Rs s) dacc x;
    (* A held type has the same reading at a later state. *)
    gkl_type_follows :
      forall (s s' : m_state MC) (t : El ty_c),
        gstays St s s' -> gheld St s t -> r_type (Rs s') t = r_type (Rs s) t;
    (* If a state with [gok] holds the accumulator and the variable, it holds
       any type that the accumulator gives the variable. *)
    gkl_variable_type_held :
      forall (s : m_state MC) (dacc : El dacc_c) (x : El bvar_c)
        (ty : El ty_c),
        gok St s -> gheld St s (dacc, x) ->
        r_type_of_variable (Rs s) dacc x = Some ty -> gheld St s ty
  }.

  (* Each claim concerns returns from a state with [gok] that holds the
     call's inputs. The fields come from [gmakers_claims] and
     [gresult_flags_claims]. *)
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
    (* A result that [spr_create] returns satisfies [result_is] with [term]
       and [dacc], as [g_make_result]. *)
    gkc_result :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => result_is r term dacc);
    (* Its flag is [try_reify], as [g_flag_of_create]. *)
    gkc_flag :
      forall (term : El named_c) (try_reify : bool) (dacc : El dacc_c),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => flag_is r try_reify);
    (* The type that [these] returns has the reading [these_tagged_immediates]
       of the numbers of the set, as [g_type_these]. *)
    gkc_these :
      forall set : El set_c,
        gif_returns_ok St set (these set)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some
                 (FlambdaTypeGrammar.these_tagged_immediates
                    (map (n_value (Ns s')) (n_contents (Ns s') set))));
    (* Both claims assume the readings below, non-bottom [tenv], no type for
       [x] and no alias in [ty_m]. When [must_be_singleton] gives [Some None],
       the new type of [x] has reading [ty_m], as in [g_make_variable]. *)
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
    (* Where [ty_m] shows the one constant [c], that reading is instead
       [this_const c], as [g_make_variable_of_one_constant]. *)
    gkc_variable_one :
      forall (dacc : El dacc_c) (x : El bvar_c) (ty : El ty_c)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaIdentifiers.const),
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
