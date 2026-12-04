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

(* This file declares two groups of contracts about the unary primitives,
   over a machine whose held values have codes (SimplifyCodesSpec.v), with
   the readings of SimplifyMachineReadingsSpec.v: [gkind_contracts], about
   kinds, and [gunary_binders], about [T.unknown] and [SPR.create_unknown].
   Their fields are unproved claims about the compiler. At the Rocq text of
   Simplify they are [port_kind_contracts] and [port_unary_binders]
   (SimplifyUnaryGroupsStatesSpec.v); [joint_kind_contracts]
   (SimplifyUnaryArithBindsJointExample.v) proves [gkind_contracts] at an
   example machine. README.md explains the terms contract, reading, codes,
   held and over a machine.

   [gif_returns_ok] finds the code of the type of its input through the
   class [Coded], so each input of a call has a type [El] of a code that
   the group takes: [siof_c] in [gkind_contracts], and [dacc_c], [bvar_c],
   [kind_c] and [named_c] in [gunary_binders]. A type that no claim asks
   to be held, such as the answers of [to_kind] and [T.unknown] or a type
   that only the readings interpret, stays an ordinary parameter. This
   file follows no file of the compiler. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

Section Unary_binders_groups.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* The group of the kinds. [kind_reads] maps kinds to the model's kinds.
     For a kind of the compiler's numbers, [kind_of_siof] gives its model
     kind and [siof_reads] its model integer kind, if it has one. *)
  Record gkind_contracts (St : gstates) (siof_c : code)
      {Dacc Te Ty Smp BVar Kind : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (kind_reads : Kind -> FlambdaKindModel.flambda_kind)
      (siof_reads : El siof_c -> option FlambdaKindModel.standard_int)
      (kind_of_siof : El siof_c -> FlambdaKindModel.flambda_kind)
      (k_naked_immediates k_int8s k_int16s k_int32s k_int64s k_nativeints
         : El siof_c)
      (any_naked_int64 : Ty) (to_kind : El siof_c -> m_comp MC Kind)
      : Prop := {
    (* From a state with [gok] that holds its input, if [to_kind]
       ([K.Standard_int_or_float.to_kind]) returns, [kind_reads] maps its
       answer to [kind_of_siof] of the input. Evidence:
       kinds/flambda_kind.ml lines 1327 to 1337. *)
    g_to_kind_int_or_float :
      forall k : El siof_c,
        gif_returns_ok St k (to_kind k)
          (fun _ kind _ => kind_reads kind = kind_of_siof k);
    (* The declared constants for the integer kinds other than tagged
       immediates have the model's integer kind of their module. Evidence:
       simplify/number_adjuncts.ml lines 372, 620, 750, 833, 924 and 1015. *)
    g_kind_naked_immediates :
      siof_reads k_naked_immediates
      = Some FlambdaKindModel.Standard_naked_immediate;
    g_kind_int8s :
      siof_reads k_int8s = Some FlambdaKindModel.Standard_naked_int8;
    g_kind_int16s :
      siof_reads k_int16s = Some FlambdaKindModel.Standard_naked_int16;
    g_kind_int32s :
      siof_reads k_int32s = Some FlambdaKindModel.Standard_naked_int32;
    g_kind_int64s :
      siof_reads k_int64s = Some FlambdaKindModel.Standard_naked_int64;
    g_kind_nativeints :
      siof_reads k_nativeints = Some FlambdaKindModel.Standard_naked_nativeint;
    (* At every state with [gok], the reading of [T.any_naked_int64] is the
       model's unknown type of naked int64s. Evidence:
       types/grammar/type_grammar.ml line 4376 and more_type_creators.ml
       line 30. *)
    g_type_any_naked_int64 :
      forall s : m_state MC,
        gok St s ->
        r_type (Rs s) any_naked_int64
        = Some
            (FlambdaTypeGrammar.unknown
               (FlambdaKindModel.Naked_number
                  FlambdaKindModel.Kind_naked_int64))
  }.

  (* The group of the binders. [kind_reads] maps kinds to the model's
     kinds, and [result_is r term dacc] relates a result to a term and an
     accumulator. At the Rocq text it is [port_result_is]
     (SimplifyUnaryGroupsStatesSpec.v), which compares the terms only for
     simples and primitives. *)
  Record gunary_binders (St : gstates) (dacc_c bvar_c kind_c named_c : code)
      {Te Ty Smp Res : Type}
      (Rs : m_state MC -> greadings (El dacc_c) Te Ty Smp (El bvar_c))
      (kind_reads : El kind_c -> FlambdaKindModel.flambda_kind)
      (result_is : Res -> El named_c -> El dacc_c -> Prop)
      (unknown : El kind_c -> m_comp MC Ty)
      (unknown_then_add :
         El dacc_c -> El bvar_c -> El kind_c -> m_comp MC (El dacc_c))
      (create_unknown :
         El dacc_c -> El bvar_c -> El kind_c -> El named_c -> m_comp MC Res)
      : Prop := {
    (* From a state with [gok] that holds the kind, if [T.unknown] of the
       kind returns, the reading of its answer at the state after is the
       model's unknown type of that kind. Evidence:
       types/grammar/more_type_creators.ml lines 21 to 37. *)
    g_type_unknown :
      forall k : El kind_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* From a state with [gok] that holds the inputs, a property [Q] of
       every return of [unknown_then_add] holds of every return of
       [SPR.create_unknown], with an accumulator [dacc'] that [result_is]
       relates to the result and the term. Evidence:
       simplify/simplify_primitive_result.ml lines 51 to 54, where
       [SPR.create_unknown] calls [T.unknown] and [DA.add_variable], then
       [create] with the flag false, and lines 27 to 33, where [create]
       reads the machine width and writes no table. *)
    g_create_unknown_adds :
      forall (dacc : El dacc_c) (x : El bvar_c) (k : El kind_c)
        (term : El named_c)
        (Q : m_state MC -> El dacc_c -> m_state MC -> Prop),
        gif_returns_ok St (dacc, x, k, term) (unknown_then_add dacc x k) Q ->
        gif_returns_ok St (dacc, x, k, term) (create_unknown dacc x k term)
          (fun s r s' =>
             exists dacc' : El dacc_c, result_is r term dacc' /\ Q s dacc' s')
  }.

End Unary_binders_groups.
