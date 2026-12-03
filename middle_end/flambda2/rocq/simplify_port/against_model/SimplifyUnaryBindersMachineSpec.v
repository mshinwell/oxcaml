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

(* THE GROUPS OF THE KINDS AND OF THE BINDERS OF THE UNARY PRIMITIVES,
   OVER A MACHINE AND OVER CODES. MACHINE FORMS: NOTHING IS PROVED
   HERE. The two groups [gkind_contracts] and [gunary_binders] of an
   earlier draft of these proofs that is not in this tree, stated again
   under the same names, over a machine whose held values have codes
   (SimplifyCodesSpec.v), with the readings of SimplifyMachineReadingsSpec.v.
   Their instances at Simplify's Rocq text are NOT here: they are
   [port_kind_contracts] and [port_unary_binders] of
   SimplifyUnaryGroupsStatesSpec.v. [joint_kind_contracts] of
   SimplifyUnaryArithBindsJointExample.v proves [gkind_contracts] at an
   example machine.

   THE CODES. [gif_returns_ok St x m Q] finds the code of the type of
   [x] from its text. So EVERY TYPE OF AN INPUT OF A CALL OF A GROUP IS
   [El] OF A CODE THAT THE GROUP TAKES: in [gkind_contracts] the kind of
   the compiler's numbers ([siof_c]); in [gunary_binders] the
   accumulator, the bound variable, the kind and the term ([dacc_c],
   [bvar_c], [kind_c], [named_c]). A TYPE THAT NO CLAIM ASKS TO BE HELD
   stays an ordinary type that the group takes: an answer that no call
   of the group is given (the kind answered by [to_kind], the type
   answered by [T.unknown], a result), and the types that the readings
   only read. An instance may give such a type as the [El] of a code.
   No call of a group takes a function as an input; no field quantifies
   over an instance of the class of the codes.

   NO CALL AFTER ANOTHER. No field of the two groups asks a call on
   what another call answered: [g_create_unknown_adds] is of the ONE
   composite call [unknown_then_add] and of [SPR.create_unknown], each
   from the same state. So no field takes [glater_ok], and THE FIELDS
   KEEP THE TEXT OF THE EARLIER DRAFT, but for the types ([El] of a
   code where a type stood). Each field is a claim about the
   compiler, as the field of the earlier draft of which it is the new
   form; its evidence is that of that field.

   No field says that a call keeps the states.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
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

  (* THE GROUP OF THE KINDS. The pieces of structure: what a kind reads
     as ([kind_reads]), the model's integer kind of a kind of the
     compiler's numbers ([siof_reads]), and the model's kind of it
     ([kind_of_siof]). *)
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
    (* [K.Standard_int_or_float.to_kind] ([to_kind]), from a state with
       [gok] that holds the input kind, answers a kind that reads as
       [kind_of_siof] of its input. *)
    (* ASSUMED. As the landed [to_kind_int_or_float] (kinds/flambda_kind.ml
       1327 to 1337; tested of the landed form on each of the nine
       constructors, outside this tree). It reads no table. MAY FAIL IF
       the function reads a state that a run changes. *)
    g_to_kind_int_or_float :
      forall k : El siof_c,
        gif_returns_ok St k (to_kind k)
          (fun _ kind _ => kind_reads kind = kind_of_siof k);
    (* The kinds of the modules of the integers other than the tagged
       immediates: the model's integer kind of each. *)
    (* ASSUMED. As the landed [kind_naked_immediates] to
       [kind_nativeints] (simplify/number_adjuncts.ml 372, 620, 750,
       833, 924 and 1015; tested of the landed form, outside this
       tree). No call. MAY FAIL IF a declared constant is another
       constructor. *)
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
    (* [T.any_naked_int64] reads, at every state with [gok], as the
       model's unknown type of the naked [int64]s. *)
    (* ASSUMED. As the landed [type_any_naked_int64]
       (types/grammar/type_grammar.ml 4376; more_type_creators.ml 30;
       tested of the landed form, outside this tree). It holds no
       identifier. MAY FAIL IF the reading at a state reads a constant
       type through a table. *)
    g_type_any_naked_int64 :
      forall s : m_state MC,
        gok St s ->
        r_type (Rs s) any_naked_int64
        = Some
            (FlambdaTypeGrammar.unknown
               (FlambdaKindModel.Naked_number
                  FlambdaKindModel.Kind_naked_int64))
  }.

  (* THE GROUP OF THE BINDERS. The pieces of structure: what a kind reads
     as, and what a result of a simplification is ([result_is]). [result_is]
     is left abstract; the group requires it in the return conditions below.
     Its instance [port_result_is] requires a Simplified/Ok result, the
     named accumulator and [is_the_term] of the given term. That predicate
     compares Simple and Prim; for the other three forms of Named.t it is
     True. *)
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
    (* [T.unknown] of a kind, from a state with [gok] that holds the input
       kind: a type that reads, at the state after, as the model's unknown
       type of that kind. *)
    (* ASSUMED. As the landed [type_unknown]
       (types/grammar/more_type_creators.ml 21 to 37; tested of the
       landed form at the 15 kinds, outside this tree). MAY FAIL IF the
       type made is read through a table that the reading at the state
       after does not follow. *)
    g_type_unknown :
      forall k : El kind_c,
        gif_returns_ok St k (unknown k)
          (fun _ ty s' =>
             r_type (Rs s') ty
             = Some (FlambdaTypeGrammar.unknown (kind_reads k)));
    (* [SPR.create_unknown] is, from a state, the composite call of its
       text and then the making of the result, which keeps the state:
       what the composite answers, the result is made of. *)
    (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54
       ([T.unknown] of the kind, [DA.add_variable] of the variable with
       that type, then [create] of the term with that accumulator and
       the flag false) and 27 to 33 ([create] puts the accumulator and
       [Ok] of the term in the result; it reads the machine width of the
       environment and writes no table). Tested of the landed form
       ([create_unknown_adds]: 3300 calls, outside this tree). MAY FAIL
       IF [create] writes a table (then the state after the composite is
       not the state after [SPR.create_unknown]), or if the two calls of
       [T.unknown] (the composite's and the function's own) give two
       types that read apart. *)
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
