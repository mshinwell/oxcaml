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


(* THE NAME OF A VARIABLE AND THE KIND OF A TYPE, OVER A MACHINE AND
   OVER CODES: two claims that more than one group of claims about
   the compiler's calls stated, each under its own name, STATED HERE
   ONCE ([gname_kind_claims], 2 fields). A group that needs one of
   the two takes this group and states neither again. They are the
   fields [variable_name] and [kind_of_type] of the landed group
   [definitions] (SimplifyBindingSpec.v), as a group over a machine
   (SimplifyMachineSpec.v) whose held values have codes
   (SimplifyCodesSpec.v). The landed group stays as it is.

   WHAT A CLAIM IS ASKED OF. A landed claim is asked at every state,
   with one reading of names and of variables. Here a claim is asked
   only from a state of the record of states given that holds the
   input of the call; THE INPUT IS READ AT THE STATE OF THE CALL AND
   THE ANSWER AT THE STATE AFTER. A NAME IS READ THROUGH A VIEW OF ITS
   TABLE ([tnm] and [nmr]): it reads at a state as a name of the model
   where the table of that state gives it a description that [nmr]
   reads as that name ([greads_at]). A variable is read by [Vs], at a
   state. A kind holds no identifier: [kind_of] is of no state.

   THE CODES. The input of each call is [El] of a code that the group
   takes (a variable; a type), and the kind answered is [El] of a
   code. The type of a name is an ordinary type: neither claim asks a
   name to be held. A group that holds names gives [El] of its code of
   names for it.

   NOTHING HERE IS PROVED OF THE COMPILER. Each field is a claim, as
   the landed field of which it is the new form. [g_variable_name_ok]
   MAY FAIL IF the readings at a state do not read a name or a
   variable through the tables of that state. Neither field says that
   the answer is new at the state after: a value that a call returns
   may be held already. THE INSTANCE AT SIMPLIFY'S ROCQ TEXT is in
   SimplifyNameKindStatesSpec.v.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* THE TWO CLAIMS, over a machine. The three codes are those of a
   type, of a variable and of a kind. [tnm] and [nmr] are the view of
   the table of names and the reading of a description of it; [Vs] is
   the reading of a variable at a state; [kind_of] is the reading of a
   kind. The calls: the name of a variable; the kind of a type. *)
Record gname_kind_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (ty_c vr_c kd_c : code O O1)
    {Dacc Te Smp BVar Nm ND : Type}
    (Rs : m_state MC ->
          greadings Dacc Te (El El_o El_o1 ty_c) Smp BVar)
    (tnm : gtable_view MC Nm ND) (nmr : ND -> name -> Prop)
    (Vs : m_state MC -> El El_o El_o1 vr_c -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind)
    (name_var : El El_o El_o1 vr_c -> m_comp MC Nm)
    (type_kind : El El_o El_o1 ty_c -> m_comp MC (El El_o El_o1 kd_c))
    : Prop := {
  (* The name of a variable reads, AT THE STATE AFTER and through the
     view of the table of names, as the model's name of what the
     variable read as at the state of the call. The landed
     [variable_name]. *)
  g_variable_name_ok :
    forall v : El El_o El_o1 vr_c,
      gif_returns_ok St v (name_var v)
        (fun s nm s' => greads_at tnm nmr s' nm (Name_var (Vs s v)));
  (* The kind of a type that reads, at the state of the call, reads as
     the model's kind of the type. The landed [kind_of_type]. *)
  g_kind_of_type_ok :
    forall (ty : El El_o El_o1 ty_c) (ty_m : flambda_type),
      gif_returns_ok St ty (type_kind ty)
        (fun s k _ =>
           r_type (Rs s) ty = Some ty_m ->
           kind_of k = FlambdaTypeGrammar.kind ty_m)
}.
