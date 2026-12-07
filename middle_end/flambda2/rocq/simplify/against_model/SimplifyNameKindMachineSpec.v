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


(* This file declares [gname_kind_claims], two contracts about calls of the
   compiler: the name of a variable, and the kind of a type. They are stated
   over a machine (SimplifyMachineSpec.v) whose held values have codes
   (SimplifyCodesSpec.v), and they are the forms over a machine of the fields
   [variable_name] and [kind_of_type] of the group [definitions]
   (SimplifyBindingSpec.v). A group of contracts that needs either claim
   takes this group. README.md explains the terms reading, contract, over a
   machine, held and codes.

   Both fields are unproved claims. Each is asked only from the states with
   [gok] that hold the input of the call ([gif_returns_ok]). Both claims use
   the state of the call to interpret the input; only the name claim uses
   the state after. A name has a reading at a state through the view [tnm]
   of its table and the reading [nmr] of a description in that table
   ([greads_at]). The instance at the Rocq text of Simplify is in
   SimplifyNameKindStatesSpec.v.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* The three codes are those of a type, a variable and a kind. [Vs] gives
   the reading of a variable at a state; [kind_of] gives the reading of a
   kind and takes no state. [name_var] and [type_kind] are the two calls. *)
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
  (* Where [name_var v], called at the state [s], returns a name, the name
     has at the state after, through [tnm] and [nmr], the reading
     [Name_var (Vs s v)]. The claim can fail if the readings at a state do
     not interpret a name or a variable through the tables of that state. *)
  g_variable_name_ok :
    forall v : El El_o El_o1 vr_c,
      gif_returns_ok St v (name_var v)
        (fun s nm s' => greads_at tnm nmr s' nm (Name_var (Vs s v)));
  (* Where [type_kind ty] returns a kind [k], if [ty] has the reading [ty_m]
     at the state of the call, [kind_of k] is the kind of [ty_m]. *)
  g_kind_of_type_ok :
    forall (ty : El El_o El_o1 ty_c) (ty_m : flambda_type),
      gif_returns_ok St ty (type_kind ty)
        (fun s k _ =>
           r_type (Rs s) ty = Some ty_m ->
           kind_of k = FlambdaTypeGrammar.kind ty_m)
}.
