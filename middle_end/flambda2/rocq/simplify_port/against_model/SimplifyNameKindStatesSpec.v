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


(* THE NAME OF A VARIABLE AND THE KIND OF A TYPE AT SIMPLIFY'S ROCQ
   TEXT, ASKED FROM THE STATES: the group of
   SimplifyNameKindMachineSpec.v, which is over a machine and over
   codes, said here of the declared calls and the declared types.
   THE TWO CLAIMS ARE STATED HERE ONCE, for every group that needs
   one of them.

   WHAT IS HERE.
   1. THE GROUP IN THE FORM OF THE STATES ([name_kind_claims]): a
      Record over a record of states [St] whose fields are written
      with [if_returns_ok] of SimplifyStatesSpec.v, at the declared
      calls. THIS IS THE FORM THAT A STATEMENT ABOUT THE ROCQ TEXT
      TAKES.
   2. THE INSTANCE OF THE GROUP OVER A MACHINE
      ([port_name_kind_claims]): at the machine of the text, the
      codes of the declared types, the readings of each state and the
      declared calls.
   3. THE EQUIVALENCE, as a statement: the instance holds exactly
      where the group in the form of the states holds. Its proof is
      in SimplifyNameKindStatesProofs.v. It says that the two ways of
      writing are one claim at the Rocq text; it says nothing of
      whether the claim is true.

   WHAT A FIELD ASKS. A landed field (the group [definitions] of
   SimplifyBindingSpec.v) is asked at every state, with one reading of
   names and of variables. Here a field is asked from the states with
   [ok] that hold the input; the input is read AT THE STATE OF THE
   CALL and the answer AT THE STATE AFTER. A NAME IS READ THROUGH A
   VIEW OF ITS TABLE ([tnm] and [nmr]): it reads at a state as a name
   of the model where the table of that state gives it a description
   that [nmr] reads as that name ([reads_at]). A variable is read by
   [Vs], at a state. A kind holds no identifier: [kind_of] is of no
   state. Neither field says that the answer is new at the state
   after. The landed group stays as it is.

   THE EVIDENCE. Each field has the comment of evidence of the landed
   field of which it is the new form (ASSUMED; what was read; what was
   tested). THAT EVIDENCE WAS GATHERED FOR A READING THAT IS NOT OF A
   STATE. [variable_name_ok] MAY FAIL IF the readings at a state do
   not read a name or a variable through the tables of that state.
   NOTHING HERE IS PROVED OF THE COMPILER.

   WHAT IS NOT HERE: a theorem of a unit; an Example; the laws of the
   states; a statement that the landed group gives the instance.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Flambda2_types Flambda_kind Name Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
From SimplifyPortAgainstModel Require Export SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyNameKindMachineSpec.
Import ListNotations.

(* THE TWO CLAIMS, IN THE FORM OF THE STATES. THE CLAIMS ARE ASSUMED,
   NOT PROVED. [tnm] and [nmr] are the view of the table of names and
   the reading of a description of it; [Vs] is the reading of a
   variable at a state; [kind_of] is the reading of a kind. *)
Record name_kind_claims (St : states) (Rs : ocaml_state -> readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* The name of a variable reads, at the state after, through the
     view of the names, as the model's name of what the variable read
     as at the state of the call. The landed [variable_name]. *)
  (* ASSUMED. Read: identifiers/int_ids.ml 645 (the name of a variable
     is the variable). Tested: [Name.var] on 300 variables of 15
     kinds: none fails. NOT OBSERVED: a reading of a name through a
     table of a state. *)
  variable_name_ok :
    forall v : SimplifyPort.decl.Variable_.t,
      if_returns_ok St v (SimplifyPort.decl.Name.var v)
        (fun s nm s' => reads_at tnm nmr s' nm (Name_var (Vs s v)));
  (* The kind of a type that reads, at the state of the call, reads as
     the model's kind of the type. The landed [kind_of_type]. *)
  (* ASSUMED. Read: types/grammar/type_grammar.ml 3851 to 3866 (by the
     head of the type). Tested: [T.kind] on 7962 types that read: none
     fails. *)
  kind_of_type_ok :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.kind ty)
        (fun s k _ =>
           type_reads (Rs s) ty ty_m ->
           kind_of k = FlambdaTypeGrammar.kind ty_m)
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the readings of each state and the
   declared calls. *)
Definition port_name_kind_claims (St : states)
    (Rs : ocaml_state -> readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gname_kind_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) tnm nmr Vs kind_of
    SimplifyPort.decl.Name.var T.kind.

(* The instance is the group in the form of the states. *)
Definition port_name_kind_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (ND : Type)
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_name_kind_claims St Rs tnm nmr Vs kind_of
    <-> name_kind_claims St Rs tnm nmr Vs kind_of.
