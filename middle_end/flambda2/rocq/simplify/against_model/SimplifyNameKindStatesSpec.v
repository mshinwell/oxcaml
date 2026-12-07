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


(* This file states, at the Rocq text of Simplify, two contracts that
   several groups of contracts take from here: the name that [Name.var]
   gives a variable, and the kind that [T.kind] gives a type. They are the
   fields [variable_name] and [kind_of_type] of the group [definitions]
   (SimplifyBindingSpec.v), written in the form of the states: each is asked
   from the states with [ok] that hold the input of the call. Both fields
   take the reading of the input at the state of the call; only the name
   that [Name.var] returns has its reading at the state after the call.
   README.md explains the terms contract, reading, Rocq text of Simplify,
   the form of the states, over a machine, [ok] and held.

   [name_kind_claims] is the group; its fields are unproved claims.
   [port_name_kind_claims] is the group [gname_kind_claims] of
   SimplifyNameKindMachineSpec.v taken at the machine of the text, and
   [port_name_kind_claims_iff_statement] states that the two are
   equivalent. The proof is in SimplifyNameKindStatesProofs.v. The file
   follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Flambda2_types Flambda_kind Name Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyNameKindMachineSpec.
Import ListNotations.

(* The two contracts in the form of the states. [tnm] is a view of the
   table of names, [nmr] relates its descriptions to names of the model, [Vs]
   gives the reading of a variable at a state, and [kind_of] gives the
   reading of a kind. A kind holds no identifier, so [kind_of] does not
   depend on the state. *)
Record name_kind_claims (St : states) (Rs : ocaml_state -> readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* The name that [Name.var] returns has a reading at the state after the
     call, through [tnm] and [nmr] ([reads_at]): the model's name of the
     variable that [Vs] gives at the state of the call. In the compiler the
     name of a variable is the variable (identifiers/int_ids.ml, line 645). *)
  variable_name_ok :
    forall v : Simplify.decl.Variable_.t,
      if_returns_ok St v (Simplify.decl.Name.var v)
        (fun s nm s' => reads_at tnm nmr s' nm (Name_var (Vs s v)));
  (* If the type has the reading [ty_m] at the state of the call, [kind_of]
     maps the kind that [T.kind] returns to the kind of [ty_m]. The compiler
     takes the kind from the head of the type (types/grammar/type_grammar.ml,
     lines 3851 to 3866). *)
  kind_of_type_ok :
    forall (ty : T.t) (ty_m : flambda_type),
      if_returns_ok St ty (T.kind ty)
        (fun s k _ =>
           type_reads (Rs s) ty ty_m ->
           kind_of k = FlambdaTypeGrammar.kind ty_m)
}.

(* The group [gname_kind_claims] at the machine of the text, the codes of
   the declared types, the readings of each state and the declared calls. *)
Definition port_name_kind_claims (St : states)
    (Rs : ocaml_state -> readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gname_kind_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.t) (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) tnm nmr Vs kind_of
    Simplify.decl.Name.var T.kind.

(* [port_name_kind_claims] holds exactly when [name_kind_claims] holds. *)
(* CR-someday mshinwell: [port_name_kind_claims] is not derived here from
   [definitions] (SimplifyBindingSpec.v). *)
Definition port_name_kind_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (ND : Type)
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_name_kind_claims St Rs tnm nmr Vs kind_of
    <-> name_kind_claims St Rs tnm nmr Vs kind_of.
