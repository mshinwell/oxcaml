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

(* CR mshinwell: [definition_nest] asks the two calls of the definition
   of a variable in the order of the compiler's text. It is a predicate
   of these proofs, and not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)


(* This file states, at the declared calls of the Rocq text of Simplify and in
   the form of the states, two groups of contracts that
   SimplifyDefinitionsMachineSpec.v states over a machine: the definition of a
   variable in a typing environment ([definitions_claims]), and the flag
   [try_reify] of the results of [SPR.create] and [SPR.create_unknown]
   ([result_flags_claims]). A statement about the Rocq text takes them in this
   form. The fields of the two records are unproved claims. README.md explains
   the terms reading, contract, over a machine, the form of the states and
   nest of premises on calls. This file follows no file of the compiler.

   The groups restate [definitions] (SimplifyBindingSpec.v), which uses one
   reading at every state, and [result_flags] (SimplifyResultBindsSpec.v),
   which needs no reading. Here each call is asked from the states with [ok]
   that hold its inputs, and [later_ok] also asks that the state come after
   its anchor. [name_kind_claims] (SimplifyNameKindStatesSpec.v) restates the
   other two fields of [definitions].

   The statements, proved in SimplifyDefinitionsStatesProofs.v:
   - [port_bound_variable_reads_after_iff_statement],
     [port_definitions_claims_iff_statement] and
     [port_result_flags_claims_iff_statement]: at [port_machine], each
     instance over a machine is equivalent to the form of the states.
   - [definition_five_give_joined_statement]: five fields of [definitions],
     written in the form of the states, give [def_joined_ok]. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_name Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_debug_uid Flambda_kind Name Name_mode
  Simplified_named Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyDefinitionsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The bound variable                                                    *)
(* ======================================================================== *)

(* From each state with [ok] after [s0] that holds [x]: if [Bound_var.var x]
   returns, the variable has the reading [x_m] at the state after, by [Vs];
   if [Bound_var.name_mode x] returns, it returns the normal mode. This is
   [bound_variable_reads] in the form of the states. *)
Definition bound_variable_reads_after (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : Simplify.decl.Bound_var.t) (x_m : variable)
    : Prop :=
  later_ok St s0 x (Simplify.decl.Bound_var.var x)
    (fun _ v s' => Vs s' v = x_m)
  /\ later_ok St s0 x (Simplify.decl.Bound_var.name_mode x)
       (fun _ mode _ => mode = Simplify.decl.Name_mode.normal).

(* This is [gbound_variable_reads] (SimplifyDefinitionsMachineSpec.v) at
   [port_machine] and the declared calls. *)
Definition port_bound_variable_reads (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : Simplify.decl.Bound_var.t) (x_m : variable)
    : Prop :=
  gbound_variable_reads opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simplify.decl.Bound_var.t) Vs
    Simplify.decl.Name_mode.normal Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode s0 x x_m.

(* [port_bound_variable_reads] and [bound_variable_reads_after] are
   equivalent. *)
Definition port_bound_variable_reads_after_iff_statement : Prop :=
  forall (St : states)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : Simplify.decl.Bound_var.t) (x_m : variable),
    port_bound_variable_reads St Vs s0 x x_m
    <-> bound_variable_reads_after St Vs s0 x x_m.

(* ======================================================================== *)
(* 2. The nest of the definition                                            *)
(* ======================================================================== *)

(* The nest of the two calls that define a variable. If
   [bound_variable_reads_after] holds, [says] must hold on return from
   [T.Typing_env.add_definition] after [Bound_name.create_var], when [te] has
   a reading [tenv] at the second call and [tenv] does not bind [x_m]. *)
Definition definition_nest (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (says :
       ocaml_state -> T.Typing_env.t -> Typing_env.t -> variable ->
       flambda_kind -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (x : Simplify.decl.Bound_var.t) (k : K.t)
    (tenv : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    bound_variable_reads_after St Vs s0 x x_m ->
    later_ok St s0 x (Simplify.decl.Bound_name.create_var x)
      (fun _ the_name s1 =>
         later_ok St s1 (te, the_name, k)
           (T.Typing_env.add_definition te the_name k)
           (fun s te' s' =>
              env_reads (Rs s) te tenv ->
              Typing_env.mem None tenv (Name_var x_m) = false ->
              says s' te' tenv x_m (kind_of k))).

(* The nest with the conclusion that the environment returned has, at the
   state after, a reading that satisfies [holds]. *)
Definition definition_joined (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' tenv x_m kind_m =>
       exists tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv' /\ holds tenv x_m kind_m tenv').

(* The nest with the conclusion that every reading of the environment
   returned, at the state after, satisfies [holds]: the form of the fields
   [definition_ok] to [definition_kept] of [definitions]. *)
Definition definition_every_reading (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' tenv x_m kind_m =>
       forall tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv' -> holds tenv x_m kind_m tenv').

(* The nest with the conclusion that the environment returned has a reading
   at the state after: the form of [definition_answer_reads]. *)
Definition definition_answer_reads_after (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' _ _ _ =>
       exists tenv' : Typing_env.t, env_reads (Rs s') te' tenv').

(* In the form of the states, five fields of [definitions] give
   [def_joined_ok]: if the environment returned has a reading and every
   reading has each property of [definition_holds], some reading has all. *)
Definition definition_five_give_joined_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    definition_answer_reads_after St Rs Vs kind_of ->
    definition_every_reading St Rs Vs kind_of definition_ok_holds ->
    definition_every_reading St Rs Vs kind_of definition_terms_holds ->
    definition_every_reading St Rs Vs kind_of definition_names_holds ->
    definition_every_reading St Rs Vs kind_of definition_kept_holds ->
    definition_joined St Rs Vs kind_of definition_holds.

(* ======================================================================== *)
(* 3. The definition of a variable                                          *)
(* ======================================================================== *)

(* The definition of a variable, in the form of the states. [Vs] gives the
   reading of a variable at a state, and [kind_of] that of a kind, which
   depends on no state. *)
Record definitions_claims (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* A bound variable made by [Bound_var.create] of [v] at the normal mode
     has, after the state where the call returns, the reading that [v] had at
     the state of the call. It restates [bound_variable_created]. *)
  (* Evidence: bound_identifiers/bound_var.ml lines 30 to 35 and 41 make a
     record of the variable and the mode, with its two projections. *)
  def_bound_variable_created_ok :
    forall (v : Simplify.decl.Variable_.t)
      (uid : Simplify.decl.Flambda_debug_uid.t),
      if_returns_ok St (v, uid)
        (Simplify.decl.Bound_var.create v uid
           Simplify.decl.Name_mode.normal)
        (fun s x s' => bound_variable_reads_after St Vs s' x (Vs s v));
  (* For a bound variable with the reading [x_m] after [s0], and an
     environment with a reading [tenv] that does not bind [x_m] at the state
     of the second call: if the two calls of [definition_nest] return, the
     environment returned has, at the state after, a reading with the four
     properties of [definition_holds] (SimplifyDefinitionsMachineSpec.v). A
     valuation that strictly satisfies [tenv] strictly satisfies that
     reading once [x_m] is bound to a value of the kind, and [tags_of_blocks]
     of [tenv] gives it of that reading ([definition_ok_holds]); the reading
     has the simples in terms and the names of [variable_defined]; and it
     keeps [tenv] if [typing_env_fits] holds of [tenv]. *)
  (* Evidence, by part. That the environment returned has a reading: none
     (the head of SimplifyReadingsSpec.v). No valuation lost:
     bound_identifiers/bound_name.ml lines 30 to 31 (the bound name holds the
     variable and its mode); types/env/typing_env.ml lines 714 to 717 and 642
     to 678 (the variable is added to the level, with the unknown type of its
     kind in the cached level, and the types of the other names do not
     change). Simples in terms and names: types/env/typing_env.ml lines 670
     to 673 (the binding is added at the mode of the bound name), and the
     model's [add_variable_definition] (rocq/types/env/FlambdaTypingEnv.v).
     Keeping: the model proves it of its own function, under the same two
     premises ([add_variable_definition_keeps_statement],
     rocq/types/meet/FlambdaMeetEnvSpec.v). For a name that the environment
     binds, the compiler stops only when its checks of invariants are on
     (types/env/typing_env.ml lines 656 to 659). *)
  def_joined_ok : definition_joined St Rs Vs kind_of definition_holds
}.

(* This is [gdefinitions_claims] (SimplifyDefinitionsMachineSpec.v) at
   [port_machine], the codes of the declared types, the readings of each
   state, the declared normal mode and the declared calls. *)
Definition port_definitions_claims (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gdefinitions_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Flambda_debug_uid.t)
    (dcode_of Simplify.decl.Bound_name.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) Vs kind_of
    Simplify.decl.Name_mode.normal Simplify.decl.Bound_var.create
    Simplify.decl.Bound_var.var Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition.

(* [port_definitions_claims] and [definitions_claims] are equivalent. *)
Definition port_definitions_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_definitions_claims St Rs Vs kind_of
    <-> definitions_claims St Rs Vs kind_of.

(* ======================================================================== *)
(* 4. The flag of the results that two makers return                        *)
(* ======================================================================== *)

(* The flag of a [Simplified] result is its field [try_reify]. *)
Definition result_flag_is (r : SPR.t) (flag : bool) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    SPR.try_reify simplified = flag
  | Simplify.decl.Simplified_named.Rewritten _ => True
  end.

(* The flag of a result, in the form of the states. The fields compare the
   compiler's field [try_reify] with a boolean, so they need no reading. *)
Record result_flags_claims (St : states) : Prop := {
  (* If [SPR.create] returns a [Simplified] result, its flag is [try_reify].
     It restates [flag_of_create]. *)
  (* Evidence: simplify/simplify_primitive_result.ml lines 27 to 33. *)
  flag_of_create_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* If [SPR.create_unknown] returns a [Simplified] result, its flag is
     false. It restates [flag_of_create_unknown]. *)
  (* Evidence: simplify/simplify_primitive_result.ml lines 51 to 54, with 27
     to 33. *)
  flag_of_create_unknown_ok :
    forall (dacc : DA.t) (x : Simplify.decl.Bound_var.t) (kind : K.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, kind, term)
        (SPR.create_unknown dacc x kind term)
        (fun _ r _ => result_flag_is r false)
}.

(* This is [gresult_flags_claims] (SimplifyDefinitionsMachineSpec.v) at
   [port_machine], with [result_flag_is]. *)
Definition port_result_flags_claims (St : states) : Prop :=
  gresult_flags_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of Simplify.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of Named.t) result_flag_is SPR.create SPR.create_unknown.

(* [port_result_flags_claims] and [result_flags_claims] are equivalent. *)
Definition port_result_flags_claims_iff_statement : Prop :=
  forall St : states,
    port_result_flags_claims St <-> result_flags_claims St.
