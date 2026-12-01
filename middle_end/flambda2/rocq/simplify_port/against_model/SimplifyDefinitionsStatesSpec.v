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


(* THE DEFINITION OF A VARIABLE AND THE FLAG OF A RESULT AT SIMPLIFY'S
   ROCQ TEXT, ASKED FROM THE STATES: the two groups of
   SimplifyDefinitionsMachineSpec.v, which are over a machine and over
   codes, said here of the declared calls and the declared types.

   WHAT IS HERE.
   1. The reading of a bound variable from the states after one state
      ([bound_variable_reads_after]), its instance over a machine
      ([port_bound_variable_reads]), and the statement that the two
      are one.
   2. The nest of the two calls of the definition, in the form of the
      states ([definition_nest]), and what is said along it: there is
      one reading with a property ([definition_joined]); every reading
      has a property ([definition_every_reading]); there is a reading
      ([definition_answer_reads_after]).
   3. EACH GROUP IN THE FORM OF THE STATES ([definitions_claims],
      [result_flags_claims]): a Record over a record of states [St]
      whose fields are written with [if_returns_ok] and [later_ok] of
      SimplifyStatesSpec.v, at the declared calls. THIS IS THE FORM
      THAT A STATEMENT ABOUT THE ROCQ TEXT TAKES.
   4. EACH INSTANCE OF THE GROUP OVER A MACHINE
      ([port_definitions_claims], [port_result_flags_claims]): at the
      machine of the text, the codes of the declared types, the
      readings of each state and the declared calls.
   5. THE STATEMENTS, whose proofs are in
      SimplifyDefinitionsStatesProofs.v: each instance holds exactly
      where the group in the form of the states holds; and the five
      fields of the form before, in the form of the states, give the
      one field of the definition. The equivalences say that the two
      ways of writing are one claim at the Rocq text; they say nothing
      of whether the claim is true.

   TWO FIELDS OF THE LANDED GROUP [definitions] ARE NOT HERE: the name
   of a variable ([variable_name]) and the kind of a type
   ([kind_of_type]). They are stated once, for every group that needs
   them, in SimplifyNameKindStatesSpec.v ([name_kind_claims], with the
   fields [variable_name_ok] and [kind_of_type_ok]). A statement that
   needs them with the definition takes both groups.

   WHAT A FIELD ASKS. A landed field (the groups [definitions] of
   SimplifyBindingSpec.v and [result_flags] of
   SimplifyResultBindsSpec.v) is asked at every state, with one
   reading of variables. Here a field is asked from the states with
   [ok] that hold the inputs; the inputs are read AT THE STATE OF THE
   CALL and a value that the call returns AT THE STATE AFTER. A
   variable is read by [Vs], at a state. A kind holds no identifier:
   [kind_of] is of no state. The landed groups stay as they are.

   THE BOUND VARIABLE. The landed [bound_variable_reads] is of no
   state. [bound_variable_reads_after] says what the two projections
   of a bound variable answer FROM THE STATES THAT COME AFTER ONE
   STATE AND HOLD IT. Nothing is said from a state that does not come
   after that one.

   THE DEFINITION IS ONE FIELD WITH ONE WITNESS ([def_joined_ok]). The
   definition is two calls: the bound name of the variable, then the
   adding of the definition. EACH IS A CALL AFTER ANOTHER
   ([later_ok]): the first is asked from the states after [s0] that
   hold the bound variable; the second from the states AFTER THE END
   OF THE FIRST that hold the environment, the bound name that the
   first answered, and the kind. THE ENVIRONMENT GIVEN IS READ AT THE
   STATE OF THE SECOND CALL. The field says: THERE IS ONE READING, AT
   THE STATE AFTER, OF THE ENVIRONMENT ANSWERED THAT HAS THE FOUR
   PROPERTIES ([definition_holds] of SimplifyDefinitionsMachineSpec.v):
   it loses no valuation; its simples in terms and its names are those
   of the model's definition; and it keeps the environment given IF
   THAT ONE FITS. That last conditional is inside the field, under the
   same guards as the other three.
   - THE FORM BEFORE had five fields on the same two calls: there is a
     reading of the environment answered, and EVERY reading of it has
     each of the four properties. THE FIVE GIVE THE ONE
     ([definition_five_give_joined_statement]). THE ONE DOES NOT GIVE
     THE FIVE, and nothing here says that it does: it speaks of one
     reading, not of every reading.
   - WHAT THE NEST DOES NOT SAY: that the state after a call comes
     after the state of the call. Over an arbitrary record of states
     the bare nest does not give it. At the states of record, the
     keeping of the calls of the list gives it; with [stays] reflexive
     and transitive, every state asked along the nest then comes after
     [s0]. A proof that takes the nest uses those facts; this file
     states none of them.
   - THE NEST ASKS OF EVERY FUTURE of the state that it is anchored
     at, not only of that state or of one run. The guard takes away
     only what the relation [stays] of the states takes away.
   - Each is a claim on what is returned, if the call returns.

   THE NAMES. The fields of [definitions_claims] begin with [def_].
   The landed names ([bound_variable_reads], [definition_answers], the
   fields of [definitions]) are not used again.

   THE EVIDENCE. Each field has the comment of evidence of the landed
   field of which it is the new form (ASSUMED; what was read; what was
   tested); the one field of the definition has those of the five.
   THAT EVIDENCE WAS GATHERED FOR A READING THAT IS NOT OF A STATE. A
   field that reads at the state after MAY FAIL IF the readings at a
   state do not read a variable or an environment through the tables
   of that state. NOTHING HERE IS PROVED OF THE COMPILER.

   WHAT IS NOT HERE: a theorem of a unit; an Example; the laws of the
   states; a statement that a landed group gives an instance.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_name Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_debug_uid Flambda_kind Name Name_mode
  Simplified_named Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyDefinitionsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The bound variable                                                    *)
(* ======================================================================== *)

(* A bound variable reads as the model's variable [x_m] AT THE NORMAL
   NAME MODE, from the states of the record that come after [s0]: from
   such a state that holds it, the variable that its first projection
   answers reads as [x_m] at the state after, and the mode that its
   second projection answers is the normal one. [Vs] is the reading of
   a variable at a state. *)
Definition bound_variable_reads_after (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : SimplifyPort.decl.Bound_var.t) (x_m : variable)
    : Prop :=
  later_ok St s0 x (SimplifyPort.decl.Bound_var.var x)
    (fun _ v s' => Vs s' v = x_m)
  /\ later_ok St s0 x (SimplifyPort.decl.Bound_var.name_mode x)
       (fun _ mode _ => mode = SimplifyPort.decl.Name_mode.normal).

(* The instance of the form over a machine, at the declared calls. *)
Definition port_bound_variable_reads (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : SimplifyPort.decl.Bound_var.t) (x_m : variable)
    : Prop :=
  gbound_variable_reads opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Bound_var.t) Vs
    SimplifyPort.decl.Name_mode.normal SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode s0 x x_m.

(* The instance is the form of the states. *)
Definition port_bound_variable_reads_after_iff_statement : Prop :=
  forall (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (s0 : ocaml_state) (x : SimplifyPort.decl.Bound_var.t) (x_m : variable),
    port_bound_variable_reads St Vs s0 x x_m
    <-> bound_variable_reads_after St Vs s0 x x_m.

(* ======================================================================== *)
(* 2. The nest of the definition                                            *)
(* ======================================================================== *)

(* THE NEST OF THE DEFINITION, with what is said of the environment
   answered as an argument ([says]): of a bound variable that reads as
   [x_m] from the states after [s0]: from such a state that holds it,
   for the bound name that the first call answers, and from a state
   after the end of the first call that holds the environment, that
   bound name and the kind, where the environment reads as [tenv] AT
   THAT STATE and [tenv] has not the variable: [says], of the state
   after, the environment answered, [tenv], [x_m] and the model's
   kind. *)
Definition definition_nest (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (says :
       ocaml_state -> T.Typing_env.t -> Typing_env.t -> variable ->
       flambda_kind -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t) (x : SimplifyPort.decl.Bound_var.t) (k : K.t)
    (tenv : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    bound_variable_reads_after St Vs s0 x x_m ->
    later_ok St s0 x (SimplifyPort.decl.Bound_name.create_var x)
      (fun _ the_name s1 =>
         later_ok St s1 (te, the_name, k)
           (T.Typing_env.add_definition te the_name k)
           (fun s te' s' =>
              env_reads (Rs s) te tenv ->
              Typing_env.mem None tenv (Name_var x_m) = false ->
              says s' te' tenv x_m (kind_of k))).

(* THE ONE FIELD: there is ONE reading, at the state after, of the
   environment answered that has [holds]. *)
Definition definition_joined (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' tenv x_m kind_m =>
       exists tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv' /\ holds tenv x_m kind_m tenv').

(* THE FORM BEFORE, of one property: EVERY reading, at the state after,
   of the environment answered has [holds]. *)
Definition definition_every_reading (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' tenv x_m kind_m =>
       forall tenv' : Typing_env.t,
         env_reads (Rs s') te' tenv' -> holds tenv x_m kind_m tenv').

(* THE FORM BEFORE, of the reading: the environment answered reads, at
   the state after. *)
Definition definition_answer_reads_after (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  definition_nest St Rs Vs kind_of
    (fun s' te' _ _ _ =>
       exists tenv' : Typing_env.t, env_reads (Rs s') te' tenv').

(* THE FIVE FIELDS OF THE FORM BEFORE GIVE THE ONE FIELD, in the form
   of the states: where the environment answered reads, and every
   reading of it has each of the four properties, there is one reading
   of it that has the four. NO CONVERSE IS STATED. *)
Definition definition_five_give_joined_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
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

(* THE DEFINITION OF A VARIABLE, IN THE FORM OF THE STATES. THE CLAIMS
   ARE ASSUMED, NOT PROVED. [Vs] is the reading of a variable at a
   state; [kind_of] is the reading of a kind. *)
Record definitions_claims (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* A bound variable made of a variable at the normal mode reads,
     FROM THE STATES AFTER THE STATE IN WHICH ITS MAKING ENDS that hold
     it, as what the variable read as at the state of the call. The
     landed [bound_variable_created]. MAY FAIL IF a variable held reads
     otherwise at a state after. *)
  (* ASSUMED. Read: bound_identifiers/bound_var.ml 30 to 35 and 41 (a
     record of the variable and the mode, and its two projections).
     Tested: a bound variable made of each of 300 variables: none
     fails; the control (made at the mode of types only) fails on 300
     of 300. *)
  def_bound_variable_created_ok :
    forall (v : SimplifyPort.decl.Variable_.t)
      (uid : SimplifyPort.decl.Flambda_debug_uid.t),
      if_returns_ok St (v, uid)
        (SimplifyPort.decl.Bound_var.create v uid
           SimplifyPort.decl.Name_mode.normal)
        (fun s x s' => bound_variable_reads_after St Vs s' x (Vs s v));
  (* THE DEFINITION, ONE FIELD WITH ONE WITNESS. Of a bound variable
     that reads as [x_m] from the states after [s0]:
     [Bound_name.create_var] is asked from the states after [s0] that
     hold the bound variable; [TE.add_definition] of the bound name
     that it answered is asked from the states after the end of that
     call that hold the environment, the bound name and the kind.
     Where the environment given reads, at the state of the second
     call, as an environment of the model that has not the variable:
     THERE IS ONE READING, AT THE STATE AFTER, OF THE ENVIRONMENT
     RETURNED, AND THAT READING HAS THE FOUR PROPERTIES OF
     [definition_holds]:
     - IT LOSES NO VALUATION ([definition_ok_holds]): a valuation that
       satisfies the environment given strictly, with the variable
       bound to a value of the kind, satisfies it strictly. And if no
       name under a [Get_tag] relation of the environment given holds
       an immediate in the valuation, none of it does in the valuation
       with the variable bound.
     - The simples that may occur in terms under it are those of the
       model's definition of the variable at the normal mode
       ([definition_terms_holds], [variable_defined]).
     - The names that it has, at any mode, are those of the model's
       definition of the variable: the names that the one given had,
       and the variable ([definition_names_holds]).
     - It keeps the environment given, IF THAT ONE FITS
       ([definition_kept_holds]; [typing_env_kept],
       rocq/types/meet/FlambdaMeetKeepsSpec.v: it fits, what fitted
       fits it, a simple keeps its kind, a name stays known). THE
       CONDITIONAL IS INSIDE THE FIELD. IT IS SAID OF THE DEFINITION
       THAT SIMPLIFY MAKES AND OF NO OTHER: a variable that the
       environment has at no mode, defined at the normal mode, with
       the unknown type of its kind. Of a name that the environment
       has, the compiler stops only where its checks of invariants are
       on (types/env/typing_env.ml 656 to 659), and nothing is
       claimed.
     In the place of the landed [definition_answer_reads],
     [definition_ok], [definition_terms], [definition_names] and
     [definition_kept], which say the four of EVERY reading of the
     environment returned. In the form of the states those five give
     this field ([definition_five_give_joined_statement]); this field
     does not give them. *)
  (* ASSUMED. The evidence is that of the five landed fields.
     OF THE READING ([definition_answer_reads]). NONE: that a value of
     the compiler reads is shown nowhere (the head of
     SimplifyReadingsSpec.v). Tested: a fresh variable of each of 15
     kinds defined in 4961 environments, 74415 definitions: each
     returns, and the environment answered reads.
     OF NO VALUATION LOST ([definition_ok]). Read:
     bound_identifiers/bound_name.ml 30 to 31 (the bound name has the
     variable and its mode); types/env/typing_env.ml 714 to 717 and
     642 to 678 (the variable is added to the level, and its type in
     the cached level is the unknown type of the kind; the types of
     the other names are not changed). Tested: 89775 cases (a
     definition, a valuation that satisfies the environment given
     strictly, a value of the kind): none fails, in either part; the
     control (a value of another kind) fails 29925 times.
     OF THE SIMPLES IN TERMS ([definition_terms]). Read:
     types/env/typing_env.ml 670 to 673 (the binding is added at the
     mode of the bound name). The model:
     rocq/types/env/FlambdaTypingEnv.v, [add_variable_definition].
     Tested: the two compared, on the 74415 definitions, on every name
     of the two environments, the variable, three constants and two
     names that neither has: none fails.
     OF THE NAMES ([definition_names]). Read: as for the simples in
     terms. Tested: on the same 74415 definitions: none fails; the
     control (against the environment given) fails on each.
     OF THE KEEPING ([definition_kept]). Evidence, and no proof: the
     model proves this of ITS OWN function, under the same two
     premises (rocq/types/meet/FlambdaMeetEnvSpec.v,
     [add_variable_definition_keeps_statement]). NOTHING FALSE IS
     KNOWN OF IT FOR A DEFINITION. Of a meet and of an equation the
     like is known false, and is a premise about the run. IF A TEST
     FINDS ONE CASE AGAINST IT, it becomes such a premise too. TESTED
     IN PART, on the same 74415 definitions: the environment answered,
     read back, passes the model's tests of a well-formed environment
     and of well-formed types; no name has the bottom type unless the
     environment is bottom; every name known is known; a name keeps
     the kind of its type; every name that the environment given had
     has the same type. None fails. NOT TESTED: that the environment
     answered is kinded and that its equations are; and the parts of
     [typing_env_kept] that are of every type and of every simple.
     THE TESTS READ THE ENVIRONMENT ANSWERED IN ONE WAY, by their own
     converter: what they observed is of that one reading, and not of
     every reading. NOT OBSERVED: a reading at a state. *)
  def_joined_ok : definition_joined St Rs Vs kind_of definition_holds
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the readings of each state, the
   declared normal mode and the declared calls. *)
Definition port_definitions_claims (St : states)
    (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  gdefinitions_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Flambda_debug_uid.t)
    (dcode_of SimplifyPort.decl.Bound_name.t) (dcode_of K.t)
    (fun s => port_readings (Rs s)) Vs kind_of
    SimplifyPort.decl.Name_mode.normal SimplifyPort.decl.Bound_var.create
    SimplifyPort.decl.Bound_var.var SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition.

(* The instance is the group in the form of the states. *)
Definition port_definitions_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    port_definitions_claims St Rs Vs kind_of
    <-> definitions_claims St Rs Vs kind_of.

(* ======================================================================== *)
(* 4. The flag of the results that two makers answer                        *)
(* ======================================================================== *)

(* What the flag of a result is: where the result is [Simplified], its
   field [try_reify]. OF A [Rewritten] RESULT IT SAYS NOTHING (that
   case is [True]), as the landed fields. *)
Definition result_flag_is (r : SPR.t) (flag : bool) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    SPR.try_reify simplified = flag
  | SimplifyPort.decl.Simplified_named.Rewritten _ => True
  end.

(* THE FLAG OF A RESULT, IN THE FORM OF THE STATES. THE CLAIMS ARE
   ASSUMED, NOT PROVED. The two read nothing as the model's: the field
   of the compiler's record is compared with a boolean, so no reading
   of a state is asked. *)
Record result_flags_claims (St : states) : Prop := {
  (* [SPR.create]: where the result returned is [Simplified], its flag
     is the flag given. OF A [Rewritten] RESULT THE FIELD SAYS NOTHING:
     it does not exclude one. The landed [flag_of_create]. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 27 to 33.
     Tested, on 27 November 2026, outside this tree: [SPR.create] on
     90 cases (3 accumulators, 15 terms, the two flags): none fails,
     and no result is rewritten; the control (the other flag) fails on
     90 of 90. Nothing is read as the model's: the field of the
     compiler's record is compared with the flag. *)
  flag_of_create_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* [SPR.create_unknown]: where the result returned is [Simplified],
     its flag is false. Of a [Rewritten] result the field says nothing,
     as the field before this one. The landed
     [flag_of_create_unknown]. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 51 to 54, with
     27 to 33. Tested, on the same day and in the same way:
     [SPR.create_unknown] on 270 cases (the same accumulators and
     terms, a fresh variable of each of 6 kinds): none fails. *)
  flag_of_create_unknown_ok :
    forall (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t) (kind : K.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, kind, term)
        (SPR.create_unknown dacc x kind term)
        (fun _ r _ => result_flag_is r false)
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE. *)
Definition port_result_flags_claims (St : states) : Prop :=
  gresult_flags_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of SimplifyPort.decl.Bound_var.t) (dcode_of K.t)
    (dcode_of Named.t) result_flag_is SPR.create SPR.create_unknown.

Definition port_result_flags_claims_iff_statement : Prop :=
  forall St : states,
    port_result_flags_claims St <-> result_flags_claims St.
