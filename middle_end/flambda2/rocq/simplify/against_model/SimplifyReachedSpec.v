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


(* This file defines, as a record of states ([reached_states]), the states
   that the declared calls of a list reach from a set of starts, at the
   machine of the text and the codes of the declared types. README.md
   explains the terms codes, held, list of record, states of record and the
   machine of the text.

   The set ([creached], [cstate], [cafter], SimplifyCodesSpec.v) is defined
   inductively from starting states and a seed of opaque values. In the
   record, [ok s] says that [s] is reached; an opaque value is held at a
   state if, when the state is reached, the value is reached there; and
   [stays s s'] says that [s'] comes after [s] by calls of the list.

   The list meant is [list_of_record] (SimplifyTextCallsSpec.v), and the
   seed meant is [simplify_seed starts]. The starts are a parameter: Rocq is
   not given the starts of the driver. The seed assumes nothing of the tables
   of a start's state: they may be non-empty and hold entries of other units.

   The theorems, proved in SimplifyReachedProofs.v:
   - [reached_stays_laws]: [stays] is reflexive and transitive;
   - [reached_call_keeps]: every call of the list keeps the states;
   - [simplify_seed_reached]: a start's state is reached and holds the
     arguments of the start;
   - [reached_grows_of_stays]: a state after a reached state holds what it held.

   This file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Code_id Flambda_cmx Flambda_unit
  Slot_offsets Target_system.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec.

(* The codes of the declared types whose head is an opaque type or type
   constructor, and the type of each. *)
Definition docode : Type := ocode opaque0 opaque1.
Definition dEl_oc : docode -> Type := El_oc opaque0 El_o0 opaque1 El_o1.

(* A declared call: the code of its input (the tuple of its arguments),
   the code of its answer, and the call. *)
Definition call : Type := @ccall opaque0 El_o0 opaque1 El_o1 port_machine.

Definition call_in (c : call) : dcode := ccall_in c.
Definition call_out (c : call) : dcode := ccall_out c.
Definition call_run (c : call) : dEl (call_in c) -> M (dEl (call_out c)) :=
  ccall_run c.

(* This constructs the call of [f] from the codes of its input and result
   types. A cast such as (f : A -> M B) can supply the types. If either type
   has no code, the entry does not elaborate. *)
Ltac mk_call_of f :=
  let T := type of f in
  lazymatch T with
  | forall _ : ?A, M ?B =>
    let ca := decl_code A in
    let cb := decl_code B in
    exact (@mk_ccall opaque0 El_o0 opaque1 El_o1 port_machine ca cb f)
  end.

Notation "'mk_call' '_' '_' f" := (ltac:(mk_call_of f))
  (at level 10, f at level 9, only parsing).

(* The call of [f] at the codes given. *)
Abbreviation mk_call_at :=
  (@mk_ccall opaque0 El_o0 opaque1 El_o1 port_machine).

(* The set reached by the calls of [calls] from the states [start] and the
   seed [seed]. *)
Definition reached (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) :
    forall o : docode, ocaml_state -> dEl_oc o -> Prop :=
  creached calls start seed.

Definition reached_state (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    : ocaml_state -> Prop :=
  cstate calls start seed.

Definition after (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) :
    ocaml_state -> ocaml_state -> Prop :=
  cafter calls start seed.

(* The set as a record of states. *)
(* CR-someday mshinwell: [reached_states] is defined by the calls of a list;
   no statement here identifies its [held] and [stays] with identifiers held
   in the compiler's tables and kept by its run. *)
Definition reached_states (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) : states :=
  creached_states calls start seed.

(* A start pairs a state with the arguments of [Simplify.run] (Simplify.v;
   middle_end/flambda2/flambda2.ml line 212). After translation the driver
   calls [reset_symbol_tables] (330 to 333) unless it keeps the tables (344,
   360). *)
Record run_start : Type := {
  start_state : ocaml_state;
  start_loader : Simplify.decl.Flambda_cmx.loader;
  start_width : Simplify.decl.Target_system.Machine_width.t;
  start_round : int;
  start_offsets :
    Simplify.decl.Code_id.Map.t Simplify.decl.Slot_offsets.t;
  start_unit : Simplify.decl.Flambda_unit.t
}.

(* The arguments of a start, as the tuple of a call, and its code. *)
Definition start_args (st : run_start) :=
  (start_loader st, start_width st, start_round st, start_offsets st,
   start_unit st).

Definition start_code : dcode :=
  dcode_of (Simplify.decl.Flambda_cmx.loader
            * Simplify.decl.Target_system.Machine_width.t * int
            * Simplify.decl.Code_id.Map.t Simplify.decl.Slot_offsets.t
            * Simplify.decl.Flambda_unit.t).

(* The starting states of the set meant: the states of the starts. *)
Definition simplify_start (starts : run_start -> Prop) (s : ocaml_state)
    : Prop :=
  exists st : run_start, starts st /\ s = start_state st.

(* The seed meant: at the state of a start, the opaque values that its
   arguments carry. *)
Definition simplify_seed (starts : run_start -> Prop)
    (o : docode) (s : ocaml_state) (v : dEl_oc o)
    : Prop :=
  exists st : run_start,
    starts st /\ s = start_state st
    /\ In (existT dEl_oc o v)
          (parts El_o0 El_o1 start_code (start_args st)).

(* The laws of [stays] hold of the set. *)
Definition reached_stays_laws_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop),
    stays_laws (reached_states calls start seed).

(* Every call of the list keeps the set. *)
Definition reached_call_keeps_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) (c : call)
    (x : dEl (call_in c)),
    calls c -> call_keeps (reached_states calls start seed) x (call_run c x).

(* A start's state is reached and holds the arguments of the start. *)
Definition simplify_seed_reached_statement : Prop :=
  forall (calls : call -> Prop) (starts : run_start -> Prop)
    (st : run_start),
    starts st ->
    ok (reached_states calls (simplify_start starts) (simplify_seed starts))
      (start_state st)
    /\ held (reached_states calls (simplify_start starts)
               (simplify_seed starts))
         (start_state st) (start_args st).

(* A state after a reached state holds what the reached state held: [grows]
   follows from [stays]. *)
Definition reached_grows_of_stays_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (s s' : ocaml_state),
    ok (reached_states calls start seed) s ->
    stays (reached_states calls start seed) s s' ->
    grows (reached_states calls start seed) s s'.
