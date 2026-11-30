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


(* THE INVARIANT OF THE STATES, DEFINED, AT THE MACHINE OF THE TEXT AND
   THE CODES OF THE DECLARED TYPES: the set REACHED from a SEED by the
   declared calls of a LIST ([creached], [cstate], [cafter] of
   SimplifyCodesSpec.v at [port_machine]), as a record of states
   ([reached_states]): [ok s] is that [s] is reached ([cstate]); what is
   held at an opaque code is that where the state is reached, the value
   is reached there at that code; [stays s s'] is that [s'] comes after
   [s] by calls of the list ([cafter]). Pairs, lists, options, the unit,
   the literals and exceptions are held by computation (the codes): the
   set has no rule for them.

   A CALL IS THE CODE OF ITS INPUT (the tuple of its arguments), THE
   CODE OF ITS ANSWER AND A FUNCTION ([call]); [mk_call _ _ f] finds
   the two codes from the type of [f], so that an entry is written as
   before (a type is given by a cast of [f], [(f : A -> M B)]), and an
   entry whose input or answer type has no code (a function in it,
   written or under a definition) does not elaborate.
   The list is a predicate on calls. THE LIST MEANT IS THE LIST OF
   RECORD ([list_of_record], SimplifyTextCallsSpec.v): the declared
   calls that are first order as written, the declared values and the
   values of the types of the text, of the forms that the generators
   read, and selected calls that the text makes of a declared function
   with its own functions, at those functions. A call whose type as
   written takes a function is not in it at every function: a set
   closed under it for every function is closed under functions that
   write any state; closed only under those that keep the set, it is
   not a definition that Rocq accepts. THE IMPORTS are a call of their
   own in the list: [Flambda_cmx.load_cmx_file_contents], on the loader
   that a start holds; the resolver of a typing environment is a
   function that Simplify's Rocq text makes of that loader (Simplify.v).

   THE SEED is, at each state, a set of opaque values ([seed]). THE
   SEED MEANT IS [simplify_seed starts]: at the state of a start, the
   opaque values that the arguments of [Simplify.run] carry, and the
   states of the starts are the starts of the set ([simplify_start]):
   the states and the arguments with which the driver calls
   [Simplify.run] on a unit (middle_end/flambda2/flambda2.ml 212),
   after its setup (the front end; [reset_symbol_tables], 330 to 333,
   where the tables are not kept, 344 and 360); [starts] names those
   calls ([run_start]).
   WHAT IS KNOWN OF IT, AND NO MORE. The starts are NAMED AND NOT
   DEFINED: Rocq is not given the driver's starts, and no theorem shows
   any of its inputs reached from them; a statement from starts that
   are empty says nothing. Each state of a start is reached and holds
   the arguments of the start ([simplify_seed_reached]). No derivation
   of the intended driver starts and the subsequent application-input
   reachability is supplied here. THE SEED ADMITS ANY TABLES AND
   ASSUMES NOTHING OF THEM: not that they are empty, not that their
   entries are of the current unit. Seen in two counts outside this
   tree, on few units: one of the .fl units of the tests, not the real
   front end, no import: at the start the tables are not empty, and
   hold symbols of another unit); one of the compiler's own driver on
   small .ml units: the tables are not empty at the start; imports
   bring code ids, symbols and constants; a second unit in one command
   starts with the entries of the first; in a constructed case a fresh
   code id is answered an old identifier). Neither is counted for
   to_cmm.

   PROVED (SimplifyReachedProofs.v): the laws of [stays] for the set
   ([reached_stays_laws]); that every call of the list keeps it
   ([reached_call_keeps]); that a start's state is reached and holds
   its arguments ([simplify_seed_reached]); that a state after a
   reached state holds what it held ([reached_grows_of_stays]).

   NOT GIVEN BY THE SET: that the readings follow the states, that a
   table keeps its entries: the one group of laws over [after]. THE
   SET GROWS WITH THE LIST: a larger list reaches more values and more
   states after a state; a call shown in the list stays in it, but a
   law said of the states of one list (of [after], of a view, of a
   reading) is not carried to a larger list: it is said again of that
   list.

   This file follows no file of the compiler. *)

From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Code_id Flambda_cmx Flambda_unit
  Slot_offsets Target_system.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec.

(* The opaque-headed codes of the declared types, and the type of
   each. *)
Definition docode : Type := ocode opaque0 opaque1.
Definition dEl_oc : docode -> Type := El_oc opaque0 El_o0 opaque1 El_o1.

(* A DECLARED CALL: the code of its input (the tuple of its arguments),
   the code of its answer, and the call. *)
Definition call : Type := @ccall opaque0 El_o0 opaque1 El_o1 port_machine.

Definition call_in (c : call) : dcode := ccall_in c.
Definition call_out (c : call) : dcode := ccall_out c.
Definition call_run (c : call) : dEl (call_in c) -> M (dEl (call_out c)) :=
  ccall_run c.

(* The call of [f], its two codes found from its type. *)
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

(* THE SET REACHED, of the list [calls], from the states [start] and
   the seed [seed]. *)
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

(* THE SET AS A RECORD OF STATES. *)
Definition reached_states (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) : states :=
  creached_states calls start seed.

(* THE START OF A RUN OF SIMPLIFY ON A UNIT: a state and the arguments
   of [Simplify.run] (Simplify.v of Simplify's Rocq text). *)
Record run_start : Type := {
  start_state : ocaml_state;
  start_loader : SimplifyPort.decl.Flambda_cmx.loader;
  start_width : SimplifyPort.decl.Target_system.Machine_width.t;
  start_round : int;
  start_offsets :
    SimplifyPort.decl.Code_id.Map.t SimplifyPort.decl.Slot_offsets.t;
  start_unit : SimplifyPort.decl.Flambda_unit.t
}.

(* The arguments of a start, as the tuple of a call, and its code. *)
Definition start_args (st : run_start) :=
  (start_loader st, start_width st, start_round st, start_offsets st,
   start_unit st).

Definition start_code : dcode :=
  dcode_of (SimplifyPort.decl.Flambda_cmx.loader
            * SimplifyPort.decl.Target_system.Machine_width.t * int
            * SimplifyPort.decl.Code_id.Map.t SimplifyPort.decl.Slot_offsets.t
            * SimplifyPort.decl.Flambda_unit.t).

(* THE STARTS OF THE SET MEANT: the states of the starts. *)
Definition simplify_start (starts : run_start -> Prop) (s : ocaml_state)
    : Prop :=
  exists st : run_start, starts st /\ s = start_state st.

(* THE SEED MEANT: at the state of a start, the opaque values that its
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

(* EVERY CALL OF THE LIST KEEPS THE SET. *)
Definition reached_call_keeps_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop) (c : call)
    (x : dEl (call_in c)),
    calls c -> call_keeps (reached_states calls start seed) x (call_run c x).

(* A START'S STATE IS REACHED AND HOLDS ITS ARGUMENTS. *)
Definition simplify_seed_reached_statement : Prop :=
  forall (calls : call -> Prop) (starts : run_start -> Prop)
    (st : run_start),
    starts st ->
    ok (reached_states calls (simplify_start starts) (simplify_seed starts))
      (start_state st)
    /\ held (reached_states calls (simplify_start starts)
               (simplify_seed starts))
         (start_state st) (start_args st).

(* FROM A REACHED STATE, WHAT COMES AFTER IT HOLDS WHAT IT HELD: grows
   follows from stays. *)
Definition reached_grows_of_stays_statement : Prop :=
  forall (calls : call -> Prop) (start : ocaml_state -> Prop)
    (seed : forall o : docode, ocaml_state -> dEl_oc o -> Prop)
    (s s' : ocaml_state),
    ok (reached_states calls start seed) s ->
    stays (reached_states calls start seed) s s' ->
    grows (reached_states calls start seed) s s'.
