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


(* THE STATES OF A RUN: the form in which a statement about a function
   of Simplify's Rocq text is said over the states of a run, and its
   laws, OVER CODES. THE FILES OF THE FORM, as far as they are built:
   SimplifyMachineSpec.v (a machine, and the machine of the text);
   SimplifyCodesSpec.v (THE CODES of the types, what is held, by
   recursion on a code, the set reached over the opaque codes, and the
   forms over a machine); SimplifyCodesDecl.v (THE CODES OF THE
   DECLARED TYPES AND OF THE TYPES OF THE TEXT, generated); this one
   (the forms over [M], at the codes of SimplifyCodesDecl.v); and
   SimplifyStatesProofs.v (their laws). Each Spec has its Proofs.

   THE CODES. A value is held at a CODE: the unit, the literals (bool,
   Z, nat, string), exceptions, pairs, lists, options, one code for
   each declared type and each Inductive or Record of the text (an
   opaque code), and one for each such type of one parameter at the
   code of its parameter. What is held is DEFINED by recursion on the
   code from what a record of states says of the opaque codes: a pair
   is held exactly where its two parts are, a list where each element
   is, [Some x] where [x] is; the unit, the literals, [None], [nil] and
   every exception are held at every state. So the laws of what is
   held for them hold by computation, of every record of states; they
   are not claims. The code of a value is found from its type by the
   class [Coded] (SimplifyCodesSpec.v), whose map into the type of the
   code is the identity: a statement says [held St s (dacc, x, ty)] as
   before. The class is a way of writing concrete types: a statement of
   the compiler over every type binds a CODE and a value of the type of
   it ([dEl c]), and no claim or law of the compiler quantifies over an
   instance of the class; a proved generic statement may
   ([held_laws_by_class_statement], SimplifyCodesSpec.v).
   WHAT THE CODES DO NOT SAY. A FUNCTION has no code (a closure, a
   callback, a printer, a computation of [M]): nothing is held of it,
   and it is never in the set reached. ONE TYPE OF THE TEXT HAS NO
   CODE: Simplify_apply_expr.simplify_apply_shared_result, of two
   parameters. A RECORD OR AN INDUCTIVE, of decl/ or of the text, has
   an opaque code: holding it says NOTHING OF ITS FIELDS (a field is
   held where an entry of the list that reads it says so). AN EXCEPTION
   IS HELD AT EVERY STATE, AND NOTHING IS SAID OF A PAYLOAD CAUGHT FROM
   IT: a statement of a handler that needs a caught payload held has
   no answer here.

   WHAT A STATEMENT OF THIS FORM SAYS. It is of EVERY [St] and every
   reading [Rs] that satisfy the groups it takes. With [ok] := False
   every field asked only at states with [ok] holds (the claims in the
   form [if_returns_ok], [call_keeps]), and the statement says nothing
   ([empty_states], [empty_okp], below); the fields not guarded by
   [ok] ([readings_follow], [accumulator_follows], [view_follows])
   still bind, under [stays]. With [ok], [held] and [stays] all True and one
   reading at every state, the groups are the claims of every state
   again, and the statement gives back the landed one
   ([trivial_states], [okp_trivial_gives]); those are the claims that
   the state may falsify. THE WORTH OF THE FORM RESTS ON A WITNESS
   BETWEEN THE TWO, which this folder does not give: one [St] and one
   [Rs] for the compiler under which the groups are true.
   THE SMALLEST SUCH WITNESS, for a toy state: a state that is one
   table of constants, a list of descriptions, an identifier being an
   index in it; [ok s] that no description is twice in the list;
   [held s v] that every identifier in [v] is below its length;
   [stays s s'] that the list of [s] is a prefix of that of [s']; the
   reading of an identifier at [s] the description at its index; the
   interning answers the index of the description where it is in the
   list, and else adds it at the end. Under it the interning keeps
   [ok], holds its answer and stays, and the readings follow.
   WHAT IS SUPPLIED IN ROCQ, with the state ([ocaml_state]) and the
   declared calls opaque: the set REACHED from a seed by the declared
   calls of a list, the seed a parameter (SimplifyReachedSpec.v: its
   laws of [held] and of [stays], and that every call of its list
   keeps it, are proved). NOT SUPPLIED: the compiler's own starts (the
   states and arguments with which the driver calls Simplify.run) and
   the proof that its data are coherent there and along the calls
   (that a table keeps its entries, that the readings follow): those
   are the one group of laws, claims; counts on real runs (outside
   this tree) are observations of runs, not proofs of the laws. The state
   of a start that [starts] selects is reached and holds the start's
   arguments ([simplify_seed_reached]); that is not a law from held to
   reached. No derivation of the intended driver
   starts and the subsequent application-input reachability is supplied
   here (SimplifyReachedSpec.v: what is known of the seed).

   THE FORM. A statement of this folder says of a declared call what
   it returns at EVERY fuel and EVERY state ([if_returns]); a state may
   have flags set otherwise, tables of identifiers that give an
   identifier another description, and counters below the stamps of
   names that a value holds. This file states the other form: a
   property [ok] of a state, a property [held] of a state and a value,
   and [if_returns_ok], asked only from the states with [ok] that hold
   the inputs. It changes no definition of the folder: [if_returns]
   stays, and [if_returns_gives_ok] says that a claim of every state
   gives the new form.

   WHAT IS GIVEN, AS ARGUMENTS (the record [states]): [ok] and [held].
   MEANT, NOT DEFINED: [ok s] is that the flags of [s] are those of one
   configuration, fixed after the driver's setup; that each table of
   identifiers of [s] maps an identifier to one description; that each
   counter is above every stamp in its table and below max_int; and
   that the current unit and the units loaded agree with the tables.
   [held s v] is that every identifier that [v] holds, as OCaml holds
   it (transitively, under delayed renamings, in coercions, in what a
   closure captures), is in the tables of [s].

   THE READINGS ARE RELATIVE TO THE STATE: an identifier is read by the
   description that the table of the state gives it ([table_view],
   [reads_at]), not by a function of the identifier alone. WHY: the
   identifier that a new datum gets depends on what the table holds
   (the compiler's Table_by_int_id.add hashes the description and
   probes on a collision; Naked_immediate n and Tagged_immediate n have
   one hash), so a fixed reading of identifiers alone need not stay
   coherent across the histories of allocation that the states permit
   (where two such data are made in two orders, and both are read: a
   certificate of two ground types, read under one valuation); a call from a
   state that lacks a datum may give its identifier to another. ALL THE
   READINGS OF THE FOLDER are then of a state ([readings_follow]: a record of
   readings at each state, the same at a later state for a value held, both
   ways). Read through the table of the state,
   a reading of a value held is the same at every later state
   ([reads_at_grows]), whatever the order.
   HOW A PROOF RELATES ONE STATE TO A LATER ONE: each call that it binds
   keeps ([call_keeps]): the state after comes after the one before
   ([stays]: every entry of every table stays, with its description),
   and holds what it held; [call_keeps_bind] chains two calls. So a
   value read at one state through a view that follows the states
   ([view_follows], a claim of each view) is read the same at every
   later state ([reads_at_stays]): what was read before a call stays
   read after it, and the proof carries the readings along the walk.
   A reading of a value that a call makes is a reading at the state
   after the call ([creates_fresh_reads]).

   THE FORM ([call_keeps]) OF THE FIELD THAT A GROUP OF CLAIMS GAINS FOR
   A DECLARED CALL: from a state with [ok] that holds the inputs, where
   the call returns, the state after has [ok], holds the answer, and
   holds every value that the state before held (the frame); where it
   raises, the state after has [ok], holds what the state before held
   and comes after it (the exception is held at every state). The
   forms of a creator
   ([creates_fresh]: the identifier answered was in no entry, and now
   has the description given) and of an interning ([interns]: the
   identifier answered has the description given, old or new).
   A CALLBACK HAS ITS OWN CONTRACT ([callback_keeps]): that a closure is
   held does not say that it keeps [ok]; the contract is of the
   callback on every argument, from the states that hold the argument
   AND the roots of its closure, named by the user ([fr]).
   A FORM WITH A PREMISE ON THE START STATE ([if_returns_okp]: the
   inputs are read at the state before), and its law of [bind], which
   gives the rest the start state, its [ok] and its premise, and that
   the state after the first call comes after it and holds what it held
   ([if_returns_okp_bind]): a reading made at an earlier state is
   carried by [readings_follow].
   THE FORM OF A CALL AFTER ANOTHER ([later_ok], and [later_same],
   [later_answers_only], [later_answers]): asked from the states with
   [ok] after a given state. EVERY NEST OF PREMISES ON CALLS (what a
   statement asks of the calls of a text) is written in it: each inner
   call is asked from the states after the end of the call before, never
   from every state. A nest is a condition of the state of the call of
   the text. That every state asked along a path of a nest comes after
   the state of the call of the text holds AT THE STATES OF RECORD, by
   the keeping of the calls of the list (the state after a call comes
   after the state of the call) and the laws of [stays]; the nest alone
   does not say it of an arbitrary record of states.
   THE LAWS OF [stays] ([stays_laws]): reflexive and transitive; a
   group of claims, of a record of states.

   PROVED HERE (SimplifyStatesProofs.v): the law of [bind] for the new
   form ([if_returns_ok_bind], and [if_returns_ok_bind_free] where the
   property of the first answer does not read the state); that a claim
   of every state gives the new form; that [grows] is reflexive and
   transitive; that a reading through the table is kept as the table
   grows.

   ASSUMED OF THE COMPILER BY THE NEW FORM, NOT PROVED (each a field of
   a group, or a reading). At [record_states], structural held/stays and
   keeps for listed calls are derived. Their interpretation as native
   holding and preservation, and the semantic reading/table laws, are not
   proved. Over any other record of states each is to be supplied where a
   statement needs it, as a premise or proved (the Example over a machine
   proves its own, [joint_calls_keep]):
   - that every declared call that a statement binds has [call_keeps]
     (a run only adds to the tables and raises the counters; no flag is
     written after the setup): a claim per call, with lines read;
   - the laws of [stays] ([stays_laws]: reflexive and transitive);
     that the table of the state answers for every identifier held;
     that each view follows the states ([view_follows]);
   - that each creator has [creates_fresh] and each interning [interns]
     (int_ids.ml 374, 506, 574, 820, 912; continuation.ml 109 to 125),
     under the bound on the counters in [ok]; each with [call_keeps],
     which the two forms state, not infer;
   - that the table of each view answers for every identifier held
     ([view_covers]);
   - that the readings follow the states ([readings_follow]; its two
     fields of a type and of an environment apart, [type_env_follow]),
     and that the reading of a type of a variable of a held accumulator
     is a type held;
   - that each callback that a claim quantifies over has
     [callback_keeps], or the claim restricts its callbacks.
   - that a reading sends an identifier new at a state to a name of
     the model that the reading of no value held there has (so that a
     name made is new in the model's term too; a statement about the
     opening of a Let_cont needs it of the continuations and
     parameters that an opening makes).
   NOT DECIDED: WHAT ok, held, stays AND THE VIEWS ARE for the
   compiler, and which inputs are admitted (the meaning in words above
   is not a definition); the endpoints of [stays] do not show that no
   flag is written and restored between them; the exhaustion or reset
   of a counter; the IMPORTS: an identifier of another unit has a stamp
   of that unit's counter, so the bound of [ok] on the counters is of
   the entries of the current unit, and a term inlined from another
   unit holds, under its renaming, identifiers that no table of [s]
   has until the import adds them: [held] must then speak of what they
   get on import (import_and_rename makes them in the current unit);
   a form for a callback that takes a continuation (what [K] is given,
   and at which states it is called; the frame [x] names what its
   closure holds); what [ok] needs of the current unit, the units loaded
   and the resolver (a name absent from an environment's map is looked
   up through them, types/env/typing_env.ml 408 to 472); what is held
   at an opaque code (a record of states says it); the closures,
   printers and resolvers that a call may run (they have no code). NO
   LAW OF [held] HERE IS A PROPERTY THAT A STATEMENT WANTS TO PROVE.

   NOT COVERED BY [readings_follow]: the fields [value_of], [fits],
   [contents_of] and [pair_contents_of] of the readings (of numbers and
   sets; none reads a table). A VIEW COVERS only the identifiers of its
   own kind: [view_covers] of the view of constants on [Simple.t] is
   false of a variable or a symbol held; it is to be asked only of a
   view whose identifiers are all of its kind.

   WHAT THE FORM HAS. The invariant defined (the reached
   set, from the seed meant: the starts of Simplify on a unit; the
   list of record: the entries kept of the forms that its generators
   read, among them the first-order declared calls and the imports, and
   the selected call sites); the laws over "after" as one group, with
   the readings of a number and of a set held at a state the same at a
   later state ([numbers_fixed]), the table of names, and an alias type read
   through its simple; the forms over a machine, so that a group takes
   its calls, its state and its monad as parameters and ONE definition
   is taken at the declared calls in a theorem and at toy calls in
   an Example; the walk with two facts, with a caught exception, through
   a call's text at one state, and the frame of a call. THE READINGS
   AT A STATE read the constants inside a type and an environment
   through the tables of that state, as of a simple ([consts_read]
   speaks of a simple only); the provers are claims of the compiler
   only so.
   THE SEED ADMITS, of the starts: tables that are not empty (the
   driver keeps them between the units of one command, and the
   counters run on: driver/compenv.ml 931 to 937, flambda2.ml 344 and
   360); any current unit; any loader. It assumes nothing of them.
   UNTRANSPORTED, AND OWED WHERE A PROOF USES THEM: readings not in
   the one group (of expressions, of the way up, of variables and
   symbols by name).
   THE TABLE OF CONSTANTS ([consts_read]): the
   reading of a simple held as a constant is the description that the
   view of the table of constants of that state gives it; so a claim
   of a call that interns a constant may say what the table gives the
   identifier answered ([interns]), and the reading at the state after
   follows ([interns_reads_const], [table_reads_const]). The two
   witnesses above. The lemmas and tactics of the walk are in
   SimplifyStatesProofs.v.

   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaModel.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Int_ids Simple.
From SimplifyPortAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* A record of states of the machine of the text, over the codes of the
   declared types: [ok] (the states that a run of Simplify can be in,
   under one configuration, meant; see the head); what is held at each
   opaque code (the state holds every identifier of the value, meant);
   [stays] (the state [s'] comes after [s] in a run: every entry of
   every table of [s] is in [s'], with its description; no counter is
   lower; the flags are the same, meant). IN THE COMMENTS OF THIS
   FOLDER, of states, "[s'] comes after [s]", "a later state" and "after
   [s]" stand for [stays St s s'] (over a machine, [gstays] or
   [cstays]); they do NOT say that [s'] is strictly later. That a state
   stays to itself is the law [stays_refl] of [stays_laws], which a
   statement has only where it takes those laws. At the states of record
   ([record_states], SimplifyTextCallsSpec.v) [stays] is [cafter]
   (SimplifyCodesSpec.v), which holds of [s] and [s] by its first case
   ([cafter_refl]) with no premise; there [reached_stays_laws]
   (SimplifyReachedSpec.v) gives the laws. *)
Definition states : Type :=
  @gstates opaque0 El_o0 opaque1 El_o1 port_machine.

Abbreviation dcoded X := (Coded opaque0 El_o0 opaque1 El_o1 X).

Definition ok (St : states) : ocaml_state -> Prop := gok St.

Definition stays (St : states) : ocaml_state -> ocaml_state -> Prop :=
  gstays St.

(* What is held at a code, and of a value of a concrete type, its code
   found by the class. *)
Definition held_at (St : states) (c : dcode) (s : ocaml_state) (v : dEl c)
    : Prop :=
  cheld St c s v.

Definition held (St : states) {X : Type} {C : dcoded X} (s : ocaml_state)
    (x : X) : Prop :=
  gheld St s x.

Arguments held St {X C} s x.

(* THE LAWS OF [stays], A GROUP OF CLAIMS. *)
Record stays_laws (St : states) : Prop := {
  stays_refl : forall s : ocaml_state, stays St s s;
  stays_trans :
    forall s1 s2 s3 : ocaml_state,
      stays St s1 s2 -> stays St s2 s3 -> stays St s1 s3
}.

(* ======================================================================== *)
(* 2. The form                                                              *)
(* ======================================================================== *)

(* The state [s'] holds every value that [s] holds, at every code. *)
Definition grows (St : states) (s s' : ocaml_state) : Prop :=
  forall (c : dcode) (v : dEl c), held St s v -> held St s' v.

(* THE NEW FORM: from every state [s] with [ok] that holds [x], at
   every fuel, if [m] returns, [Q s] holds of the answer and the state
   after. [Q] sees the state before, so that a claim may say that a
   name made is new at it. [x] is chosen by the user of a claim: the
   inputs of the call AND whatever else must stay held (the frame).
   Nothing is said of an exception or of a run out of fuel. *)
Definition if_returns_ok (St : states) {X A : Type} {CX : dcoded X} (x : X)
    (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> held St s x -> wp m (Q s) any_exn n s.

(* THE FIELD THAT A GROUP GAINS FOR A CALL: from every state with [ok]
   that holds [x], where [m] returns or raises, the state after has
   [ok], holds the answer or the exception (an exception is held at
   every state), holds what the state before held, and comes after it
   ([stays]). *)
Definition call_keeps (St : states) {X A : Type} {CX : dcoded X}
    {CA : dcoded A} (x : X) (m : M A) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> held St s x ->
    wp m
      (fun a s' => ok St s' /\ held St s' a /\ grows St s s' /\ stays St s s')
      (fun e s' => ok St s' /\ held St s' e /\ grows St s s' /\ stays St s s')
      n s.

(* A CALLBACK'S CONTRACT: on every argument, from the states that hold
   it and the roots [fr] of the closure, the call keeps (at a concrete
   type, [call_keeps St (fr, a) (f a)], by computation). *)
Definition callback_keeps (St : states) {F A B : Type} {CF : dcoded F}
    {CA : dcoded A} {CB : dcoded B} (fr : F) (f : A -> M B) : Prop :=
  forall (a : A) (n : nat) (s : ocaml_state),
    ok St s -> held St s fr -> held St s a ->
    wp (f a)
      (fun b s' => ok St s' /\ held St s' b /\ grows St s s' /\ stays St s s')
      (fun e s' => ok St s' /\ held St s' e /\ grows St s s' /\ stays St s s')
      n s.

(* THE FORM WITH A PREMISE ON THE START STATE: from every state [s]
   with [ok] and [P s] that holds [x], at every fuel, if [m] returns,
   [Q s] holds of the answer and the state after. *)
Definition if_returns_okp (St : states) (P : ocaml_state -> Prop)
    {X A : Type} {CX : dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> P s -> held St s x -> wp m (Q s) any_exn n s.

(* THE FORM OF A CALL AFTER ANOTHER: from every state with [ok] that
   comes after [s0] and holds [x]. In a nest of calls (what a statement
   asks of the calls of a text), each inner call is asked in this form
   with [s0] the state after the end of the call before, and the first
   from the states after the state of the call of the text. The nest
   alone does not say that the state after a call comes after the state
   of that call: at the states of record the keeping of the calls of
   the list says it, and with [stays] reflexive and transitive every
   state asked along a path of the nest then comes after the first; of
   an arbitrary record of states the nest does not say it. *)
Definition later_ok (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  if_returns_okp St (fun s => stays St s0 s) x m Q.

(* The same, where [m] raises nothing and returns only [a]. *)
Definition later_answers_only (St : states) (s0 : ocaml_state)
    {X A : Type} {CX : dcoded X} (x : X) (m : M A) (a : A) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> stays St s0 s -> held St s x ->
    match run m n s with
    | Returned a' _ => a' = a
    | Raised _ _ => False
    | Out_of_fuel => True
    end.

(* The same, where [m] answers at the same state what [P] says. *)
Definition later_same (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : dcoded X} (x : X) (m : M A) (P : A -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> stays St s0 s -> held St s x ->
    wp m (fun a s' => P a /\ s' = s) any_exn n s.

(* The same, where [m] raises nothing: its exception branch is False. *)
Definition later_answers (St : states) (s0 : ocaml_state) {X A : Type}
    {CX : dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> stays St s0 s -> held St s x ->
    wp m (Q s) (fun _ _ => False) n s.

(* THE REST, a premise on a function given (as [down_to_up]): from every
   state with [ok] after [s0] that holds what is handed on and where
   [handed] reads it, the rest ends in [Q s0]. Asked of the caller; the
   readings of what is handed on are read at that state. *)
Definition down_rest_ok (St : states) (cd ca : dcode) {R : Type}
    (handed : ocaml_state -> dEl cd -> dEl ca -> Prop)
    (f : dEl cd -> dEl ca -> M R)
    (Q : ocaml_state -> R -> ocaml_state -> Prop) (s0 : ocaml_state) : Prop :=
  forall (s1 : ocaml_state) (n : nat) (d : dEl cd) (a : dEl ca),
    ok St s1 -> stays St s0 s1 -> held St s1 (d, a) -> handed s1 d a ->
    wp (f d a) (Q s0) any_exn n s1.

(* THE READINGS AT EACH STATE FOLLOW THE STATES: for a value held, the
   reading at a later state is the reading at the earlier one; and the
   type that the reading gives a variable of a held accumulator is
   held. A group of claims, of the readings. *)
Record readings_follow (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  simple_follows :
    forall (s s' : ocaml_state) (v : SimplifyPort.decl.Simple.t),
      stays St s s' -> held St s v -> simple_of (Rs s') v = simple_of (Rs s) v;
  type_follows :
    forall (s s' : ocaml_state) (t : SimplifyPort.decl.Flambda2_types.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t;
  env_follows :
    forall (s s' : ocaml_state)
      (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s te ->
      (env_reads (Rs s') te tenv <-> env_reads (Rs s) te tenv);
  variable_follows :
    forall (s s' : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t),
      stays St s s' -> held St s (dacc, x) ->
      type_of_variable (Rs s') dacc x = type_of_variable (Rs s) dacc x;
  variable_type_held :
    forall (s : ocaml_state) (dacc : SimplifyPort.decl.Downwards_acc.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      ok St s -> held St s (dacc, x) ->
      type_of_variable (Rs s) dacc x = Some ty -> held St s ty
}.

(* Two fields of [readings_follow] named apart: the reading of a type
   and of an environment follow the states. A statement whose proof
   uses only these two takes this group as its premise
   ([readings_follow_type_env]: [readings_follow] gives it). *)
Record type_env_follow (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  te_type_follows :
    forall (s s' : ocaml_state) (t : SimplifyPort.decl.Flambda2_types.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t;
  te_env_follows :
    forall (s s' : ocaml_state)
      (te : SimplifyPort.decl.Flambda2_types.Typing_env.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s te ->
      (env_reads (Rs s') te tenv <-> env_reads (Rs s) te tenv)
}.

Definition readings_follow_type_env_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    readings_follow St Rs -> type_env_follow St Rs.

(* A VIEW OF ONE TABLE OF IDENTIFIERS: the description that the table
   of a state gives an identifier, if any. *)
Definition table_view (Id D : Type) : Type := gtable_view port_machine Id D.

Definition lookup {Id D : Type} (t : table_view Id D) :
    ocaml_state -> Id -> option D :=
  glookup t.

(* The table of [s'] keeps every entry of the table of [s]. *)
Definition table_grows {Id D : Type} (t : table_view Id D)
    (s s' : ocaml_state) : Prop :=
  forall (i : Id) (d : D), lookup t s i = Some d -> lookup t s' i = Some d.

(* AN IDENTIFIER NEW AT [s]: the table of [s] has no entry for it. *)
Definition new_at {Id D : Type} (t : table_view Id D) (s : ocaml_state)
    (i : Id) : Prop :=
  lookup t s i = None.

(* A VIEW COVERS WHAT IS HELD: its table answers for every identifier
   held. A claim, of each view. *)
Definition view_covers (St : states) {Id D : Type} {CI : dcoded Id}
    (t : table_view Id D) : Prop :=
  forall (s : ocaml_state) (i : Id), ok St s -> held St s i ->
    lookup t s i <> None.

(* A CREATOR: the call keeps, and where it returns an identifier, it is
   new at the state before, it has the description [d] after, and every
   entry before is kept. (Of the counters, the bound is in [ok].) *)
Definition creates_fresh (St : states) {X Id D : Type} {CX : dcoded X}
    {CI : dcoded Id} (t : table_view Id D) (x : X) (m : M Id) (d : D)
    : Prop :=
  call_keeps St x m /\ if_returns_ok St x m
    (fun s i s' => new_at t s i /\ lookup t s' i = Some d
                   /\ table_grows t s s').

(* AN INTERNING: the call keeps, and where it returns an identifier, it
   has the description [d] after (an old entry or a new one), and every
   entry before is kept. Where Naked_immediate n and Tagged_immediate n
   share a hash, the second made gets the next free slot: that is what
   the answer's lookup says, whatever the slot. *)
Definition interns (St : states) {X Id D : Type} {CX : dcoded X}
    {CI : dcoded Id} (t : table_view Id D) (x : X) (m : M Id) (d : D)
    : Prop :=
  call_keeps St x m /\ if_returns_ok St x m
    (fun s i s' => lookup t s' i = Some d /\ table_grows t s s').

(* A VIEW FOLLOWS THE STATES: where a state comes after another, the
   table that the view gives keeps EVERY ENTRY, held or not (an entry
   of another unit too). A claim, of each view. *)
Definition view_follows (St : states) {Id D : Type} (t : table_view Id D)
    : Prop :=
  forall s s' : ocaml_state, stays St s s' -> table_grows t s s'.

(* A READING THROUGH THE TABLE OF THE STATE: the identifier [i] reads as
   [m] at [s] where its description there reads as [m]. *)
Definition reads_at {Id D Mo : Type} (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s : ocaml_state) (i : Id) (m : Mo)
    : Prop :=
  exists d : D, lookup t s i = Some d /\ descr_reads d m.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* THE LAW OF [bind]: where the first call keeps and its answer has [R]
   at the state after, and the rest from any such state gives [Q]. *)
Definition if_returns_ok_bind_statement : Prop :=
  forall (St : states) (cx ca : dcode) (B : Type) (x : dEl cx)
    (m : M (dEl ca)) (k : dEl ca -> M B)
    (R : ocaml_state -> dEl ca -> ocaml_state -> Prop)
    (Q : ocaml_state -> B -> ocaml_state -> Prop),
    call_keeps St x m -> if_returns_ok St x m R ->
    (forall (s : ocaml_state) (a : dEl ca) (n : nat) (s' : ocaml_state),
       R s a s' -> ok St s' -> held St s' (x, a) ->
       wp (k a) (Q s) any_exn n s') ->
    if_returns_ok St x (bind m k) Q.

(* The same where [R] and [Q] do not read the states and the rest is
   in the new form, of [x] and the answer. *)
Definition if_returns_ok_bind_free_statement : Prop :=
  forall (St : states) (cx ca : dcode) (B : Type) (x : dEl cx)
    (m : M (dEl ca)) (k : dEl ca -> M B) (R : dEl ca -> Prop)
    (Q : B -> Prop),
    call_keeps St x m -> if_returns_ok St x m (fun _ a _ => R a) ->
    (forall a : dEl ca,
       R a -> if_returns_ok St (x, a) (k a) (fun _ b _ => Q b)) ->
    if_returns_ok St x (bind m k) (fun _ b _ => Q b).

(* A CLAIM OF EVERY STATE GIVES THE NEW FORM, for every [x]. *)
Definition if_returns_gives_ok_statement : Prop :=
  forall (St : states) (cx : dcode) (A : Type) (x : dEl cx) (m : M A)
    (Q : A -> Prop),
    if_returns m Q -> if_returns_ok St x m (fun _ a _ => Q a).

(* [grows] is reflexive and transitive. *)
Definition grows_refl_statement : Prop :=
  forall (St : states) (s : ocaml_state), grows St s s.

(* Of any record of states: [grows] is transitive. *)
Definition grows_trans_statement : Prop :=
  forall (St : states) (s1 s2 s3 : ocaml_state),
    grows St s1 s2 -> grows St s2 s3 -> grows St s1 s3.

(* A READING THROUGH THE TABLE IS KEPT AS THE TABLE GROWS. *)
Definition reads_at_grows_statement : Prop :=
  forall (Id D Mo : Type) (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s s' : ocaml_state) (i : Id) (m : Mo),
    table_grows t s s' ->
    reads_at t descr_reads s i m -> reads_at t descr_reads s' i m.

(* TWO CALLS THAT KEEP MAKE ONE THAT KEEPS. *)
Definition call_keeps_bind_statement : Prop :=
  forall (St : states) (cx ca cb : dcode) (x : dEl cx) (m : M (dEl ca))
    (k : dEl ca -> M (dEl cb)),
    stays_laws St ->
    call_keeps St x m -> (forall a : dEl ca, call_keeps St (x, a) (k a)) ->
    call_keeps St x (bind m k).

(* A VALUE READ AT ONE STATE IS READ THE SAME AT A LATER ONE: through a
   view that follows the states. *)
Definition reads_at_stays_statement : Prop :=
  forall (St : states) (Id D Mo : Type) (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s s' : ocaml_state) (i : Id) (m : Mo),
    view_follows St t -> stays St s s' ->
    reads_at t descr_reads s i m -> reads_at t descr_reads s' i m.

(* THE LAW OF [bind] OF THE FORM WITH A PREMISE ON THE START: the rest
   is given the start state, its [ok], its premise and what it holds,
   and that the state after the first call has [ok], holds [x] and the
   answer, comes after the start and holds what it held. *)
Definition if_returns_okp_bind_statement : Prop :=
  forall (St : states) (P : ocaml_state -> Prop) (cx ca : dcode) (B : Type)
    (x : dEl cx) (m : M (dEl ca)) (k : dEl ca -> M B)
    (R : ocaml_state -> dEl ca -> ocaml_state -> Prop)
    (Q : ocaml_state -> B -> ocaml_state -> Prop),
    call_keeps St x m -> if_returns_okp St P x m R ->
    (forall (s : ocaml_state) (a : dEl ca) (n : nat) (s' : ocaml_state),
       ok St s -> P s -> held St s x -> R s a s' ->
       ok St s' -> held St s' (x, a) -> grows St s s' -> stays St s s' ->
       wp (k a) (Q s) any_exn n s') ->
    if_returns_okp St P x (bind m k) Q.

(* A CALL ASKED AFTER [s0] IS ASKED AFTER EVERY LATER STATE: where [s1]
   comes after [s0], what is asked from the states after [s0] holds
   from the states after [s1]. *)
Definition later_ok_later_statement : Prop :=
  forall (St : states) (s0 s1 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    stays_laws St -> stays St s0 s1 ->
    later_ok St s0 x m Q -> later_ok St s1 x m Q.

(* A claim of the form asked from every state gives the form asked
   after any state. *)
Definition if_returns_ok_gives_later_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_ok St x m Q -> later_ok St s0 x m Q.

(* A CLAIM OF THE FORM WITHOUT A PREMISE GIVES THE ONE WITH. *)
Definition if_returns_ok_gives_okp_statement : Prop :=
  forall (St : states) (P : ocaml_state -> Prop) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_ok St x m Q -> if_returns_okp St P x m Q.

(* What a creator answers reads at the state after as its description
   reads. *)
Definition creates_fresh_reads_statement : Prop :=
  forall (St : states) (cx ci : dcode) (D Mo : Type)
    (t : table_view (dEl ci) D) (descr_reads : D -> Mo -> Prop)
    (x : dEl cx) (m : M (dEl ci)) (d : D) (mo : Mo),
    creates_fresh St t x m d -> descr_reads d mo ->
    if_returns_ok St x m
      (fun s i s' => new_at t s i /\ reads_at t descr_reads s' i mo).

(* THE FORMS OVER A MACHINE AT THE MACHINE OF THE TEXT ARE THE FORMS OVER
   [M] (each statement, of two conditions that agree at every state and
   answer, so that a nest is carried over level by level). *)
Definition port_if_returns_ok_iff_statement : Prop :=
  forall (St : states) (cx : dcode) (A : Type) (x : dEl cx) (m : M A)
    (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' <-> Q' s a s') ->
    (if_returns_ok St x m Q <-> gif_returns_ok St x m Q').

Definition port_if_returns_okp_iff_statement : Prop :=
  forall (St : states) (P : ocaml_state -> Prop) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' <-> Q' s a s') ->
    (if_returns_okp St P x m Q <-> gif_returns_okp St P x m Q').

Definition port_later_ok_iff_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' <-> Q' s a s') ->
    (later_ok St s0 x m Q <-> glater_ok St s0 x m Q').

Definition port_later_answers_iff_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q Q' : ocaml_state -> A -> ocaml_state -> Prop),
    (forall s a s', Q s a s' <-> Q' s a s') ->
    (later_answers St s0 x m Q <-> glater_answers St s0 x m Q').

Definition port_later_same_iff_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (P : A -> Prop),
    later_same St s0 x m P <-> glater_same St s0 x m P.

Definition port_down_rest_ok_iff_statement : Prop :=
  forall (St : states) (cd ca : dcode) (R : Type)
    (handed : ocaml_state -> dEl cd -> dEl ca -> Prop)
    (f : dEl cd -> dEl ca -> M R)
    (Q : ocaml_state -> R -> ocaml_state -> Prop) (s0 : ocaml_state),
    down_rest_ok St cd ca handed f Q s0 <-> gdown_rest_ok St handed f Q s0.

Definition port_call_keeps_iff_statement : Prop :=
  forall (St : states) (cx ca : dcode) (x : dEl cx) (m : M (dEl ca)),
    call_keeps St x m <-> gcall_keeps St x m.

(* ======================================================================== *)
(* 4. The table of constants                                                *)
(* ======================================================================== *)

(* THE READINGS OF CONSTANTS ARE THOSE OF THE TABLE OF THE STATE: a
   simple held at a state with [ok] reads there as the constant [c] of
   the model exactly where the view [tc] of the table of constants gives
   it a description that [cr] reads as [c]. A group of claims, of the
   readings. [tc] is MEANT to be the compiler's table of constants
   (identifiers/int_ids.ml 366 to 374: Const.create is Table.add on it),
   seen from the simples whose flags are those of a constant (745 to
   752); [cr] is MEANT to read each description as one constant of the
   model (Naked_immediate n as the model's Naked_immediate of n, and so
   on). With the claim [interns] of a call that makes a constant, it
   says that what the call answers reads, at the state after, as the
   constant made, whatever identifier the table gave it. *)
Record consts_read (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop) : Prop := {
  const_reads_by_table :
    forall (s : ocaml_state) (v : SimplifyPort.decl.Simple.t)
      (c : FlambdaModel.const),
      ok St s -> held St s v ->
      (simple_reads (Rs s) v (FlambdaModel.Const c) <-> reads_at tc cr s v c);
  consts_follow : view_follows St tc
}.

(* What the table of a state gives a simple held, the reading of that
   state gives it. *)
Definition table_reads_const_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (s : ocaml_state) (v : SimplifyPort.decl.Simple.t)
    (d : SimplifyPort.decl.Int_ids.Const.Descr.t) (c : FlambdaModel.const),
    consts_read St Rs tc cr -> ok St s -> held St s v ->
    lookup tc s v = Some d -> cr d c ->
    simple_reads (Rs s) v (FlambdaModel.Const c).

(* AN INTERNING OF A CONSTANT: what it answers reads, at the state
   after, as the constant that its description reads as. *)
Definition interns_reads_const_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view SimplifyPort.decl.Simple.t
            SimplifyPort.decl.Int_ids.Const.Descr.t)
    (cr : SimplifyPort.decl.Int_ids.Const.Descr.t -> FlambdaModel.const ->
          Prop)
    (cx : dcode) (x : dEl cx) (m : M SimplifyPort.decl.Simple.t)
    (d : SimplifyPort.decl.Int_ids.Const.Descr.t) (c : FlambdaModel.const),
    consts_read St Rs tc cr -> interns St tc x m d -> cr d c ->
    if_returns_ok St x m
      (fun _ v s' => simple_reads (Rs s') v (FlambdaModel.Const c)).

(* ======================================================================== *)
(* 5. The two witnesses at the ends                                         *)
(* ======================================================================== *)

(* NO STATE HAS [ok]: every statement of the form holds, and says
   nothing. *)
Definition empty_states : states :=
  {| cok := fun _ => False; cheld_base := fun _ _ _ => True;
     cstays := fun _ _ => True |}.

(* At the record of states in which no state has [ok], every [if_returns_okp]
   holds: a statement over it says nothing. *)
Definition empty_okp_statement : Prop :=
  forall (P : ocaml_state -> Prop) (cx : dcode) (A : Type) (x : dEl cx)
    (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_okp empty_states P x m Q.

(* EVERY STATE HAS [ok], HOLDS EVERY VALUE AND STAYS AFTER EVERY
   OTHER: the laws hold, every call keeps, one reading at every state
   follows; and a statement of the form there is the landed one. *)
Definition trivial_states : states :=
  {| cok := fun _ => True; cheld_base := fun _ _ _ => True;
     cstays := fun _ _ => True |}.

(* At that record every value of every code is held, and the laws of
   [stays] hold. *)
Definition trivial_held_statement : Prop :=
  forall (c : dcode) (s : ocaml_state) (v : dEl c),
    held_at trivial_states c s v.

Definition trivial_stays_laws_statement : Prop := stays_laws trivial_states.

(* At that record, every computation keeps the states. *)
Definition trivial_call_keeps_statement : Prop :=
  forall (cx ca : dcode) (x : dEl cx) (m : M (dEl ca)),
    call_keeps trivial_states x m.

(* At that record, readings that are the same at every state follow the
   states. *)
Definition trivial_readings_follow_statement : Prop :=
  forall R : readings, readings_follow trivial_states (fun _ => R).

(* At that record, [if_returns_okp] with no premise on the start gives
   [if_returns]: what the answer is, from every state, if the computation
   returns. *)
Definition okp_trivial_gives_statement : Prop :=
  forall (cx : dcode) (A : Type) (x : dEl cx) (m : M A) (Q : A -> Prop),
    if_returns_okp trivial_states (fun _ => True) x m (fun _ a _ => Q a) ->
    if_returns m Q.
