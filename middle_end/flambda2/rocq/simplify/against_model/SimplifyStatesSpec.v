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


(* This file defines premises on calls of the Rocq text of Simplify for a
   chosen record of states, asked from the states with [ok] that hold the
   inputs of a call rather than from every state. README.md explains the
   terms reading, codes, held, [ok], [stays] and keeps the states.

   A record of states ([states]) gives [ok], what a state holds at each
   opaque code, and [stays]. [ok s] is meant to say that the flags of [s] are
   those of one configuration fixed after the driver's setup, that each table
   maps an identifier to one description, that each counter is above every
   stamp of the current unit in its table and below max_int, and that the
   current unit and the units loaded agree with the tables. [held s v] is
   meant to say that every identifier in [v], as OCaml holds it (transitively,
   under delayed renamings, in coercions and in what a closure captures), is
   in the tables of [s]. These are intended meanings, not definitions. Tables
   persist across the units of one command (driver/compenv.ml 931 to 937,
   flambda2.ml 344 and 360). When the local map lacks a name from another
   unit, lookup consults the resolver (types/env/typing_env.ml 408 to 472).

   The file defines these premises, [call_keeps], views of the tables and
   the unproved groups of claims [stays_laws], [readings_follow],
   [type_env_follow] and [consts_read]. The statements, proved in
   SimplifyStatesProofs.v, are laws of [bind], that [if_returns] implies
   [if_returns_ok], that the forms over [M] agree with those over a machine
   at [port_machine], laws of readings through a table, and facts about
   [empty_states] and [trivial_states]. It follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Int_ids Simple.
From SimplifyAgainstModel Require Import FlambdaPortIntArithInvalidSpec
  SimplifyReadingsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

(* A record of states of the machine of the text, at the codes of the
   declared types and of the types of the text (SimplifyCodesDecl.v). *)
Definition states : Type :=
  @gstates opaque0 El_o0 opaque1 El_o1 port_machine.

Abbreviation dcoded X := (Coded opaque0 El_o0 opaque1 El_o1 X).

Definition ok (St : states) : ocaml_state -> Prop := gok St.

Definition stays (St : states) : ocaml_state -> ocaml_state -> Prop :=
  gstays St.

(* What a state holds at a code, and what it holds of a value of a concrete
   type, whose code the class [Coded] finds. *)
Definition held_at (St : states) (c : dcode) (s : ocaml_state) (v : dEl c)
    : Prop :=
  cheld St c s v.

(* CR-someday mshinwell: [held], as intended, leaves out a term inlined
   from another unit before the import adds its identifiers to the
   tables. *)
Definition held (St : states) {X : Type} {C : dcoded X} (s : ocaml_state)
    (x : X) : Prop :=
  gheld St s x.

Arguments held St {X C} s x.

(* A group of claims: [stays] is reflexive and transitive. *)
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

(* From every state [s] with [ok] that holds [x], at every fuel, if [m]
   returns, [Q s] holds of the answer and the state after. [Q] sees the state
   before, so that a claim may say that a name made is new there. [x] groups
   the inputs of the call with anything else that must stay held. *)
Definition if_returns_ok (St : states) {X A : Type} {CX : dcoded X} (x : X)
    (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> held St s x -> wp m (Q s) any_exn n s.

(* The call keeps the states: from every state with [ok] that holds [x],
   where [m] returns or raises, the state after has [ok], holds the answer or
   the exception, holds what the state before held, and comes after it. *)
Definition call_keeps (St : states) {X A : Type} {CX : dcoded X}
    {CA : dcoded A} (x : X) (m : M A) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> held St s x ->
    wp m
      (fun a s' => ok St s' /\ held St s' a /\ grows St s s' /\ stays St s s')
      (fun e s' => ok St s' /\ held St s' e /\ grows St s s' /\ stays St s s')
      n s.

(* The contract of a callback [f], with [fr] the roots of its closure, chosen
   by the user of the claim: on every argument [a], from every state with
   [ok] that holds [fr] and [a], the call [f a] keeps the states. *)
Definition callback_keeps (St : states) {F A B : Type} {CF : dcoded F}
    {CA : dcoded A} {CB : dcoded B} (fr : F) (f : A -> M B) : Prop :=
  forall (a : A) (n : nat) (s : ocaml_state),
    ok St s -> held St s fr -> held St s a ->
    wp (f a)
      (fun b s' => ok St s' /\ held St s' b /\ grows St s s' /\ stays St s s')
      (fun e s' => ok St s' /\ held St s' e /\ grows St s s' /\ stays St s s')
      n s.

(* As [if_returns_ok], from the states that also satisfy [P]. *)
Definition if_returns_okp (St : states) (P : ocaml_state -> Prop)
    {X A : Type} {CX : dcoded X} (x : X) (m : M A)
    (Q : ocaml_state -> A -> ocaml_state -> Prop) : Prop :=
  forall (n : nat) (s : ocaml_state),
    ok St s -> P s -> held St s x -> wp m (Q s) any_exn n s.

(* A premise anchored at [s0]: as [if_returns_ok], from the states that come
   after [s0]. In a nest of premises on calls, each inner call is asked in
   this form, with [s0] the state where the call before it ends. *)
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

(* A premise on the rest of the way down, a function [f] given as
   [down_to_up]: from every state [s1] with [ok] that comes after [s0], holds
   [d] and [a], and where [handed s1 d a] holds, if [f d a] returns, [Q s0]
   holds of the answer and the state after. The caller establishes it. *)
Definition down_rest_ok (St : states) (cd ca : dcode) {R : Type}
    (handed : ocaml_state -> dEl cd -> dEl ca -> Prop)
    (f : dEl cd -> dEl ca -> M R)
    (Q : ocaml_state -> R -> ocaml_state -> Prop) (s0 : ocaml_state) : Prop :=
  forall (s1 : ocaml_state) (n : nat) (d : dEl cd) (a : dEl ca),
    ok St s1 -> stays St s0 s1 -> held St s1 (d, a) -> handed s1 d a ->
    wp (f d a) (Q s0) any_exn n s1.

(* A group of claims: held simples, types and typing environments keep their
   readings at later states. For a held accumulator and variable, the type
   that the reading gives the variable is the same there; at a state with
   [ok], any type so given is held. *)
Record readings_follow (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  simple_follows :
    forall (s s' : ocaml_state) (v : Simplify.decl.Simple.t),
      stays St s s' -> held St s v -> simple_of (Rs s') v = simple_of (Rs s) v;
  type_follows :
    forall (s s' : ocaml_state) (t : Simplify.decl.Flambda2_types.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t;
  env_follows :
    forall (s s' : ocaml_state)
      (te : Simplify.decl.Flambda2_types.Typing_env.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s te ->
      (env_reads (Rs s') te tenv <-> env_reads (Rs s) te tenv);
  variable_follows :
    forall (s s' : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t),
      stays St s s' -> held St s (dacc, x) ->
      type_of_variable (Rs s') dacc x = type_of_variable (Rs s) dacc x;
  variable_type_held :
    forall (s : ocaml_state) (dacc : Simplify.decl.Downwards_acc.t)
      (x : Simplify.decl.Bound_var.t)
      (ty : Simplify.decl.Flambda2_types.t),
      ok St s -> held St s (dacc, x) ->
      type_of_variable (Rs s) dacc x = Some ty -> held St s ty
}.

(* The two fields of [readings_follow] for types and typing environments, as
   a group of their own, for the statements whose proofs use only these
   ([readings_follow_type_env] derives it from [readings_follow]). *)
Record type_env_follow (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  te_type_follows :
    forall (s s' : ocaml_state) (t : Simplify.decl.Flambda2_types.t),
      stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t;
  te_env_follows :
    forall (s s' : ocaml_state)
      (te : Simplify.decl.Flambda2_types.Typing_env.t)
      (tenv : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t),
      stays St s s' -> held St s te ->
      (env_reads (Rs s') te tenv <-> env_reads (Rs s) te tenv)
}.

Definition readings_follow_type_env_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    readings_follow St Rs -> type_env_follow St Rs.

(* A view of one table of identifiers: the description, if any, that the
   table of a state gives an identifier. *)
Definition table_view (Id D : Type) : Type := gtable_view port_machine Id D.

Definition lookup {Id D : Type} (t : table_view Id D) :
    ocaml_state -> Id -> option D :=
  glookup t.

(* The table of [s'] keeps every entry of the table of [s]. *)
Definition table_grows {Id D : Type} (t : table_view Id D)
    (s s' : ocaml_state) : Prop :=
  forall (i : Id) (d : D), lookup t s i = Some d -> lookup t s' i = Some d.

(* An identifier new at [s]: the table of [s] has no entry for it. *)
Definition new_at {Id D : Type} (t : table_view Id D) (s : ocaml_state)
    (i : Id) : Prop :=
  lookup t s i = None.

(* A claim of a view: at each state with [ok], the view has an entry for
   every held identifier of its type of identifiers. The view of constants on
   [Simple.t] fails it if such a state holds a variable or a symbol. *)
Definition view_covers (St : states) {Id D : Type} {CI : dcoded Id}
    (t : table_view Id D) : Prop :=
  forall (s : ocaml_state) (i : Id), ok St s -> held St s i ->
    lookup t s i <> None.

(* A creator: the call keeps the states, and from every state with [ok] that
   holds [x], if it returns an identifier, that identifier is new at the state
   before, has the description [d] after, and every entry before is kept.
   This form and [interns] are meant for the functions that make identifiers
   in identifiers/int_ids.ml (lines 374, 506, 574, 820 and 912) and
   identifiers/continuation.ml (lines 109 to 125). *)
Definition creates_fresh (St : states) {X Id D : Type} {CX : dcoded X}
    {CI : dcoded Id} (t : table_view Id D) (x : X) (m : M Id) (d : D)
    : Prop :=
  call_keeps St x m /\ if_returns_ok St x m
    (fun s i s' => new_at t s i /\ lookup t s' i = Some d
                   /\ table_grows t s s').

(* An interning: the call keeps the states, and from every state with [ok]
   that holds [x], if it returns an identifier, that identifier has the
   description [d] after, in an old entry or a new one, and every entry before
   is kept. The claim does not fix the identifier: where Naked_immediate n and
   Tagged_immediate n share a hash, the one made second gets the next free
   slot. *)
Definition interns (St : states) {X Id D : Type} {CX : dcoded X}
    {CI : dcoded Id} (t : table_view Id D) (x : X) (m : M Id) (d : D)
    : Prop :=
  call_keeps St x m /\ if_returns_ok St x m
    (fun s i s' => lookup t s' i = Some d /\ table_grows t s s').

(* A claim of a view: where a state comes after another, the table that the
   view gives keeps every entry, held or not, including entries of other
   units. *)
Definition view_follows (St : states) {Id D : Type} (t : table_view Id D)
    : Prop :=
  forall s s' : ocaml_state, stays St s s' -> table_grows t s s'.

(* A reading through the table of the state: [i] has the reading [m] at [s]
   when its description there has the reading [m] under [descr_reads].
   Readings depend on the state because the identifier that a new datum gets
   depends on what the table holds: the compiler's Table_by_int_id.add hashes
   the description and probes on a collision. *)
Definition reads_at {Id D Mo : Type} (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s : ocaml_state) (i : Id) (m : Mo)
    : Prop :=
  exists d : D, lookup t s i = Some d /\ descr_reads d m.

(* ======================================================================== *)
(* 3. The statements                                                        *)
(* ======================================================================== *)

(* The law of [bind] for [if_returns_ok], where the first call keeps the
   states. *)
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

(* The same, where [R] and [Q] do not look at the states and the premise on
   the rest has the form [if_returns_ok], at [x] and the answer. *)
Definition if_returns_ok_bind_free_statement : Prop :=
  forall (St : states) (cx ca : dcode) (B : Type) (x : dEl cx)
    (m : M (dEl ca)) (k : dEl ca -> M B) (R : dEl ca -> Prop)
    (Q : B -> Prop),
    call_keeps St x m -> if_returns_ok St x m (fun _ a _ => R a) ->
    (forall a : dEl ca,
       R a -> if_returns_ok St (x, a) (k a) (fun _ b _ => Q b)) ->
    if_returns_ok St x (bind m k) (fun _ b _ => Q b).

(* A claim from every state gives [if_returns_ok], for every [x]. *)
Definition if_returns_gives_ok_statement : Prop :=
  forall (St : states) (cx : dcode) (A : Type) (x : dEl cx) (m : M A)
    (Q : A -> Prop),
    if_returns m Q -> if_returns_ok St x m (fun _ a _ => Q a).

(* [grows] is reflexive. *)
Definition grows_refl_statement : Prop :=
  forall (St : states) (s : ocaml_state), grows St s s.

(* [grows] is transitive. *)
Definition grows_trans_statement : Prop :=
  forall (St : states) (s1 s2 s3 : ocaml_state),
    grows St s1 s2 -> grows St s2 s3 -> grows St s1 s3.

(* A reading through a table is kept as the table grows. *)
Definition reads_at_grows_statement : Prop :=
  forall (Id D Mo : Type) (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s s' : ocaml_state) (i : Id) (m : Mo),
    table_grows t s s' ->
    reads_at t descr_reads s i m -> reads_at t descr_reads s' i m.

(* Under [stays_laws], two calls that keep the states, bound one after the
   other, make a call that keeps them. *)
Definition call_keeps_bind_statement : Prop :=
  forall (St : states) (cx ca cb : dcode) (x : dEl cx) (m : M (dEl ca))
    (k : dEl ca -> M (dEl cb)),
    stays_laws St ->
    call_keeps St x m -> (forall a : dEl ca, call_keeps St (x, a) (k a)) ->
    call_keeps St x (bind m k).

(* Through a view that follows the states, a reading at one state is a
   reading at every later state. *)
Definition reads_at_stays_statement : Prop :=
  forall (St : states) (Id D Mo : Type) (t : table_view Id D)
    (descr_reads : D -> Mo -> Prop) (s s' : ocaml_state) (i : Id) (m : Mo),
    view_follows St t -> stays St s s' ->
    reads_at t descr_reads s i m -> reads_at t descr_reads s' i m.

(* The law of [bind] for [if_returns_okp]. The rest may assume that the start
   state has [ok], satisfies [P] and holds [x], and that the state after the
   first call has [ok], holds [x] and the answer, holds what the start held
   and comes after it. *)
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

(* Under [stays_laws], [later_ok] at [s0] implies [later_ok] at every state
   that comes after [s0]. *)
Definition later_ok_later_statement : Prop :=
  forall (St : states) (s0 s1 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    stays_laws St -> stays St s0 s1 ->
    later_ok St s0 x m Q -> later_ok St s1 x m Q.

(* [if_returns_ok] gives [later_ok] at every state. *)
Definition if_returns_ok_gives_later_statement : Prop :=
  forall (St : states) (s0 : ocaml_state) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_ok St x m Q -> later_ok St s0 x m Q.

(* [if_returns_ok] gives [if_returns_okp], for every premise [P]. *)
Definition if_returns_ok_gives_okp_statement : Prop :=
  forall (St : states) (P : ocaml_state -> Prop) (cx : dcode) (A : Type)
    (x : dEl cx) (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_ok St x m Q -> if_returns_okp St P x m Q.

(* From every state with [ok] that holds [x], what a creator returns is new
   at that state, and at the state after it has every reading of its
   description. *)
Definition creates_fresh_reads_statement : Prop :=
  forall (St : states) (cx ci : dcode) (D Mo : Type)
    (t : table_view (dEl ci) D) (descr_reads : D -> Mo -> Prop)
    (x : dEl cx) (m : M (dEl ci)) (d : D) (mo : Mo),
    creates_fresh St t x m d -> descr_reads d mo ->
    if_returns_ok St x m
      (fun s i s' => new_at t s i /\ reads_at t descr_reads s' i mo).

(* At the machine of the text, the forms over [M] agree with the forms over a
   machine. The first four statements take two conditions that agree at every
   state and answer, so that a nest of premises can be carried over level by
   level. *)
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

(* A group of claims: at a state with [ok], a held simple has the constant
   [c] as a reading exactly when the view [tc] gives it a description that
   [cr] relates to [c]; and [tc] follows the states. [tc] is meant to be the
   compiler's table of constants, on which Const.create is Table.add
   (identifiers/int_ids.ml lines 366 to 374), seen from the simples whose
   flags are those of a constant (lines 745 to 752), and [cr] is meant to
   relate each description to one constant of the model. *)
Record consts_read (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop) : Prop := {
  const_reads_by_table :
    forall (s : ocaml_state) (v : Simplify.decl.Simple.t)
      (c : FlambdaIdentifiers.const),
      ok St s -> held St s v ->
      (simple_reads (Rs s) v (FlambdaIdentifiers.Const c) <-> reads_at tc cr s v c);
  consts_follow : view_follows St tc
}.

(* Under [consts_read], at a state with [ok], a held simple to which the
   table gives a description has as a reading each constant that [cr]
   relates to that description. *)
Definition table_reads_const_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (s : ocaml_state) (v : Simplify.decl.Simple.t)
    (d : Simplify.decl.Int_ids.Const.Descr.t) (c : FlambdaIdentifiers.const),
    consts_read St Rs tc cr -> ok St s -> held St s v ->
    lookup tc s v = Some d -> cr d c ->
    simple_reads (Rs s) v (FlambdaIdentifiers.Const c).

(* Under [consts_read], from every state with [ok] that holds [x], what an
   interning with the description [d] returns has at the state after, as a
   reading, each constant that [cr] relates to [d]. *)
Definition interns_reads_const_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simplify.decl.Simple.t
            Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (cx : dcode) (x : dEl cx) (m : M Simplify.decl.Simple.t)
    (d : Simplify.decl.Int_ids.Const.Descr.t) (c : FlambdaIdentifiers.const),
    consts_read St Rs tc cr -> interns St tc x m d -> cr d c ->
    if_returns_ok St x m
      (fun _ v s' => simple_reads (Rs s') v (FlambdaIdentifiers.Const c)).

(* ======================================================================== *)
(* 5. Two records of states at the extremes                                 *)
(* ======================================================================== *)

(* No state has [ok]. *)
Definition empty_states : states :=
  {| cok := fun _ => False; cheld_base := fun _ _ _ => True;
     cstays := fun _ _ => True |}.

(* At [empty_states], every [if_returns_okp] holds. *)
Definition empty_okp_statement : Prop :=
  forall (P : ocaml_state -> Prop) (cx : dcode) (A : Type) (x : dEl cx)
    (m : M A) (Q : ocaml_state -> A -> ocaml_state -> Prop),
    if_returns_okp empty_states P x m Q.

(* Every state has [ok] and holds every value, and [stays] relates any two
   states. *)
Definition trivial_states : states :=
  {| cok := fun _ => True; cheld_base := fun _ _ _ => True;
     cstays := fun _ _ => True |}.

(* At [trivial_states], every value of every code is held, and [stays_laws]
   holds. *)
Definition trivial_held_statement : Prop :=
  forall (c : dcode) (s : ocaml_state) (v : dEl c),
    held_at trivial_states c s v.

Definition trivial_stays_laws_statement : Prop := stays_laws trivial_states.

(* At [trivial_states], every computation keeps the states. *)
Definition trivial_call_keeps_statement : Prop :=
  forall (cx ca : dcode) (x : dEl cx) (m : M (dEl ca)),
    call_keeps trivial_states x m.

(* At [trivial_states], readings that are the same at every state follow the
   states. *)
Definition trivial_readings_follow_statement : Prop :=
  forall R : readings, readings_follow trivial_states (fun _ => R).

(* At [trivial_states], [if_returns_okp] with no premise on the start gives
   [if_returns]. *)
Definition okp_trivial_gives_statement : Prop :=
  forall (cx : dcode) (A : Type) (x : dEl cx) (m : M A) (Q : A -> Prop),
    if_returns_okp trivial_states (fun _ => True) x m (fun _ a _ => Q a) ->
    if_returns m Q.
