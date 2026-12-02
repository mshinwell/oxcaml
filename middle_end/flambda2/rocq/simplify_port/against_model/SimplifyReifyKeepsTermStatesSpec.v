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

(* REIFICATION KEEPS THE TERM AND THE ACCUMULATOR, IN THREE CASES: THE
   STATEMENT OF THE FUNCTION [try_to_reify] OF SIMPLIFY'S ROCQ TEXT
   (lifting/Reification.v 282 to 342) AT THE STATES OF RECORD, UNDER
   A NEST OF PREMISES ON THE CALLS OF THE TEXT IN THE FORM OF A CALL
   AFTER ANOTHER. It states again, at those states, the conclusion
   of [try_to_reify_keeps] (SimplifyReifyKeepsProofs.v 46; its
   statement, SimplifyReifyKeepsSpec.v 264). IT IS PROVED: the
   theorem [reify_keeps_term_states]
   (SimplifyReifyKeepsTermStatesProofs.v). The five bridges of
   section 4 are proved in the same file, before it.
   IN THIS FILE AND IN ITS FILE OF PROOFS, "LANDED" IS SAID OF
   [try_to_reify_keeps], of its file of statements
   (SimplifyReifyKeepsSpec.v: [reify_keeps], [answer_keeps]) and of
   its proof, which were in this folder before these files.

   REACH: NOT CLASSIFIED in the count of the section "Claims that do
   not hold of the compiler" of README.md. That section says: "A
   statement of these files that was added after that reading is not
   classified here."

   THE NAMES, AND THE THREE THEOREMS OF THIS TEXT THAT "KEEP".
   - THE LANDED [try_to_reify_keeps]: under [reify_keeps], a premise
     asked at every fuel and from every state, the text, IF IT
     RETURNS, from whatever state, returns the pair given.
   - THE COMPANION [try_to_reify_keeps_states] of the theorem
     [try_to_reify_binds_states] (SimplifyReifyBindsStatesSpec.v):
     THE TEXT KEEPS THE STATES. It is about the states: under a nest
     (a premise on what the declared calls answer) that asks only
     that the text does not lift, it concludes of the state after
     and not which pair is returned; it takes no group of claims
     and no reading. From a state of record that holds the
     accumulator, the term, the bound variable and the kind, IF THE
     TEXT RETURNS, the state after is of the record, comes after the
     state of the call and holds the pair returned. IT DOES NOT SAY
     WHICH PAIR IS RETURNED.
   - THE STATEMENT OF THIS FILE,
     [try_to_reify_keeps_term_states_statement] (its theorem is
     [reify_keeps_term_states]), CONCLUDES WHICH PAIR IS RETURNED:
     THE TEXT KEEPS THE TERM AND THE ACCUMULATOR, the landed
     conclusion, at the states of record, under a nest in the form
     of the companion's that asks more of the answer.
   A list of the theorems by name would have had a name twice with
   either of the two names that are taken: so this one has a third.

   WHAT THE TEXT DOES. It takes the name mode and the variable of the
   bound variable given, the environment of the accumulator, the
   name of the variable, the typing environment of the environment,
   and the type that it has for the name at the kind given; it takes
   the typing environment again and asks the declared [T.reify]
   about that type, with two functions of the environment. By the
   answer:
   - [Cannot_reify]: it returns the term and the accumulator given.
   - [Lift]: where [Name_mode.is_normal] of the name mode and the
     permission to lift are both true, it makes a static constant
     and lifts it. Otherwise it returns the term and the accumulator
     given.
   - [Simple]: where [Simple.equal] answers true of the simple and
     the simple of the variable, it returns the term and the
     accumulator given. Otherwise it returns a term that it makes of
     the simple, and an accumulator that it makes with an equation
     on the variable.
   - [Invalid_]: it returns Invalid.
   THE STATEMENT IS OF THE BRANCHES THAT RETURN THE PAIR GIVEN. Of the
   others it says nothing: not that what they return is another
   pair.

   THE STATEMENT ([try_to_reify_keeps_term_states_statement]): from
   every state reached from the starts of Simplify that has [ok],
   that holds the accumulator, the bound variable and the kind, and
   AFTER WHICH THE NEST HOLDS ([reify_keeps_term_calls], a condition
   of that state), IF THE TEXT RETURNS, it returns the pair of the
   term given, as a result that is Ok, and of the accumulator given.
   The conclusion is an equality of that pair: the landed one. That
   the state holds the term or the debugging information is not
   asked.
   IT IS ABOUT THE TEXT OF SIMPLIFY ALONE. THE NEST IS ITSELF AN
   ASSUMED PREMISE ON WHAT THE CALLS RETURN, though it is not a group
   of named claims. No additional state law, separate call claim,
   text claim or reading is assumed beyond the displayed nest and
   imported framework, and nothing of the model is in it. It does
   not say that the term given is right. It says that this step
   changes neither the term nor the accumulator.
   IT IS OF THE TEXT, NOT OF THE DECLARED FUNCTION: [simplify_named]
   calls the declared [try_to_reify] (decl/Reification.v). That the
   declared function runs as this text is a claim of text, AND IT IS
   NOT MADE HERE.

   THE NEST ([reify_keeps_term_calls]) is the nest of the
   companion ([reify_does_not_lift_calls],
   SimplifyReifyBindsStatesSpec.v) down to the call of [T.reify]:
   the eight declared calls of the text, in the order of the text,
   each with the arguments that the text gives it, each asked by
   [later_ok] (SimplifyStatesSpec.v) from the states with [ok] that
   come after the state where the call before ended and hold its
   arguments; the first from the states with [ok] that come after
   the state of the call of the text and hold the bound variable.
   THE CALL OF [T.reify] IS THE ONE THAT THE TEXT MAKES
   ([reify_with_tests], of that file): at the two functions that the
   text gives it. What is asked of its answer
   ([answer_keeps_term_calls]) is the landed [answer_keeps] in the
   form of a call after another:
   - [Cannot_reify]: nothing is asked;
   - [Lift]: of what [Name_mode.is_normal] returns of the name mode,
     from the states with [ok] that come after the state after
     [T.reify] and hold the name mode, that it and the permission to
     lift are not both true;
   - [Simple]: of what [Simple.var] returns of the variable, from
     the states with [ok] that come after the state after [T.reify]
     and hold the variable, and then of what [Simple.equal] returns
     of the simple of the answer and that simple, from the states
     with [ok] that come after the state after [Simple.var] and hold
     the two, that it is true;
   - [Invalid_]: False. THE STATEMENT DOES NOT COVER AN ANSWER THAT IS
     INVALID, and the premise shuts it out.
   IT HAS NO PREMISE THAT [T.reify] ANSWERS ONE THING, and it does not
   say that a call returns. Each level is asked at every fuel and of
   every state with its guards: IT IS NO RECORD OF ONE RUN.
   WHAT THE NEST ALONE DOES NOT SAY: that the state after a call
   comes after the state of that call. At the states of record the
   keeping of the calls of the list says it.

   WHAT DIFFERS FROM THE LANDED PREMISE ([reify_keeps],
   SimplifyReifyKeepsSpec.v 236), AND FROM THE LANDED STATEMENT.
   1. THE LANDED PREMISE ASKS EACH CALL AT EVERY FUEL AND FROM EVERY
      STATE ([if_returns]). The nest asks each call from the states
      with [ok] of the record of states given that come after the
      state where the call before ended and that hold its arguments.
   2. THE LANDED PREMISE ASKS [T.reify] WITH EVERY TWO FUNCTIONS that
      have its two predicates ([tests_defined_at_toplevel],
      [tests_symbol_projection]). The nest asks it at the two
      functions of the text, and at no other.
   3. THE LANDED STATEMENT IS OF EVERY STATE. This one is of the
      states of record with [ok] that hold the accumulator, the
      bound variable and the kind.
   THE LANDED PREMISE GIVES THE NEST, at every record of states and
   from every state ([landed_reify_keeps_gives_term_calls_statement],
   proved: the two functions of the text have the two predicates, as
   the landed proof shows). NO CONVERSE IMPLICATION IS PROVED, and
   neither statement is derived here from the other: under the
   landed premise this statement gives, at the states of record that
   it is of, what the landed statement gives at every state.

   WHAT TIES IT TO THE COMPANION. The nest gives the nest of
   the companion, from the same state
   ([keeps_term_calls_do_not_lift_statement], proved). So, from a
   state of record that has the nest and holds the accumulator, the
   term, the bound variable and the kind, the companion applies too:
   the state after is of the record, comes after the state of the
   call and holds the pair returned. THAT IS THE COMPANION'S
   CONCLUSION, ABOUT THE STATES, UNDER ITS OWN PREMISE THAT THE TERM
   IS HELD: it is not in the statement of this file, which concludes
   which pair is returned and says nothing of the state after.

   WHAT IS ASSUMED. The nest, the [ok] of the state and what it
   holds: they are the premises, and NOTHING OF THEM IS PROVED OF THE
   COMPILER. And the imported framework: the states of record are
   those that SimplifyTextCallsSpec.v defines as reached from the
   starts of Simplify by its list of record, in which each call of
   the walk is.

   NOT COVERED: the three cases that the nest shuts out.
   - A CONSTANT IS LIFTED (the answer [Lift], at the normal name mode,
     with lifting allowed).
   - A TERM IS MADE OF THE SIMPLE OF THE ANSWER (the answer [Simple],
     where [Simple.equal] answers false). The theorem
     [try_to_reify_binds_states] (SimplifyReifyBindsStatesSpec.v) is
     of that case among others, under its own premises.
   - INVALID.

   NOT SAID: that [try_to_reify] returns; which permitted answer it gets
   from [T.reify]; that an answer of [T.reify] is right; what the caller
   does with the pair; anything of an exception or of a run out of fuel.

   THE FORM OVER A MACHINE. The nest and the whole premise are
   instances of the forms of SimplifyReifyKeepsTermMachineSpec.v at
   the machine of the text ([port_reify_keeps_term_calls],
   [port_reify_keeps_term_premise]); the statement with that one
   conjunction as its premise is
   [try_to_reify_keeps_term_machine_statement]. The instance of the
   nest is the nest, and the two statements are one (section 4,
   proved). IT IS OF THE MACHINE OF THE TEXT, not of every machine.

   This file follows no file of the compiler. THE NEST AND THE
   STATEMENT FOLLOW THE BODY OF [try_to_reify] IN THE ROCQ TEXT OF
   SIMPLIFY (lifting/Reification.v 282 to 342; that text says of
   itself that it is lines 156 to 199 of its OCaml original, which
   was not read for the definitions and the proofs of these files).
   The nest names its declared calls down to [T.reify] in their
   order, each with the arguments that the text gives it; it has
   the four cases of the answer, the test of the name mode and of
   the permission to lift, and the two calls of the case [Simple].
   The statement has, in an equation, the pair that three branches
   of the text return. THEY ARE PROPOSITIONS ABOUT WHAT THOSE CALLS
   AND THE TEXT RETURN, AND NOT A TRANSCRIPTION OF THE BODY OF THAT
   FUNCTION. [reify_with_tests] (SimplifyReifyBindsStatesSpec.v),
   the call of [T.reify] with the two functions that the text gives
   it, is taken by name: the two functions are not written here.
   LINES OF THIS FILE ARE LINES OF SimplifyReifyBindsStatesSpec.v,
   byte for byte: in [answer_keeps_term_calls], the ten lines from
   the type of the answer down to the call of [Simple.equal], which
   are lines of [answer_binds_calls]; in [reify_keeps_term_calls],
   the twenty lines after its first, down to the call of [T.reify],
   which are lines of [reify_does_not_lift_calls]; nine of the
   first twelve lines of the statement, which are lines of
   [try_to_reify_keeps_states_statement]; and, of the first
   thirteen lines of each of the two instances of section 3, eleven
   and ten, which are lines of [port_reify_does_not_lift_calls].
   [answer_keeps_term_calls] follows [answer_keeps]
   (SimplifyReifyKeepsSpec.v 188 to 202), with [later_ok] where that
   has [if_returns]; the conclusion of the statement is that of
   [try_to_reify_keeps_statement] (the same file, 264 to 273). *)

From Stdlib Require Import Bool.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda2_types Flambda_kind Name Name_mode Or_invalid
  Simple Simplified_named Variable_.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyReachedSpec SimplifyTextCallsSpec SimplifyReifyBindsMachineSpec
  SimplifyReifyBindsStatesSpec SimplifyReifyKeepsTermMachineSpec.
From SimplifyPortAgainstModel Require SimplifyReifyKeepsSpec.

(* ======================================================================== *)
(* 1. The nest                                                              *)
(* ======================================================================== *)

(* WHAT IS ASKED OF THE ANSWER OF [T.reify], from the states that come
   after [s0], the state after [T.reify]. [mode] and [v] are the name
   mode and the variable that the calls before it returned. It is
   the landed [answer_keeps] in the form of a call after another. *)
Definition answer_keeps_term_calls (St : states)
    (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (allow_lifting : bool)
    (answer : T.reification_result) (s0 : ocaml_state) : Prop :=
  match answer with
  | T.Cannot_reify => True
  | T.Lift _ =>
    later_ok St s0 mode (SimplifyPort.decl.Name_mode.is_normal mode)
      (fun _ normal _ => normal && allow_lifting = false)
  | T.Simple s =>
    later_ok St s0 v (SimplifyPort.decl.Simple.var v)
      (fun _ sv s1 =>
         later_ok St s1 (s, sv) (SimplifyPort.decl.Simple.equal s sv)
           (fun _ same _ => same = true))
  | T.Invalid_ => False
  end.

(* THE NEST: the declared calls of the text, in the order of the text,
   down to the call of [T.reify] that the text makes
   ([reify_with_tests]); then what its answer asks. It reads nothing
   as the model's. *)
Definition reify_keeps_term_calls (St : states) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (SimplifyPort.decl.Bound_var.name_mode x)
    (fun _ mode s1 =>
     later_ok St s1 x (SimplifyPort.decl.Bound_var.var x)
       (fun _ v s2 =>
        later_ok St s2 dacc (DA.denv dacc)
          (fun _ denv s3 =>
           later_ok St s3 v (SimplifyPort.decl.Name.var v)
             (fun _ nm s4 =>
              later_ok St s4 denv (DE.typing_env denv)
                (fun _ te s5 =>
                 later_ok St s5 (te, nm, Some kind)
                   (T.Typing_env.find te nm (Some kind))
                   (fun _ ty s6 =>
                    later_ok St s6 denv (DE.typing_env denv)
                      (fun _ te' s7 =>
                       later_ok St s7 (denv, te', ty)
                         (reify_with_tests denv te' ty)
                         (fun _ answer s8 =>
                            answer_keeps_term_calls St mode v
                              allow_lifting answer s8)))))))).

(* ======================================================================== *)
(* 2. The statement                                                         *)
(* ======================================================================== *)

(* [try_to_reify_keeps] OVER THE STATES OF RECORD: from every state
   reached from the starts of Simplify that has [ok], after which the
   nest holds, and that holds the accumulator, the bound variable and
   the kind, IF THE TEXT RETURNS, it returns the term given, as a
   result that is Ok, and the accumulator given. Proved:
   [reify_keeps_term_states]. *)
Definition try_to_reify_keeps_term_states_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool),
    if_returns_okp (record_states starts)
      (fun s =>
         reify_keeps_term_calls (record_states starts) dacc x kind_c
           allow_lifting s)
      (dacc, x, kind_c)
      (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun _ out _ => out = (SimplifyPort.decl.Or_invalid.Ok term, dacc)).

(* ======================================================================== *)
(* 3. The form over a machine, at the machine of the text                   *)
(* ======================================================================== *)

(* THE INSTANCES OF THE FORMS OVER A MACHINE
   (SimplifyReifyKeepsTermMachineSpec.v), at the declared calls and
   the codes of the declared types. The reification is the call that
   the text makes. *)
Definition port_reify_keeps_term_calls (St : states) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  greify_keeps_term_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of SimplifyPort.decl.Name_mode.t) answer_case
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal dacc x kind allow_lifting s0.

(* THE WHOLE PREMISE OF THE STATEMENT AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([greify_keeps_term_premise]). *)
Definition port_reify_keeps_term_premise (St : states) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s : ocaml_state) : Prop :=
  greify_keeps_term_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of SimplifyPort.decl.Name_mode.t) answer_case
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal dacc x kind allow_lifting s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. Proved:
   [reify_keeps_term_machine]. *)
Definition try_to_reify_keeps_term_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool)
    (n : nat) (s : ocaml_state),
    port_reify_keeps_term_premise (record_states starts) dacc x kind_c
      allow_lifting s ->
    wp
      (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun out _ => out = (SimplifyPort.decl.Or_invalid.Ok term, dacc))
      any_exn n s.

(* ======================================================================== *)
(* 4. The bridges                                                           *)
(* ======================================================================== *)

(* THE INSTANCE OVER A MACHINE OF THE NEST IS THE NEST. *)
Definition port_reify_keeps_term_calls_iff_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    port_reify_keeps_term_calls St dacc x kind allow_lifting s0
    <-> reify_keeps_term_calls St dacc x kind allow_lifting s0.

(* THE NEST GIVES THE NEST OF THE COMPANION
   [try_to_reify_keeps_states], from the same state: where the nest
   holds, the text does not lift. *)
Definition keeps_term_calls_do_not_lift_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    reify_keeps_term_calls St dacc x kind allow_lifting s0 ->
    reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* THE LANDED PREMISE GIVES THE NEST, at every record of states and
   from every state. THIS DERIVES A GUARDED PREMISE FROM A LANDED ONE
   THAT IS ASKED AT EVERY FUEL AND FROM EVERY STATE; it is no evidence
   that either holds of the compiler. No converse is stated. *)
Definition landed_reify_keeps_gives_term_calls_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    SimplifyReifyKeepsSpec.reify_keeps dacc x kind allow_lifting ->
    reify_keeps_term_calls St dacc x kind allow_lifting s0.

(* THE NEST ASKED AFTER A STATE IS ASKED AFTER EVERY LATER STATE, where
   [stays] has its laws: a caller that has the nest at its own start
   has it at the state where it calls the text. *)
Definition keeps_term_calls_later_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 s1 : ocaml_state),
    stays_laws St -> stays St s0 s1 ->
    reify_keeps_term_calls St dacc x kind allow_lifting s0 ->
    reify_keeps_term_calls St dacc x kind allow_lifting s1.

(* The two statements are one. *)
Definition try_to_reify_keeps_term_machine_iff_statement : Prop :=
  try_to_reify_keeps_term_machine_statement
  <-> try_to_reify_keeps_term_states_statement.
