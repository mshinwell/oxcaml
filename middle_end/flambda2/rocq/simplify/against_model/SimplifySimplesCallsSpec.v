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


(* CR mshinwell: [gcoercion_calls] asks two calls, the coercion of a
   simple and then "is the identity" on the coercion answered, in the
   order of the compiler's text (Simplify_simple.v 59 and 60;
   simplify/simplify_simple.ml 28 and 29), over a machine. It is a
   predicate of these proofs, and not a transcription of that text
   as a function (PROVENANCE.md has the row). This file has the MIT
   header of an original file: are more credits owed? *)

(* THE TYPE OF A SIMPLE OF A TERM AND ITS COERCION, ASKED AT THE CALLS
   OF A RUN: the form over a machine.

   WHAT IT ANSWERS. Two fields of the group [simples]
   (SimplifySimpleContractsSpec.v), [type_simple_in_term] and
   [coercion_of_reading], say of [TE.type_simple_in_term_exn], of
   [Simple.coercion] and of [Coercion.is_id], AT ALL STATES AND FOR
   ONE READING THAT NO STATE INDEXES: where the environment and the
   simple read and the model's environment has the simple, the type
   and the simple answered read as the type and the canonical element
   that the model's function answers; and a simple that reads has the
   identity for its coercion. THE FIELD [type_simple_in_term] IS
   RECORDED AS NOT HOLDING OF THE COMPILER (README.md, the section
   CLAIMS THAT DO NOT HOLD OF THE COMPILER, the entry THE TYPE OF A
   SIMPLE): at a state whose table of constants gives an identifier
   the naked 0 where the reading gives the tagged 0, the compiler
   answers a type of the kind of naked immediates and the model a
   type of the kind of values.

   WHAT IS HERE. The two sentences AS PREMISES ON THE CALLS, in the
   form of a call after another ([glater_ok]), WITH THE READING OF
   THE STATE OF THE CALL for what is given and the reading of the
   state after for what is answered, as [gmeet_keeps_calls]
   (SimplifyJoinEquationsMachineSpec.v) is.
   - [gtype_simple_typed], [gtype_simple_calls]: the premise on a call
     of the typing of a simple.
   - [gcoercion_is_id], [gcoercion_calls]: the premise on a call of
     the coercion of a simple and on the call of "is the identity"
     after it.
   The two statements are proved in SimplifySimplesCallsProofs.v. The
   form at the machine of Simplify's Rocq text, the calls of
   [simplify_simple] one after the other, and what they give of
   [simplify_simple] and of [simplify_simples] are in
   SimplifySimplesCallsPortSpec.v.

   WHAT THE PREMISES SAY OF A RUN, IN PLAIN WORDS.
   [gtype_simple_calls]: at THIS call of the typing of a simple, at
   each state with [ok] that stays from the anchor and holds the
   inputs, WHERE THE CALL RETURNS (nothing is asked where it raises),
   for each reading AT THAT STATE of the environment given, where the
   simple given reads AT THAT STATE and the model's environment has
   it ([mem_simple None]): the model's function, at the name mode of
   the call, answers a type and a canonical element, and the type and
   the simple that the call answered read as them AT THE STATE AFTER.
   [gcoercion_calls]: at THIS call of the coercion of a simple, where
   it returns and the simple reads at the state of the call, the call
   of "is the identity" on the coercion answered, from the state
   after, answers [true] where it returns.
   THE ANCHOR is a state [s0]: in a nest of calls it is the state
   that the call before returned.
   EACH READING OF THE ENVIRONMENT. The reading of an environment is
   a relation, so the premise is of each reading of the environment
   given at the state of the call. The readings of a simple and of a
   type are functions.

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known.
   - A READING AT A STATE THAT DOES NOT FOLLOW THE TABLES OF THAT
     STATE. The entry of README.md has a state and a reading; with
     that reading at that state the premise does not hold of the call
     of the entry. A premise of the readings of the states says
     nothing by itself of how a reading follows the table of
     constants of its state.
   - A NAME THAT THE MODEL'S ENVIRONMENT HAS NOT. Nothing is asked of
     it (the guard [mem_simple None], as in the field: a symbol of
     another compilation unit that only a term names, and a variable
     of another unit at the mode of types).
   - A SIMPLE WHOSE COERCION IS NOT THE IDENTITY. [gcoercion_calls]
     asks nothing of a simple that does not read at the state of the
     call; of a reading that reads such a simple it does not hold.
     The runs of the count named below have such simples.
   - THE TYPE ANSWERED. That the type answered reads as the alias
     type, at the kind of the type of the simple, of the canonical
     element is from reading the compiler and the model
     (types/env/typing_env.ml 947 to 990 against the model's
     FlambdaTypingEnv.v 874 to 903, as the field has it); one count
     on runs compares the type, at a sample of the calls and by one
     reading (below).

   NOT SHOWN, of either premise as it is stated here. A COUNT ON RUNS
   WAS MADE, outside this tree, at the compiler's call of
   [TE.type_simple_in_term_exn] of [simplify_simple0]
   (simplify/simplify_simple.ml 25), with the environment of the
   call replayed in the model: THE CANONICAL SIMPLE ANSWERED AND THE
   TYPE ANSWERED, each against what the model's function answers for
   the simple given at the name mode of the call; and, at the two
   calls after it (28 and 29), whether the coercion of the simple
   answered is the identity. What it found, and what it does not
   show, is said once, in the head of SimplifySimplesCallsPortSpec.v,
   at the words WHAT A COUNT ON RUNS FOUND AT THE CALL. A COUNT AT
   THE CALLS OF SOME PROGRAMS IS NOT THE PREMISE: such a count is of
   the states at which those runs made the call, and of the replay,
   not of a reading of a statement. What is known of the field is
   written at it (SimplifySimpleContractsSpec.v): on the
   environments of Simplify replayed in the model, the canonical
   element of each name and whether the environment has it are
   compared at each name mode; THE TYPE ANSWERED IS NOT COMPARED
   THERE.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. THE PREMISE IS OF MORE STATES THAN A RUN HAS. [glater_ok] asks
      the call at EACH state with [ok] that stays from the anchor and
      holds the inputs, at each fuel.
   3. NOTHING HERE REPAIRS A STATEMENT THAT TAKES THE GROUP [simples]
      WHOLE. Such a statement is in the form of all states
      ([if_returns]), with one reading that no state indexes. By a
      search on names, OF THE FILES THAT WERE IN THE FOLDER BEFORE
      THIS FILE, 11 have 13 statements that take the group whole:
      - the two statements of SimplifySimpleSpec.v;
      - the ways down of an [Apply_cont] (SimplifyApplyContSpec.v,
        SimplifyApplyContWithinSpec.v, SimplifyApplyContCorrectSpec.v)
        and of a [Switch] (SimplifySwitchSpec.v,
        SimplifySwitchWithinSpec.v, SimplifySwitchCorrectSpec.v), one
        statement each;
      - the way down of a [Let] (SimplifyLetDownSpec.v, one) and the
        binary primitives for the [Let]
        (SimplifyNamedBinaryBindsFullySpec.v, two;
        SimplifyNamedBinaryBindsSpec.v and
        SimplifyPrimitiveBinaryBindsSpec.v, one each).
      THE COUNT IS OF THOSE FILES ONLY. Four statements of
      SimplifySimplesCallsPortSpec.v take the group whole too, at one
      reading: three conclude a premise on the calls, where the
      reading of each state is that reading
      ([simples_give_type_simple_calls_statement],
      [simples_give_coercion_calls_statement],
      [simples_give_simple_calls_statement]), and one concludes the
      two claims of that file ([simples_give_two_claims_statement]).
      A file that comes into the folder after these two may have
      more: no count of those is given here.
   4. THE STATEMENTS THAT TAKE A DEFINITION OF THIS FILE, by a search
      on names: its own two
      ([gtype_simple_all_gives_calls_statement] takes
      [gtype_simple_typed] and [gtype_simple_calls];
      [gcoercion_all_gives_calls_statement] takes [gcoercion_calls]).
      Two definitions of SimplifySimplesCallsPortSpec.v take one
      each: [port_type_simple_calls] is [gtype_simple_calls], and
      [port_coercion_calls] is [gcoercion_calls], at the declared
      calls; [port_type_simple_calls_iff_statement] and
      [port_coercion_calls_iff_statement] of that file take those
      two. No statement of a file that was in the folder before this
      file takes a definition of it.

   WHERE THE TEXT IS FROM. The body of [gtype_simple_typed] repeats
   the field [type_simple_in_term] of SimplifySimpleContractsSpec.v
   with the readings at the two states, and [gcoercion_is_id] and
   [gcoercion_calls] the field [coercion_of_reading]. The binders of
   the premises follow [gmeet_keeps_calls]
   (SimplifyJoinEquationsMachineSpec.v) and [gneed_meet_answered]
   (SimplifyUnaryMachineSpec.v).
   No function of the compiler is transcribed here. The order of the
   two calls asked by [gcoercion_calls] is that of the compiler's text
   (the CR above). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.

(* ======================================================================== *)
(* 1. The premise on a call of the typing of a simple                       *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE TYPING OF A SIMPLE at the name mode that reads
   as [mode_m], from the state [s] to the state [s']: for each reading
   at [s] of the environment given, where the simple given reads at
   [s] and the model's environment has it, the model's function
   answers a type and a canonical element, and the type and the
   simple answered read as them at [s']. *)
Definition gtype_simple_typed {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (te_c ty_c smp_c : code O O1) {Dacc BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_m : FlambdaBindingTime.Name_mode.t) (te : El El_o El_o1 te_c)
    (smp : El El_o El_o1 smp_c) (s : m_state MC)
    (answer : El El_o El_o1 ty_c * El El_o El_o1 smp_c) (s' : m_state MC)
    : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg_m : FlambdaModel.simple),
    r_env (Rs s) te tenv ->
    r_simple (Rs s) smp = Some arg_m ->
    FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
    exists (ty_m : FlambdaTypeGrammar.flambda_type)
      (c_m : FlambdaModel.simple),
      FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
        (Some mode_m) arg_m
      = Some (Some (ty_m, c_m))
      /\ r_type (Rs s') (fst answer) = Some ty_m
      /\ r_simple (Rs s') (snd answer) = Some c_m.

(* THE PREMISE "THIS CALL TYPES THE SIMPLE AS THE MODEL DOES": asked
   from the states that stay from [s0]. A PREMISE ON THE CALLS OF A
   STATEMENT, AND NO CLAIM OF A GROUP. [mode_of] is the reading of a
   name mode. *)
Definition gtype_simple_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c mode_c ty_c smp_c : code O O1) {Dacc BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_of : El El_o El_o1 mode_c -> FlambdaBindingTime.Name_mode.t)
    (type_simple :
       El El_o El_o1 te_c -> option (El El_o El_o1 mode_c) ->
       El El_o El_o1 smp_c ->
       m_comp MC (El El_o El_o1 ty_c * El El_o El_o1 smp_c))
    (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
    (smp : El El_o El_o1 smp_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, mode, smp) (type_simple te (Some mode) smp)
    (gtype_simple_typed te_c ty_c smp_c Rs (mode_of mode) te smp).

(* ======================================================================== *)
(* 2. The premise on a call of the coercion of a simple                     *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE COERCION OF A SIMPLE, from [s] to [s1]: where
   the simple reads at [s], the call of "is the identity" on the
   coercion answered, from the states that stay from [s1], answers
   [true] where it returns. *)
Definition gcoercion_is_id {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine}
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (is_id : El El_o El_o1 co_c -> m_comp MC bool)
    (smp : El El_o El_o1 smp_c) (s : m_state MC)
    (co : El El_o El_o1 co_c) (s1 : m_state MC) : Prop :=
  forall c_m : FlambdaModel.simple,
    r_simple (Rs s) smp = Some c_m ->
    glater_ok St s1 co (is_id co) (fun _ b _ => b = true).

(* THE PREMISE "THE COERCION OF THIS SIMPLE IS THE IDENTITY": asked
   from the states that stay from [s0]. A PREMISE ON THE CALLS OF A
   STATEMENT, AND NO CLAIM OF A GROUP. *)
Definition gcoercion_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    {Dacc Te Ty BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (coercion : El El_o El_o1 smp_c -> m_comp MC (El El_o El_o1 co_c))
    (is_id : El El_o El_o1 co_c -> m_comp MC bool)
    (smp : El El_o El_o1 smp_c) (s0 : m_state MC) : Prop :=
  glater_ok St s0 smp (coercion smp)
    (gcoercion_is_id St smp_c co_c Rs is_id smp).

(* ======================================================================== *)
(* 3. What is proved of the two premises                                    *)
(* ======================================================================== *)

(* THE SENTENCE OF THE TYPING OF A SIMPLE AT EACH STATE WITH [ok] GIVES
   THE PREMISE AT EACH ANCHOR. *)
Definition gtype_simple_all_gives_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c mode_c ty_c smp_c : code O O1) (Dacc BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c)
         (El El_o El_o1 smp_c) BVar)
    (mode_of : El El_o El_o1 mode_c -> FlambdaBindingTime.Name_mode.t)
    (type_simple :
       El El_o El_o1 te_c -> option (El El_o El_o1 mode_c) ->
       El El_o El_o1 smp_c ->
       m_comp MC (El El_o El_o1 ty_c * El El_o El_o1 smp_c)),
    (forall (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
       (smp : El El_o El_o1 smp_c),
       gif_returns_ok St (te, mode, smp) (type_simple te (Some mode) smp)
         (gtype_simple_typed te_c ty_c smp_c Rs (mode_of mode) te smp)) ->
    forall (te : El El_o El_o1 te_c) (mode : El El_o El_o1 mode_c)
      (smp : El El_o El_o1 smp_c) (s0 : m_state MC),
      gtype_simple_calls O El_o O1 El_o1 MC St te_c mode_c ty_c smp_c Rs
        mode_of type_simple te mode smp s0.

(* THE SAME OF THE COERCION: the sentence at each state with [ok], of
   the call of the coercion and of the call of "is the identity" after
   it, gives the premise at each anchor. *)
Definition gcoercion_all_gives_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (smp_c co_c : code O O1)
    (Dacc Te Ty BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty (El El_o El_o1 smp_c) BVar)
    (coercion : El El_o El_o1 smp_c -> m_comp MC (El El_o El_o1 co_c))
    (is_id : El El_o El_o1 co_c -> m_comp MC bool),
    (forall smp : El El_o El_o1 smp_c,
       gif_returns_ok St smp (coercion smp)
         (fun s co _ =>
            forall c_m : FlambdaModel.simple,
              r_simple (Rs s) smp = Some c_m ->
              gif_returns_ok St co (is_id co) (fun _ b _ => b = true))) ->
    forall (smp : El El_o El_o1 smp_c) (s0 : m_state MC),
      gcoercion_calls O El_o O1 El_o1 MC St smp_c co_c Rs coercion is_id
        smp s0.
