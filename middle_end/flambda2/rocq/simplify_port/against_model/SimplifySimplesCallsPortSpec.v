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


(* CR mshinwell: [simple_calls], through [coercion_calls], asks four
   calls of the text of [simplify_simple0] (Simplify_simple.v 50, 55,
   59 and 60; simplify/simplify_simple.ml 24, 25, 28 and 29) one after
   another, in the order of that text: [DA.typing_env], then
   [TE.type_simple_in_term_exn] on the environment answered, then
   [Simple.coercion] on the simple answered and [Coercion.is_id] on
   that coercion. They are predicates of these proofs (nests of
   [later_ok]), and not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)

(* THE TYPE OF A SIMPLE OF A TERM AND ITS COERCION, ASKED AT THE CALLS
   OF A RUN, AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT; and what the
   calls give of [simplify_simple] and of [simplify_simples]
   (Simplify_simple.v) in the form of the states.

   WHAT IS HERE.
   - [type_simple_calls], [port_type_simple_calls]: the premise on a
     call of [TE.type_simple_in_term_exn], with its instance of the
     form over a machine (SimplifySimplesCallsSpec.v) and the
     statement that the two are one.
   - [coercion_calls], [port_coercion_calls]: the same of a call of
     [Simple.coercion] and the call of [Coercion.is_id] after it.
   - [simple_calls], [simples_calls]: THE CALLS OF [simplify_simple0],
     ONE AFTER THE OTHER, each with what is asked of it; and the same
     for each simple of a list.
   - [normal_mode_claim], [fold_right_text_claim]: the two fields of
     the group [simples] that name no reading, each under a name.
   - [simplify_simple_states_statement],
     [simplify_simples_states_statement]: the conclusions of the two
     statements of SimplifySimpleSpec.v IN THE FORM OF THE STATES,
     under the calls.
   - Four statements FROM THE GROUP [simples]: at a reading that is
     the same at each state, the group gives the two premises at each
     anchor, the two claims, and (with the group [accumulator]) the
     calls of [simplify_simple0].
   The statements are proved in SimplifySimplesCallsPortProofs.v.

   WHAT THE PREMISE SAYS OF THE COMPILER AT THE CALL, IN PLAIN WORDS.
   [type_simple_calls]: at THIS call of [TE.type_simple_in_term_exn]
   (in [simplify_simple0]: Simplify_simple.v 55,
   simplify/simplify_simple.ml 25), at each state with [ok] that
   stays from the anchor and holds the inputs, WHERE THE CALL RETURNS
   (nothing is asked where it raises [Not_found]), for each reading
   AT THAT STATE of the typing environment given, where the simple
   given reads AT THAT STATE and the model's environment has it
   ([mem_simple None]): the model's [type_simple_in_term_exn], at the
   name mode of the call, answers a type and a canonical element, and
   the type and the simple that the compiler answered read as them AT
   THE STATE AFTER.
   [coercion_calls]: at THIS call of [Simple.coercion] (Simplify_simple.v
   59, simplify_simple.ml 28), where it returns and the simple reads
   at the state of the call, the call of [Coercion.is_id] (60; 29) on
   the coercion answered, from the state after, answers [true] where
   it returns.

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known
   (in full: the head of SimplifySimplesCallsSpec.v).
   - A reading at a state that does not follow the tables of that
     state: the field [type_simple_in_term] of [simples] IS RECORDED
     AS NOT HOLDING OF THE COMPILER at such a state and reading
     (README.md, the section CLAIMS THAT DO NOT HOLD OF THE COMPILER,
     the entry THE TYPE OF A SIMPLE: the table of constants gives an
     identifier the naked 0 where the reading gives the tagged 0).
   - A name that the model's environment has not: nothing is asked.
   - A simple whose coercion is not the identity, under a reading
     that reads it. The runs of the count below have calls at which
     the simple answered is such a simple.
   - The type answered: one count on runs compares it, at a sample
     of the calls and by one reading (below).

   WHAT A COUNT ON RUNS FOUND AT THE CALL, of the two premises. A
   COUNT IS NOT THE PREMISE, AND NEITHER PREMISE IS SHOWN: what this
   count does not show is at the end of this paragraph. It was made
   by a test outside this tree (no file of this tree records it), on
   2 December 2026, on the compiler of this tree, with a probe after
   the call of [TE.type_simple_in_term_exn] in [simplify_simple0]
   (simplify/simplify_simple.ml, line 25; lines 28 and 29 are the
   coercion of the simple answered and the test that it is the
   identity). IT IS A COUNT AT THE COMPILER'S CALL, and not at a run
   of Simplify's Rocq text; the call is counted whatever function
   called [simplify_simple0].
   THE PROGRAMS, eight sets, AND THE ORDER OF EACH ROW. The four sets
   OF THE N-WAY JOIN are run with the join algorithm set to the n-way
   one; the four DEFAULT SETS are run with no setting of it. WHICH
   JOIN AND WHICH MEET THE COMPILER RUNS, AND WHICH ONES THE MODEL
   HAS: README.md of this folder, at the words WHICH JOIN AND WHICH
   MEET. What the count has of the join algorithm of each process is
   in (i), below: N_way in the sets of the n-way join, Binary in the
   default sets. The call that is counted here is of no join and of
   no meet. Where the compiler answers Binary, the join and the meet
   that make the environments of the calls are, by that paragraph,
   ones that the model has not: A CALL THAT IS COUNTED IN A DEFAULT
   SET IS NOT EVIDENCE OF A RUN WITH THE MODEL'S JOIN AND MEET.
   A ROW HAS THE FOUR SETS OF THE N-WAY JOIN, THEN A DOUBLE BAR, THEN
   THE FOUR DEFAULT SETS. In each four: the tests; the tests at -O3;
   the standard library; the standard library at -O3. The tests are
   the 1021 .fl units of the tests of this tree (975 of them are
   simplified), run by a driver of the count that sets the join
   algorithm as the flag does. The standard library is its 79
   implementations, each compiled by the compiler's own driver with
   the tree's own rules, with -O3 and with -flambda2-join-algorithm
   n-way put before them where the set has them.
   AT EACH CALL, by the compiler's own answers, nothing read. The
   calls:
     42153 | 46341 | 348917 | 385023 || 42153 | 46373 | 348940 | 385046
   Each of them returns (none raises [Not_found]), and the name mode
   is the normal one at each. THE COERCION OF THE SIMPLE ANSWERED is
   the identity at
     42009 | 46164 | 346477 | 382539 || 42009 | 46196 | 346500 | 382562
   calls, and IS NOT THE IDENTITY at
     144 | 177 | 2440 | 2484 || 144 | 177 | 2440 | 2484
   calls. AT THOSE THE COMPILER TAKES THE BRANCH OF WHICH THE
   STATEMENTS OF THIS FILE SAY NOTHING, and [coercion_calls] holds of
   such a call only under a reading that does not read the simple
   answered (the model's simples have no coercion). The coercion of
   the simple GIVEN is not the identity at
     137 | 170 | 2280 | 2310 || 137 | 170 | 2280 | 2310
   calls.
   AT A SAMPLE OF THE CALLS, BY THE READING OF THE COUNT, which is one
   reading and not each: the environment of the call is replayed in
   the model and the simple given is read; where the call returned,
   the environment and the simple read, and the model's environment
   has the simple ([mem_simple None]), the canonical simple answered
   and the type answered, as read, are compared with what the
   model's [type_simple_in_term_exn] answers for the simple given at
   the name mode of the call. THE SAMPLE: in each process the calls
   are cut into runs of calls at one environment value; the sample
   is 200 runs from the start, then one run in five, 500 runs at
   most. The calls of the sample:
     40109 | 44266 | 38776 | 39729 || 40109 | 44292 | 38772 | 39725
   The premise [type_simple_calls] was asked, and the model's
   function answered a type and a canonical simple, at
     38249 | 42149 | 27006 | 27477 || 38249 | 42175 | 27002 | 27473
   of them. AT EACH OF THOSE THE CANONICAL SIMPLE ANSWERED READS AS
   THE MODEL'S, AND THE TYPE ANSWERED READS AS THE MODEL'S: none
   differs, none does not read, and no two types are of two kinds
   (the kind of the entry THE TYPE OF A SIMPLE of README.md). So at
   none of those is the simple answered a simple whose coercion is
   not the identity: the count does not read such a simple. The
   premise was not asked: where the environment does not read (it
   has a type of arrays, or a simple with a coercion, which the
   model has not), at
     1523 | 1752 | 10510 | 10977 || 1523 | 1752 | 10510 | 10977
   calls; where the model's environment has not the simple (at each
   of them a symbol of another compilation unit), at
     212 | 212 | 1123 | 1138 || 212 | 212 | 1123 | 1138
   calls; and where the simple given does not read (at each of them
   its coercion is not the identity), at
     125 | 153 | 137 | 137 || 125 | 153 | 137 | 137
   calls.
   CAN THE COMPARISON SAY THAT TWO DIFFER: on one set (the tests
   with no flag, a default set) the model was asked of ANOTHER
   simple than the one given, at 32298 calls; the comparison
   said that the canonical simple and the type each differ at
   27676 of them and are the same at 4329.
   WHAT THE COUNT DOES NOT SHOW.
   (a) The premises are of EACH state with [ok] that stays from the
   anchor and holds the inputs, and of EACH reading of the
   environment given at that state. The count is of the states at
   which those runs made the call; and of the compiler's own
   answers, and of ONE reading.
   (b) The premises read what is given at the state of the call and
   what is answered at the state after. The count read both after
   the call, in one process, with one numbering of the names for a
   process.
   (c) Of the calls outside the sample only what is said above of
   each call is known: the canonical simple and the type are not
   compared there.
   (d) Where the environment of a call does not read, nothing is
   compared. In a unit whose environment has a type of arrays from
   early on, few calls are compared.
   (e) THE STATE AND THE READING OF THE ENTRY OF README.md (THE TYPE
   OF A SIMPLE) ARE NOT ONES THAT THIS COUNT MAKES: its reading is
   the converter of one process on that process's own table of
   constants, and the entry has a table and a reading that do not
   agree. That no call of the sample is of that kind says nothing of
   such a reading.
   (f) Of [coercion_calls] the count has, at each call, whether the
   coercion of the simple answered is the identity. It does not read
   that simple outside the sample.
   (g) The control is on one set, a default set. It shows that the
   comparison says that two differ at calls where they do; it does
   not show that it sees each difference.
   (h) That Simplify's Rocq text makes these calls with these
   arguments is not the count.
   (i) WHICH JOIN AND WHICH MEET RAN AT A CALL IS NOT RECORDED. By the
   compiler's text the setting is read at each call (types/meet.ml,
   lines 17 to 21; types/join_levels.ml, line 62). What the count
   has is the join algorithm that the compiler answered at the end
   of each process: N_way in each process of the four sets of the
   n-way join, Binary in each process of the four default sets. The
   parameters that the compiler reads from its environment
   (OCAMLPARAM) at the time of the runs are not recorded, nor
   whether the setting match-in-match, which also gives the n-way
   join, was on in a set of the n-way join.
   (j) Where a row says 0, or the words say "none", none was found in
   those runs; no more is said.
   WHAT IS KNOWN OF THE FIELDS is written at them
   (SimplifySimpleContractsSpec.v): the canonical element of each
   name and whether the environment has it are compared at each name
   mode on the environments of Simplify replayed in the model; THE
   TYPE ANSWERED IS NOT COMPARED THERE.
   WHERE THESE WORDS ARE FROM: the form of this paragraph, and most
   of the words of (a) and (b), are those of the item WHAT A COUNT ON
   RUNS FOUND AT THE CALLS OF THE LOOP of the head of
   SimplifyJoinEquationsMachineSpec.v, a file of this folder.

   THE CALLS OF [simplify_simple0] ([simple_calls]), from an anchor,
   for an environment [tenv] of the model:
   - [DA.typing_env dacc] (Simplify_simple.v 50; simplify_simple.ml
     24): where it returns, THE ENVIRONMENT ANSWERED READS AS [tenv]
     AT THE STATE AFTER;
   - from that state, [type_simple_calls] of the environment
     answered, the mode and the simple;
   - from the state after that call, [coercion_calls] of the simple
     answered.
   THE READING OF THE ACCUMULATOR. The statements of
   SimplifySimpleSpec.v take [accumulator_reads R dacc tenv] and the
   group [accumulator], whose field says of [DA.typing_env], at all
   states, that the environment answered reads as [tenv]. Here that
   sentence is of the call, in the calls, as [tagged_invalid_start]
   (SimplifyUnaryArithInvalidStatesSpec.v) has it; no statement of
   this file takes the group [accumulator] but the last one.

   WHAT THE TWO STATEMENTS SAY. Of the states of a record of runs
   ([record_states]), with readings that follow the states
   ([readings_follow]):
   - [simplify_simple_states_statement]: at a state with [ok] that
     holds the inputs, where the calls from that state are as
     [simple_calls] asks and [simplify_simple] returns a type and a
     simple: for the model's simple that the simple given reads as AT
     THE STATE OF THE CALL, if the model's environment has it, the
     type and the simple answered read, AT THE STATE AFTER, as the
     type and the canonical element that the model's
     [type_simple_in_term_exn] answers at the name mode; and at the
     normal mode, for a simple bound at it, they are the model's
     [argument_type] and [canonical_in_terms]. It takes
     [normal_mode_claim].
   - [simplify_simples_states_statement]: the same of a list at the
     normal mode, in the form that a caller takes, where the calls
     are as [simples_calls] asks of each simple of the list. It takes
     the two claims.
   NOT SAID: that [simplify_simple] returns; anything of the branch
   of [simplify_simple0] for a coercion that is not the identity (the
   calls say that [Coercion.is_id] answers [true]).

   THE LIMITS.
   1. A PREMISE IS NOT A FACT: nothing here shows a premise of a call
      of the compiler. A count at the calls of some programs (above,
      WHAT A COUNT ON RUNS FOUND AT THE CALL) is not the premise.
   2. [later_ok] asks the call at EACH state with [ok] that stays from
      the anchor and holds the inputs. [simples_calls] asks the calls
      of each simple of the list FROM THE ONE ANCHOR, the state of
      the call of [simplify_simples]. That takes in the state at
      which the fold reaches the simple: that state has [ok], stays
      from the anchor and holds the inputs (the proof has it from
      what the record keeps of the calls before). It takes in more
      states than that one too.
   3. TWO CLAIMS STAY IN THE FORM OF ALL STATES, AND NAME NO READING.
      [normal_mode_claim] is an equation between two values of the
      compiler's type of name modes: no fuel, no state and no reading
      is in it. [fold_right_text_claim] says that a declared function
      of the library runs as its text, in the tree's standing form
      for such a claim (the same end, value and state at each fuel
      and each state): it is of the run alone, and reads no value in
      the model. The README has no entry on either.
   4. NOTHING HERE REPAIRS A STATEMENT THAT TAKES THE GROUP [simples]
      WHOLE (the list: the head of SimplifySimplesCallsSpec.v). The
      ways down of an [Apply_cont] and of a [Switch] call the
      DECLARED [simplify_simples] and [simplify_simple], and take the
      claims that the declared functions run as this text
      ([text_simplify_simples] of the group [texts],
      SimplifyExprContractsSpec.v; [text_simplify_simple] of the
      group [switches], SimplifySwitchContractsSpec.v); they are in
      the form of all states.
   5. THE STATEMENTS FROM THE GROUP are of a reading that is the same
      at each state ([forall s, Rs s = R]). They show that the calls
      ask no more than the two groups at such readings; they give
      nothing for readings that follow the states.
   6. THE STATEMENTS THAT TAKE A DEFINITION OF THIS FILE, by a search
      on names: its own eight; and two of
      SimplifySimplesReadStatesSpec.v, a file that comes into the
      folder after this one
      ([simplify_simples_read_states_statement] takes
      [simples_calls], [normal_mode_claim] and
      [fold_right_text_claim];
      [simplify_simple_declared_states_statement] takes
      [simple_calls] and [normal_mode_claim]). A file that comes
      after those may have more: no list of them is kept here. No
      statement of a file that was in the folder before this file
      takes a definition of it.

   WHERE THE TEXT IS FROM. The conclusions of the two statements
   repeat those of [simplify_simple_correct_statement] and
   [simplify_simples_correct_statement] (SimplifySimpleSpec.v) with
   the readings at the states. [type_simple_calls] and
   [coercion_calls] repeat the fields [type_simple_in_term] and
   [coercion_of_reading], and the two claims the fields
   [normal_is_normal] and [list_fold_right], of
   SimplifySimpleContractsSpec.v. The form of [simple_calls] follows
   [invalid_answered_calls] and [tagged_invalid_start]
   (SimplifyUnaryArithInvalidStatesSpec.v), and the form of the two
   statements [unary_arith_invalid_tagged_states_statement] of that
   file.
   No function of the compiler is transcribed here. The order of calls
   asked by [simple_calls] and [coercion_calls] is that of the compiler's
   text, as the CR above says. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_simple.
From SimplifyPort.decl Require Coercion Downwards_acc Flambda2_types List
  Name_mode Simple.
From SimplifyPortAgainstModel Require Export SimplifySimpleContractsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifySimplesCallsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The premise on a call of the typing of a simple                       *)
(* ======================================================================== *)

(* THE PREMISE "THIS CALL TYPES THE SIMPLE AS THE MODEL DOES", for a
   unit that takes it: asked from the states that stay from [s0]. The
   environment and the simple given are read at the state of the
   call, the type and the simple answered at the state after. A
   PREMISE, OF EACH READING OF THE ENVIRONMENT GIVEN. Not shown; what
   a count on runs found at the call: the head of this file. *)
Definition type_simple_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (mode : SimplifyPort.decl.Name_mode.t)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 (te, mode, smp)
    (T.Typing_env.type_simple_in_term_exn te (Some mode) smp)
    (fun s answer s' =>
       forall (tenv : FlambdaTypingEnv.Typing_env.t)
         (arg_m : FlambdaModel.simple),
         env_reads (Rs s) te tenv ->
         simple_reads (Rs s) smp arg_m ->
         FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
         exists (ty_m : FlambdaTypeGrammar.flambda_type)
           (c_m : FlambdaModel.simple),
           FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
             (Some (name_mode_of mode)) arg_m
           = Some (Some (ty_m, c_m))
           /\ type_reads (Rs s') (fst answer) ty_m
           /\ simple_reads (Rs s') (snd answer) c_m).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_type_simple_calls (St : states)
    (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (mode : SimplifyPort.decl.Name_mode.t) (smp : Simple.t)
    (s0 : ocaml_state) : Prop :=
  gtype_simple_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of SimplifyPort.decl.Name_mode.t)
    (dcode_of T.t) (dcode_of Simple.t) (fun s => port_readings (Rs s))
    name_mode_of T.Typing_env.type_simple_in_term_exn te mode smp s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_type_simple_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (te : T.Typing_env.t)
    (mode : SimplifyPort.decl.Name_mode.t) (smp : Simple.t)
    (s0 : ocaml_state),
    port_type_simple_calls St Rs te mode smp s0
    <-> type_simple_calls St Rs te mode smp s0.

(* ======================================================================== *)
(* 2. The premise on a call of the coercion of a simple                     *)
(* ======================================================================== *)

(* THE PREMISE "THE COERCION OF THIS SIMPLE IS THE IDENTITY": asked
   from the states that stay from [s0]. Where [Simple.coercion]
   returns and the simple reads at the state of the call, the call of
   [Coercion.is_id] on the coercion answered, from the states that
   stay from the state after, answers [true] where it returns. A
   PREMISE. Not shown; what a count on runs found at the call: the
   head of this file. *)
Definition coercion_calls (St : states) (Rs : ocaml_state -> readings)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 smp (Simple.coercion smp)
    (fun s coercion s1 =>
       forall c_m : FlambdaModel.simple,
         simple_reads (Rs s) smp c_m ->
         later_ok St s1 coercion (SimplifyPort.decl.Coercion.is_id coercion)
           (fun _ b _ => b = true)).

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared calls. *)
Definition port_coercion_calls (St : states) (Rs : ocaml_state -> readings)
    (smp : Simple.t) (s0 : ocaml_state) : Prop :=
  gcoercion_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Coercion.t)
    (fun s => port_readings (Rs s)) Simple.coercion
    SimplifyPort.decl.Coercion.is_id smp s0.

(* THE INSTANCE IS THE PREMISE IN THE FORM OF THE STATES. *)
Definition port_coercion_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (smp : Simple.t)
    (s0 : ocaml_state),
    port_coercion_calls St Rs smp s0 <-> coercion_calls St Rs smp s0.

(* ======================================================================== *)
(* 3. The calls of [simplify_simple0], one after the other                  *)
(* ======================================================================== *)

(* THE CALLS OF [simplify_simple0] FROM THE STATE [s0], for the
   model's environment [tenv]: where [DA.typing_env dacc] returns,
   the environment answered reads as [tenv] at the state after, and
   from that state the call of [TE.type_simple_in_term_exn] is as
   [type_simple_calls] asks; and where that call returns, the calls
   of [Simple.coercion] and of [Coercion.is_id] are, from the state
   after, as [coercion_calls] asks of the simple answered. A PREMISE
   ON THE CALLS OF A STATEMENT. *)
Definition simple_calls (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (smp : Simple.t) (mode : SimplifyPort.decl.Name_mode.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  later_ok St s0 dacc (DA.typing_env dacc)
    (fun _ te s1 =>
       env_reads (Rs s1) te tenv
       /\ type_simple_calls St Rs te mode smp s1
       /\ later_ok St s1 (te, mode, smp)
            (T.Typing_env.type_simple_in_term_exn te (Some mode) smp)
            (fun _ answer s2 => coercion_calls St Rs (snd answer) s2)).

(* THE CALLS OF [simplify_simples] of a list, from the state [s0]:
   [simple_calls] of each simple of the list at the normal mode, FROM
   THE ONE ANCHOR [s0]. *)
Definition simples_calls (St : states) (Rs : ocaml_state -> readings)
    (dacc : DA.t) (args : list Simple.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state) : Prop :=
  Forall
    (fun smp =>
       simple_calls St Rs dacc smp SimplifyPort.decl.Name_mode.normal tenv s0)
    args.

(* ======================================================================== *)
(* 4. The two claims of the group [simples] that name no reading            *)
(* ======================================================================== *)

(* [Name_mode.normal] is the constructor [Normal]. *)
(* ASSUMED where a statement takes it. The evidence of the field
   [normal_is_normal] of [simples] (SimplifySimpleContractsSpec.v),
   which says this. *)
Definition normal_mode_claim : Prop :=
  SimplifyPort.decl.Name_mode.normal = SimplifyPort.decl.Name_mode.Normal.

(* [List.fold_right] runs as its text: with each function, list,
   start, fuel and state, the same end, value and state. *)
(* ASSUMED where a statement takes it. The evidence of the field
   [list_fold_right] of [simples] (SimplifySimpleContractsSpec.v),
   which says this. *)
Definition fold_right_text_claim : Prop :=
  forall (A Acc : Type) (f : A -> Acc -> M Acc) (l : list A) (accu : Acc)
    (n : nat) (st : ocaml_state),
    run (SimplifyPort.decl.List.fold_right f l accu) n st
    = run (fold_right_text f l accu) n st.

(* ======================================================================== *)
(* 5. What the calls give                                                   *)
(* ======================================================================== *)

(* [simplify_simple] at any name mode [mode], in the form of the
   states; and, at the normal mode, for a simple bound at it, the two
   premises of the model's statements. *)
Definition simplify_simple_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    forall (dacc : DA.t) (smp : Simple.t)
      (mode : SimplifyPort.decl.Name_mode.t)
      (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_okp (record_states starts)
        (simple_calls (record_states starts) Rs dacc smp mode tenv)
        (dacc, smp, mode)
        (SimplifyPort.Simplify_simple.simplify_simple dacc smp mode)
        (fun s (answer : T.t * Simple.t) s' =>
           forall arg_m : FlambdaModel.simple,
             simple_reads (Rs s) smp arg_m ->
             FlambdaTypingEnv.Typing_env.mem_simple None tenv arg_m = true ->
             exists (ty_m : FlambdaTypeGrammar.flambda_type)
               (c_m : FlambdaModel.simple),
               type_reads (Rs s') (fst answer) ty_m
               /\ simple_reads (Rs s') (snd answer) c_m
               /\ FlambdaTypingEnv.Typing_env.type_simple_in_term_exn tenv
                    (Some (name_mode_of mode)) arg_m
                  = Some (Some (ty_m, c_m))
               /\ (mode = SimplifyPort.decl.Name_mode.normal ->
                   FlambdaTypingEnv.Typing_env.mem_simple
                     (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                   = true ->
                   FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m
                     ty_m
                   /\ FlambdaTypingEnvRefinementSpec.canonical_in_terms
                        tenv arg_m c_m)).

(* [simplify_simples] of a list of simples that read, at the state of
   the call, as [args_m], each bound at the normal mode: the types
   and the simples of the result read, at the state after, as lists
   of which the types are the types of the arguments and the simples
   their canonical elements. *)
Definition simplify_simples_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings),
    readings_follow (record_states starts) Rs ->
    normal_mode_claim ->
    fold_right_text_claim ->
    forall (dacc : DA.t) (args : list Simple.t)
      (tenv : FlambdaTypingEnv.Typing_env.t),
      if_returns_okp (record_states starts)
        (simples_calls (record_states starts) Rs dacc args tenv)
        (dacc, args)
        (SimplifyPort.Simplify_simple.simplify_simples dacc args)
        (fun s result s' =>
           forall args_m : list FlambdaModel.simple,
             Forall2 (simple_reads (Rs s)) args args_m ->
             Forall
               (fun arg_m =>
                  FlambdaTypingEnv.Typing_env.mem_simple
                    (Some FlambdaBindingTime.Name_mode.normal) tenv arg_m
                  = true)
               args_m ->
             exists (tys_m : list FlambdaTypeGrammar.flambda_type)
               (canonicals_m : list FlambdaModel.simple),
               Forall2 (type_reads (Rs s'))
                 (SimplifyPort.Simplify_simple.simple_tys result) tys_m
               /\ Forall2 (simple_reads (Rs s'))
                    (SimplifyPort.Simplify_simple.simples result)
                    canonicals_m
               /\ Forall2 (FlambdaSimplifyPrimitivesSpec.argument_type tenv)
                    args_m tys_m
               /\ Forall2
                    (FlambdaTypingEnvRefinementSpec.canonical_in_terms tenv)
                    args_m canonicals_m).

(* ======================================================================== *)
(* 6. From the group [simples], at a reading that is the same at each state *)
(* ======================================================================== *)

(* THE FIELD [type_simple_in_term] GIVES THE PREMISE AT EACH ANCHOR,
   where the reading of each state is the reading of the group. *)
Definition simples_give_type_simple_calls_statement : Prop :=
  forall R : readings,
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (mode : SimplifyPort.decl.Name_mode.t)
        (smp : Simple.t) (s0 : ocaml_state),
        type_simple_calls St Rs te mode smp s0.

(* THE FIELD [coercion_of_reading] GIVES THE PREMISE AT EACH ANCHOR,
   where the reading of each state is the reading of the group. *)
Definition simples_give_coercion_calls_statement : Prop :=
  forall R : readings,
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (smp : Simple.t) (s0 : ocaml_state), coercion_calls St Rs smp s0.

(* THE GROUP GIVES THE TWO CLAIMS. *)
Definition simples_give_two_claims_statement : Prop :=
  forall R : readings,
    simples R -> normal_mode_claim /\ fold_right_text_claim.

(* THE GROUPS [accumulator] AND [simples] GIVE THE CALLS OF
   [simplify_simple0] AT EACH ANCHOR, for an accumulator that reads
   as [tenv], where the reading of each state is the reading of the
   groups. *)
Definition simples_give_simple_calls_statement : Prop :=
  forall R : readings,
    accumulator R ->
    simples R ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (dacc : DA.t) (smp : Simple.t)
        (mode : SimplifyPort.decl.Name_mode.t)
        (tenv : FlambdaTypingEnv.Typing_env.t) (s0 : ocaml_state),
        accumulator_reads R dacc tenv ->
        simple_calls St Rs dacc smp mode tenv s0.
