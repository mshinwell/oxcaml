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

(* CR mshinwell: [gloop_asks_calls] and [gloop_adds_no_name_calls] ask
   the calls of the loop of [add_equations_on_params] in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)


(* A DRAFT, ON THE KIT OF CODES: MACHINE FORMS; NOTHING IS PROVED IN
   THIS FILE. WHAT THE TWO STATEMENTS OF THE EQUATIONS ON THE
   PARAMETERS OF A CONTINUATION ASK OF THE CALLS OF THE LOOP, OVER A
   MACHINE AND OVER CODES: the premises [loop_asks_ok] and
   [loop_adds_no_name_ok] of the sealed unit equations-states-4
   (its files SimplifyJoinEquationsStatesSpec.v d9de8158...98b4 and
   SimplifyJoinNamesStatesSpec.v e839ad90...2205, on the kit before
   the codes) stated again UNDER NEW NAMES, as NESTS: [gloop_asks_calls]
   and [gloop_adds_no_name_calls]. Their instances at the machine of
   Simplify's Rocq text are in the file
   SimplifyJoinEquationsStatesSpec.v beside this one (not the bytes
   of the sealed unit's file of that name). The two statements are in
   SimplifyJoinEquationsStatementsSpec.v, and they are proved from
   the nests in the form of the states
   (SimplifyJoinEquationsStatementsProofs.v): that is where it is
   shown that these forms are enough for them.

   THE FORM OF A NEST. Each call is asked by [glater_ok]
   (SimplifyCodesSpec.v) from the states with [gok] that FOLLOW THE
   STATE AFTER THE CALL BEFORE ([gstays]) and hold its inputs; the
   first call of the loop from the states that follow [s0].
   [glater_ok St s0 x m Q] is, by definition,
   [gif_returns_okp St (fun s => gstays St s0 s) x m Q].
   - THE ANCHORS, in the order of the text (Join_points.v 389 to 437
     of Simplify's Rocq text; the OCaml original:
     simplify/join_points.ml 267 to 301; the order was taken from
     the nests of the sealed unit and not certified again against
     the compiler's text). For a parameter and the type of its
     argument: the name of the parameter after [s0]; its kind with a
     subkind after the state after that; whether the subkind says
     something, after the state after that. Where it does: the kind
     of the subkind, the machine width of the environment, the
     unknown type of the subkind, the meet, each after the state
     after the call before; where the meet answers [Bottom], the
     bottom type of the kind after the state after the meet; then
     the equation, after the state after the last of those. Where
     the subkind says nothing: the equation after the state after
     that test. THE REST OF THE LOOP IS ASKED AFTER THE STATE AFTER
     THE EQUATION, on the environment that the equation answered.
   - WHAT IS ASKED AT A CALL. Of the machine width: that it is the
     64-bit one ([mw64]). Of the meet and of the equation: what each
     keeps ([gmeet_keeps_calls], [gequation_keeps_calls]) AND THAT
     IT KEEPS THE SIMPLES AT THE NORMAL NAME MODE
     ([gmeet_terms_calls], [gequation_terms_calls],
     SimplifyTermsCallsSpec.v), or, in the second nest, that it adds
     no name ([gmeet_adds_no_name_calls],
     [gequation_adds_no_name_calls]):
     OF EVERY READING OF THE ENVIRONMENT GIVEN AT THE STATE OF THE
     CALL AND OF EVERY READING OF THE ANSWER AT THE STATE AFTER.
     AT WHICH STATES: NOT AT EVERY STATE. Each of the six is a
     [glater_ok]: asked, where the call returns, from the states
     with [gok] that follow the anchor of its level and hold the
     inputs of the call, of the readings of that state and of the
     state after. The anchor of the meet is the state after the
     unknown type of the subkind was answered. The anchor of the
     equation is the state after the meet (where it answered [Ok]),
     the state after the bottom type (where the meet answered
     [Bottom]), or the state after the test of the subkind (where
     the subkind says nothing).
     Those are PREMISES, NOT CLAIMS OF A GROUP, AND THE ONE WITNESS
     OF A GROUP DOES NOT GIVE THEM (a field in the one-witness form
     speaks of ONE reading of an answer, and says other things of
     it; these are asked of EVERY reading): where a reading after
     does not keep, or adds a name, the premise is not met and a
     statement that takes the nest says nothing. What the second
     nest asks of a meet is KNOWN FALSE OF SOME MEETS (the head of
     SimplifyTypingEnvContractsSpec.v, 2, (d)).
     THE TWO PREMISES OF THE SIMPLES, IN THE FIRST NEST. They were a
     part of what the statements took as claims, at every state
     with [gok]: [g_meet_ok] (SimplifyEnvironmentsMachineSpec.v) had
     it of one reading and has it no more; [g_equation_ok]
     (SimplifyEquationClaimsSpec.v) has it of one reading, and the
     statements take [gequation_sound_claims]
     (SimplifyTermsCallsSpec.v), which is without it, in its place.
     Here they are asked of the calls of this nest only, of every
     reading. README.md (the section "Claims
     that do not hold of the compiler", the entry AN EQUATION OR A
     MEET AFTER THE CURRENT UNIT CHANGES) records an equation and a
     meet, at a state in which the current unit is not the unit of
     a variable, that return with that variable at the name mode of
     types: under a reading of that entry's coverage, which gives
     the variable its modes, a premise of the simples is not met at
     such a call. NOTHING SHOWS
     THEM OF THE CALLS OF THE LOOP IN A RUN OF THE COMPILER.
     Tested: by a count on runs, which found no call against them
     where it asked them and which is not the premise: the item
     WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP, below.
     [gequation_keeps_calls] IS NOT DEFINED HERE: it is the
     definition of SimplifyEquationClaimsSpec.v (the heap owner's
     file, taken by its bytes), THE ONE HOME of the premise, which
     the unit of the reification that binds takes too.
   - WHAT A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP, of the two
     premises of the simples; and, after it, what a second count
     found of the premise of the second nest. A COUNT IS NOT THE
     PREMISE: what the first one does not show is under the words
     WHAT THE COUNT DOES NOT SHOW, below. The first was made by a
     test outside this tree (no file of this tree records it), on 2
     December 2026, on the compiler of this tree with probes before
     and after the four calls of the loop
     (middle_end/flambda2/simplify/join_points.ml): line 291, the
     meet; 296, the equation of the bottom type, where the meet
     answers [Bottom]; 298, the equation of the type that the meet
     answers; 299, the equation of the type of the argument, where
     the subkind says nothing.
     THE PROGRAMS, eight sets: four that run the n-way join and its
     meet, which are what the model has, and four that run the
     compiler's default. IN THE FOUR N-WAY SETS
     [Flambda_features.join_algorithm ()] answered N_way at the end
     of each process; IN THE FOUR DEFAULT SETS it answered Binary.
     Where it answers Binary, by the compiler's text, [T.meet] is
     the other meet (types/meet_and_join.ml; types/meet.ml chooses
     at each call) and a join of environments is the binary one: THE
     MODEL HAS NO TEXT OF EITHER. EACH ROW BELOW HAS THE FOUR N-WAY
     SETS FIRST AND, AFTER "||", THE FOUR DEFAULT SETS; each four in
     this order: the 1021 .fl units of the tests of this tree (975
     of them are simplified) with no level given, and at -O3; the 79
     implementations of the standard library with no level given,
     and at -O3.
     THE FLAGS. The standard library is compiled by the compiler's
     own driver with the arguments of this tree's rules (none is of
     the join, of the meet, of match-in-match or of a level), and
     before them -flambda2-join-algorithm n-way in the n-way sets
     and -O3 in the sets at -O3. The tests are simplified by a
     driver of the test, which does not parse the compiler's flags:
     for the n-way sets it sets the reference that the flag sets
     ([Oxcaml_flags.Flambda2.join_algorithm]) to N_way, and for -O3
     it calls [Clflags.set_o3 ()]. NOT RECORDED: which of the two
     meets ran at a call (the choice is read at each call; what is
     recorded is the answer at the end of each process); whether
     match-in-match, which also makes the answer N_way, was on in
     the n-way sets (no argument of the runs sets it); the
     parameters of the environment at the time of the runs (the
     answer Binary of the default sets shows that nothing there
     made it N_way).
     WHAT WAS COMPARED, at each call that answered an environment:
     the names that are members, at the normal name mode, of the
     environment given and of the environment answered (the
     compiler's membership of a simple is that of its name; THE
     COERCION OF A SIMPLE IS NOT READ). IN THREE WAYS. (1) By the
     compiler's own membership. (2) BY THE READING OF THE COUNT, which
     is one reading and not each: the two environments are replayed
     in the model and the model's membership is asked; the guards
     of the premise are tested on that reading, in this order: the
     environment given reads; each type given reads; the
     environment given passes the count's test of
     [typing_env_fits]; each type given passes the count's test of
     [type_fits]; for a meet, the two types are of one kind; the
     environment answered reads; for a meet, the type answered
     reads. (3) BY A SECOND FORM OF THAT READING, which counts as
     known a name of another compilation unit of which the
     compiler's membership answers true.
     THE COUNTS. Calls that answered an environment:
       291: 3537 | 3735 | 17911 | 19315 || 3537 | 3735 | 17911 | 19315
       296: 0 | 0 | 0 | 40 || 0 | 0 | 0 | 40
       298: 3537 | 3735 | 17911 | 19315 || 3537 | 3735 | 17911 | 19315
       299: 1007 | 1074 | 7124 | 8094 || 1007 | 1074 | 7099 | 8069
     (At 291 the meet answered [Bottom], and nothing is asked, at
     0 | 0 | 0 | 40 || 0 | 0 | 0 | 40 more calls.)
     A NAME LOST OR ADDED BY THE COMPILER'S OWN MEMBERSHIP: at no
     call of the four, in every set.
     A NAME LOST OR ADDED BY THE READING OR BY ITS SECOND FORM, AT A
     CALL WHERE EVERY GUARD HOLDS AS THE TEST TESTS THEM: at no call
     of the four, in every set, by either.
     WHERE THE TEST ASKED THE PREMISE (every guard tested and held,
     the test of [typing_env_fits] among them) and no name
     differed, by the reading:
       291: 2728 | 2884 | 310 | 315 || 2728 | 2884 | 306 | 311
       298: 2728 | 2884 | 310 | 315 || 2728 | 2884 | 306 | 311
       299: 883 | 916 | 167 | 167 || 883 | 916 | 165 | 165
     and by its second form:
       291: 2762 | 2919 | 317 | 322 || 2762 | 2919 | 313 | 318
       298: 2762 | 2919 | 317 | 322 || 2762 | 2919 | 313 | 318
       299: 883 | 916 | 167 | 167 || 883 | 916 | 165 | 165
     AT NO CALL OF 296 DID THE TEST ASK THE PREMISE: at each of its
     calls the environment given does not read (it has a type of
     arrays, which the model has not), so the readings compare
     nothing there; the compiler's own membership is all that was
     compared.
     THE NUMBER OF THE CALLS AT WHICH THE PREMISE IS ASKED IS NOT
     KNOWN BEYOND THOSE ROWS. The test of [typing_env_fits] is slow:
     it is made at a sample of the calls (in each process, the calls
     of the first 30 runs of calls at one environment given, then of
     one run in a hundred, 60 runs at most) and at every call where
     a name differs. The rows that follow are of the reading (2);
     those of its second form are not written here. Outside the
     sample, every guard that was tested held and no name differed
     at
       291: 0 | 0 | 10 | 10 || 0 | 0 | 10 | 10
       298: 653 | 688 | 7102 | 7409 || 653 | 688 | 7106 | 7413
       299: 80 | 114 | 3178 | 3343 || 80 | 114 | 3180 | 3345
     calls, where the test of [typing_env_fits] was not made; and at
       291: 653 | 688 | 17481 | 18875 || 653 | 688 | 17485 | 18879
       299: 0 | 0 | 116 | 132 || 0 | 0 | 116 | 132
     calls THE ENVIRONMENT ANSWERED WAS THE VERY VALUE GIVEN AND
     NOTHING WAS READ, no guard tested (at 298, at no call). The
     calls of these two kinds are an upper bound of the calls asked
     outside the sample. At the other calls a guard that is tested
     fails: the environment given or a type given does not read (it
     has a type of arrays, or a coercion, which the model has not),
     or a type given is not kinded in the reading of the
     environment given:
       291: 156 | 163 | 110 | 115 || 156 | 163 | 110 | 115
       296: 0 | 0 | 0 | 40 || 0 | 0 | 0 | 40
       298: 156 | 163 | 10499 | 11591 || 156 | 163 | 10499 | 11591
       299: 44 | 44 | 3663 | 4452 || 44 | 44 | 3638 | 4427
     AT 298 AND AT 299 THE READING SEES A SYMBOL OF ANOTHER
     COMPILATION UNIT ADDED, at calls where the premise is not asked
     under it (they are among the calls of the last four rows):
       298: 34 | 35 | 40 | 44 || 34 | 35 | 40 | 44
       299: 0 | 0 | 4 | 4 || 0 | 0 | 4 | 4
     At each of those calls no name is lost. The type of the
     equation is an alias of a symbol of another compilation unit;
     the reading of the environment given has no entry for that
     symbol and the reading of the environment answered has one;
     the compiler's own membership answers true of it in both. So
     [type_kinded], a part of [type_fits], does not hold of that
     type in the reading of the environment given, and THE PREMISE
     IS NOT ASKED AT THOSE CALLS UNDER THAT READING: of them the
     count says nothing under it. Under the second form, which
     knows such a symbol in both environments, no name differs at
     them and no guard that was tested fails. WHAT FOLLOWS FOR A
     STATEMENT THAT TAKES THIS NEST, which is of the readings that
     it is given: at a reading that does not know, in the
     environment given, a symbol of another unit that the type
     names, the premise of the simples asks nothing of that
     equation; and the start of the statements of the equations
     ([gequations_inputs_fit], SimplifyJoinEquationsPremiseSpec.v:
     each type of an argument, as read, fits the environment of the
     start, as read; [type_kinded] is a part of [type_fits]) is not
     met where the type of an argument is not kinded in that
     environment. SO, OF A CALL OF THE LOOP WITH SUCH AN ARGUMENT,
     THOSE STATEMENTS SAY NOTHING AT A READING THAT DOES NOT KNOW
     THE SYMBOL IN THE ENVIRONMENT OF THE START: WHAT THEY SAY OF
     IT, THEY SAY AT A READING THAT KNOWS SUCH SYMBOLS.
     WHAT THE COUNT DOES NOT SHOW.
     (a) The premises are of EACH state with [gok] that follows the
     anchor and holds the inputs, and of EACH reading of the
     environment given and of the answer. The count is of the
     states at which those runs made the calls; and of the
     compiler's own membership, of ONE reading, and of a second
     form of it.
     (b) The premises read what is given at the state of the call
     and what is answered at the state after. The test read both
     after the call, in one process.
     (c) The count's test of [typing_env_fits] is made of tests
     that are not shown to decide its five parts whole: a call
     counted as asked may fail a part of a guard that the test does
     not decide.
     (d) Outside the sample the number of the calls asked is not
     known, and where the environment answered was the very value
     given nothing was read (above).
     (e) At a call where the environment given or the environment
     answered does not read, the readings compare nothing; the
     compiler's own membership is still compared.
     (f) THE CASE OF THE ENTRY OF README.md (AN EQUATION OR A MEET
     AFTER THE CURRENT UNIT CHANGES) WAS NOT MET: at no call of the
     four, in any set, did the environment given have a variable of
     another compilation unit at the normal name mode. The count
     says nothing of that case.
     (g) Where a row says 0, none was found in those runs; no more
     is said.
     THE SECOND NEST (no name is added: [gmeet_adds_no_name_calls],
     [gequation_adds_no_name_calls], below) HAS A SECOND COUNT, made
     the same day by a test outside this tree (no file of this tree
     records it), at the same four calls and on the same eight sets,
     AT EVERY CALL THAT ANSWERED AN ENVIRONMENT (no sample; they are
     as many at each line as in the first count). A COUNT IS NOT THE
     PREMISE: what this one does not show is at its end.
     WHAT WAS COMPARED: whether a name is a member, with no minimum
     name mode, of the environment answered and not of the
     environment given. IN THE SAME THREE WAYS. Under the two
     readings THE PREMISE IS ASKED WHERE THE TWO ENVIRONMENTS READ:
     it has no guard on the types and none of [typing_env_fits].
     (1) BY THE COMPILER'S OWN MEMBERSHIP A NAME IS ADDED AT NO CALL
     of the four, in every set. (With no minimum name mode that
     membership answers true of every variable and every symbol of
     another compilation unit, in every environment:
     middle_end/flambda2/types/env/typing_env.ml, [mem].)
     (2) BY THE READING OF THE COUNT THE PREMISE IS ASKED AND DOES NOT
     HOLD, a name is added, at
       298: 34 | 35 | 40 | 44 || 34 | 35 | 40 | 44
       299: 0 | 0 | 4 | 4 || 0 | 0 | 4 | 4
     calls of the equations (in the n-way sets 153 and 8 calls,
     161 in all; in the default sets 153 and 8, 161 in all);
     at 291 and at 296, at no call. These two rows have the numbers
     of the two rows of the first count where the reading sees a
     symbol added. EVERY NAME ADDED IS A NAME OF ANOTHER COMPILATION
     UNIT of which the compiler's own membership answers true before
     and after the call; counted one by one they are
       298: 34 | 35 | 361 | 369 || 34 | 35 | 361 | 369
       299: 0 | 0 | 9 | 9 || 0 | 0 | 9 | 9
     names: symbols, and at 298, in each of the four sets of the
     standard library, 2 variables, which the environment answered
     knows at the mode of types. At
       298: 34 | 35 | 22 | 22 || 34 | 35 | 22 | 22
     of those calls every name added is a symbol that a value given
     to the call names; at the others, and at each of those of 299,
     a name is added that no value given to the call names. By the
     text of that reading, the reading of an environment has a name
     of another unit where a type of a name that it has names it,
     or where it is an alias of such a name, and nowhere else; so
     an equation whose type is the first to name such a symbol
     makes it a member of the reading of the environment answered,
     and with it the names that the type of that symbol names. No
     name was followed to the type that brought it.
     (3) BY THE SECOND FORM, which counts such a name as known, A
     NAME IS ADDED AT NO CALL of the four, in every set.
     WHERE THE PREMISE WAS ASKED AND NO NAME IS ADDED, by the reading:
       291: 3433 | 3625 | 7457 | 7774 || 3433 | 3625 | 7457 | 7774
       298: 3381 | 3572 | 7412 | 7724 || 3381 | 3572 | 7412 | 7724
       299: 963 | 1030 | 3441 | 3607 || 963 | 1030 | 3441 | 3607
     and by its second form:
       291: 3433 | 3625 | 7457 | 7774 || 3433 | 3625 | 7457 | 7774
       298: 3415 | 3607 | 7452 | 7768 || 3415 | 3607 | 7452 | 7768
       299: 963 | 1030 | 3445 | 3611 || 963 | 1030 | 3445 | 3611
     AT THE OTHER CALLS THE PREMISE IS NOT ASKED UNDER THE TWO
     READINGS: the environment given or the environment answered
     does not read (it has a type of arrays, or the coercion of a
     simple, which the model has not):
       291: 104 | 110 | 10454 | 11541 || 104 | 110 | 10454 | 11541
       296: 0 | 0 | 0 | 40 || 0 | 0 | 0 | 40
       298: 122 | 128 | 10459 | 11547 || 122 | 128 | 10459 | 11547
       299: 44 | 44 | 3679 | 4483 || 44 | 44 | 3654 | 4458
     SO THE WORDS "KNOWN FALSE OF SOME MEETS", which the comments have
     at the second nest for a meet of several cases under the n-way
     join, HAVE A SECOND CAUSE, AND IT IS AT THE EQUATIONS AND OF A
     READING: under the reading of the count, an equation whose
     type is the first to name a symbol of another compilation unit
     adds that symbol, and the premise does not hold of that reading
     at that equation. The premise is of each reading of the
     environment given and of the answer, at the readings that a
     statement is given. NOT SHOWN:
     that the reading of the count has the other premises that the
     statements put on their readings; that the states of those
     calls have [gok] and follow the anchor.
     THE CASE THAT THE COMMENTS NAME WAS NOT MET IN THESE RUNS: by the
     compiler's own membership no name is added at 291 at any call,
     with the n-way join or without it, so no meet of the loop was
     seen to define a variable; the instance of that case is not in
     this tree and was not run.
     WHAT THE SECOND COUNT DOES NOT SHOW.
     (a) As (a) above. Where the reading finds no name added,
     nothing is shown of another reading.
     (b) The test read the environment given and the answer both
     after the call.
     (c) Where an environment does not read, the readings compare
     nothing; the compiler's own membership is still compared.
     (d) The compiler's own membership was asked of the names that
     the test takes from the two environments: the variables that
     their levels define, the names that have an equation, their
     defined symbols. Of another name it was not asked.
     (e) Where the environment answered was the very value given,
     the reading read that value once; that no name is added there
     rests on the reading being a function of the value.
     (f) Where a row says 0, none was found in those runs; no more
     is said.
   - WHAT THE FORM BEFORE THE CODES ASKED AND THIS ONE DOES NOT. There
     every call but the first was asked from EVERY state with [ok]
     that holds its inputs: also from a state that has nothing to do
     with the run of the calls before it. Here nothing is asked of a
     call from a state that does not follow its anchor.
   - WHAT A NEST DOES NOT SAY: that the state after a call follows
     the state of the call. Over an arbitrary record of states the
     bare nest does not give it: a return could go to a state that
     the state of the call does not come before. AT THE STATES OF
     RECORD THE KEEPING OF EACH CALL OF THE LIST GIVES IT; with that,
     and with [gstays] reflexive and transitive, every state asked
     along a nested path follows [s0]. A proof that takes a nest
     uses those facts where it needs them, and none is assumed here.
   - "FOLLOWS" IS NOT "IS": each call is asked from EVERY state with
     [gok] that follows its anchor and holds its inputs, not only
     from the state after the call before. The text may make other
     calls between two calls of the nest. A NEST IS NO RECORD OF ONE
     RUN, and it does not say that a call returns.
   - A NEST IS A CONDITION OF THE STATE [s0]: in a statement it is a
     conjunct of what is asked at the state of the call of the text,
     beside the readings asked there, with [s0] that state. The
     first call of the text of the function (the list of the
     parameters) is not in the nest: nothing is asked of it but its
     claim; at the states of record the state after it follows [s0].

   THE CODES. Every type of an input of a call of the nests is [El]
   of a code that the nests take (a typing environment, a type, a
   parameter, a name, a kind with a subkind, a kind, the machine
   width, an allocation mode), or an option or a pair of those.
   What the meet answers (a declared sum of a pair) is taken apart
   as a value and is not asked to be held here. No call of the nests
   takes a function.

   NO CLAIM OF TEXT IS IN THIS FILE: the proofs of the two statements
   of the sealed unit use none (the loop is a fixpoint of the text;
   their walk binds eleven declared calls of the first order and the
   taking apart of an answer of the meet).

   This file follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import SimplifyJoinUseEnvSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyTermsCallsSpec.
Import ListNotations.

Section Loop_nests.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  Variable St : gstates.
  Variables te_c ty_c bp_c nm_c ks_c kd_c mw_c am_c : code.
  Variables Dacc Smp BVar : Type.
  Variable Rs :
    m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar.
  Variable name : El bp_c -> m_comp MC (El nm_c).
  Variable kind : El bp_c -> m_comp MC (El ks_c).
  Variable has_useful_subkind_info : El ks_c -> m_comp MC bool.
  Variable kind_of_subkind : El ks_c -> m_comp MC (El kd_c).
  Variable machine_width : El te_c -> m_comp MC (El mw_c).
  Variable mw64 : El mw_c.
  Variable unknown_with_subkind :
    option (El am_c) -> El mw_c -> El ks_c -> m_comp MC (El ty_c).
  Variable meet :
    El te_c -> El ty_c -> El ty_c ->
    m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)).
  Variable bottom : El kd_c -> m_comp MC (El ty_c).
  Variable add_equation :
    El te_c -> El nm_c -> El ty_c -> m_comp MC (El te_c).

  (* ====================================================================== *)
  (* 1. What a meet and an equation keep                                    *)
  (* ====================================================================== *)

  (* What this meet answers keeps what it was given: asked from the
     states that follow [s0] and hold the three inputs, the inputs
     read at the state of the call and the answer at the state after.
     A PREMISE, OF EVERY READING BEFORE AND OF EVERY READING AFTER. *)
  Definition gmeet_keeps_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t)
           (t1 t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           r_type (Rs s) ty1 = Some t1 ->
           r_type (Rs s') ty = Some t ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ FlambdaTypeGrammar.kind t = FlambdaTypeGrammar.kind t1).

  (* The same of what an equation answers is [gequation_keeps_calls]
     of SimplifyEquationClaimsSpec.v. That a meet and an equation
     keep the simples at the normal name mode: [gmeet_terms_calls]
     and [gequation_terms_calls] of SimplifyTermsCallsSpec.v. *)

  (* ====================================================================== *)
  (* 2. The nest of the first statement                                     *)
  (* ====================================================================== *)

  (* WHAT IS ASKED OF THE CALLS OF THE LOOP, from the states that
     follow [s0]. For a parameter whose subkind says something: the
     environment answers the 64-bit width; the meet of the unknown
     type of the subkind with the type of the argument keeps; then
     the equation on the name of the parameter (of the type answered,
     or of the bottom type where the meet is [Bottom]) keeps. For
     another parameter, the equation of the type of the argument
     keeps. EACH MEET AND EACH EQUATION THAT IS ASKED TO KEEP IS
     ALSO ASKED TO KEEP THE SIMPLES AT THE NORMAL NAME MODE
     ([gmeet_terms_calls], [gequation_terms_calls]). And so on, from
     the environment that the equation answers, after the state
     after the equation. *)
  Fixpoint gloop_asks_calls (te : El te_c) (params : list (El bp_c))
      (tys : list (El ty_c)) (s0 : m_state MC) {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_keeps_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
            add_equation te1 nm ty1 sa
          /\ gequation_terms_calls O El_o O1 El_o1 MC St te_c nm_c ty_c Rs
               add_equation te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_asks_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 width = mw64
                                 /\ glater_ok St s5
                                      (@None (El am_c), width, ks)
                                      (unknown_with_subkind None width ks)
                                      (fun _ ty_kind s6 =>
                                         gmeet_keeps_calls te ty_kind ty s6
                                         /\ gmeet_terms_calls O El_o O1
                                              El_o1 MC St te_c ty_c Rs meet
                                              te ty_kind ty s6
                                         /\ glater_ok St s6 (te, ty_kind, ty)
                                              (meet te ty_kind ty)
                                              (fun _ answer s7 =>
                                                 match answer with
                                                 | SimplifyPort.decl.Or_bottom
                                                   .Bottom =>
                                                   glater_ok St s7 raw_kind
                                                     (bottom raw_kind)
                                                     (fun _ ty_bottom s8 =>
                                                        step te nm ty_bottom
                                                          s8)
                                                 | SimplifyPort.decl.Or_bottom
                                                   .Ok (meet_ty, te1) =>
                                                   step te1 nm meet_ty s7
                                                 end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

  (* ====================================================================== *)
  (* 3. The nest of the second statement: no name is added                  *)
  (* ====================================================================== *)

  (* What this meet answers knows no name that the environment given
     did not: asked from the states that follow [s0] and hold the
     three inputs. A PREMISE, of every reading before and of every
     reading after. KNOWN FALSE OF SOME MEETS. *)
  Definition gmeet_adds_no_name_calls (te : El te_c) (ty1 ty2 : El ty_c)
      (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
      (fun s answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv tenv' : Typing_env.t),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* The same of what this equation answers. *)
  Definition gequation_adds_no_name_calls (te : El te_c) (nm : El nm_c)
      (ty : El ty_c) (s0 : m_state MC) : Prop :=
    glater_ok St s0 (te, nm, ty) (add_equation te nm ty)
      (fun s te' s' =>
         forall tenv tenv' : Typing_env.t,
           r_env (Rs s) te tenv ->
           r_env (Rs s') te' tenv' ->
           no_new_name tenv tenv').

  (* WHAT IS ASKED OF THE CALLS OF THE LOOP, ONE THING MORE, from the
     states that follow [s0]: the calls of [gloop_asks_calls] in the
     same order and at the same anchors, the meet and the equation
     asked that they add no name. The width is not asked here. *)
  Fixpoint gloop_adds_no_name_calls (te : El te_c)
      (params : list (El bp_c)) (tys : list (El ty_c)) (s0 : m_state MC)
      {struct params} : Prop :=
    match params, tys with
    | param :: params, ty :: tys =>
      let step :=
        fun (te1 : El te_c) (nm : El nm_c) (ty1 : El ty_c)
          (sa : m_state MC) =>
          gequation_adds_no_name_calls te1 nm ty1 sa
          /\ glater_ok St sa (te1, nm, ty1) (add_equation te1 nm ty1)
               (fun _ te' sb => gloop_adds_no_name_calls te' params tys sb)
      in
      glater_ok St s0 param (name param)
        (fun _ nm s1 =>
           glater_ok St s1 param (kind param)
             (fun _ ks s2 =>
                glater_ok St s2 ks (has_useful_subkind_info ks)
                  (fun _ useful s3 =>
                     if useful
                     then
                       glater_ok St s3 ks (kind_of_subkind ks)
                         (fun _ raw_kind s4 =>
                            glater_ok St s4 te (machine_width te)
                              (fun _ width s5 =>
                                 glater_ok St s5
                                   (@None (El am_c), width, ks)
                                   (unknown_with_subkind None width ks)
                                   (fun _ ty_kind s6 =>
                                      gmeet_adds_no_name_calls te ty_kind ty
                                        s6
                                      /\ glater_ok St s6 (te, ty_kind, ty)
                                           (meet te ty_kind ty)
                                           (fun _ answer s7 =>
                                              match answer with
                                              | SimplifyPort.decl.Or_bottom
                                                .Bottom =>
                                                glater_ok St s7 raw_kind
                                                  (bottom raw_kind)
                                                  (fun _ ty_bottom s8 =>
                                                     step te nm ty_bottom s8)
                                              | SimplifyPort.decl.Or_bottom
                                                .Ok (meet_ty, te1) =>
                                                step te1 nm meet_ty s7
                                              end))))
                     else step te nm ty s3)))
    | _, _ => True
    end.

End Loop_nests.
