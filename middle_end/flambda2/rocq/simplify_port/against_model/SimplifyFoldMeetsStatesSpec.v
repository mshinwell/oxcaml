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


(* CR mshinwell: [meets_fold_step] writes out in the monad the
   callback given to [Misc.Stdlib.List.fold_left_map2] in
   [add_continuation_use] of env/Continuation_uses_env.v (lines 155
   to 161). That text follows
   middle_end/flambda2/simplify/env/continuation_uses_env.ml
   (lines 81 to 88; Git blob
   6e36ec2883044b77c7c9897d3bca57c0e6083a5b), a file under the
   compiler's licence (LGPL-2.1 with the special exception on linking,
   the file LICENSE at the root of this repository). The definition
   writes the calls of [T.unknown_with_subkind] and [T.meet] and the
   results of both branches; [runs_as_meets_fold_step] states a claim
   about that body. The head and PROVENANCE.md credit the project
   predicates reused elsewhere in this file. The head above is the
   MIT head of this folder. For this mixed file, which notice should
   it carry: the donor's head, this one, or both with separately
   scoped notices? *)

(* THE FOLD OF THE MEETS WHERE THE USE OF A CONTINUATION IS RECORDED,
   IN THE FORM OF THE STATES.

   WHAT IT IS OF. Where the text records the use of a continuation
   ([add_continuation_use], env/Continuation_uses_env.v;
   env/continuation_uses_env.ml 80 to 90) a fold goes over the types
   of the arguments and the kinds of the parameters. For each pair it
   calls [T.unknown_with_subkind] on the kind and then [T.meet] on
   the environment so far, the type of the argument and the type
   that the call before answered. The landed lemmas of that fold
   ([meet_step] and the fold in [text_add_continuation_use],
   SimplifyApplyContProofs.v) take six fields of the group
   [environments] and the rule [fold_left_map2_inv] of [library], in
   the form of all states and of one reading. HERE THE READING IS OF
   EACH STATE ([Rs], a function of the state), the premises are in
   the form of the states (SimplifyStatesSpec.v), and the fold is
   walked by its text ([fold_left_map2_text_claim]), by induction on
   the two lists.

   WHAT IS HERE.
   - [list_rev_claim]: the field [list_rev] of the group
     [inline_terms], under a name.
   - [meets_fold_step], [runs_as_meets_fold_step]: what the function
     given to the fold does, and "a function runs as it".
   - [fold_meets_calls]: THE PREMISES AT THE CALLS OF THE FOLD, one
     after the other: at each meet, [meet_keeps_calls] and
     [meet_terms_calls].
   - [meets_chain_kept], [meets_values_fit], [meets_chain]: what the
     fold gives of the environment.
   - [fold_meets_states_statement]: the fold in the form of the
     states. [fold_meets_keeps_statement]: the fold keeps the states
     of a record of runs.
   - [environments_give_fold_meets_calls_statement]: at a reading
     that is the same at each state, the group [environments] and
     the nest of the landed lemma give [fold_meets_calls].
   The three statements are proved in SimplifyFoldMeetsStatesProofs.v.

   THE PREMISES OF [fold_meets_states_statement], EACH AS ITS
   DEFINITION SAYS IT. EACH IS ASSUMED WHERE THE STATEMENT TAKES IT;
   NONE IS PROVED HERE.
   - [type_env_follow] (SimplifyStatesSpec.v), of the states of the
     record and the readings [Rs]: from a state to a state that
     stays from it, a type that the state before held has the same
     reading, and an environment that it held reads as the same
     environments. A law of the readings.
   - [fold_left_map2_text_claim] (SimplifyFoldLeftMap2TextSpec.v):
     the declared fold runs as its text. A contract of text; the
     head of its file says how it was tested.
   - [list_rev_claim]: the declared [List.rev] runs as the reverse of
     the list. A contract of text.
   - [subkind_claims], [meet_claims] and [meet_kept_claims]
     (SimplifyEnvironmentsPortSpec.v), of the states of the record,
     of [Rs] and of [subkind_of]. The proof takes three of their
     five fields. [subkind_type_witness_ok]: ONE reading of the type
     that [T.unknown_with_subkind] answers, at the state after, is
     of the kind, is no alias, names nothing, is well formed, and
     each value of the kind and of the subkind has it.
     [meet_witness_ok]: where the meet answers a type and an
     environment, ONE reading of the two at the state after loses no
     value. IN FULL: a valuation of which the claims speak
     ([meet_valued]) and a value that has both types under it give a
     valuation that agrees with the one given on what the environment
     given knew, satisfies the environment answered strictly and
     gives the value the type answered, AND IN WHICH NO NAME UNDER A
     [Get_tag] RELATION OF THE ENVIRONMENT ANSWERED OR OF THE TYPE
     ANSWERED HOLDS AN IMMEDIATE. THE TREE HAS NO EVIDENCE FOR THAT
     LAST PART: the comment at the landed field of the same claim at
     one reading ([meet_ok] of [environments],
     SimplifyTypingEnvContractsSpec.v) says "NONE for the last
     clause, of the tags in the answer". The proof here takes the
     valuation that agrees, that it satisfies the environment
     answered, and its tags of that environment.
     [meet_alias_left_ok]: of the meet of an alias of a
     simple that may occur in terms, as the type on the left, the
     type answered is the type given (an equality of the compiler's
     values; a count on runs at this meet: below, THE TYPE ANSWERED).
     The proof takes neither [meet_bottom_ok] nor
     [meet_kept_witness_ok].
   - [good_meet_valued good] and [good_kept_by_meets good]
     (SimplifyApplyContSpec.v), of the predicate [good] on an
     environment, a static environment and a valuation. Where [good]
     holds, the static environment is valid and no name under a
     [Get_tag] relation of the environment holds an immediate. And a
     meet keeps [good]: from an environment to one that keeps it and
     has the same simples at the normal name mode, and from a
     valuation to an extension that satisfies the second environment
     strictly, with no immediate under a [Get_tag] relation of it.
   - [runs_as_meets_fold_step f]: the function given runs as
     [meets_fold_step] at the width of 64 bits.
   - Of the model's side: [tenv] fits ([typing_env_fits]); each
     argument of [args_m] may occur in terms of [tenv] at the normal
     name mode; [subkind_of] reads each kind of [kss] as the kind
     and the subkind of [kinds] at its place.
   - AT THE STATE OF THE CALL (a state with [ok] of the record that
     holds the environment and the two lists, where the fold
     returns: [if_returns_ok]): the environment reads as [tenv];
     each type reads as an alias of the argument of [args_m] at its
     place ([alias_read]); each type has a reading that fits [tenv]
     and is of the kind of [kinds] at its place; and the calls of
     the fold from that state are as [fold_meets_calls] asks.
   THE CONCLUSION, AT THE STATE AFTER: the environment answered reads
   as an environment [tenv_u] with [meets_chain good tenv tenv_u
   args_m kinds], and the types answered read as aliases of the same
   arguments, each at its place.

   THE PREMISES AT THE CALLS ([fold_meets_calls]). A PREMISE ON THE
   CALLS OF A STATEMENT, AND NO CLAIM OF A GROUP. NOT SHOWN. A count on
   runs was made at the compiler's meet of this fold (below, WHAT A
   COUNT ON RUNS FOUND AT THE MEET OF THE FOLD); a count is not the
   premise.
   From the state of the call, where [T.unknown_with_subkind] returns
   a type for the kind, it asks of the meet of the type of the
   argument with that type:
   - [meet_keeps_calls] (SimplifyJoinEquationsStatesSpec.v): with
     each reading of the environment and of the type of the argument
     at the state of the meet, and each reading of the answer at the
     state after, the environment answered keeps the one given, and
     the type answered fits it and is of the kind of the type of the
     argument (the proof here takes the part of the environment);
   - [meet_terms_calls] (SimplifyTermsCallsPortSpec.v): on what is
     asked of a meet at the state of the call ([meet_asked]), with
     each reading of the answer at the state after, the environment
     answered has the simples of the one given at the normal name
     mode ([same_terms]);
   and, where the meet returns, the same of the rest of the two
   lists from the state after, with the environment that the meet
   answered (the environment given, where it answered [Bottom]).
   WHY THESE ARE PREMISES AND NO FIELDS. What a meet with the unknown
   type of a subkind keeps is covered by no field: so says the
   comment at [subkind_meets_keep] (SimplifyApplyContSpec.v), the
   premise in which the landed lemma takes it, of one reading.
   [meet_kept_witness_ok] is of a meet with the type of one constant
   in an environment without extensions. That a meet keeps the
   simples at the normal name mode is a premise on a call and no
   field by the head of SimplifyEnvironmentsMachineSpec.v.
   AT A READING THAT IS THE SAME AT EACH STATE THEY ASK NO MORE THAN
   THE LANDED LEMMA TOOK ([environments_give_fold_meets_calls_
   statement], section 4): from the group [environments] at the
   reading [R] (the proof takes its field [meet_terms]) and the
   nest [subkind_meets_keep R te tys kss], the calls of the fold
   are as [fold_meets_calls] asks, from each state and with any
   states.

   WHAT MAY NOT HOLD OF THE COMPILER, as far as it is known.
   - [fold_meets_calls] is of EACH reading of the environment given
     and of the answer, at each meet of the fold. That the
     environment which the compiler's meet with the unknown type of
     a subkind answers keeps the one given, in the model's sense
     ([typing_env_kept]), and has its simples at the normal name
     mode, is taken and not shown. A count on runs found no meet of
     the fold at which a part that it tested does not hold. It
     tested one reading and a second form of it, at the states of
     those runs, and not each part of [typing_env_kept]: WHAT A COUNT
     ON RUNS FOUND AT THE MEET OF THE FOLD, below.
   - [runs_as_meets_fold_step] is of the width of 64 bits. In the
     text the function given to the fold has the width that
     [T.Typing_env.machine_width] answers for the environment at the
     use; with that width of 64 bits it runs as [meets_fold_step].
     The proof of the lemma [add_use_wp]
     (SimplifyRecordUseStatesProofs.v) shows it, where that call
     answers 64 bits, as [add_use_calls] of that file asks. The landed
     lemma takes the same of the width as a premise ([use_width_is_64],
     SimplifyApplyContSpec.v). For a target of 32 bits nothing is said.
   - The claims of the groups and the two contracts of text: the
     heads of their files say the limits of each.

   WHAT A COUNT ON RUNS FOUND AT THE MEET OF THE FOLD, of the two
   premises of [fold_meets_calls]. A COUNT IS NOT THE PREMISE: what
   this one does not show is at the end of this paragraph. It was
   made by a test outside this tree (no file of this tree records
   it), on 2 December 2026, on the compiler of this tree, with probes
   before and after the meet that the text of the step ports
   (env/continuation_uses_env.ml, line 83: the meet of the type of
   an argument with the unknown type of the subkind of its
   parameter). IT IS A COUNT AT THE COMPILER'S MEET, and not at a run
   of Simplify's Rocq text.
   THE PROGRAMS, eight sets, AND THE ORDER OF EACH ROW. The four sets
   OF THE N-WAY JOIN are run with the join algorithm set to the n-way
   one; the four DEFAULT SETS are run with no setting of it. WHICH
   JOIN AND WHICH MEET THE COMPILER RUNS, AND WHICH ONES THE MODEL
   HAS: README.md of this folder, at the words WHICH JOIN AND WHICH
   MEET. What the count has of the join algorithm of each process is
   in (j), below: N_way in the sets of the n-way join, Binary in the
   default sets. Where the compiler answers Binary, its meet is, by
   that paragraph, one that the model has not: A MEET THAT IS COUNTED
   IN A DEFAULT SET IS NOT EVIDENCE OF THE MODEL'S MEET.
   A ROW HAS THE FOUR SETS OF THE N-WAY JOIN, THEN A DOUBLE BAR, THEN
   THE FOUR DEFAULT SETS. In each four: the tests; the tests at -O3;
   the standard library; the standard library at -O3. The tests are
   the 1021 .fl units of the tests of this tree (975 of them are
   simplified), run by a driver of the count that sets the join
   algorithm as the flag does. The standard library is its 79
   implementations, each compiled by the compiler's own driver with
   the tree's own rules, with -O3 and with -flambda2-join-algorithm
   n-way put before them where the set has them.
   THE MEETS. The meet answered a type and an environment at
     9137 | 9509 | 60015 | 64683 || 9137 | 9509 | 59990 | 64658
   meets, and [Bottom], where the premises ask nothing, at
     0 | 0 | 24 | 92 || 0 | 0 | 24 | 92
   more. What follows is of the meets that answered an environment.
   WHAT WAS COMPARED FOR THE SIMPLES ([meet_terms_calls]): the names
   that are members, at the normal name mode, of the environment
   given and of the environment answered (the compiler's membership
   of a simple is that of its name; THE COERCION OF A SIMPLE IS NOT
   READ). IN THREE WAYS. (1) By the compiler's own membership. (2) BY
   THE READING OF THE COUNT, which is one reading and not each: the
   two environments are replayed in the model and the model's
   membership is asked; the guards of the premise are tested on that
   reading, in this order: the environment given reads; each type
   given reads; the environment given passes the count's test of
   [typing_env_fits]; each type given passes the count's test of
   [type_fits]; the two types are of one kind; the environment
   answered reads; the type answered reads. (3) BY A SECOND FORM OF
   THAT READING, which counts as known a name of another compilation
   unit of which the compiler's membership answers true.
   A NAME LOST OR ADDED: at no meet, in each set, by the compiler's
   own membership; and at no meet, in each set, by the reading or by
   its second form, where the guards hold and where one does not.
   WHAT WAS TESTED FOR THE KEEPS PREMISE ([meet_keeps_calls]). (1) By
   the compiler's own answers: each name of the environment given is
   known to the environment answered, at no minimum name mode, and
   the kind of the type answered is the kind of the type of the
   argument. BOTH HOLD AT EACH MEET, in each set (where the
   environment answered was the very value given, the names were
   not asked). (2) By the reading of the count, under the same
   guards: the environment answered is well formed; its types are
   well formed; no name has the bottom type unless the environment
   is bottom; no name that the environment given knew, at any name
   mode, is lost; no name's type changes kind; the environment
   answered passes the count's test of [typing_env_fits]; the type
   answered passes the count's test of [type_fits] in the
   environment answered, and is of the kind of the type of the
   argument. NO PART THAT WAS TESTED DOES NOT HOLD, at any meet of
   any set.
   AT HOW MANY MEETS, by the reading (2). Each guard was tested and
   held, and each of the tests of the keeps premise was made, at
     7891 | 8161 | 2619 | 2624 || 7891 | 8161 | 2635 | 2640
   meets. THE NUMBER OF THE MEETS AT WHICH THE PREMISES ARE ASKED IS
   NOT KNOWN BEYOND THAT ROW. The tests of an environment are slow.
   They are made at a sample: in each process the calls of the
   probes are cut into runs of calls at one environment given, and
   the sample is 30 runs from the start, then one run in a hundred,
   60 runs at most. The meets of the sample are
     7857 | 8123 | 2006 | 1994 || 7857 | 8123 | 2021 | 2009
   of the row above. They are made also at the 40 meets from the
   start of a process whose environment answered is another value
   than the one given, which are
     34 | 38 | 613 | 630 || 34 | 38 | 614 | 631
   of the row above; and at each meet where a name differs. Outside
   those, where the environment answered was another value, each
   guard that was tested held, and the tests of an environment were
   not made (of the guards, that the environment given fits; of the
   keeps premise, the three tests of the environment answered and
   that it fits), at
     0 | 0 | 1466 | 1539 || 0 | 0 | 1469 | 1542
   meets; and at
     809 | 892 | 53673 | 57620 || 809 | 892 | 53649 | 57596
   meets THE ENVIRONMENT ANSWERED WAS THE VERY VALUE GIVEN AND NOTHING
   WAS READ: no guard was tested, and of the keeps premise only the
   kind of the type answered, as the compiler answers it. The meets
   of these two rows are an upper bound of the meets asked outside
   the sample. At the other meets,
     437 | 456 | 2257 | 2900 || 437 | 456 | 2237 | 2880
   a guard that is tested does not hold: mostly the environment
   given or a type given does not read (it has a type of arrays,
   which the model has not). By the second form of the reading, in
   the sample, each guard held and no name differed at
     7909 | 8176 | 2035 | 2023 || 7909 | 8176 | 2049 | 2037
   meets.
   THE TYPE ANSWERED, at the same meet: a second count of that test,
   of the claim [meet_alias_left_ok], which the proof here takes at
   this meet (the type given is the type of the argument, the type
   on the left). (1) BY THE COMPILER'S OWN COMPARISON, at each meet
   that answered a type and an environment: the type answered is the
   very value given at
     9078 | 9464 | 58643 | 63099 || 9078 | 9464 | 58618 | 63074
   meets; it is another value that the compiler's structural
   equality of types calls equal at no meet; and it is NOT EQUAL to
   the type given at
     59 | 45 | 1372 | 1584 || 59 | 45 | 1372 | 1584
   meets, AT EACH OF WHICH THE TYPE GIVEN IS NO ALIAS for the
   compiler; by the reading of the count the claim, which is of a
   type given that reads as an alias, is asked at none of them. At
   each meet whose type given is an alias for the compiler, the type
   answered is the very value given. (2) THE CLAIM WITH ITS GUARDS, BY
   THE READING OF THE COUNT: the environment given and the two types
   read; the environment passes the count's test of
   [typing_env_fits] and the two types its test of [type_fits]; they
   are of one kind; the type given reads as an alias of a simple
   that is a member of the environment, as read, at the normal name
   mode. The claim was asked at
     6244 | 6698 | 1067 | 1086 || 6244 | 6698 | 1070 | 1089
   meets, and at each of them the type answered is the very value
   given, and reads as the model type that the type given reads as.
   It was not asked, a guard not holding (mostly: the type given is
   no alias; or a type of arrays, which the model has not), at
     2774 | 2593 | 3254 | 3455 || 2774 | 2593 | 3248 | 3449
   meets. And at
     119 | 218 | 55694 | 60142 || 119 | 218 | 55672 | 60120
   meets, outside the sample of that count (30 runs of meets at one
   environment given from the start of a process, then one run in a
   hundred, 60 runs at most), the type answered is the very value
   given and nothing was read: what the claim concludes holds there,
   and whether its guards hold there is not known.
   WHAT THE COUNT DOES NOT SHOW.
   (a) The premises are of EACH state with [ok] that stays from the
   state of the call and holds the inputs, and of EACH reading of
   the environment given and of the answer. The count is of the
   states at which those runs made the meet; and of the compiler's
   own answers, of ONE reading, and of a second form of it.
   (b) The premises read what is given at the state of the call and
   what is answered at the state after. The count read both after
   the call, in one process.
   (c) The count's test of [typing_env_fits] is made of tests that
   are not shown to decide its five parts whole: a meet counted as
   asked may be one at which a part of a guard, which the test does
   not decide, does not hold.
   (d) Outside the sample the number of the meets asked is not
   known, and where the environment answered was the very value
   given nothing was read (above).
   (e) OF [typing_env_kept] THE COUNT ASKS ONLY THE NAMES AND THE
   TYPES THAT THE TWO ENVIRONMENTS HOLD. NOT TESTED: that a type
   which fitted the environment given fits the environment answered,
   for each type; and that a simple which was of a kind in the
   environment given is of that kind in the environment answered,
   for each simple.
   (f) A meet that does not return is not asked. Meets of the fold
   that were started and did not return before the process ended:
     1 | 1 | 0 | 0 || 1 | 1 | 0 | 0
   (g) THE CASE OF THE ENTRY OF README.md (AN EQUATION OR A MEET AFTER
   THE CURRENT UNIT CHANGES) WAS NOT MET: at no meet of the fold, in
   any set, did the environment given have a variable of another
   compilation unit at the normal name mode. The count says nothing
   of that case.
   (h) That Simplify's Rocq text makes these calls with these
   arguments is not the count: it is the claim
   [runs_as_meets_fold_step] and the claim of the text of the fold.
   (i) OF THE CLAIM [meet_alias_left_ok]: it is of each state and
   of each reading, under its guards. The count is of the meets of
   those runs, with one reading for the guards; (c) and (d) are true
   of it too. The compiler's comparison of the type answered with the
   type given says nothing of what the environment answered knows of
   the simple.
   (j) WHICH JOIN AND WHICH MEET RAN AT A CALL IS NOT RECORDED. By the
   compiler's text the setting is read at each call (types/meet.ml,
   lines 17 to 21; types/join_levels.ml, line 62). What the count
   has is the join algorithm that the compiler answered at the end
   of each process: N_way in each process of the four sets of the
   n-way join, Binary in each process of the four default sets. The
   parameters that the compiler reads from its environment
   (OCAMLPARAM) at the time of the runs are not recorded, nor
   whether the setting match-in-match, which also gives the n-way
   join, was on in a set of the n-way join.
   (k) Where a row says 0, or the words say "at no meet", none was
   found in those runs; no more is said.
   WHERE THESE WORDS ARE FROM: the form of this paragraph, and most
   of the words of (a) to (d) and of (g), are those of the item WHAT
   A COUNT ON RUNS FOUND AT THE CALLS OF THE LOOP of the head of
   SimplifyJoinEquationsMachineSpec.v, a file of this folder, which
   says the same of the calls of the loop of the equations.

   WHAT THE STATEMENTS DO NOT SAY.
   - Nothing of the answer where the fold raises or the fuel runs
     out: [fold_meets_states_statement] is of the returns. Its
     premises give the two lists one length, so the call of
     [Stdlib.invalid_arg] of the text, where one list ends before
     the other, is not on its way. [fold_meets_keeps_statement] is
     of lists of any lengths, and of the returns and the raises.
   - The two statements of the fold are of the states of a record of
     runs ([record_states starts]) and of no other record of states:
     the proofs take from the record that [T.unknown_with_subkind],
     [T.meet], [List.rev] and [Stdlib.invalid_arg] keep the states.
   - [fold_meets_keeps_statement] takes the claim of the text of the
     fold and [runs_as_meets_fold_step], and no claim of a group.
   - USED BY ONE CASE, THROUGH TWO WALKS. [record_use_calls]
     (SimplifyRecordUseStatesSpec.v) asks [fold_meets_calls];
     [record_use_states_statement] of that file takes [list_rev_claim]
     and concludes [meets_chain], as [fold_meets_at_calls_statement]
     (SimplifyFoldMeetsAtCallsSpec.v) does, which takes
     [fold_meets_calls] too. The walks down of an [Apply_cont] and of
     a [Switch] in the form of the states
     ([apply_cont_down_states_statement],
     SimplifyApplyContDownCallsSpec.v; [switch_down_states_statement],
     SimplifySwitchDownCallsSpec.v) ask [record_use_calls] and take
     [list_rev_claim]. THE CASE is the way down of a [Switch] at its
     calls ([simplify_switch_down_calls_statement],
     SimplifySwitchDownCallsCaseSpec.v): it takes [list_rev_claim],
     and its proof is over the two walks. NOT SO: no case of the way
     down of an [Apply_cont] stands on this file; the walk of
     SimplifyApplyContDownCallsSpec.v has no layer of a case over it.
   - NO EXAMPLE: no toy machine is shown here at which
     [fold_meets_calls] is met.

   WHERE THE TEXT IS FROM. [list_rev_claim] repeats the field
   [list_rev] of SimplifyExprInlineContractsSpec.v. [meets_fold_step]
   says, in the monad, what the function given to the fold does in
   Simplify's Rocq text (env/Continuation_uses_env.v, in
   [add_continuation_use]; that text ports
   env/continuation_uses_env.ml 81 to 88): the two calls in their
   order and the two answers. The nest [fold_meets_calls] follows the
   last three levels of [loop_asks_calls]
   (SimplifyJoinEquationsStatesSpec.v) and the form of
   [subkind_meets_keep] (SimplifyApplyContSpec.v).
   [meets_values_fit] has the body of [values_fit] of
   SimplifyApplyContProofs.v, with the definition renamed.
   [meets_chain_kept] re-expresses [chain_kept] using [same_terms]
   instead of its explicit membership-equality predicate.
   [meets_chain] reuses [met_chain] with those two new predicate names
   and the type [good_type] written out. These are reused predicates
   of this project; this file does not import that Proofs file.
   The Lemmas [meets_chain_kept_is_chain_kept] and
   [meets_chain_is_met_chain] of SimplifyFoldMeetsStatesProofs.v say,
   of [meets_chain_kept] and of [meets_chain], that each holds where
   the predicate of SimplifyApplyContProofs.v holds, and only there;
   the proofs use the landed lemmas of [met_chain] ([met_chain_nil],
   [met_chain_step], [met_chain_bottom]) at them. The premises
   and the conclusion of [fold_meets_states_statement] repeat those
   of the fold in [text_add_continuation_use], with the readings at
   the states.

   This file follows no file of the compiler, with ONE EXCEPTION:
   [meets_fold_step], of which the CR above speaks. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind List
  Misc Name Or_bottom Target_system.
From SimplifyPortAgainstModel Require Import SimplifyExprContractsSpec
  SimplifyTypingEnvContractsSpec SimplifyApplyContSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyReachedSpec SimplifyTextCallsSpec
  SimplifyEnvironmentsPortSpec SimplifyJoinEquationsStatesSpec
  SimplifyTermsCallsPortSpec SimplifyFoldLeftMap2TextSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. Two claims of text, and the function given to the fold                *)
(* ======================================================================== *)

(* [List.rev] runs as the reverse of the list. *)
(* ASSUMED where a statement takes it. A CONTRACT OF TEXT. The evidence
   of the field [list_rev] of [inline_terms]
   (SimplifyExprInlineContractsSpec.v), which says this. *)
Definition list_rev_claim : Prop :=
  forall (A : Type) (l : list A),
    runs_as_text (SimplifyPort.decl.List.rev l) (fun r => r) (ret (rev l)).

(* WHAT THE FUNCTION GIVEN TO THE FOLD DOES, at the machine width [w]:
   the type of the kind, then the meet; where the meet answers
   [Bottom], the environment and the type given; where it answers a
   type and an environment, those two. *)
Definition meets_fold_step
    (w : SimplifyPort.decl.Target_system.Machine_width.t)
    (te : T.Typing_env.t) (ty : T.t) (ks : K.With_subkind.t)
    : M (T.Typing_env.t * T.t) :=
  bind (T.unknown_with_subkind None w ks)
    (fun kind_ty =>
       bind (T.meet te ty kind_ty)
         (fun r =>
            ret
              match r with
              | SimplifyPort.decl.Or_bottom.Bottom => (te, ty)
              | SimplifyPort.decl.Or_bottom.Ok (ty', te') => (te', ty')
              end)).

(* A FUNCTION RUNS AS THAT STEP AT THE WIDTH OF 64 BITS: with each
   environment, type, kind, fuel and state, the same end, value and
   state. *)
Definition runs_as_meets_fold_step
    (f :
       T.Typing_env.t -> T.t -> K.With_subkind.t ->
       M (T.Typing_env.t * T.t)) : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t) (ks : K.With_subkind.t) (n : nat)
    (s : ocaml_state),
    run (f te ty ks) n s
    = run
        (meets_fold_step
           SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four te ty
           ks)
        n s.

(* ======================================================================== *)
(* 2. The premises at the calls of the fold                                 *)
(* ======================================================================== *)

(* THE CALLS OF THE FOLD FROM THE STATE [s0], ONE AFTER THE OTHER, of
   the environment [te], the types [tys] and the kinds [kss]: where
   [T.unknown_with_subkind] returns a type for the kind, the meet of
   the type of the argument with it keeps the environment
   ([meet_keeps_calls]) and keeps the simples at the normal name mode
   ([meet_terms_calls]), each asked from the state after; and where
   the meet returns, the same of the rest of the two lists, from the
   state after, with the environment that the meet answered (the
   environment given, where it answered [Bottom]). A PREMISE ON THE
   CALLS OF A STATEMENT, AND NO CLAIM OF A GROUP. *)
(* ASSUMED where a statement takes it. Not shown. The head of this
   file says what may not hold of the compiler, and what a count on
   runs found at the compiler's meet of this fold. *)
Fixpoint fold_meets_calls (St : states) (Rs : ocaml_state -> readings)
    (te : T.Typing_env.t) (tys : list T.t) (kss : list K.With_subkind.t)
    (s0 : ocaml_state) {struct tys} : Prop :=
  match tys, kss with
  | ty :: tys, ks :: kss =>
    later_ok St s0
      (@None SimplifyPort.decl.Alloc_mode.For_types.t,
       SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
      (T.unknown_with_subkind None
         SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
      (fun _ kind_ty s1 =>
         meet_keeps_calls St Rs te ty kind_ty s1
         /\ meet_terms_calls St Rs te ty kind_ty s1
         /\ later_ok St s1 (te, ty, kind_ty) (T.meet te ty kind_ty)
              (fun _ r s2 =>
                 match r with
                 | SimplifyPort.decl.Or_bottom.Bottom =>
                   fold_meets_calls St Rs te tys kss s2
                 | SimplifyPort.decl.Or_bottom.Ok (_, te') =>
                   fold_meets_calls St Rs te' tys kss s2
                 end))
  | _, _ => True
  end.

(* ======================================================================== *)
(* 3. What the fold gives                                                   *)
(* ======================================================================== *)

(* The second environment is kept from the other and has the same
   simples at the normal name mode. *)
Definition meets_chain_kept (tenv tenv' : Typing_env.t) : Prop :=
  typing_env_kept tenv tenv' /\ same_terms tenv tenv'.

(* The arguments have, in the valuation, values of the kinds and the
   subkinds. *)
Definition meets_values_fit (statics : static_env) (vars : env)
    (args : list simple) (kinds : list (flambda_kind * param_subkind))
    : Prop :=
  Forall2
    (fun s ks =>
       exists v : value,
         eval_simple vars s = Some v
         /\ kind_of_value v = fst ks
         /\ value_at statics (snd ks) v = true)
    args kinds.

(* The second environment is so kept, and a valuation of the other
   that is [good] and gives the arguments values of the kinds has an
   extension that satisfies it and is [good]. *)
Definition meets_chain (good : Typing_env.t -> static_env -> env -> Prop)
    (tenv tenv' : Typing_env.t) (args : list simple)
    (kinds : list (flambda_kind * param_subkind)) : Prop :=
  meets_chain_kept tenv tenv'
  /\ forall (statics : static_env) (vars valuation : env),
       bound_in_terms tenv vars ->
       typing_env_satisfied_strictly statics valuation tenv ->
       agrees_in_terms tenv valuation vars ->
       good tenv statics valuation ->
       meets_values_fit statics vars args kinds ->
       exists valuation' : env,
         typing_env_satisfied_strictly statics valuation' tenv'
         /\ extended_from tenv valuation valuation'
         /\ good tenv' statics valuation'.

(* THE FOLD, IN THE FORM OF THE STATES. At each state with [ok] of the
   record that holds the environment and the two lists, where the fold
   returns: if, AT THE STATE OF THE CALL, the environment reads as
   [tenv], the types read as aliases of the arguments [args_m], each
   with a type that fits and has the kind of its parameter, and the
   calls of the fold are as [fold_meets_calls] asks, then, AT THE
   STATE AFTER, the environment answered reads as an environment that
   [meets_chain] relates to [tenv], and the types answered read as
   aliases of the same arguments. *)
Definition fold_meets_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind))
    (good : Typing_env.t -> static_env -> env -> Prop),
    type_env_follow (record_states starts) Rs ->
    fold_left_map2_text_claim -> list_rev_claim ->
    subkind_claims (record_states starts) Rs subkind_of ->
    meet_claims (record_states starts) Rs ->
    meet_kept_claims (record_states starts) Rs ->
    good_meet_valued good -> good_kept_by_meets good ->
    forall
      f :
        T.Typing_env.t -> T.t -> K.With_subkind.t ->
        M (T.Typing_env.t * T.t),
      runs_as_meets_fold_step f ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t) (tenv : Typing_env.t)
        (args_m : list simple) (kinds : list (flambda_kind * param_subkind)),
        typing_env_fits tenv ->
        Forall
          (fun c =>
             Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
               tenv c
             = true)
          args_m ->
        Forall2 (fun ks k_m => subkind_of ks = Some k_m) kss kinds ->
        if_returns_ok (record_states starts) (te, tys, kss)
          (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 f te tys kss)
          (fun s p s' =>
             env_reads (Rs s) te tenv ->
             Forall2 (alias_read (Rs s)) tys args_m ->
             Forall2
               (fun ty k =>
                  exists t : flambda_type,
                    type_reads (Rs s) ty t /\ type_fits tenv t /\ kind t = k)
               tys (map fst kinds) ->
             fold_meets_calls (record_states starts) Rs te tys kss s ->
             exists tenv_u : Typing_env.t,
               env_reads (Rs s') (fst p) tenv_u
               /\ meets_chain good tenv tenv_u args_m kinds
               /\ Forall2 (alias_read (Rs s')) (snd p) args_m).

(* THE FOLD KEEPS THE STATES OF A RECORD OF RUNS: from a state with
   [ok] that holds the environment and the two lists, where it returns
   or raises, the state after has [ok], holds what was returned or
   raised, holds what the state before held, and stays from it. *)
Definition fold_meets_keeps_statement : Prop :=
  forall starts : run_start -> Prop,
    fold_left_map2_text_claim ->
    forall
      f :
        T.Typing_env.t -> T.t -> K.With_subkind.t ->
        M (T.Typing_env.t * T.t),
      runs_as_meets_fold_step f ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t),
        call_keeps (record_states starts) (te, tys, kss)
          (SimplifyPort.decl.Misc.Stdlib.List.fold_left_map2 f te tys kss).

(* ======================================================================== *)
(* 4. From the group [environments], at a reading that is the same at each  *)
(*    state                                                                 *)
(* ======================================================================== *)

(* THE PREMISES AT THE CALLS ASK NO MORE THAN THE LANDED LEMMA TOOK.
   Where the reading of each state is the reading [R] of the group
   [environments], the nest of the landed lemma ([subkind_meets_keep],
   which [fold_meets_keep] gives at the fold) gives the calls of the
   fold at each anchor. *)
Definition environments_give_fold_meets_calls_statement : Prop :=
  forall (R : readings) (name_of : SimplifyPort.decl.Name.t -> option name)
    (subkind_of : K.With_subkind.t -> option (flambda_kind * param_subkind)),
    environments R name_of subkind_of ->
    forall (St : states) (Rs : ocaml_state -> readings),
      (forall s : ocaml_state, Rs s = R) ->
      forall (te : T.Typing_env.t) (tys : list T.t)
        (kss : list K.With_subkind.t) (s0 : ocaml_state),
        subkind_meets_keep R te tys kss ->
        fold_meets_calls St Rs te tys kss s0.
