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

(* CR mshinwell: reify_with_tests writes out the call of T.reify with the
   two functions that lifting/Reification.v gives it (lines 258 to 261),
   which that file has from
   middle_end/flambda2/simplify/lifting/reification.ml, lines 165 to 172.
   This original file has the MIT header of the files written for these
   proofs; the transcription rule gives that donor's LGPL
   2.1/linking-exception notice. Are additional donor credits needed for
   this definition? *)

(* THE UNIT ON THE STATES OVER CODES. The walk of its one caller is in
   SimplifyNamedReachSpec.v, and what follows at that call is in
   SimplifyNamedReifyBindsSpec.v.

   REIFICATION FOR A [Let], IN THE FORM OF THE STATES, ON THE STATES
   OVER CODES: the statement of [try_to_reify_binds]
   (SimplifyReifyBindsSpec.v) STATED AGAIN UNDER A NEW NAME,
   [try_to_reify_binds_states], of the function [try_to_reify] of the
   Rocq text of Simplify (lifting/Reification.v 241 to 306), at the
   states of record. The first theorem keeps its name and its place.
   This one is proved (SimplifyReifyBindsStatesProofs.v).

   WHY IT IS STATED AGAIN. The first group [reification] says, at
   every state and with one reading of identifiers alone, that the
   simple which [T.reify] answers reads, and that what it reads as
   has the only value of the type. From a state whose table of
   constants is empty the compiler answers one identifier for the
   tagged immediate 0 and for the naked immediate 0. So the two
   claims are not both true under a reading that reads both types
   faithfully (the head of SimplifyReifyBindsSpec.v says under which
   coverage and conditions).

   THE STATES ARE THE STATES OF RECORD ([record_states starts],
   SimplifyTextCallsSpec.v): those reached from the starts of
   Simplify by the calls of the list of record. A VALUE IS HELD AT THE
   CODE OF ITS TYPE (SimplifyCodesSpec.v, SimplifyCodesDecl.v): what
   is held of a pair is what is held of its two parts, by
   computation. THE READINGS ARE OF A STATE: of simples, types and
   environments ([Rs]), of variables ([Vs]), of expressions ([Xs]). A
   NAME IS READ THROUGH A VIEW OF THE TABLE OF NAMES OF A STATE ([tnm],
   [nmr], by [reads_at]). The inputs of a call are read at the state
   of the call, what it answers at the state after. A kind holds no
   identifier: [kind_of] is of no state.

   THE CONCLUSION, of what the text returns IF IT RETURNS, from a
   state of record that holds the accumulator, the bound variable and
   the kind and that has THE START CONDITION ([reify_binds_start]):
   the pair returned has [reified_binds] (SimplifyReifyBindsSpec.v)
   with the readings of the state after. That the start holds the
   term or the debugging information is not required.

   THE START CONDITION, of the state [s] of the call of the text. It
   has three parts.
   - THE TYPING ENVIRONMENT OF THE ACCUMULATOR READS as [tenv1] at
     [s]: the typing environment that the text of the accumulator has
     at [s] ([accumulator_typing_env (Xs s) dacc]: the typing
     environment of the text of the environment of the text of the
     accumulator) reads there as [tenv1]. IT IS A READING OF A VALUE
     AT ONE STATE: NO CALL IS ASKED. The reading of an accumulator of
     the first statement ([accumulator_reads]) is of two declared
     calls, with every fuel and from every state. UNDER THE TWO
     CLAIMS OF TEXT OF A VALUE EACH OF THE TWO READINGS GIVES THE
     OTHER ([accumulator_gives_text_env], which takes a state: the
     reading by calls says nothing where there is no state;
     [text_env_gives_accumulator]; SimplifyValueTextsStatesProofs.v).
     Without those claims the two are not one reading. The
     conclusion of the statement still has [accumulator_reads], of
     the accumulator returned.
   - THE BOUND VARIABLE ([bound_variable_var_reads]): from every
     state of record that comes after [s] ([stays]: [s] is one, by
     the laws of [stays]) and that holds the bound variable, the
     variable that [Bound_var.var] answers reads, at the state after,
     as [x_m].
     NOTHING IS ASKED FROM A STATE THAT DOES NOT FOLLOW THE START: a
     reading of a variable through the table of a state need not
     read the bound variable as [x_m] at a state of another history,
     and the following laws relate states connected by stays, rather
     than unrelated allocation histories. The proof uses the premise
     once, at the call of [Bound_var.var] that the text makes. The
     binding of a variable in this form takes a
     reading of a bound variable that asks this FROM EVERY STATE OF
     RECORD that holds it, and asks that its name mode is the normal
     one (which this text asks only where it lifts). That statement
     is not in this tree; it gives this premise at every start.
   - THE NEST ([reify_binds_calls]): what is asked of the declared
     calls of the text, in the order of the text, IN THE FORM OF A
     CALL AFTER ANOTHER ([later_ok], SimplifyStatesSpec.v). The first
     call is asked from the states with [ok] that come after [s] and
     hold its arguments; each other call from the states with [ok]
     that come after the state where the call before ended and hold
     its arguments. NO CALL OF THE NEST IS ASKED FROM EVERY STATE.
     The call of [T.reify] is the one that the text makes
     ([reify_with_tests]): at the two functions that the text gives
     it, as the list of record has it. THE ENTRY OF THE LIST IS OF
     THAT ONE CALL: that it keeps the states is of [T.reify] at these
     two functions, and is no statement of [T.reify] at other
     functions. Of an answer [Lift]: that
     nothing is lifted. Of another simple: that the equation keeps
     the environment, OF EVERY READING BEFORE AND OF EVERY READING
     AFTER. The text of the accumulator is read at the state at
     which the first call of the nest is asked.
     THE LEVEL OF THE FIND ASKS, BESIDE THE NEXT LEVEL, THE READING
     OF THE TYPE FOUND ([found_type_reads]): where the typing
     environment given reads, at the state of that call, as
     [tenv1], and the name given reads there through the view as the
     name of [x_m], and [tenv1] knows that name, THERE IS A TYPE that
     the model's [find] gives the name in [tenv1] at the kind read,
     and the type answered reads as it at the state after. The
     statement before this one took a claim of EVERY call of the
     find, of every environment, name and kind ([find_ok], a field
     of the group). IT IS NOW ASKED AT THE ONE PLACE OF THE NEST
     WHERE THE FIND IS CALLED, for the one environment and the one
     variable of the start. With the guards of its level it is still
     of EVERY state with [ok] that comes after the anchor and holds
     the arguments, of every fuel, and of every return from there:
     it is not of one run that was observed. THE OBLIGATION IS
     TRANSFERRED TO THE CALLER. Nothing here proves it of the
     compiler's [find], and no case of the compiler's [find] goes
     away by it (below, TWO CASES OF INPUT THAT THE UNIT DOES NOT
     SETTLE).
     WHAT THE NEST ALONE DOES NOT SAY: that the state after a call
     comes after the state of that call. AT THE STATES OF RECORD, BY
     THE KEEPING OF THE CALLS OF THE LIST, it does. The head of the
     file of proofs says where the proof uses those facts.
   THE TWO PREMISES OF THE MODEL'S SIDE, [in_scope_in_terms] and
   [typing_env_fits], are as in the first statement: taken and not
   shown.

   WHAT IS ASSUMED, EACH BY ITS NAME. NOTHING OF IT IS PROVED OF THE
   COMPILER; the line of evidence of each is at its field, or in the
   file named.
   1. NINE CLAIMS OF DECLARED CALLS, in three groups.
      [reification_ok], 6 claims, below: [reify_ok],
      [simple_of_variable_ok], [simple_equal_self_ok],
      [alias_type_ok], [create_simple_ok], [term_of_created_ok].
      [name_kind_claims] (SimplifyNameKindStatesSpec.v, a file that
      this unit shares with others), 2 claims: [variable_name_ok],
      [kind_of_type_ok]. [equation_claims]
      (SimplifyEquationClaimsPortSpec.v, shared too), 1 claim:
      [equation_ok]. Each is asked from the states with [ok] that
      hold the arguments of its call. Six of the nine are fields of
      the first groups in this form, a name read through the view.
      [reify_ok] stands where four fields on [T.reify] stood, and
      [equation_ok]
      where three on [T.Typing_env.add_equation] stood: EACH OF THESE
      TWO SAYS OF ONE READING, WHICH IT CLAIMS THERE IS, what the
      first fields say of every reading; it is enough for the proof,
      and it is not those fields in one.
      A NAME. [variable_name_ok] says that the name answered reads,
      through the view, at the state after the call. The level of
      the find ([found_type_reads]) and [equation_ok] take a name
      that reads through the view at the state of their call. THE
      TEXT MAKES EACH OF THESE TWO CALLS AT
      THE STATE WHERE THE NAME WAS MADE (before [find], the
      projection of the typing environment runs as the return of a
      value, at one state): no law that a name read at a state is
      read the same later is taken.
      THE EQUALITY OF TWO SIMPLES. The first group's field on
      [Simple.equal] (the answer is true exactly where the two
      simples read as one simple of the model) IS NOT TAKEN, IN ANY
      FORM. Asked of every two simples held, under a reading that
      reads a poison as the model's poison of its kind, it is false
      at a state that holds two poisons of one kind made with
      different strings: the description of a poison has its string
      (identifiers/int_ids.ml 225 to 226), so they are two
      identifiers; [Simple.equal] compares identifiers (the same
      file, 784 to 787); and the model's poison has no string
      (FlambdaModel.v), so the two read as one constant. In its
      place the group has ONE CLAIM THAT READS NOTHING,
      [simple_equal_self_ok]: of a simple and itself, [Simple.equal]
      answers true. WHAT THE PROOF USES OF THE EQUALITY IS PROVED
      ([equal_false_not_the_variable], below): where the answer is
      false and the second simple reads as a variable, the first
      does not read as that variable. IT RESTS ON TWO CLAUSES OF THE
      LAWS OF THE STATES, [vars_by_table] and [names_one_law]
      (SimplifyStateLawsSpec.v), WHICH ARE ASSUMED AND NOT DECIDED:
      the implication is as good as those two clauses, and no
      better.
   2. FOUR CLAIMS OF TEXT, in two groups. [value_text_claims]
      (SimplifyValueTextsStatesSpec.v, a file that this unit shares
      with others), 2 claims of a value: [reify_text_da_denv] and
      [reify_text_de_typing_env], the two of the group [texts]
      (SimplifyExprContractsSpec.v) that the proof uses.
      [reify_text_claims], 2 claims, below, each of a declared call
      and its text: [reify_text_add_equation_on_variable] and
      [reify_text_with_denv], two of the group [reification]
      (SimplifyReifyContractsSpec.v). Each of the four is in its
      landed form. THE TWO GROUPS ARE TAKEN IN THE PLACE OF THOSE TWO
      GROUPS WHOLE, which give them ([texts_give_value_text_claims],
      of the shared file; [reification_gives_text_claims]).
      They are CLAIMS OF EVERY FUEL AND EVERY STATE, taken at the
      reading of expressions of each state. What was compared is in
      the line of evidence of each.
   3. THE LAWS OF THE STATES, [state_laws]
      (SimplifyStateLawsSpec.v): the group is a premise whole; the
      proof uses its fields [follows] (what is read at a state is
      read the same later, of a value held), [consts] (a constant
      is read through the table of constants), and, for the
      equality, [vars_by_table] (a simple held reads as a variable
      exactly where the table of names reads it so) and
      [names_one_law] (two identifiers that the table of names reads
      as one variable at one state are one). IN THE FORM OF THIS
      BASE two clauses of the group have a guard that they had not:
      [variable_type_held] is asked at a state with [ok], and
      [numbers_fixed] of a number or a set of numbers held, between a
      state and a state that comes after it. BOTH GUARDS ARE OF
      STATES: neither clause was, or is, a claim of a run or of a
      fuel. The proof of this statement uses neither.
   4. THE TEXT OF A VALUE HELD IS HELD, [reify_text_held], below: two
      of the nine fields of the group [text_held_laws]
      (SimplifyExprStateLawsSpec.v), of the text of an accumulator and
      of the text of an environment, for the typing environment of
      the accumulator given. THE GROUP IS TAKEN IN THE PLACE OF THAT
      GROUP WHOLE; that group gives it ([text_held_laws_give]).
   5. A VARIABLE HELD READS THE SAME LATER: [reading_follows] of [Vs]
      (the form of SimplifyExprStateLawsSpec.v), a premise of the
      statement. The text takes the variable of the bound variable
      once and uses it at three later states. IT IS A LAW ABOUT A
      READING, of the kind of the laws of that file. Other statements
      that read a variable at two states need it; its place is among
      the laws of that file, and it is stated here because this
      statement is the first that needs it. Meant: a variable is an
      identifier
      of the table of variables, which only gains and keeps each
      description. COUNTED, outside this tree: the two counts that the
      head of SimplifyStateLawsSpec.v names are of the tables (a
      description is kept to the end of Simplify; a table only gains).
      NO RUN COUNTS THE LAW ITSELF: no reading of a variable was made
      at two states.
   NO CLAIM SAYS THAT A CALL KEEPS THE STATES: the declared calls of
   the walk are shown in the list of record. No law of what is held
   is assumed for this statement alone; [state_laws] is a premise
   whole, and laws of what is held are among its fields; the two of
   [reify_text_held] are laws of what is held.

   WHAT SPEAKS OF RUNS WITH EVERY FUEL AND FROM EVERY STATE.
   - THE FOUR CLAIMS OF TEXT ARE THE ONLY FIELDS THAT SAY SO DIRECTLY
     AND WITH NO GUARD: each says that the run of a declared call
     and the run of its text end alike, with every fuel and from
     every state of the monad, a state of record or not, at the text
     read at any state.
   - THEY ARE NOT THE ONLY PLACES WHERE SUCH CALLS OCCUR. The clause
     [accumulator_follows] of [state_laws] compares two readings
     [accumulator_reads], and that reading is, by its definition, of
     two declared calls ([DA.denv], [DE.typing_env]) with every fuel
     and from every state, whatever the state of the clause is. THE
     CONCLUSION of the statement has one such reading too, of the
     accumulator returned. These are readings by calls inside a
     guarded clause and inside the conclusion; they are not claims
     that two runs end alike. The first part of the start condition
     has no such reading any more.
   THE GUARDS OF THE OTHER PREMISES. The nine claims of declared
   calls, the two of [reify_text_held] and the clauses of
   [state_laws] of one state are asked at a state with [ok]. The
   start condition is of the state of the call; its nests are asked
   from the states with [ok] that come after their anchors, with
   every fuel. The clauses of [state_laws] of two states and
   [reading_follows] of [Vs] are asked between a state and a state
   that comes after it ([stays]), of a value held; BUT THE TWO
   CLAUSES OF THE VIEWS ([consts_follow], [names_follow]) ARE OF
   EVERY ENTRY OF THE VIEW between two such states, of a value held
   or not, and have no guard [ok] of their own. [in_scope_in_terms]
   and [typing_env_fits] are of the model's values only.

   THE FORMS OVER A MACHINE. Each of these premises has beside it ITS
   INSTANCE OF A LISTED FORM OVER A MACHINE, at the machine of the
   text ([port_machine]), the codes of the declared types and the
   readings of each state; and the two are proved to be one:
   - [port_reification_ok], of [greification_ok]
     (SimplifyReifyBindsMachineSpec.v);
   - [port_name_kind_claims], of [gname_kind_claims]
     (SimplifyNameKindMachineSpec.v; the proof is of that shared
     file);
   - [port_equation_claims], of [gequation_claims]
     (SimplifyEquationClaimsSpec.v);
   - [port_value_text_claims], of [gvalue_text_claims]
     (SimplifyValueTextsMachineSpec.v; the proof is of that shared
     file); [port_reify_text_claims], of [greify_text_claims];
   - [port_reify_text_held], of [greify_text_held];
   - [port_bound_variable_var_reads] and [port_reify_binds_calls],
     and with them the start condition, [port_reify_binds_start], of
     [greify_binds_start]; [port_reify_does_not_lift_calls], of the
     companion;
   - [port_state_laws], of [gstate_laws]
     (SimplifyStateLawsMachineSpec.v; that the two are one is
     [state_laws_iff] of SimplifyStateLawsMachineProofs.v);
   - [reading_follows] of [Vs] is [creading_follows] of that file at
     the code of a variable, by the definitions.
   THE WHOLE PREMISE OF THE THEOREM IS ONE CONJUNCTION OVER A MACHINE
   ([greify_binds_premise], SimplifyReifyBindsMachineSpec.v): the
   laws, the claims of text, the three groups, the two conditions on
   the model's values, and, of the state of the call, that it has
   [ok], holds the inputs and has the start condition.
   [try_to_reify_binds_machine_statement] is the statement with that
   conjunction at the machine of the text
   ([port_reify_binds_premise]) as its one premise, and
   [reify_machine_statement_iff] says that the two statements are
   one. NO PREMISE OF THAT STATEMENT IS IN A FORM OVER [M]. The forms
   over a machine are LISTED FORMS. Theorems of the five files of
   proofs of this unit (SimplifyReifyBindsStatesProofs.v,
   SimplifyNameKindStatesProofs.v, SimplifyValueTextsStatesProofs.v,
   SimplifyEquationClaimsProofs.v, SimplifyEquationClaimsPortProofs.v)
   and of its example (SimplifyReifyBindsJointExample.v) take them:
   those that say that an instance at the machine of the text is its
   premise (of the list above, and [reify_machine_statement_iff]),
   and those of the example, where the forms hold together at one toy
   machine. NO THEOREM OF THOSE SIX FILES SHOWS THAT THE PREMISES HOLD
   TOGETHER AT THE MACHINE OF THE TEXT.

   THE COUNT OF THE NAMED FIELDS OF THE GROUPS THAT THE STATEMENT
   TAKES: 31. Nine claims of declared calls (6, 2 and 1); four
   claims of text (2 and 2); eighteen laws (the fifteen clauses of
   [state_laws], the two of [reify_text_held], [reading_follows] of
   [Vs]). The statement before this one had ten claims of declared
   calls: the tenth, of the find, is now among the conditions of
   the caller, where it is no less owed. IT IS A COUNT OF THE FIELDS
   OF THIS STATEMENT, NOT OF EVERY OBLIGATION: the conditions of the
   caller are beside it.

   NOT DECIDED, EACH FOR THE COMPILER: of [reification_ok],
   [reify_ok], [simple_of_variable_ok] and [alias_type_ok]; the two
   of [name_kind_claims]; [equation_ok] of [equation_claims]; the
   four claims of text ([reify_text_da_denv] and
   [reify_text_de_typing_env] of [value_text_claims];
   [reify_text_add_equation_on_variable] and [reify_text_with_denv]
   of [reify_text_claims]);
   the fifteen clauses of the laws of the states ([simple_follows],
   [type_follows], [env_follows], [variable_follows],
   [variable_type_held], [numbers_fixed], [accumulator_follows],
   [const_reads_by_table], [consts_follow], [names_follow],
   [vars_by_table], [contents_by_elements],
   [pair_contents_by_elements], [names_one_law], [alias_by_simple]);
   the two of [reify_text_held] ([reify_da_text_held],
   [reify_de_text_held]); and [reading_follows] of [Vs].
   TRUE BY THE SOURCE READ, each of the implementation that was
   inspected and where the call returns: [simple_equal_self_ok];
   [create_simple_ok], under the correspondence of the declared
   constructor and the compiler's; [term_of_created_ok], under the
   correspondence of the declared projection
   [Simplified_named.named] and the field of the record that the
   compiler returns (without that correspondence it is not
   decided). The lines read are at each field. This is not a proof
   in Rocq of a declared function, and each of the three stays a
   claim that the statement assumes.
   NOT DEFINED, PARAMETERS OF THE STATEMENT: the view of the names
   ([tnm], [nmr]), the view of the constants ([tc], [cr]), the view
   of the names seen from the simples ([tn], [nr]), and the readings.
   THE PREMISES ARE FOR THE CALLER TO GIVE, and nothing here gives
   them: the start condition (the typing environment of the text of
   the accumulator reads at the start; the reading of the bound
   variable after it; the nest, with the reading of the type found
   at its level of the find and "the equation keeps" at its last
   level); [in_scope_in_terms] and [typing_env_fits]; that the
   start is a state of record which holds the inputs. NOT DECIDED
   FOR ANY CALL OF THE COMPILER.

   THE COMPANION ([try_to_reify_keeps_states], proved in the same file as
   the theorem): from a state of record that holds the accumulator,
   the term, the bound variable and the kind, AFTER WHICH THE TEXT
   DOES NOT LIFT, if the text returns, the state after is of the
   record, holds what the state of the call held, comes after it and
   holds the pair returned. IT TAKES NO GROUP OF CLAIMS AND NO READING:
   each call of its walk is in the list of record. ITS PREMISE ON THE
   CALLS ([reify_does_not_lift_calls], a nest in the form of a call
   after another): the text does not lift. The arm that lifts calls two
   functions of the text, [create_static_const] and [lift], that the
   walk of this file does not pass. The nest of the theorem gives it
   from the same state ([reify_calls_do_not_lift]), and so does a
   flag that is false ([no_flag_does_not_lift]). THE TERM IS AMONG
   THE INPUTS THAT THE START HOLDS: three ways of the text return the
   term given; the theorem does not ask that.
   ITS LIMITS. IT IS OF A RETURN ONLY: that the state after has [ok],
   holds what was held, comes after the start and holds the pair is
   said where the text returns; it does not say that the text
   returns, and nothing of a run that raises. WHERE THE FLAG IS TRUE
   AND [T.reify] RETURNS [Lift], THE LAST LEVEL OF ITS NEST FAILS AT
   AN ELIGIBLE CALL OF [Name_mode.is_normal] THAT FOLLOWS AND
   RETURNS TRUE (a call from a state with [ok] that comes after the
   state where [T.reify] ended and that holds the name mode): the
   companion, like the theorem, says nothing of such a call of the
   text. The nest is of returns only: a call of
   [Name_mode.is_normal] that does not return defeats no level.

   REACH: NOT CLASSIFIED in the count of the section "Claims that do
   not hold of the compiler" of README.md. That section says: "A
   statement of these files that was added after that reading is not
   classified here."

   REACH IS NOT SHOWN. The theorem is of a call from a state of
   record that holds the accumulator, the bound variable and the
   kind. That Simplify calls the function from such a state is not
   proved: the theorems of its callers, up to Simplify.run, have to
   give it. The starts are named and not defined; A STATEMENT FROM
   STARTS THAT ARE EMPTY SAYS NOTHING, and so does one whose premise
   no state has. Against the second there is the Example (the whole
   premise holds at one state of a toy machine); against the first
   there is no theorem in this folder. THE WALK OF ONE CALLER (the
   arm of a primitive of [simplify_named]) IS IN
   SimplifyNamedReachSpec.v: it gives the two premises of the states
   at the call that the arm makes FROM THE SAME TWO PREMISES AT THE
   START OF THE ARM, which are not proved; the callers above the arm
   are not walked. Neither the Example nor that walk defines the
   starts.

   WHERE THE PREMISE ON THE CALLS FAILS. At a call of the text where
   [T.reify] returns [Lift], the flag is true and an eligible call
   of [Name_mode.is_normal] that follows returns true, the theorem
   says nothing. A count outside
   this tree, at the calls of [try_to_reify] in Simplify on the 1021
   .fl test units: checker version 21, with a work limit of 33000 per
   unit, reports that [T.reify] answered Lift and a constant was
   lifted at 925 of 6295 calls at the default flags and at 926 of
   6597 at -O3, and reports no other answer Lift. The recorded
   version 20 run reports the same values. To cover those calls the
   model must say what a lifted constant is.

   THE PREMISES AT EVERY CALL. A count outside this tree, of 28
   November 2026, of selected checks of the first statement
   ([try_to_reify_binds], SimplifyReifyBindsSpec.v), at a probe after
   [T.reify] answered: one observed state per call. Checker version
   26, with a cap of 1000000 checked calls and 3600 seconds of the
   checker per unit and no bound of work, reports no configured cap
   or checker stop reached. At the default flags and at -O3 its
   check of the call premise (row B5) reports Holds at 2482 and 2651
   calls, Part at 2839 and 2967, Fails at 925 and 926, and Undecided
   at 49 and 53. Part is reported for another-simple answers, for
   which two parts have no test; Fails for a Lift answer in normal
   mode with lifting allowed; Undecided where an environment of the
   nest does not convert. Row B1 reports environment-conversion
   failure at 203 and 214 calls. These are checker outcomes, not
   proofs of the premises or of the absence of a formal reading.
   Unit-by-unit selected row counts agree with a second observation:
   in 1009 units this is checker version 25 with a work limit of
   33000 per unit, which checked every call there; in the other 12
   it is a second run of version 26. NOT COUNTED: the premises of
   this statement at its two-state readings, or anything before
   [T.reify] is called.

   ASSUMED, NOT PROVED: the laws of the states; what the table of the
   state after gives the answer of [T.reify]; that an answer which
   the table does not read was held before the call. THE EXAMPLE
   (SimplifyReifyBindsJointExample.v) shows that the whole premise
   of the machine statement can hold together at a toy machine that
   has a maker in the nest. THE THEOREM IS PROVED OF THE TEXT'S
   MACHINE AND IS NOT APPLIED TO THE TOY; the Example says nothing of
   the compiler.

   A VARIABLE OF ANOTHER UNIT. A count outside this tree, of 28
   November 2026, reported by checker version 26 on the 79
   implementations of the standard library, compiled by the
   compiler's own driver at the default flags and at -O3; two runs
   of each set of flags report the same counts. The probe is inside
   [try_to_reify], after [T.reify] answered. The checker reports
   that the type found for the bound variable names a variable of
   another unit at 190 and 263 calls: one such variable at each,
   which the compiler's typing environment knows at the name mode
   [in_types]. At each of those calls the type found converts to a
   type of the model. The typing environment of the accumulator
   converts at 92 and 103 of them and does not at 98 and 160 (the
   checker reports a type that the model has not). A second count,
   by checker version 28 (version 26 with notes), two runs of each
   set of flags: at each of the 98 and 160 the reading stops at a
   name of the environment whose type the converter of the tests
   refuses as a type of arrays, and no variable of another unit that
   the type found names is among the names refused. At the 92 and
   103 the checker reports that the environment read knows the
   variable, that the model's [find] gives the variable a type, and
   that its tests for [typing_env_fits] of the environment read
   pass. NOT COUNTED: anything before [T.reify] is called; a
   variable that only an equation of the environment names; whether
   the type found is the type that the model's [find] gives the
   bound variable at those calls; the other premises of this
   statement on those units (their counts are of units that import
   nothing). The checker's converter reads a variable without the
   table of the readings. NOTHING OF IT DECIDES [equation_ok] FOR AN
   EQUATION ON A VARIABLE OF ANOTHER UNIT.

   TWO CASES OF INPUT THAT THE UNIT DOES NOT SETTLE. THE UNIT FIXES
   NO READER: the readings and the views are parameters of the
   statement.
   (1) A NAME WITH A COERCION. The compiler's [T.reify] can answer
       the canonical simple of an alias, which may be a name with a
       coercion that is not the identity (read: types/reify.ml 251
       to 261; types/env/aliases.ml 848 to 853 and 886 to 887;
       identifiers/int_ids.ml 814 to 825). A simple of the model has
       no coercion (FlambdaModel.v); THAT ALONE MAKES NO READER
       REJECT AN INPUT. AT A CALL WHERE THE GUARDS OF [reify_ok] ON
       ITS INPUT FAIL UNDER THE READER (the environment or the type
       given has no reading there, or the model's input is not well
       formed) THE CLAIM SAYS NOTHING. A reader may be specified so
       that they fail wherever a simple with such a coercion occurs
       in the input; HOW MANY REAL CALLS THAT EXCLUDES IS NOT
       ESTABLISHED. WHERE THE GUARDS HOLD THE CLAIM IS OPEN. Of such
       a call, from a state with [ok] that holds the inputs, that
       returns [Simple v], this part of the claim fails ONLY IF BOTH
       WAYS OF [reified_reads] ARE EXCLUDED: [v] was not held at the
       state of the call with a reading there, AND the table of
       constants of the state after gives it no description that
       reads as a constant. That [v] has no reading as a simple at
       the state after is not, alone, that failure. (What the claim
       asks besides of the simple of the model stays owed: it may
       occur in terms, is of the kind, has the only value.)
       COUNTED, outside this tree (a checker of the answers
       of [T.reify], version 1; two recorded runs report the same
       counts; no bound of work): the answer is a name with a
       coercion that is not the identity at 5 of 6295 calls and at 5
       of 6597 on the 1021 .fl test units at the default flags and
       at -O3, and at 113 of 50609 and 127 of 55071 on the 79 units
       of the standard library; each such coercion is a change of
       depth. AT NONE OF THOSE CALLS was the entry of the name in
       the table of simples made between the probe at the end of
       [simplify_primitive] and the probe after [T.reify]: each was
       made earlier in the same run of Simplify. THE LIMITS OF THAT
       COUNT: "made by the call" means between those two probes; an
       entry of the table is not, by itself, a value held, so
       WHETHER SUCH AN ANSWER IS HELD AT THE STATE OF THE CALL IS NOT
       DECIDED; the units counted are not every program.
   (2) THE FIND OF A NAME OF ANOTHER UNIT. ONE BRANCH of the
       compiler's [T.Typing_env.find] answers a type with no check
       of the kind asked, and without making it bottom where the
       environment given is bottom. It is taken where the name is
       NOT IN THE ENVIRONMENT'S OWN MAP, its unit is NOT THE CURRENT
       ONE, the resolver of the environment answers a map for that
       unit, and THAT MAP HAS THE NAME: the type of that entry is
       answered as it is (read: types/env/typing_env.ml 411 to 414,
       431, 446 to 447, 465 to 468). A name of another unit that the
       environment's own map has goes by the branch that checks (469
       to 472). What the map of the resolver is (that it is what the
       other unit exported) was not read. The model's [find] has no
       other unit; for a name of its map it answers nothing where
       the kind asked is not the kind of the type, and the bottom
       type of that kind where the environment is bottom
       (FlambdaTypingEnv.v 582 to 606); how the two compare at such
       a call depends on the reader. The reading of the type found
       is asked of the caller, for the one variable of the start
       ([found_type_reads]). AT A CALL WHERE ITS CONDITIONS FAIL
       UNDER THE READER it says nothing, AND HOW MANY REAL CALLS
       THAT EXCLUDES IS NOT ESTABLISHED; WHERE THEY HOLD IT IS OPEN.
       NEITHER "THE NAME IS OF THE CURRENT UNIT" NOR "THE NAME IS IN
       THE ENVIRONMENT'S OWN MAP" IS A CONDITION OF THE LEVEL, and
       neither is needed for it. Each would be one sufficient way
       for a caller to keep the call off that branch; the caller
       owes the compatibility of the readers in either case.

   EXCEPTIONS. The text catches none. The conclusion is of a return.
   A call of the list keeps the states where it raises too, and
   nothing is concluded of a run that raises. An exception that is
   caught is not exercised here.

   THE INTEGERS. A constant of the model holds an integer of any
   size. Nothing here relates it to an integer of the machine: the
   reading [cr] of a description is a parameter, and what it gives is
   assumed in [reify_ok]. That obligation stays.

   NOT COVERED: a constant that is lifted. NOT EXERCISED: a creator
   of a name; that the view of a table answers for every identifier
   held. NOT SAID: that the text returns; that the declared
   [try_to_reify] runs as this text; which of the two cases holds of
   a term.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify and of its declarations. It writes
   out two lines of that text, in [reify_with_tests]
   (lifting/Reification.v 258 to 261; the OCaml original:
   simplify/lifting/reification.ml 165 to 172), and no other. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Int_ids Name Name_mode
  Option Or_invalid Simple Simplified_named Symbol_projection Target_system
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export FlambdaModelTagsSpec
  SimplifyReifyBindsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyCodesDecl SimplifyStatesSpec SimplifyReachedSpec
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyNameReadingsSpec SimplifyStateLawsSpec
  SimplifyExprStateLawsSpec SimplifyStateLawsMachineSpec
  SimplifyMachineReadingsSpec SimplifyValueTextsMachineSpec
  SimplifyValueTextsStatesSpec SimplifyNameKindMachineSpec
  SimplifyNameKindStatesSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyReifyBindsMachineSpec.
From SimplifyPortAgainstModel Require SimplifyExprRewriteReadingsSpec.
Import ListNotations.

(* The description that the table of constants gives an identifier. *)
Abbreviation const_descr := SimplifyPort.decl.Int_ids.Const.Descr.t.

(* ======================================================================== *)
(* 1. The call of [T.reify], and the reading of what it answers             *)
(* ======================================================================== *)

(* THE CALL OF [T.reify] THAT THE TEXT OF [try_to_reify] MAKES, of the
   environment [denv] that its two functions hold, the typing
   environment and the type: the first function asks whether a
   variable is defined at toplevel in [denv], the second whether [denv]
   has a symbol projection for it. The list of record has it as one
   call on these three ([text_calls_lifting]). *)
Definition reify_with_tests (denv : DE.t) (te : T.Typing_env.t) (ty : T.t)
    : M T.reification_result :=
  T.reify te
    (fun var => DE.is_defined_at_toplevel denv var)
    (fun var =>
       bind (DE.find_symbol_projection denv var)
         (fun found => SimplifyPort.decl.Option.is_some found))
    te ty.

(* The simple [v] that a call answered, from the state [s] to the state
   [s'], reads as [s_m]: it was held at [s] and reads there as [s_m];
   or the table of constants of [s'] gives it a description that reads
   as a constant, and [s_m] is that constant. *)
Definition reified_reads (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) (s s' : ocaml_state)
    (v : Simple.t) (s_m : simple) : Prop :=
  (held St s v /\ simple_reads (Rs s) v s_m)
  \/ exists (d : const_descr) (c : const),
       SimplifyStatesSpec.lookup tc s' v = Some d /\ cr d c /\ s_m = Const c.

(* THE FOUR CASES OF AN ANSWER OF [T.reify], as the form over a machine
   takes it apart: each constructor of the declared type is one
   case. *)
Definition answer_case (answer : T.reification_result)
    : answer_shape Simple.t :=
  match answer with
  | T.Cannot_reify => shape_cannot
  | T.Lift _ => shape_lift
  | T.Simple s => shape_simple s
  | T.Invalid_ => shape_invalid
  end.

(* ======================================================================== *)
(* 2. The bound variable                                                    *)
(* ======================================================================== *)

(* From a state that follows [s0] and holds a bound variable, the
   variable that its first projection answers reads as [x_m] at the
   state after. [Vs] is the reading of a variable at a state. *)
Definition bound_variable_var_reads (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (x : SimplifyPort.decl.Bound_var.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (SimplifyPort.decl.Bound_var.var x)
    (fun _ v s' => Vs s' v = x_m).

(* The instance of the form over a machine, at the declared call. *)
Definition port_bound_variable_var_reads (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (x : SimplifyPort.decl.Bound_var.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  gbound_variable_var_reads opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    SimplifyPort.decl.Bound_var.var Vs x x_m s0.

(* ======================================================================== *)
(* 3. The premises on what the calls return: the two nests                  *)
(* ======================================================================== *)

(* The last level of the two nests, THE EQUATION KEEPS, is
   [equation_keeps_calls] of SimplifyEquationClaimsPortSpec.v: the
   one home of that premise, for every unit that takes it. *)

(* The alias equation keeps: the kind of the type, the alias type of
   the simple, the name of the variable, the equation; each call from
   the states that follow the state after the call before. [te0] is
   the typing environment of the accumulator. *)
Definition alias_equation_keeps_calls (St : states)
    (Rs : ocaml_state -> readings) (te0 : T.Typing_env.t)
    (v : SimplifyPort.decl.Variable_.t) (ty : T.t) (s : Simple.t)
    (s0 : ocaml_state) : Prop :=
  later_ok St s0 ty (T.kind ty)
    (fun _ k s1 =>
       later_ok St s1 (k, s) (T.alias_type_of k s)
         (fun _ alias s2 =>
            later_ok St s2 v (SimplifyPort.decl.Name.var v)
              (fun _ nm s3 => equation_keeps_calls St Rs te0 nm alias s3))).

(* What the answer of [T.reify] asks, from the states that follow
   [s0], the state after the reification. *)
Definition answer_binds_calls (St : states) (Rs : ocaml_state -> readings)
    (te0 : T.Typing_env.t) (mode : SimplifyPort.decl.Name_mode.t)
    (v : SimplifyPort.decl.Variable_.t) (ty : T.t) (allow_lifting : bool)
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
           (fun _ same s2 =>
              same = false ->
              alias_equation_keeps_calls St Rs te0 v ty s s2))
  | T.Invalid_ => True
  end.

(* THE READING OF THE TYPE FOUND: WHAT THE NEST ASKS OF THE ONE CALL OF
   [T.Typing_env.find] THAT THE TEXT MAKES, of the typing environment
   [te] and the name [nm] given, from the state [s] of the call to the
   state [s'] after. Where [te] reads at [s] as [tenv1], and [nm]
   reads there, through the view of the names, as the name of the
   model's variable [x_m], and [tenv1] knows that name: THERE IS A
   TYPE that the model's [find] gives the name in [tenv1] at the kind
   read, and the type answered reads as it at [s'].
   IT IS A CONDITION THAT THE CALLER GIVES WITH THE NEST, of one place
   of the nest, one environment of the model and one variable; the
   level asks it of every eligible state after its anchor and of
   every fuel. It is not a claim of every call of the find: the
   statement before this one took such a claim ([find_ok], of every
   environment, name and kind). NOTHING HERE PROVES IT OF THE
   COMPILER'S FUNCTION.
   READ, of the compiler (types/env/typing_env.ml 408 to 478): for a
   name that the environment's own map has, the kind asked is checked
   against the kind of the type (a fatal error where they differ),
   and the type of the map is answered, or its bottom where the
   environment is bottom (411, 469 to 472). For a name that the map
   lacks, of another unit, where the resolver of the environment
   answers a map for that unit and that map has the name, the type
   of that entry is answered as it is, with no check of the kind and
   not made bottom (412 to 414, 431, 446 to 447, 465 to 468); what
   that map is was not read. READ, of the model (FlambdaTypingEnv.v
   582 to
   606): its [find] has no other unit; for a name of its map it
   answers nothing where the kind asked is not the kind of the type,
   and the bottom type of the kind where the environment is bottom.
   NOT DECIDED FOR THE COMPILER: nothing read gives that the type
   answered reads, at the state after, as the model's type. Neither
   that the name of the call is of the current unit, nor that it is
   in the environment's own map, is a condition here; each would be
   a sufficient way to keep the call off the second branch, and
   neither is a necessary one. *)
Definition found_type_reads (Rs : ocaml_state -> readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind)
    (te : T.Typing_env.t) (nm : SimplifyPort.decl.Name.t) (kind : K.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) (ty : T.t)
    (s' : ocaml_state) : Prop :=
  env_reads (Rs s) te tenv1 ->
  reads_at tnm nmr s nm (Name_var x_m) ->
  Typing_env.mem None tenv1 (Name_var x_m) = true ->
  exists t : flambda_type,
    Typing_env.find tenv1 (Name_var x_m) (Some (kind_of kind)) = Some t
    /\ type_reads (Rs s') ty t.

(* THE NEST OF THE THEOREM: the declared calls of the text, in the
   order of the text. The first is asked from the states that follow
   [s0], the state of the call of the text; each other from the states
   that follow the state after the call before. THE TEXT OF THE
   ACCUMULATOR IS READ AT THE STATE OF THE FIRST CALL of the nest
   ([Xs sa]). THE LEVEL OF THE FIND has, beside the next level, the
   reading of the type found ([found_type_reads], of the state [sc]
   of that call), for the model's environment [tenv1] and variable
   [x_m] of the start. The last call of the first part is the call of
   [T.reify] that the text makes ([reify_with_tests]). *)
Definition reify_binds_calls (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state) : Prop :=
  later_ok St s0 x (SimplifyPort.decl.Bound_var.name_mode x)
    (fun sa mode s1 =>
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
                   (fun sc ty s6 =>
                    found_type_reads Rs tnm nmr kind_of te nm kind tenv1 x_m
                      sc ty s6
                    /\ later_ok St s6 denv (DE.typing_env denv)
                         (fun _ te' s7 =>
                          later_ok St s7 (denv, te', ty)
                            (reify_with_tests denv te' ty)
                            (fun _ answer s8 =>
                               answer_binds_calls St Rs
                                 (accumulator_typing_env (Xs sa) dacc) mode
                                 v ty allow_lifting answer s8)))))))).

(* THE NEST OF THE COMPANION: the same calls down to the call of
   [T.reify]; where the answer is [Lift], [Name_mode.is_normal] of the
   name mode and the flag are not both true. It reads nothing as the
   model's. *)
Definition reify_does_not_lift_calls (St : states) (dacc : DA.t)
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
                            match answer with
                            | T.Lift _ =>
                              later_ok St s8 mode
                                (SimplifyPort.decl.Name_mode.is_normal mode)
                                (fun _ normal _ =>
                                   normal && allow_lifting = false)
                            | _ => True
                            end)))))))).

(* THE INSTANCES OF THE FORMS OVER A MACHINE, at the declared calls,
   the codes of the declared types and the readings of each state. The
   typing environment of an accumulator is read through the texts of
   the claims of text ([accumulator_typing_env], which is by
   definition the typing environment of the text of the environment
   of the text of the accumulator). *)
Definition port_reify_binds_calls (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind)
    (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s0 : ocaml_state) : Prop :=
  greify_binds_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of SimplifyPort.decl.Name_mode.t)
    (fun s => port_readings (Rs s)) ND tnm nmr kind_of
    (fun s d => accumulator_typing_env (Xs s) d) answer_case
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation dacc x kind allow_lifting tenv1 x_m s0.

Definition port_reify_does_not_lift_calls (St : states) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (s0 : ocaml_state) : Prop :=
  greify_does_not_lift_calls opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of SimplifyPort.decl.Name_mode.t) answer_case
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal dacc x kind allow_lifting s0.

(* The instances are the forms over [M]. *)
Definition port_bound_variable_reads_iff_statement : Prop :=
  forall (St : states)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (x : SimplifyPort.decl.Bound_var.t) (x_m : variable) (s0 : ocaml_state),
    port_bound_variable_var_reads St Vs x x_m s0
    <-> bound_variable_var_reads St Vs x x_m s0.

Definition port_reify_binds_calls_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    port_reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind
      allow_lifting tenv1 x_m s0
    <-> reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
          tenv1 x_m s0.

Definition port_does_not_lift_calls_iff_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (allow_lifting : bool) (s0 : ocaml_state),
    port_reify_does_not_lift_calls St dacc x kind allow_lifting s0
    <-> reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* THE START CONDITION OF THE THEOREM, of the state [s] of the call of
   the text: the typing environment that the text of the accumulator
   has at [s] reads there as [tenv1] (a reading of a value at one
   state: no call is asked); after [s] the variable of the bound
   variable reads as [x_m]; and THE NEST, asked from the states that
   follow [s]. *)
Definition reify_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv1
  /\ bound_variable_var_reads St Vs x x_m s
  /\ reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
       tenv1 x_m s.

(* THE INSTANCE OF THE START CONDITION OVER A MACHINE
   ([greify_binds_start]), at the declared calls. *)
Definition port_reify_binds_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state) : Prop :=
  greify_binds_start opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result)
    (dcode_of SimplifyPort.decl.Name_mode.t)
    (fun st => port_readings (Rs st)) ND tnm nmr kind_of
    (fun st d => accumulator_typing_env (Xs st) d) answer_case
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Vs dacc x kind allow_lifting tenv1 x_m s.

Definition port_reify_binds_start_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s : ocaml_state),
    port_reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc x kind
      allow_lifting tenv1 x_m s
    <-> reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc x kind
          allow_lifting tenv1 x_m s.

(* THE TYPING ENVIRONMENT OF AN ACCUMULATOR THAT THE START AND THE NEST
   TAKE IS THE COMPOSITION OF THE READINGS OF THE CLAIMS OF TEXT: the
   typing
   environment of the text of the environment of the text of the
   accumulator. *)
Definition accumulator_typing_env_is_statement : Prop :=
  forall (X : expr_readings) (dacc : DA.t),
    accumulator_typing_env X dacc
    = SimplifyPort.env.Downwards_env.typing_env
        (de_text X (SimplifyPort.env.Downwards_acc.denv (da_text X dacc))).

(* ======================================================================== *)
(* 4. The groups                                                            *)
(* ======================================================================== *)

(* THE CLAIMS ARE ASSUMED, NOT PROVED. THE FINDING OF A TYPE IS NOT
   AMONG THEM: what the theorem asks of it is a level of the nest
   ([found_type_reads]). The name of a variable and the kind of a
   type are claimed in a shared file ([name_kind_claims],
   SimplifyNameKindStatesSpec.v), and the adding of an equation in
   another ([equation_claims], SimplifyEquationClaimsPortSpec.v). *)
Record reification_ok (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) : Prop := {
  (* ONE CLAIM ON THE CALL OF [T.reify] THAT THE TEXT MAKES, where the
     group [reification] has four on [T.reify]; not the four in one.
     On an environment and a type that read at the state before, the
     type well formed: for an answer [Simple] THERE IS a simple of the
     model that the answer reads as THROUGH THE TABLE OF THE STATE
     AFTER WHERE IT IS A CONSTANT MADE OR FOUND ([reified_reads]), that
     may occur in terms, is of the kind of the type, and has the only
     value of the type; and where the answer is Invalid the type has
     no value. *)
  (* ASSUMED. No proof of this claim for the compiler is supplied
     here. The function has no Rocq body in this unit; its post-state
     interpretation and held-before alternative remain assumed.
     COMPARED, outside this tree, at the calls of [try_to_reify] in
     Simplify on the 1021 .fl test units, at the default flags and at
     -O3, at a probe after the call. Checker version 21, with a work
     limit of 33000 per unit, runs the model's reification on the
     environment and the type read, and reports: where the compiler
     answers Simple, the model answers the same simple at 2605 and
     2801 calls (at 53 and 57 the environment does not convert);
     where it answers Lift, the model answers Lift at 868 and 869
     (what is lifted is not compared; 57 and 57 do not convert);
     where it answers that it cannot, so does the model at 2145 and
     2239 (93 and 100 do not convert). No difference was reported in
     the comparisons performed. The checker reports that the
     environment read knows the simple answered, at the normal mode,
     at each of the 2605 and 2801. No answer Invalid was reported
     among the calls measured. The recorded version 20 run reports
     the same values. NOT COUNTED: whether the simple answered was in
     the tables before the call (the probe is after it). *)
  reify_ok :
    forall (denv : DE.t) (te : T.Typing_env.t) (ty : T.t)
      (tenv : Typing_env.t) (t : flambda_type),
      if_returns_ok St (denv, te, ty) (reify_with_tests denv te ty)
        (fun s answer s' =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty t ->
           well_formed_input tenv t ->
           (forall v : Simple.t,
              answer = T.Simple v ->
              exists s_m : simple,
                reified_reads St Rs tc cr s s' v s_m
                /\ Typing_env.mem_simple (Some Name_mode.normal) tenv s_m
                   = true
                /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t)
                /\ only_value_of tenv t s_m)
           /\ (answer = T.Invalid_ -> no_value_of tenv t));
  (* [Simple.var] of a variable reads, at the state after, as the
     model's [Var] of what the variable reads as at the state of the
     call. *)
  (* ASSUMED. The evidence of [simple_of_variable] of the group
     [reification]. *)
  simple_of_variable_ok :
    forall v : SimplifyPort.decl.Variable_.t,
      if_returns_ok St v (SimplifyPort.decl.Simple.var v)
        (fun s sv s' => simple_reads (Rs s') sv (Var (Vs s v)));
  (* [Simple.equal] of a simple and itself answers true. IT READS
     NOTHING AS THE MODEL'S, and says nothing of two simples that
     differ. *)
  (* ASSUMED. Read: identifiers/int_ids.ml 720 to 721 (a simple is an
     identifier) and 784 to 787 (the equality of the simples is that
     of the identifiers); the same file, 29, and
     algorithms/table_by_int_id.ml 17 to 20 (an identifier is an
     integer of [Numbers.Int]); utils/numbers.ml 17 to 30 and
     utils/identifiable.ml 266 to 268 (its equality is that of two
     integers). FALSE IF the equality of an integer and itself is
     false. *)
  simple_equal_self_ok :
    forall s : Simple.t,
      if_returns_ok St s (SimplifyPort.decl.Simple.equal s s)
        (fun _ e _ => e = true);
  (* [T.alias_type_of], at a kind, of a simple that reads at the state
     of the call: the type answered reads, at the state after, as the
     model's alias type of what the simple reads as, at the kind
     read. *)
  (* ASSUMED. The evidence of [alias_type_reads] of the group
     [reification]. *)
  alias_type_ok :
    forall (k : K.t) (s : Simple.t) (s_m : simple),
      if_returns_ok St (k, s) (T.alias_type_of k s)
        (fun st ty s' =>
           simple_reads (Rs st) s s_m ->
           type_reads (Rs s') ty (alias_type_of (kind_of k) s_m));
  (* [Named.create_simple] answers the term of the simple. *)
  (* ASSUMED. The evidence of [simple_created] of the group
     [reification]. Read: terms/flambda.ml 1398 (it answers [Simple]
     of the simple given). *)
  create_simple_ok :
    forall s : Simple.t,
      if_returns_ok St s (Named.create_simple s)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Simple s);
  (* [Simplified_named.create] of a term that is a simple or a
     primitive answers a record whose term is that one. *)
  (* ASSUMED. The evidence of [term_of_created] of the group
     [reification]. Read: simplify/simplified_named.ml 38 to 61 (of
     a simple, the simple; of a primitive, the primitive with its
     debugging information). *)
  term_of_created_ok :
    forall (machine_width : SimplifyPort.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns_ok St (machine_width, term)
        (SimplifyPort.decl.Simplified_named.create machine_width term)
        (fun _ sn _ =>
           is_the_term term (SimplifyPort.decl.Simplified_named.named sn))
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE, at the declared calls. *)
Definition port_reification_ok (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop) : Prop :=
  greification_ok opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t)
    (fun s => port_readings (Rs s)) Vs kind_of tc cr T.Simple T.Invalid_
    SimplifyPort.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (SimplifyPort.decl.Simplified_named.named sn))
    reify_with_tests SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal T.alias_type_of Named.create_simple
    SimplifyPort.decl.Simplified_named.create.

Definition port_reification_ok_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop),
    port_reification_ok St Rs Vs kind_of tc cr
    <-> reification_ok St Rs Vs kind_of tc cr.

(* WHAT TIES THE CASES OF AN ANSWER TO THE CONSTRUCTORS THAT THE GROUP
   NAMES: the case of a simple is [T.Simple] of it, and the case
   "invalid" is [T.Invalid_]. *)
Definition answer_case_ties_statement : Prop :=
  (forall (a : T.reification_result) (v : Simple.t),
     answer_case a = shape_simple v <-> a = T.Simple v)
  /\ (forall a : T.reification_result,
        answer_case a = shape_invalid <-> a = T.Invalid_)
  /\ (forall a : T.reification_result,
        answer_case a = shape_cannot <-> a = T.Cannot_reify)
  /\ (forall a : T.reification_result,
        answer_case a = shape_lift <-> exists l, a = T.Lift l).

(* TWO CLAIMS OF TEXT THAT THE PROOFS OF THIS UNIT USE, at a reading
   of expressions, each of a declared call and its text: two of the
   group [reification] (SimplifyReifyContractsSpec.v), each in its
   landed form. THIS GROUP IS TAKEN IN THE PLACE OF THAT GROUP WHOLE.
   The two claims of text of a value that the proofs use beside these
   are [value_text_claims] of SimplifyValueTextsStatesSpec.v, a file
   that this unit shares with others. *)
Record reify_text_claims (X : expr_readings) : Prop := {
  (* ASSUMED. The evidence of [text_de_add_equation_on_variable] of
     the group [reification]: the text is env/Downwards_env.v 957 to
     964; what was compared is said there. *)
  reify_text_add_equation_on_variable :
    forall (denv : SimplifyPort.decl.Downwards_env.t)
      (v : SimplifyPort.decl.Variable_.t)
      (ty : SimplifyPort.decl.Flambda2_types.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_env.add_equation_on_variable denv v ty)
        (de_text X)
        (SimplifyPort.env.Downwards_env.add_equation_on_variable
           (de_text X denv) v ty);
  (* ASSUMED. The evidence of [text_da_with_denv] of the group
     [reification]: the text is env/Downwards_acc.v 240 to 241. *)
  reify_text_with_denv :
    forall (dacc : DA.t) (denv : SimplifyPort.decl.Downwards_env.t),
      runs_as_text (SimplifyPort.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.with_denv (da_text X dacc) denv)
}.

(* THE INSTANCE OF THE TWO CLAIMS OVER A MACHINE, at the declared
   calls and the texts, with the readings of expressions of each
   state. *)
Definition port_reify_text_claims (Xs : ocaml_state -> expr_readings)
    : Prop :=
  greify_text_claims port_machine (fun s => da_text (Xs s))
    (fun s => de_text (Xs s))
    SimplifyPort.decl.Downwards_env.add_equation_on_variable
    SimplifyPort.env.Downwards_env.add_equation_on_variable
    SimplifyPort.decl.Downwards_acc.with_denv
    SimplifyPort.env.Downwards_acc.with_denv.

Definition port_reify_text_claims_iff_statement : Prop :=
  forall Xs : ocaml_state -> expr_readings,
    port_reify_text_claims Xs
    <-> forall s : ocaml_state, reify_text_claims (Xs s).

(* The group [reification] gives the two claims. *)
Definition reification_gives_text_claims_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    SimplifyReifyContractsSpec.reification R X name_of var_of kind_of ->
    reify_text_claims X.

(* THE TEXT OF A VALUE HELD IS HELD, of the two texts that the proofs
   of this unit read: two of the nine fields of the group
   [text_held_laws] (SimplifyExprStateLawsSpec.v), each in its form
   there. THIS GROUP IS TAKEN IN THE PLACE OF THAT GROUP
   WHOLE; that group gives it ([text_held_laws_give_statement]). *)
Record reify_text_held (St : states) (Xs : ocaml_state -> expr_readings)
    : Prop := {
  (* ASSUMED. What is said of [da_text_held] at the group
     [text_held_laws]. *)
  reify_da_text_held : reading_held St (fun s => da_text (Xs s));
  (* ASSUMED. What is said of [de_text_held] at that group. *)
  reify_de_text_held : reading_held St (fun s => de_text (Xs s))
}.

(* THE INSTANCE OF THE TWO FORMS OVER A MACHINE, at the codes of the
   declared types and of the records of the text. *)
Definition port_reify_text_held (St : states)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  greify_text_held opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of DE.t) (dcode_of SimplifyPort.env.Downwards_env.t)
    (fun s => da_text (Xs s)) (fun s => de_text (Xs s)).

Definition port_reify_text_held_iff_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings),
    port_reify_text_held St Xs <-> reify_text_held St Xs.

(* That group gives the two. *)
Definition text_held_laws_give_statement : Prop :=
  forall (St : states) (Xs : ocaml_state -> expr_readings)
    (Ws : ocaml_state -> SimplifyExprRewriteReadingsSpec.rewrite_readings),
    text_held_laws St Xs Ws -> reify_text_held St Xs.

(* ======================================================================== *)
(* 5. The equality against the simple of a variable                         *)
(* ======================================================================== *)

(* WHAT THE PROOF USES OF [Simple.equal], OF ANY RECORD OF STATES:
   under the laws of the states and the claim that [Simple.equal] of
   a simple and itself answers true, from a state with [ok] that
   holds two simples, where the first reads there as [s_m] and the
   second as the variable [x_m]: if [Simple.equal] answers false,
   [s_m] is not that variable.
   IT RESTS ON TWO CLAUSES OF THE LAWS OF THE STATES: [vars_by_table]
   (each of the two readings as a variable is a reading through the
   table of names) and [names_one_law] (so the two identifiers are
   one). Both are assumed and not decided: the implication is as
   good as those two clauses, and no better. It says nothing of two
   simples that read as one constant. *)
Definition equal_false_not_the_variable_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (alias_of : K.t -> Simple.t -> M T.t),
    state_laws St Rs tc cr tn nr alias_of ->
    (forall s : Simple.t,
       if_returns_ok St s (SimplifyPort.decl.Simple.equal s s)
         (fun _ e _ => e = true)) ->
    forall (s sv : Simple.t) (s_m : simple) (x_m : variable),
      if_returns_ok St (s, sv) (SimplifyPort.decl.Simple.equal s sv)
        (fun st e _ =>
           simple_reads (Rs st) s s_m ->
           simple_reads (Rs st) sv (Var x_m) ->
           e = false -> s_m <> Var x_m).

(* ======================================================================== *)
(* 6. The statement                                                         *)
(* ======================================================================== *)

(* [try_to_reify_binds] OVER THE STATES OF RECORD: from every state
   reached from the starts of Simplify that has THE START CONDITION
   ([reify_binds_start]: the typing environment of the text of the
   accumulator given reads there as [tenv1]; after it the bound
   variable reads as [x_m]; and the nest [reify_binds_calls], asked
   from the states that follow it), and
   that holds the accumulator, the bound variable and the kind, if
   the text returns, the pair returned has [reified_binds]
   (SimplifyReifyBindsSpec.v) with the readings of the state after. *)
Definition try_to_reify_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop),
    state_laws (record_states starts) Rs tc cr tn nr T.alias_type_of ->
    reify_text_held (record_states starts) Xs ->
    reading_follows (record_states starts) Vs ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, reify_text_claims (Xs s)) ->
    reification_ok (record_states starts) Rs Vs kind_of tc cr ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    equation_claims (record_states starts) Rs tnm nmr ->
    forall (dacc : DA.t) (dbg : SimplifyPort.decl.Debuginfo.t)
      (term : SimplifyPort.decl.Simplified_named.t)
      (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t)
      (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable),
      in_scope_in_terms tenv1 x_m ->
      typing_env_fits tenv1 ->
      if_returns_okp (record_states starts)
        (fun s =>
           reify_binds_start (record_states starts) Rs Xs tnm nmr Vs kind_of
             dacc x kind_c allow_lifting tenv1 x_m s)
        (dacc, x, kind_c)
        (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
           allow_lifting)
        (fun _ out s' =>
           reified_binds (Rs s') (Xs s') x_m tenv1 term dacc out).

(* THE WHOLE PREMISE OF THE THEOREM AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([greify_binds_premise], SimplifyReifyBindsMachineSpec.v) at the
   codes of the declared types and of the two records of the text,
   the readings of each state, the declared calls and the two
   functions of the text. *)
Definition port_reify_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t) (kind : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s : ocaml_state) : Prop :=
  greify_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t)
    (dcode_of SimplifyPort.decl.Name_mode.t) (dcode_of Num.t)
    (dcode_of Num.Set_.t) (dcode_of Num.Pair.Set_.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) const_descr N ND
    (fun st => port_readings (Rs st)) (fun st => port_num_readings (Rs st))
    tc cr tn nr tnm nmr Vs kind_of (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) answer_case T.Simple
    T.Invalid_ SimplifyPort.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (SimplifyPort.decl.Simplified_named.named sn))
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Named.create_simple
    SimplifyPort.decl.Simplified_named.create Num.Set_.elements
    Num.Pair.Set_.elements
    SimplifyPort.decl.Downwards_env.add_equation_on_variable
    SimplifyPort.env.Downwards_env.add_equation_on_variable
    SimplifyPort.decl.Downwards_acc.with_denv
    SimplifyPort.env.Downwards_acc.with_denv dacc x kind allow_lifting tenv1
    x_m s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. *)
Definition try_to_reify_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (dacc : DA.t) (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (n : nat) (s : ocaml_state),
    port_reify_binds_premise (record_states starts) Rs Xs tnm nmr Vs kind_of
      tc cr tn nr dacc x kind_c allow_lifting tenv1 x_m s ->
    wp
      (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun out s' => reified_binds (Rs s') (Xs s') x_m tenv1 term dacc out)
      any_exn n s.

(* The two statements are one. *)
Definition reify_machine_statement_iff_statement : Prop :=
  try_to_reify_binds_machine_statement
  <-> try_to_reify_binds_states_statement.

(* ======================================================================== *)
(* 7. The companion: the text keeps the states                              *)
(* ======================================================================== *)

(* Where the flag is false the text does not lift, whatever the calls
   answer. *)
Definition no_flag_does_not_lift_statement : Prop :=
  forall (St : states) (dacc : DA.t) (x : SimplifyPort.decl.Bound_var.t)
    (kind : K.t) (s0 : ocaml_state),
    reify_does_not_lift_calls St dacc x kind false s0.

(* The nest of the theorem gives the nest of the companion, from the
   same state. *)
Definition reify_calls_do_not_lift_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (ND : Type)
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop) (kind_of : K.t -> flambda_kind) (dacc : DA.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind : K.t) (allow_lifting : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s0 : ocaml_state),
    reify_binds_calls St Rs Xs tnm nmr kind_of dacc x kind allow_lifting
      tenv1 x_m s0 ->
    reify_does_not_lift_calls St dacc x kind allow_lifting s0.

(* THE COMPANION: [try_to_reify] KEEPS THE STATES. From a state of
   record that holds the accumulator, the term, the bound variable and
   the kind, AFTER WHICH THE TEXT DOES NOT LIFT (the nest, a premise on
   what the calls answer), if the text returns: the state after is of
   the record, holds what the state of the call held, comes after it,
   and holds the pair returned. No group of claims, no reading. *)
Definition try_to_reify_keeps_states_statement : Prop :=
  forall (starts : run_start -> Prop) (dacc : DA.t)
    (dbg : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (x : SimplifyPort.decl.Bound_var.t) (kind_c : K.t) (allow_lifting : bool),
    if_returns_okp (record_states starts)
      (fun s =>
         reify_does_not_lift_calls (record_states starts) dacc x kind_c
           allow_lifting s)
      (dacc, term, x, kind_c)
      (SimplifyPort.lifting.Reification.try_to_reify dacc dbg term x kind_c
         allow_lifting)
      (fun s out s' =>
         ok (record_states starts) s'
         /\ grows (record_states starts) s s'
         /\ stays (record_states starts) s s'
         /\ held (record_states starts) s' out).
