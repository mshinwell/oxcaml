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

(* CR mshinwell: two toy functions, [j_use_env_text] and [j_define_text],
   are made of the toy's calls in the order in which the compiler's text
   makes its calls. The arguments, types and answers of the toy are its own
   (PROVENANCE.md has the row). And [j_eq_step] follows the control and the
   calls of the loop of the equations (join_points.ml, lines 280 to 299);
   [j_add_eqs] is a RESTRICTED toy adaptation (of the empty and the
   singleton list), not the whole recursion; [j_map_site] follows
   [arg_types] and then the equations (join_points.ml, lines 306 to 308).
   That text is Join_points.v of the Rocq text, which follows
   middle_end/flambda2/simplify/join_points.ml (Git blob
   dc788b485510b01a33423d68b383ec7f2e63c6f4), a file under the compiler's
   licence. The words of its head that this file follows no file of the
   compiler, or writes out no function of it, are of the file as a whole,
   and not of these parts. This file has the MIT header of an original
   file: are more credits owed? *)


(* THE JOINT EXAMPLE OF THE ENVIRONMENT OF A HANDLER FOR ONE INLINABLE
   USE, WITH THE ENVIRONMENT OF A USE (THE CALLER), THE DEFINITION OF
   THE PARAMETERS AND THE EQUATIONS ON THE PARAMETERS OF A
   CONTINUATION, ON THE KIT OF CODES: ONE TOY FOR THE UNITS. A CLOSED
   EXAMPLE OF THE TRANSFER OF PREMISES ON A TOY, AND NOT A RESULT ABOUT
   THE COMPILER. Its machine, states, readings, views and calls are
   its own. IT IS THE EXAMPLE OF THE CALLER WITH THE DEFINITION
   (SimplifyJoinUseEnvDefineJointExample.v of the unit
   use-env-codes-4, which is not a file of this unit), EXTENDED: its
   text is taken, and changed where said. That Example was the
   Example of the caller (SimplifyJoinUseEnvJointExample.v of the
   unit use-env-codes-3) extended; what was added then is said under
   "WHAT IS NEW HERE": the sections 18 to 24. WHAT IS ADDED NOW, for
   the unit of one inlinable use, is said first: a kind in a use,
   ten calls and their cases of the invariant in the sections 1, 2
   and 4, and the sections 25 to 30.

   THE UNIT OF ONE INLINABLE USE AT THE TOY (the sections 25 to 30).
   WHAT IS SHOWN.
   - THE WHOLE PREMISE OF THE STATEMENT OF ONE INLINABLE USE
     ([ghandler_one_use_premise],
     SimplifyJoinHandlerOneUseMachineSpec.v: the definition whose
     instance at the machine of Simplify's Rocq text is the one
     premise on the compiler's side of the two theorems of the case;
     THE SEPARATE HYPOTHESIS OF THE MODEL ALONE, good gives use_good,
     IS NO PART OF IT: below) HOLDS AT THE TOY
     ([joint_handler_premise]), AT THE STATE AFTER THE MAKER OF A
     VARIABLE RAN ([jsv]), a state of the set that holds the inputs.
     Its parts: the two definitions of what the environment of a use
     takes (shown before: [joint_use_whole_premise]); THE EIGHT
     CLAIMS, every field ([joint_one_use_claims]); the law that the
     environment of the text of a use held follows the states
     ([joint_u_env_follows]); what the state holds; THE THREE
     CONDITIONS ON THE CALLER ([joint_one_use_conditions]).
   - WHERE IT FAILS, AT THAT STATE AND AT INPUTS HELD
     ([joint_handler_premise_false_of_not_inlinable]): of the use
     that differs from the use of the start by its kind alone, which
     is held there, the whole premise is false, whatever the other
     inputs: the getter of its kind returns and does not answer the
     inlinable kind. It is a failure at inputs held, not a fact of
     before and after a maker.
   - THE CALLS OF THE CASE RUN IN THE ORDER OF THE TEXT AND RETURN
     ([joint_handler_calls_asked]), each from a state of the set that
     holds its input: the kind of the use; THE TOY'S ENVIRONMENT OF A
     USE ([j_use_env_text], made of calls of the list), which ends at
     a later state ([s1]); the typing environment of what it
     answered; the extra parameters, the definitions of them, their
     list and the fold over no parameter; the typing environment set
     again; the lifted constants; the four setters. At the end the
     typing environment of the text of the environment reads as THE
     MODEL'S ENVIRONMENT IN WHICH THE VARIABLE IS DEFINED.
   - (b), THE NATIVE FORM, FOR THE ONE READING THAT IS NEW: the
     environment of what the environment of a use answers
     ([use3_env] of the premise; at the toy what is answered is the
     environment). In [joint_handler_calls_asked]: the environment
     answered CARRIES THE VARIABLE MADE BEFORE THE START AND THE NAME
     MADE INSIDE THE RUN, is held at the state after ([s1]), and (ii)
     is not held at the state of the start. The other readings that
     the premise names were shown before, each at its own state (the
     record of the text and the environment of the text of a use at
     [jsw], the types of the text of a use at [s1], the readings of
     the parameters at [jsv]).
   - THE GENERIC LEMMA THAT CARRIES A PREMISE TO A LATER STATE IS APPLIED
     AT THE TOY ([joint_use_premise_later], by
     [guse_env_premise_later],
     SimplifyJoinHandlerOneUsePremiseLemmas.v): what the environment
     of a use takes, shown at [jsv], holds at the later state [jsw].
     IT IS NOT A THEOREM OF THE CASE: nothing of [one_use_made] or of
     [use_made] comes from it.
   - THE MAKER OF A VARIABLE IS A CREATOR ([joint_new_var_creator]), as
     said under "THE MAKERS".
   WHAT IS NOT SHOWN, AND THE LIMITS.
   - THE CONCLUSION OF NEITHER STATEMENT OF THE CASE IS SHOWN AT THE TOY:
     that the typing environment answered reads as an environment of
     the model that has [one_use_made]
     (SimplifyJoinHandlerOneUseSpec.v), or [use_made]
     (SimplifyJoinUseEnvSpec.v), is not proved of the toy. THE TWO
     THEOREMS ([handler_one_use],
     SimplifyJoinHandlerOneUseStatesProofs.v; [handler_one_use_made],
     SimplifyJoinHandlerOneUseMadeStatesProofs.v, of the same
     premises) ARE OF THE TEXT'S MACHINE, WHOSE TEXT THEY WALK, AND ARE
     NOT APPLIED HERE. What the toy shows of the unit is that its
     whole premise can hold, with the laws and the claims of the
     units below, on one machine, at a state after a maker ran; and
     where it fails.
   - WHAT IS OUTSIDE THE WHOLE PREMISE, AND SO NOT AT THE TOY: the
     separate hypothesis of the model alone (the property [good] of
     the conclusion gives [use_good]). It is of no machine. That the
     calls keep the states is of the list of record at the text's
     machine; at the toy every call is of the toy's list
     ([joint_calls_keep]).
   - THE FOUR SETTERS AND THE ADDITION OF THE LIFTED CONSTANTS ANSWER THE
     ENVIRONMENT GIVEN, AT THE STATE OF THE CALL: an environment of the
     toy has none of the four fields, and the toy has no constant.
     So the third to the sixth claim, and the third condition, hold
     by that; NOTHING IS EXERCISED of a setter or of an addition that
     changes an environment or a state.
   - THE DEFINITIONS OF PARAMETERS AND THE FOLD OVER NO PARAMETER RETURN
     ONLY OF NO PARAMETER AND OF NO EXTRA ARGUMENT. (The compiler's
     fold raises where the two lists differ in length; the toy's
     does not return.)
   - THE EXTRA PARAMETERS AND ARGUMENTS ARE PARAMETERS ALONE; the lifted
     constants, an inlining state, a tracker and an extra argument
     are of the type of one value; THE KIND OF A USE IS A BOOLEAN.
   - NO GETTER OF THE EXTRA ARGUMENTS, NO LOOKUP OF THE USE IN THEM AND
     NO GETTER OF THE FORK IS AT THE TOY: the premise over a machine
     names none (at the text's machine each is a call of the list of
     record, and nothing is supposed of what it answers).
   - THE THREE CONDITIONS HOLD FROM EVERY STATE, so nothing is shown of
     their anchor; THE NEW LAW HOLDS BECAUSE THE READING IS OF NO STATE.
   - The toy's environment of a use answers the environment only.
   WHAT IS NEW IN THE TOY FOR IT. A USE HAS A KIND (a boolean: true is
   the inlinable one), and the constructor of a use takes it; the
   uses of the Example of before are inlinable. TEN CALLS MORE
   (thirty-eight), each answering at the state of the call: the
   kind of a use; the setting of a typing environment in an
   environment; the four setters; the definitions of parameters in
   a typing environment; the fold of the extra arguments over no
   parameter; the addition of the lifted constants; the extra
   parameters of what was given. NO TYPE IS NEW.

   THE MAKERS OF THE TOY, AND WHAT EACH STANDS FOR IN THE COMPILER (the
   lines are of the compiler's files at the landed commit of the
   model's stage 146, 5081ad25a3).
   - THE MAKER OF A VARIABLE ([j_new_var]) STANDS FOR [Variable.create]
     (identifiers/int_ids.ml 508 to 511, by
     [create_in_compilation_unit], 492 to 506), WHICH MAKES AN ENTRY OF
     THE TABLE OF THE VARIABLES IN THE COMPILER ([Table.add], 506). It
     is on the path of no unit: it runs from the first state, BEFORE
     THE START of each unit, and the whole premise of each unit is
     shown at a state after it. It takes no argument: nothing of the
     name, the kind or the compilation unit of a variable is at the
     toy. IT IS A CREATOR, FROM EVERY STATE OF THE SET
     ([joint_new_var_creator]): the call keeps the states, and where
     it returns the variable answered is new at the state of the
     call, has its entry at the state after, and every entry of
     before is kept. THE KIT'S FORM OF A CREATOR ([gcreates_fresh],
     SimplifyCodesSpec.v) NAMES ONE DESCRIPTION, THE SAME FROM EVERY
     STATE, for what the call answers. In the view that the premises
     read ([jtv]) the description of a variable is its number: A
     VARIABLE KEEPS ITS DESCRIPTION AT THE STATES AFTER, AND THE NUMBER
     OF THE VARIABLE NEWLY ANSWERED VARIES WITH THE STATE OF THE CALL.
     So THE FORM WITH ONE FIXED DESCRIPTION WAS NOT ESTABLISHED
     UNIFORMLY FOR [jtv] (it is not said false, ill typed or
     impossible to state). The form as it is written is proved of
     the view that says only that a variable was made ([jtv_made]),
     and the same content is proved of the view of the premises
     with the description of the variable answered.
   - THE MAKER OF A NAME ([j_name], the name of a parameter, on the
     path of the equations) STANDS FOR [Bound_parameter.name]
     (bound_identifiers/bound_parameter.ml 75), which is [Name.var]
     of the variable of the parameter, THE IDENTITY
     (identifiers/int_ids.ml 645). IN THE COMPILER THAT CALL MAKES NO
     ENTRY OF A TABLE: THE GROWTH OF THE TABLE OF THE NAMES IS THE
     TOY'S ALONE.
   - THE SETTING OF THE HISTORY ([j_with_replay]) stands for
     [DE.with_replay_history] (simplify/env/downwards_env.ml 773 to
     782). IT MAKES A VARIABLE AT THE TOY ONLY (a whim of the toy, so
     that the state at which the definition and the equations are
     called is not the state of the caller's call): the lines read
     write a field of a record and no table ([Replay_history.replay],
     which they call, was not read).
   THE THIRD LINE OF THE RULE OF THE JOINT EXAMPLE (its addendum 8:
   "the stand-in for a call that makes no entry in the compiler
   makes no entry in the toy, while a table grows by another call"):
   NOT SHOWN. TWO CALLS OF THE TOY STAND FOR CALLS WHOSE LINES READ
   MAKE NO ENTRY OF A TABLE IN THE COMPILER, AND EACH WRITES A TABLE
   OF THE TOY: [j_name] (for [Bound_parameter.name], that is
   [Name.var]) writes the table of the names; [j_with_replay] (for
   [DE.with_replay_history]) makes a variable, and so writes the
   table of the variables. The third call that writes a table is
   the maker of a variable, [j_new_var], which stands for a call
   that makes an entry in the compiler. No other call of the toy
   writes a table but by calling one of these.

   WHAT IT SHOWS OF THE UNITS BELOW, AS BEFORE. ON THE SAME TOY:
   - THE WHOLE PREMISE OF THE DEFINITION OF THE PARAMETERS
     ([gdefine_premise], SimplifyJoinDefineMachineSpec.v) HOLDS, AT
     THE STATE AT WHICH THE CALLER CALLS THE DEFINITION, of the
     environment that the caller gives it ([joint_define_premise]).
     Its eight parts are proved at the toy ([joint_define_groups]):
     THREE WERE AT THE TOY OF THE CALLER (the law of the readings,
     that the view of the variables follows the states, the claims
     of the parameters), FIVE ARE NEW (the law of the text, the
     reading of a variable, the first writer's claims of a
     definition, the variable of a parameter, the two claims of
     text);
   - THE PREMISE OF THE CALLER UP TO THE EQUATIONS, WITH WHAT THE
     DEFINITION TAKES IN THE PLACE OF THE OWED STATEMENT
     ([guse_env_premise_with_definition],
     SimplifyJoinUseEnvDefinePremiseSpec.v) HOLDS, at a state after
     a maker of a variable ran ([joint_use_premise_with_definition]);
   - THE SITE IS A CALL OF THE LIST ([j_map_site]: it stands for the
     call that is given the function, in the form that the
     statements over a machine give it, a call of four arguments;
     NO FUNCTION IS AN ARGUMENT OF THE TOY'S SITE, which runs the
     toy's equations itself), and the guarded form of the claim of
     text ([guse_map_runs_function]) holds of it
     ([joint_map_runs_function]). The packaged premise of the
     statement of the caller with the definition, at the machine of
     Simplify's Rocq text
     ([port_use_env_whole_premise_with_definition],
     SimplifyJoinUseEnvDefinePortSpec.v), is the conjunction of the
     instances of two definitions: BOTH DEFINITIONS HOLD AT THE TOY
     ([joint_use_whole_premise]);
   - THE CALLER'S PREMISE OF BEFORE, UP TO THE EQUATIONS
     ([guse_env_premise], SimplifyJoinUseEnvPremiseSpec.v), IS
     DERIVED from the premise with the definition and the owed
     statement at the toy ([joint_use_premise_from_definition], by
     the theorem of the composition of the caller with the
     definition, [guse_definition_gives_premise],
     SimplifyJoinUseEnvDefinePremiseLemmas.v);
   - THE WHOLE PREMISE OF THE SECOND STATEMENT OF THE EQUATIONS
     ([gequations_names_premise]) IS DERIVED FROM THAT, AT THE STATE
     AT WHICH THE SITE CALLS THE EQUATIONS, OF THE RUN OF THE SITE
     ([joint_site_callee_premise_derived], by the second theorem of
     the composition of the caller,
     [guse_site_gives_equations_premise],
     SimplifyJoinUseEnvPremiseLemmas.v); and, as in the Example of
     the caller, of the four runs ([joint_callee_premise_derived],
     by the first, [guse_gives_equations_premise]). NEITHER IS PROVED
     AGAIN BY HAND;
   - WHERE A PREMISE FAILS: the premise of the definition and the
     premise of the caller with the definition are FALSE at the
     first state, where the parameters are not held
     ([joint_define_premise_false_before],
     [joint_use_premise_with_definition_false_before]: facts of
     before and after the maker); the premise of the definition is
     FALSE of the environment that the definition answered, at a
     state that holds it and the parameters
     ([joint_define_premise_false_of_the_defined]); the premise of
     the equations is FALSE of the caller's own environment, before
     the definition
     ([joint_callee_premise_false_before_definition]).
   If no machine, states, readings and calls satisfied the laws, the
   claims and the premises on the calls together, this file would
   not compile.

   WHAT IT DOES NOT SHOW.
   - THE CALLER'S SEMANTIC RESULT IS NOT SHOWN AT THE TOY. What the
     statement of the caller concludes of the environment answered
     ([use_made], SimplifyJoinUseEnvSpec.v) is not proved of what
     the toy's site answers. THE STATEMENTS OF THE CALLER, OF THE
     DEFINITION AND OF THE EQUATIONS ARE PROVED OF THE TEXT'S MACHINE
     AND ARE NOT APPLIED HERE: the toy runs no text of Simplify, and
     the toy's equations and the toy's text of the definition return
     of one parameter at most.
   - THE CONCLUSION OF THE DEFINITION IS NOT DERIVED FROM ITS EIGHT
     PARTS AT THE TOY. The theorem that derives it
     ([define_params_gives], SimplifyJoinDefineStatesProofs.v) is of
     the machine of Simplify's Rocq text, whose text it walks. Over
     a machine the theorem of the composition with the definition
     TAKES THE OWED STATEMENT AS A PREMISE and does not use the eight
     parts. At the toy the owed statement ([joint_define_gives]) is
     proved as in the Example of the caller, BY A LEMMA OF THE MODEL
     ALONE. So what the toy shows of the definition is that its
     whole premise can hold, with the caller's, on one machine, at
     the state of its call; and where it fails.
   - THE PREMISE OF THE DEFINITION AT THE STATE OF ITS CALL IS PROVED
     OF THE TOY; it is not derived from the caller's premise by a
     theorem (no theorem of this unit says that).
   - THE CLAIMS OF TEXT OF THE DEFINITION ARE OF A TOY TEXT: the toy's
     definition is a call of the list with its own answer, and the
     toy's text of it is made of calls of the list. Each claim is of
     a run that returns, one way. Nothing is shown of the text of
     Simplify.
   The other limits are under "THE LIMITS THAT STAND", below.

   WHAT THE THEOREMS OF THE COMPOSITION OF THE CALLER ARE, AND ARE NOT.
   EACH IS ABOUT SUPPLIED RETURNS: it takes four runs that return,
   EACH WITH ITS OWN FUEL, and the states between them; it is not a
   completed execution of the caller. Here the runs are those of the
   toy's calls, given with the fuel 0 (no call of the toy reads its
   fuel; the site hands its fuel to the calls that it makes). (At
   Simplify's Rocq text the statement of the caller,
   [use_env_machine] of SimplifyJoinUseEnvPortProofs.v, takes the
   run of the text apart, and there ALL THE RUNS HAVE THE ONE FUEL OF
   THE RUN OF THE TEXT.) THE CONDITIONS THAT THE EQUATIONS ASK OF
   THEIR CALLS ARE NOT DISCHARGED BY THE CALLER: THEY ARE RELAYED, as
   the innermost level of the caller's nest. At the toy they are
   proved of the toy's calls, inside the proof of the caller's nest
   ([juse_asks_holds], by [jloop_asks_holds] and
   [jloop_adds_holds]): the toy supplies them, as the caller of the
   caller would have to.

   THE NAMED PREMISES THAT THE TOY SUPPLIES, EACH PROVED AT THE TOY.
   - THE EIGHT PARTS OF WHAT THE DEFINITION TAKES
     ([joint_define_groups]): [joint_type_env_follow],
     [joint_de_text_held], [joint_views_follow] (its first part),
     [joint_variables_by_view], [joint_definitions_claims],
     [joint_parameter_claims], [joint_param_variable_claims],
     [joint_define_text_claims].
   - THE OWED STATEMENT OF THE DEFINITION OF THE PARAMETERS
     ([joint_define_gives], the toy's instance of
     [gdefine_params_gives]), FOR THE CALLER'S PREMISE OF BEFORE AND
     FOR THE THEOREM OF THE COMPOSITION WITH THE DEFINITION. IT IS
     SUPPLIED BY A LEMMA OF THE MODEL ALONE ([create_x0_defined]: the
     model's variable is defined, from the empty environment of the
     model, in the model's environment of the toy; by the landed
     lemmas of one definition after the others,
     SimplifyJoinDefineProofs.v, and the first writer's lemmas of
     the definition of a variable). IT IS NOT THE STATEMENT ABOUT THE
     COMPILER'S FUNCTION [DE.define_parameters]: the toy's definition
     returns only of no parameter and of the one parameter of the
     variable 0 in an environment that defines no variable.
   - The guarded form of the claim of text, of the toy's site
     ([joint_map_runs_function]).
   - The keeping of the typing environment by the replay history
     ([joint_replay_keeps]).
   - The two claims of the parts of a use ([joint_parts_claims]).
   - The five laws of the readings of a text ([joint_text_laws]).
   - What the equations take and the caller hands on: the law of
     the readings, the two laws of the views and the four groups of
     claims ([joint_groups]); and the two nests of the equations,
     as said above.
   - Beside the premise: the laws of [stays] of the set and the
     keeping of the four calls ([joint_stays_laws],
     [joint_use_calls_keep]).

   THE TOY. It is the toy of the Example of the equations
   (SimplifyJoinEquationsJointExample.v, of the unit
   equations-codes-states-4), EXTENDED TWICE; its text is taken, and
   changed where said.
   AS IN THE EXAMPLE OF THE EQUATIONS. A STATE has two tables: the
   count of the variables made (the variable [i] has its entry where
   [i] is below the count) and the table of the names (the variable
   that each name made so far is of). A variable ([jvar]) and a name
   ([jnm]) are identifiers of them. A type ([jty]): the type of the
   argument, the unknown type, the type with no value, THE ALIAS OF A
   NAME. A parameter ([jbp]) has a variable and a kind with a
   subkind. The fourteen calls of that toy: the list of the
   parameters, the nine calls of the nests of the equations (THE NAME
   OF A PARAMETER IS THE MAKER OF A NAME; the width reads the state;
   the meet answers [Bottom] or its second type and the environment
   given), the alias of a name, THE MAKER OF A VARIABLE and the two
   constructors of the parameters. The views of the variables and of
   the names read the state; the readings of the parameters are of
   no state.
   AS IN THE EXAMPLE OF THE CALLER.
   - A TYPING ENVIRONMENT ([jte]) has, beside its equations, THE
     VARIABLES THAT IT DEFINES. The adding of an equation keeps
     them.
   - AN ENVIRONMENT ([jde]) has a typing environment and a flag (its
     replay history was set). A USE ([juse]) has an environment and
     the types of its arguments (and now a kind, as said above). A
     replay history: one value.
   - SEVEN CALLS (twenty-one with the fourteen). THE FOUR OF THE
     CALLER: the environment of a use and the types of its arguments
     (the parts of the use, at the state of the call); THE SETTING OF
     THE HISTORY, which answers the same typing environment AND MAKES
     A VARIABLE (a whim of the toy, so that the state at which the
     definition and the equations are called is not the state of the
     caller's call); THE DEFINITION OF THE PARAMETERS ([j_define]),
     which returns only of no parameter (the environment given) and
     of the one parameter of the variable 0 in an environment that
     defines no variable (that environment, defining the variable of
     the parameter), and of any other input does not return. And
     three that are not of the caller's text: the projection of the
     typing environment of an environment, and two constructors (an
     environment from a typing environment; a use from an
     environment and types, and now a kind).
   - THE READING OF AN ENVIRONMENT AS THE MODEL'S IS ONE OF TWO: a
     typing environment of the toy reads, where each name of its
     equations has its entry, as THE EMPTY ENVIRONMENT OF THE MODEL
     where it defines no variable, and as the model's environment
     in which the model's variable is defined ([tenv0]) where it
     defines one. The equations of a typing environment of the toy
     are in its value, and not in its reading as the model's.
   - THE THREE READINGS OF A TEXT ([jde_te], [ju_env], [ju_tys]) ARE
     OF NO STATE: each answers a part of a value of the toy.
   WHAT IS NEW HERE.
   - A BOUND VARIABLE ([jbv]) and A BOUND NAME ([jbn]) have a variable
     and a mode; A MODE IS A BOOLEAN (true: the normal one). A
     debugging identifier: one value. THE BOUND VARIABLE OF THE
     READINGS OF A STATE IS THE TOY'S (in the Example of the caller it
     was the type of one value).
   - SEVEN CALLS MORE (twenty-eight). THE SIX OF THE DEFINITION: the
     variable and the debugging identifier of a parameter; the
     making of a bound variable and its two projections; the bound
     name of a bound variable; THE DEFINITION OF A BOUND NAME IN A
     TYPING ENVIRONMENT ([j_add_definition]), which returns only of
     the bound name of the variable 0 at the normal mode in a typing
     environment that defines no variable. EACH OF THE SIX ANSWERS AT
     THE STATE OF THE CALL. And THE SITE ([j_map_site]), which stands
     for the call that is given the function: the types of the
     arguments of the use, then the toy's equations on the typing
     environment of the environment given. THE SITE CHANGES THE
     STATE: its equations make a name.
   - THE TOY'S EQUATIONS ([j_add_eqs]) AND THE TOY'S TEXT OF THE
     DEFINITION ([j_define_text], [j_fold], [j_fold_text], [j_step])
     ARE NOT CALLS OF THE LIST: they are made of calls of the list.
     The equations return of no parameter and no type, and of one
     parameter and one type, only; the fold of the text, of no
     parameter and of one parameter only.
   - THE RECORD OF THE TEXT OF AN ENVIRONMENT ([jde_text]) is the pair
     of its typing environment and its flag; its typing environment
     ([jdet_te]) is the first part. THE READING OF A VARIABLE AT A
     STATE ([jVs]) is the model's variable of its number. BOTH ARE OF
     NO STATE. The reading of the typing environment of an
     environment that the premise with the definition names (the
     first part of the record) is, at the toy, [jde_te].
   ITS STATES ([jstates]) are the set reached by the list from the
   first state, at which are seeded the typing environment that
   defines nothing, the type of the argument and one kind with a
   subkind. NO VARIABLE, PARAMETER, ENVIRONMENT, USE, BOUND VARIABLE OR
   BOUND NAME IS SEEDED.
   THE START OF THE CALLER AT THE TOY is the state after the first
   variable was made ([jsv]), with no history, the parameters that
   carry that variable, and the use whose environment defines
   nothing and whose one argument has the type of the argument. On
   the model's side: the empty environment, the model's variable,
   the kind of the naked immediates, and a constant as the
   argument. THE STATE AT WHICH THE DEFINITION IS CALLED, AND AT WHICH
   THE SITE IS CALLED, IS A LATER STATE ([jsw]: the setting of the
   history made a variable). THE STATE AFTER THE SITE IS A LATER ONE
   AGAIN ([s1]: the name of the parameter was made).

   WHAT IS PROVED, on that ONE machine, record of states, codes,
   views and readings: every statement below names the same
   [jstates], [jreadings], [jparams], [jtv], [jvr], [jtn], [jnr],
   the same readings of a text and the same calls.
   (a) THE MAKERS, AND THE CALLS IN THEIR ORDER
       ([joint_variable_made], [joint_calls_asked],
       [joint_define_calls_asked], [joint_site_runs]). The maker of a
       variable runs from the first state and answers an identifier
       that did not read before and reads after
       ([joint_variable_made]). From the state of the start, the
       calls of the caller's nest run in its order and return, each
       at a state of the set that holds its input: the four calls of
       the caller (the second ends at a later state), then the calls
       of the nest of the equations, of which THE NAME OF THE
       PARAMETER MAKES A NAME that reads as nothing before and as the
       name of the model's variable after ([joint_calls_asked]). THE
       CALLS OF THE TEXT OF THE DEFINITION run in the order of the
       text and return, at the state at which the caller calls the
       definition, each from a state of the set that holds its
       input; the text returns the record of the text of the
       environment that the call of the list returns
       ([joint_define_calls_asked]). THE SITE, a call of the list,
       returns from a state of the set that holds its inputs, at a
       later state ([joint_site_runs]).
   (b), THE NATIVE FORM, for every reading that the premises name
       whose answer is a value of the toy that can carry an
       identifier. EACH READER IS SAID AT ITS OWN STATE: they are not
       all read at one state after.
       - THE READINGS OF THE PARAMETERS ([r_param_id], [r_params]),
         AT THE STATE AFTER THE MAKER OF THE VARIABLE ([jsv]):
         [joint_variable_made] ([r_param_ks] is no carrier);
       - [jde_te] AND [ju_env], AT THE STATE AFTER THE DEFINITION
         ([jsw]), and [ju_tys], AT THE STATE AFTER THE MAKER OF THE
         NAME ([s1]): [joint_texts_native]. They are of no state, so
         (b) is said with what is held. Before the maker of the
         variable ran, the typing environment that defines the new
         variable, the environment that has it and the use of that
         environment ARE NOT HELD. At the state at which the
         definition returns, the environment that the definition
         answers is held and [jde_te] ANSWERS, OF IT, A TYPING
         ENVIRONMENT THAT DEFINES THE NEW VARIABLE; a constructor
         answers the use of that environment, and [ju_env] ANSWERS,
         OF THAT USE, THAT ENVIRONMENT. Before the maker of the name
         ran, the use whose type is the alias of the new name IS NOT
         HELD; after it a constructor answers that use, and [ju_tys]
         ANSWERS, OF IT, THE ALIAS OF THE NEW NAME;
       - THE RECORD OF THE TEXT ([jde_text]), AT THE STATE AFTER THE
         DEFINITION ([jsw]): [joint_definition_native]. Before the
         maker of the variable ran, the bound variable and the bound
         name of the new variable, and the record of the text of the
         environment that defines it, ARE NOT HELD. At the state at
         which the definition returns they are held, and [jde_text]
         ANSWERS, OF THE ENVIRONMENT THAT THE DEFINITION ANSWERED, A
         RECORD WHOSE TYPING ENVIRONMENT DEFINES THE NEW VARIABLE.
   THE MODEL-IMAGE FORM, for the readings whose answers are of the
       model ([joint_reading_of_the_new],
       [joint_definition_native]; IT IS NOT (b)). THE READING OF AN
       ENVIRONMENT CHANGES WITH THE DEFINITION: the typing
       environment of the environment of the use, and of that
       environment with its history set, reads as the empty
       environment of the model; that of the environment that the
       definition answered reads as the model's environment with
       the variable. The alias of the new name reads, after the
       maker of the name, as the model's alias of the model's
       variable, and as nothing before; the environment that the
       equation answers reads after and not before. The reading of
       a variable at a state answers, of the new variable, the
       model's variable.
   (ii) WHAT A MAKER MAKES IS NOT HELD BEFORE IT RAN: by the
       invariant of the set reached ([joint_invariant]), in
       [joint_variable_made], [joint_texts_native],
       [joint_definition_native] and [joint_new_not_held_before].
   (c) THE LAWS, THE CLAIMS AND THE PREMISES ON THE CALLS:
       - what the equations take: [joint_type_env_follow],
         [joint_views_follow], [joint_meet_claims],
         [joint_equation_claims], [joint_subkind_claims],
         [joint_parameter_claims] (every field), as in the Example
         of the equations, at this toy ([joint_equation_claims] is
         the claim of an equation with its part of the simples; it
         gives the claim that the equations take, which is without
         that part: [gequation_claims_give_sound] of
         SimplifyTermsCallsProofs.v);
       - what the caller adds: [joint_parts_claims],
         [joint_text_laws], [joint_replay_keeps],
         [joint_define_gives] (every field);
       - what the definition takes: the five new parts named above
         (every field), and [joint_define_groups];
       - [joint_define_premise]: THE WHOLE PREMISE OF THE DEFINITION,
         at the state of its call; and where it is false, as said
         above;
       - [joint_use_start]: THE START CONDITION OF THE CALLER, at the
         state after the variable was made, WITH ITS NEST, which has
         the two nests of the equations;
       - [joint_use_premise]: THE PREMISE OF THE CALLER OF BEFORE, UP
         TO THE EQUATIONS, proved by hand as in the Example of the
         caller; [joint_use_premise_with_definition]: THE PREMISE OF
         THE CALLER UP TO THE EQUATIONS WITH WHAT THE DEFINITION
         TAKES; [joint_use_premise_from_definition]: the first,
         derived from the second;
       - [joint_use_premise_false_before],
         [joint_use_premise_with_definition_false_before]: EACH IS
         FALSE AT THE FIRST STATE, of those parameters (the variable
         does not read there);
       - [joint_map_runs_function], [joint_use_whole_premise]: the
         guarded form of the claim of text at the toy's site, and
         the two conjuncts of the packaged premise together;
       - [joint_use_runs], [joint_site_runs]: the four runs of the
         caller from the state of the start, and the three runs and
         the run of the site; the second ends at a LATER state, from
         which the others run;
       - [joint_callee_premise_derived],
         [joint_callee_first_premise_derived],
         [joint_site_callee_premise_derived]: THE WHOLE PREMISE OF
         EACH STATEMENT OF THE EQUATIONS, AT THE STATE OF THEIR CALL,
         of the typing environment of the environment that the
         definition answered, DERIVED by the theorems of the
         composition; with the model's environment in which the
         parameter is defined;
       - [joint_callee_premise_false_before_definition]: THE CLOSED
         FAILURE. Of the typing environment of the environment of
         the use (what the caller has before the definition), the
         premise of the equations is false at every state, whatever
         the types and the model's side: that typing environment
         reads only as the empty environment of the model, which
         does not know the parameter.
       - [joint_stays_laws], [joint_calls_keep],
         [joint_use_calls_keep]: the laws of [stays] of the set, and
         every call of the list keeps the states.
   (i) [joint_held_laws]: the laws of what is held, on the same
       machine, by computation.
   A LEVEL OF THE FIRST NEST OF THE EQUATIONS, OFF ITS ANCHOR
   ([joint_width_level], [joint_unscoped_false]), as in the Example
   of the equations, at the states of this toy: the level "the width
   is the 64-bit one", anchored at the state after the name was
   made, holds; anchored at the state at which the equations are
   called, it is false, with any continuation. NEITHER WHOLE NEST IS
   NEGATED.

   THE LIMITS THAT STAND.
   - NOTHING OF THE STATEMENTS THEMSELVES, as said under "WHAT IT DOES
     NOT SHOW": they are of functions of Simplify's Rocq text, which
     the toy does not run.
   - THE OWED STATEMENT IS SUPPLIED OF A DEFINITION THAT RETURNS OF TWO
     SHAPES OF INPUT ONLY, and the definition of a bound name returns
     of one shape only. Nothing is shown of a definition of two
     parameters, or of a parameter in an environment that defines a
     variable already; the toy's fold of the text and the toy's
     equations do not return of two parameters.
   - THE SIX CALLS OF THE DEFINITION ANSWER AT THE STATE OF THE CALL.
     So, of the definition, nothing is exercised across a change of
     state inside its text; "from the states after" is asked, in the
     claims of a definition, of a reading of a variable that is of
     no state.
   - THE STEP OF THE TOY'S TEXT MAKES ONLY THE CALLS OF WHICH A GROUP
     HAS A CLAIM, in the order of the function of the text of the
     definition. The text of [define_variable0] of Simplify is not
     copied.
   - THE READINGS OF A TEXT, THE RECORD OF THE TEXT AND THE READING OF A
     VARIABLE ARE OF NO STATE. So the laws "follows the states" hold
     by that and are not exercised, and "read at the state of the
     call" and "read at the state after" are one reading at the toy
     (so are they in the two claims of text and in the guarded form
     of the claim of text). What IS exercised across the changes of
     state: the reading of the parameters through the view of the
     variables (which reads the state), the reading of the types,
     the reading as the model's of the typing environment of the
     environment of the use, and what is held.
   - TWO CALLS OF THE LIST CHANGE THE STATE BESIDE THE MAKERS: the
     setting of the history (the table of the variables only) and
     the site (by the maker of a name that its equations call). The
     definition and the two calls on a use answer at the state of
     their call.
   - NOTHING IS SHOWN OF AN ANCHOR OF THE CALLER'S OWN FOUR LEVELS: at
     the toy the caller's nest holds anchored at any state
     ([juse_asks_holds]).
   - THE FIRST NEST OF THE EQUATIONS IS PROVED OF AN ENVIRONMENT THAT
     DEFINES A VARIABLE ONLY ([jloop_asks_holds]): what a meet keeps
     is asked of every reading, and the alias of the model's
     variable does not fit the empty environment of the model. The
     second nest is proved of every environment.
   - THE LIMITS OF THE EXAMPLE OF THE EQUATIONS STAND: the reading of
     an environment as the model's does not see the equations, so
     "the meet keeps", "the equation keeps", "keeps the simples at
     the normal name mode" and "no new name" ask OF THE ENVIRONMENT
     only that a model's environment is kept by itself and has its
     own simples and its own names ("the meet keeps" asks ALSO that
     the type answered fits it and has the kind of the first type
     given); THE SECOND NEST ASKS OF A MEET WHAT IS KNOWN FALSE OF
     SOME MEETS OF THE COMPILER, and that it holds of the toy's meet
     says nothing of those; THE FIRST NEST ASKS OF A MEET AND OF AN
     EQUATION THAT IT KEEPS THE SIMPLES AT THE NORMAL NAME MODE
     ([j_meet_terms], [j_equation_terms]), WHICH README.md RECORDS
     AS NOT HOLDING OF AN EQUATION AND OF A MEET OF THE COMPILER
     AFTER THE CURRENT UNIT CHANGES (the section "Claims that do not
     hold of the compiler"), and that it holds of the toy's calls
     says nothing of those; the toy's meet is not a meet of the
     model; the nest of the start meets no [Bottom] and no parameter
     whose subkind says nothing; the model's side has one variable,
     one kind, one subkind and one constant; no call raises.
   Nothing of the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith PArith Bool Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs FlambdaEnvAliases
  FlambdaEnvAliasesSpec FlambdaEnvAliasesProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaTypingEnvOperationsSpec
  FlambdaTypingEnvOperationsProofs FlambdaMeetEnv FlambdaMeetSpec
  FlambdaMeetEnvSpec FlambdaMeetEnvProofs FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec SimplifyBindingSpec SimplifyJoinDefineSpec
  SimplifyJoinDefineProofs SimplifyJoinUseEnvSpec SimplifyJoinEquationsProofs
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec
  SimplifyEquationClaimsSpec SimplifyEnvironmentsMachineSpec
  SimplifyJoinParametersMachineSpec SimplifyJoinEquationsMachineSpec
  SimplifyJoinEquationsPremiseSpec SimplifyStateLawsMachineSpec
  SimplifyJoinUseEnvPremiseSpec SimplifyJoinUseEnvPremiseLemmas
  SimplifyDefinitionsMachineSpec SimplifyReturnsAsTextSpec
  SimplifyJoinDefineMachineSpec SimplifyJoinUseEnvDefinePremiseSpec
  SimplifyJoinUseEnvDefinePremiseLemmas SimplifyJoinHandlerOneUseMachineSpec
  SimplifyJoinHandlerOneUsePremiseLemmas
  SimplifyTermsCallsSpec SimplifyTermsCallsProofs.
Import ListNotations.

#[local] Set Elimination Schemes.

Module PB := SimplifyPort.decl.Or_bottom.
Module MM := FlambdaBindingTime.Name_mode.

(* ======================================================================== *)
(* 1. The machine and its codes                                             *)
(* ======================================================================== *)

(* A state: the count of the variables made so far (the table of the
   variables: the variable [i] has its entry where [i] is below the
   count), and the table of the names, a list of the variables that
   the names made so far are of. *)
Definition jstate : Type := (nat * list nat)%type.

Definition jvars (s : jstate) : nat := fst s.
Definition jnames (s : jstate) : list nat := snd s.

Definition jmachine : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

(* A variable: an identifier of the table of the variables. *)
Inductive jvar : Type := Jvar (i : nat).

Definition vidx (v : jvar) : nat := match v with Jvar i => i end.

(* A name: an index in the table of the names. *)
Inductive jnm : Type := Jnm (i : nat).

Definition idx (v : jnm) : nat := match v with Jnm i => i end.

(* A type: the type of the argument; the unknown type; the type with
   no value; the alias of a name. *)
Inductive jty : Type :=
| TArg
| TUnknown
| TBottom
| TAlias (nm : jnm).

(* A kind with a subkind: one whose subkind says nothing, one whose
   subkind says something. *)
Inductive jks : Type :=
| KPlain
| KUseful.

(* A parameter: its variable and its kind with a subkind. *)
Inductive jbp : Type := Jbp (x : jvar) (ks : jks).

Inductive jbps : Type := Jbps (l : list jbp).

(* A typing environment: THE VARIABLES THAT IT DEFINES, and its
   equations, the newest first. *)
Inductive jte : Type := Jte (defs : list jvar) (eqs : list (jnm * jty)).

(* AN ENVIRONMENT: its typing environment, and whether its replay
   history was set. A USE: its environment, the types of its
   arguments, and ITS KIND, A BOOLEAN (true: the inlinable one). A
   replay history: one value. *)
Inductive jde : Type := Jde (te : jte) (replayed : bool).

Inductive juse : Type :=
  Juse (denv : jde) (tys : list jty) (inlinable : bool).

Inductive jrh : Type := JRh.

Inductive jkd : Type := JKd.

(* A BOUND VARIABLE: a variable and whether its mode is the normal one.
   A DEBUGGING IDENTIFIER: one value. A BOUND NAME: a variable and
   whether its mode is the normal one. A NAME MODE IS A BOOLEAN: true
   is the normal one. THE RECORD OF THE TEXT OF AN ENVIRONMENT IS A
   PAIR: its typing environment, and whether its replay history was
   set. *)
Inductive jbv : Type := Jbv (x : jvar) (normal : bool).

Inductive juid : Type := JUid.

Inductive jbn : Type := Jbn (x : jvar) (normal : bool).

Definition bv_x (b : jbv) : jvar := match b with Jbv x _ => x end.
Definition bv_normal (b : jbv) : bool := match b with Jbv _ m => m end.
Definition bn_x (b : jbn) : jvar := match b with Jbn x _ => x end.
Definition bn_normal (b : jbn) : bool := match b with Jbn _ m => m end.

(* A machine width: the 64-bit one and another. *)
Inductive jmw : Type :=
| JMw64
| JMw32.

Inductive jam : Type := JAm.

Definition bp_var (p : jbp) : jvar := match p with Jbp x _ => x end.
Definition bp_ks (p : jbp) : jks := match p with Jbp _ ks => ks end.
Definition bps_list (b : jbps) : list jbp := match b with Jbps l => l end.
Definition te_defs (te : jte) : list jvar :=
  match te with Jte d _ => d end.
Definition te_eqs (te : jte) : list (jnm * jty) :=
  match te with Jte _ e => e end.
Definition de_te_of (d : jde) : jte := match d with Jde te _ => te end.
Definition de_replayed (d : jde) : bool :=
  match d with Jde _ r => r end.
Definition use_env (u : juse) : jde := match u with Juse d _ _ => d end.
Definition use_tys (u : juse) : list jty :=
  match u with Juse _ tys _ => tys end.
Definition use_inl (u : juse) : bool := match u with Juse _ _ k => k end.

(* The names of the opaque types of the toy, and the type of each. *)
Inductive jo : Type :=
| o_te
| o_ty
| o_bps
| o_bp
| o_nm
| o_ks
| o_kd
| o_mw
| o_am
| o_var
| o_de
| o_use
| o_rh
| o_bv
| o_uid
| o_bn.

Definition jEl (o : jo) : Type :=
  match o with
  | o_te => jte
  | o_ty => jty
  | o_bps => jbps
  | o_bp => jbp
  | o_nm => jnm
  | o_ks => jks
  | o_kd => jkd
  | o_mw => jmw
  | o_am => jam
  | o_var => jvar
  | o_de => jde
  | o_use => juse
  | o_rh => jrh
  | o_bv => jbv
  | o_uid => juid
  | o_bn => jbn
  end.

(* The one opaque type of one parameter: what a meet answers. *)
Inductive jo1 : Type := o_orb.

Definition jEl1 (o : jo1) (A : Type) : Type :=
  match o with o_orb => PB.t A end.

Abbreviation jcode := (code jo jo1).
Abbreviation jocode := (ocode jo jo1).
Abbreviation jElq := (El_oc jo jEl jo1 jEl1).

Definition c_te : jcode := c_opaque o_te.
Definition c_ty : jcode := c_opaque o_ty.
Definition c_bps : jcode := c_opaque o_bps.
Definition c_bp : jcode := c_opaque o_bp.
Definition c_nm : jcode := c_opaque o_nm.
Definition c_ks : jcode := c_opaque o_ks.
Definition c_kd : jcode := c_opaque o_kd.
Definition c_mw : jcode := c_opaque o_mw.
Definition c_am : jcode := c_opaque o_am.
Definition c_var : jcode := c_opaque o_var.
Definition c_de : jcode := c_opaque o_de.
Definition c_use : jcode := c_opaque o_use.
Definition c_rh : jcode := c_opaque o_rh.
Definition c_bv : jcode := c_opaque o_bv.
Definition c_uid : jcode := c_opaque o_uid.
Definition c_bn : jcode := c_opaque o_bn.
(* The code of the record of the text of an environment. *)
Definition c_det : jcode := c_pair c_te c_bool.
Definition c_answer : jcode := c_opaque1 o_orb (c_pair c_ty c_te).

(* The code of a type of the toy, from its text. *)
Ltac toy_leaf A :=
  lazymatch A with
  | jte => constr:(c_te)
  | jty => constr:(c_ty)
  | jbps => constr:(c_bps)
  | jbp => constr:(c_bp)
  | jnm => constr:(c_nm)
  | jks => constr:(c_ks)
  | jkd => constr:(c_kd)
  | jmw => constr:(c_mw)
  | jam => constr:(c_am)
  | jvar => constr:(c_var)
  | jde => constr:(c_de)
  | juse => constr:(c_use)
  | jrh => constr:(c_rh)
  | jbv => constr:(c_bv)
  | juid => constr:(c_uid)
  | jbn => constr:(c_bn)
  end.

#[local] Hint Extern 0 (Coded jo jEl jo1 jEl1 ?A) =>
  let c := code_struct jo jo1 toy_leaf A in
  exact (@Build_Coded jo jEl jo1 jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 2. The calls                                                             *)
(* ======================================================================== *)

(* THE MAKER OF A VARIABLE: a new variable, the next of the count. IT
   IS NOT A CALL OF THE NESTS. *)
Definition j_new_var (_ : unit) : m_comp jmachine jvar :=
  fun _ s => GReturned (Jvar (jvars s)) (S (jvars s), jnames s).

(* Two constructors, which are not calls of the nests: a parameter
   from a variable and a kind with a subkind; the parameters from a
   list. Each answers at the state of the call. *)
Definition j_mk_param (x : jvar) (ks : jks) : m_comp jmachine jbp :=
  fun _ s => GReturned (Jbp x ks) s.

Definition j_mk_params (l : list jbp) : m_comp jmachine jbps :=
  fun _ s => GReturned (Jbps l) s.

Definition j_to_list (b : jbps) : m_comp jmachine (list jbp) :=
  fun _ s => GReturned (bps_list b) s.

(* THE MAKER OF A NAME: the name of a parameter is a new name, added at
   the end of the table of the names with the variable of the
   parameter. *)
Definition j_name (p : jbp) : m_comp jmachine jnm :=
  fun _ s =>
    GReturned (Jnm (length (jnames s)))
      (jvars s, jnames s ++ [vidx (bp_var p)]).

Definition j_kind (p : jbp) : m_comp jmachine jks :=
  fun _ s => GReturned (bp_ks p) s.

Definition j_useful (ks : jks) : m_comp jmachine bool :=
  fun _ s =>
    GReturned
      match ks with
      | KUseful => true
      | KPlain => false
      end
      s.

Definition j_raw (ks : jks) : m_comp jmachine jkd :=
  fun _ s => GReturned JKd s.

(* THE WIDTH READS THE STATE: the 64-bit one where the table of the
   names has a name, the other one where it is empty. *)
Definition j_width (te : jte) : m_comp jmachine jmw :=
  fun _ s =>
    GReturned
      match jnames s with
      | [] => JMw32
      | _ :: _ => JMw64
      end
      s.

Definition j_unknown (am : option jam) (w : jmw) (ks : jks)
    : m_comp jmachine jty :=
  fun _ s => GReturned TUnknown s.

(* The meet answers [Bottom] where one of the two types is the type
   with no value; else its second type and the environment given. *)
Definition j_meet_answer (te : jte) (ty1 ty2 : jty) : PB.t (jty * jte) :=
  match ty1, ty2 with
  | TBottom, _ => PB.Bottom
  | _, TBottom => PB.Bottom
  | _, _ => PB.Ok (ty2, te)
  end.

Definition j_meet (te : jte) (ty1 ty2 : jty)
    : m_comp jmachine (PB.t (jty * jte)) :=
  fun _ s => GReturned (j_meet_answer te ty1 ty2) s.

(* Where the meet answers a type and an environment, they are its
   second type and the environment given. *)
Lemma j_meet_ok_is (te te' : jte) (ty1 ty2 ty : jty) :
  j_meet_answer te ty1 ty2 = PB.Ok (ty, te') -> ty = ty2 /\ te' = te.
Proof.
  destruct ty1, ty2; cbn; intro E; try discriminate E;
    injection E as <- <-; split; reflexivity.
Qed.

(* Where it answers [Bottom], one of the two types is the type with
   no value. *)
Lemma j_meet_bottom_is (te : jte) (ty1 ty2 : jty) :
  j_meet_answer te ty1 ty2 = PB.Bottom -> ty1 = TBottom \/ ty2 = TBottom.
Proof.
  destruct ty1, ty2; cbn; intro E; try discriminate E;
    first [left; reflexivity | right; reflexivity].
Qed.

Definition j_bottom (k : jkd) : m_comp jmachine jty :=
  fun _ s => GReturned TBottom s.

(* The adding of an equation answers a new environment, which has the
   equation, and defines what the environment given defines. *)
Definition j_add (te : jte) (nm : jnm) (ty : jty) : m_comp jmachine jte :=
  fun _ s => GReturned (Jte (te_defs te) ((nm, ty) :: te_eqs te)) s.

(* A CALL THAT IS NOT OF THE NESTS: the type that is the alias of a
   name. *)
Definition j_alias (nm : jnm) : m_comp jmachine jty :=
  fun _ s => GReturned (TAlias nm) s.

(* THE FOUR CALLS OF THE CALLER BEFORE THE EQUATIONS. The environment
   of a use and the types of its arguments: the parts of the use, at
   the state of the call. The replay history is set: the same typing
   environment; AND THE CALL MAKES A VARIABLE (one more in the count:
   a whim of the toy, so that the state at which the equations are
   called is not the state of the caller's call). *)
Definition j_env_at_use (u : juse) : m_comp jmachine jde :=
  fun _ s => GReturned (use_env u) s.

Definition j_arg_types (u : juse) : m_comp jmachine (list jty) :=
  fun _ s => GReturned (use_tys u) s.

Definition j_with_replay (replay : option (jrh * bool)) (d : jde)
    : m_comp jmachine jde :=
  fun _ s => GReturned (Jde (de_te_of d) true) (S (jvars s), jnames s).

(* THE DEFINITION OF THE PARAMETERS RETURNS ONLY OF NO PARAMETER (the
   environment given) AND OF THE ONE PARAMETER OF THE VARIABLE 0 IN AN
   ENVIRONMENT THAT DEFINES NO VARIABLE (that environment, defining
   the variable of the parameter). OF ANY OTHER INPUT IT DOES NOT
   RETURN, with any fuel: the model's side of the toy has one
   variable. *)
Definition j_define_answer (d : jde) (b : jbps) : option jde :=
  match bps_list b with
  | [] => Some d
  | [p] =>
    match te_defs (de_te_of d), vidx (bp_var p) with
    | [], 0 =>
      Some (Jde (Jte [bp_var p] (te_eqs (de_te_of d))) (de_replayed d))
    | _, _ => None
    end
  | _ :: _ :: _ => None
  end.

Definition j_define (extra : bool) (d : jde) (b : jbps)
    : m_comp jmachine jde :=
  fun _ s =>
    match j_define_answer d b with
    | Some d' => GReturned d' s
    | None => GOut_of_fuel
    end.

(* THREE CALLS THAT ARE NOT OF THE CALLER'S TEXT: the typing environment
   of an environment (a projection), and two constructors (an
   environment from a typing environment; a use from an environment,
   types and a kind). Each answers at the state of the call. *)
Definition j_de_te (d : jde) : m_comp jmachine jte :=
  fun _ s => GReturned (de_te_of d) s.

Definition j_mk_denv (te : jte) : m_comp jmachine jde :=
  fun _ s => GReturned (Jde te false) s.

Definition j_mk_use (d : jde) (tys : list jty) (inlinable : bool)
    : m_comp jmachine juse :=
  fun _ s => GReturned (Juse d tys inlinable) s.

(* THE SIX CALLS OF THE DEFINITION OF THE PARAMETERS. EACH ANSWERS AT THE
   STATE OF THE CALL: none writes a table. The variable and the
   debugging identifier of a parameter; a bound variable made of a
   variable, a debugging identifier and a mode, and its two
   projections; the bound name of a bound variable. *)
Definition j_var_and_uid (p : jbp) : m_comp jmachine (jvar * juid) :=
  fun _ s => GReturned (bp_var p, JUid) s.

Definition j_bv_create (v : jvar) (uid : juid) (mode : bool)
    : m_comp jmachine jbv :=
  fun _ s => GReturned (Jbv v mode) s.

Definition j_bv_var (x : jbv) : m_comp jmachine jvar :=
  fun _ s => GReturned (bv_x x) s.

Definition j_bv_mode (x : jbv) : m_comp jmachine bool :=
  fun _ s => GReturned (bv_normal x) s.

Definition j_create_var (x : jbv) : m_comp jmachine jbn :=
  fun _ s => GReturned (Jbn (bv_x x) (bv_normal x)) s.

(* THE DEFINITION OF A VARIABLE RETURNS ONLY OF THE BOUND NAME OF THE
   VARIABLE 0 AT THE NORMAL MODE, IN A TYPING ENVIRONMENT THAT DEFINES
   NO VARIABLE (that environment, defining the variable). OF ANY OTHER
   INPUT IT DOES NOT RETURN, with any fuel: the model's side of the
   toy has one variable. *)
Definition j_add_definition_answer (te : jte) (bn : jbn) : option jte :=
  match te_defs te, vidx (bn_x bn), bn_normal bn with
  | [], 0, true => Some (Jte [bn_x bn] (te_eqs te))
  | _, _, _ => None
  end.

Definition j_add_definition (te : jte) (bn : jbn) (k : jkd)
    : m_comp jmachine jte :=
  fun _ s =>
    match j_add_definition_answer te bn with
    | Some te' => GReturned te' s
    | None => GOut_of_fuel
    end.

(* The return of a value, and a computation after another, with the
   same fuel. *)
Definition jret {A : Type} (a : A) : m_comp jmachine A :=
  fun _ s => GReturned a s.

Definition jbind {A B : Type} (m : m_comp jmachine A)
    (k : A -> m_comp jmachine B) : m_comp jmachine B :=
  fun n s =>
    match m n s with
    | GReturned a s' => k a n s'
    | GRaised e s' => GRaised e s'
    | GOut_of_fuel => GOut_of_fuel
    end.

(* THE EQUATION ON ONE PARAMETER, in the order of the first nest of
   the equations ([gloop_asks_calls],
   SimplifyJoinEquationsMachineSpec.v): the name of the parameter
   (WHICH ADDS
   A NAME TO THE TABLE), its kind with a subkind, the test of the
   subkind; where it says something, the kind of the subkind, the
   width, the unknown type, the meet of it and of the type given,
   and the equation of what the meet answers (of the bottom type
   where it answers [Bottom]); else the equation of the type given. *)
Definition j_eq_step (te : jte) (p : jbp) (ty : jty) : m_comp jmachine jte :=
  jbind (j_name p)
    (fun nm =>
       jbind (j_kind p)
         (fun ks =>
            jbind (j_useful ks)
              (fun useful =>
                 if useful
                 then
                   jbind (j_raw ks)
                     (fun k =>
                        jbind (j_width te)
                          (fun w =>
                             jbind (j_unknown None w ks)
                               (fun unk =>
                                  jbind (j_meet te unk ty)
                                    (fun answer =>
                                       match answer with
                                       | PB.Bottom =>
                                         jbind (j_bottom k)
                                           (fun bot => j_add te nm bot)
                                       | PB.Ok (ty', te') =>
                                         j_add te' nm ty'
                                       end))))
                 else j_add te nm ty))).

(* THE EQUATIONS OF THE TOY: the list of the parameters; of no parameter
   and no type, the environment given; of one parameter and one type,
   the equation on it. OF ANY OTHER LISTS THEY DO NOT RETURN, with any
   fuel. THEY ARE NOT A CALL OF THE LIST: they are made of calls of
   the list. *)
Definition j_add_eqs (te : jte) (is_recursive : bool) (b : jbps)
    (tys : list jty) : m_comp jmachine jte :=
  jbind (j_to_list b)
    (fun l =>
       match l, tys with
       | [], [] => jret te
       | [p], [ty] => j_eq_step te p ty
       | _, _ => fun _ _ => GOut_of_fuel
       end).

(* THE SITE, A CALL OF THE LIST: the types of the arguments of the use,
   then the toy's equations on the typing environment of the
   environment given; it answers that environment with the typing
   environment that the equations answered. IT STANDS FOR THE CALL
   THAT IS GIVEN THE FUNCTION, in the form that the statements over a
   machine give it ([map_site], SimplifyJoinUseEnvPremiseSpec.v: a
   call of whether the continuation is recursive, the parameters,
   the use and the environment; at Simplify's text,
   [DE.map_typing_env] at the function of the text). NO FUNCTION IS AN
   ARGUMENT OF THE TOY'S SITE: it runs the toy's equations itself. *)
Definition j_map_site (is_recursive : bool) (b : jbps) (u : juse) (d : jde)
    : m_comp jmachine jde :=
  jbind (j_arg_types u)
    (fun tys =>
       jbind (j_add_eqs (de_te_of d) is_recursive b tys)
         (fun te' => jret (Jde te' (de_replayed d)))).

Arguments j_map_site : simpl never.

(* THE TEN CALLS OF THE UNIT OF ONE INLINABLE USE (the environment of a
   handler). EACH ANSWERS AT THE STATE OF THE CALL: none writes a
   table. THE KIND OF A USE IS A BOOLEAN (true: the inlinable one): the
   getter of the kind of a use answers its flag. *)
Definition j_use_kind (u : juse) : m_comp jmachine bool :=
  fun _ s => GReturned (use_inl u) s.

(* THE SETTING OF A TYPING ENVIRONMENT IN AN ENVIRONMENT: the environment
   with that typing environment and its own flag. *)
Definition j_with_te (d : jde) (te : jte) : m_comp jmachine jde :=
  fun _ s => GReturned (Jde te (de_replayed d)) s.

(* THE FOUR SETTERS ANSWER THE ENVIRONMENT GIVEN: an environment of the
   toy has none of the four fields. An inlining state and a tracker
   of the inlining history are of the type of one value. *)
Definition j_set_ist (d : jde) (inlining_state : unit)
    : m_comp jmachine jde :=
  fun _ s => GReturned d s.

Definition j_set_iht (tracker : unit) (d : jde) : m_comp jmachine jde :=
  fun _ s => GReturned d s.

Definition j_set_dbg (d from : jde) : m_comp jmachine jde :=
  fun _ s => GReturned d s.

Definition j_set_top (d : jde) (at_unit_toplevel : bool)
    : m_comp jmachine jde :=
  fun _ s => GReturned d s.

(* THE DEFINITIONS OF PARAMETERS IN A TYPING ENVIRONMENT RETURN ONLY OF NO
   PARAMETER (the typing environment given). OF ANY OTHER PARAMETERS
   THEY DO NOT RETURN, with any fuel. *)
Definition j_add_defs (te : jte) (b : jbps) : m_comp jmachine jte :=
  fun _ s =>
    match bps_list b with
    | [] => GReturned te s
    | _ :: _ => GOut_of_fuel
    end.

(* THE FOLD OF THE EXTRA ARGUMENTS OVER NO PARAMETER RETURNS ONLY OF NO
   EXTRA ARGUMENT (the typing environment given, at the state of the
   call). OF ANY OTHER LIST IT DOES NOT RETURN, with any fuel. An extra
   argument is of the type of one value. *)
Definition j_extra_fold (te : jte) (extra_args : list unit)
    : m_comp jmachine jte :=
  fun _ s =>
    match extra_args with
    | [] => GReturned te s
    | _ :: _ => GOut_of_fuel
    end.

(* THE ADDITION OF THE LIFTED CONSTANTS ANSWERS THE ENVIRONMENT GIVEN: the
   toy has no constant. The lifted constants are of the type of one
   value. *)
Definition j_add_lifted (d : jde) (lifted : unit) : m_comp jmachine jde :=
  fun _ s => GReturned d s.

(* THE EXTRA PARAMETERS AND ARGUMENTS OF THE TOY ARE PARAMETERS ALONE (the
   toy has no extra argument): the getter of the extra parameters
   answers what it is given. *)
Definition j_extra_params (extra : jbps) : m_comp jmachine jbps :=
  fun _ s => GReturned extra s.

(* THE TOY'S ENVIRONMENT OF A USE: the calls of the caller's text in
   their order (the environment of the use; the setting of the
   history; the definition of the parameters; the site). IT IS NOT A
   CALL OF THE LIST: it is made of calls of the list. It stands for
   [compute_use_env_with_ids] at a continuation that is not
   recursive. WHAT IT ANSWERS IS THE ENVIRONMENT: the toy has no
   identifier of a use, and the kind of the use is not answered
   again. *)
Definition j_use_env_text (replay : option (jrh * bool)) (b : jbps)
    (u : juse) : m_comp jmachine jde :=
  jbind (j_env_at_use u)
    (fun d0 =>
       jbind (j_with_replay replay d0)
         (fun d1 =>
            jbind (j_define false d1 b)
              (fun d2 => j_map_site false b u d2))).

Abbreviation jcall := (ccall jo jEl jo1 jEl1 jmachine).
Abbreviation jmk := (@mk_ccall jo jEl jo1 jEl1 jmachine).

(* THE LIST (thirty-eight): the list of the parameters, the nine calls
   of the nests of the equations, the alias of a name, the maker of
   a variable and the two constructors of the parameters; then the
   four calls of the caller, the projection and the two constructors
   of an environment and of a use; THEN THE SIX CALLS OF THE DEFINITION
   OF THE PARAMETERS (the variable and the debugging identifier of a
   parameter; the making of a bound variable and its two projections;
   the bound name; the definition) AND THE SITE, which stands for the
   call that is given the function; THEN THE TEN CALLS OF THE UNIT OF
   ONE INLINABLE USE (the kind of a use; the setting of a typing
   environment; the four setters; the definitions of parameters; the
   fold over no parameter; the addition of the lifted constants; the
   extra parameters). The constructor of a use takes its kind. *)
Definition jcalls (c : jcall) : Prop :=
  c = jmk c_bps (c_list c_bp) j_to_list
  \/ c = jmk c_bp c_nm j_name
  \/ c = jmk c_bp c_ks j_kind
  \/ c = jmk c_ks c_bool j_useful
  \/ c = jmk c_ks c_kd j_raw
  \/ c = jmk c_te c_mw j_width
  \/ c = jmk (c_pair (c_pair (c_option c_am) c_mw) c_ks) c_ty
           (fun p => j_unknown (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_pair (c_pair c_te c_ty) c_ty) c_answer
           (fun p => j_meet (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_kd c_ty j_bottom
  \/ c = jmk (c_pair (c_pair c_te c_nm) c_ty) c_te
           (fun p => j_add (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_nm c_ty j_alias
  \/ c = jmk c_unit c_var j_new_var
  \/ c = jmk (c_pair c_var c_ks) c_bp (fun p => j_mk_param (fst p) (snd p))
  \/ c = jmk (c_list c_bp) c_bps j_mk_params
  \/ c = jmk c_use c_de j_env_at_use
  \/ c = jmk c_use (c_list c_ty) j_arg_types
  \/ c = jmk (c_pair (c_option (c_pair c_rh c_bool)) c_de) c_de
           (fun p => j_with_replay (fst p) (snd p))
  \/ c = jmk (c_pair (c_pair c_bool c_de) c_bps) c_de
           (fun p => j_define (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_de c_te j_de_te
  \/ c = jmk c_te c_de j_mk_denv
  \/ c = jmk (c_pair (c_pair c_de (c_list c_ty)) c_bool) c_use
           (fun p => j_mk_use (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_bp (c_pair c_var c_uid) j_var_and_uid
  \/ c = jmk (c_pair (c_pair c_var c_uid) c_bool) c_bv
           (fun p => j_bv_create (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_bv c_var j_bv_var
  \/ c = jmk c_bv c_bool j_bv_mode
  \/ c = jmk c_bv c_bn j_create_var
  \/ c = jmk (c_pair (c_pair c_te c_bn) c_kd) c_te
           (fun p => j_add_definition (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_pair (c_pair (c_pair c_bool c_bps) c_use) c_de) c_de
           (fun p =>
              j_map_site (fst (fst (fst p))) (snd (fst (fst p)))
                (snd (fst p)) (snd p))
  \/ c = jmk c_use c_bool j_use_kind
  \/ c = jmk (c_pair c_de c_te) c_de (fun p => j_with_te (fst p) (snd p))
  \/ c = jmk (c_pair c_de c_unit) c_de (fun p => j_set_ist (fst p) (snd p))
  \/ c = jmk (c_pair c_unit c_de) c_de (fun p => j_set_iht (fst p) (snd p))
  \/ c = jmk (c_pair c_de c_de) c_de (fun p => j_set_dbg (fst p) (snd p))
  \/ c = jmk (c_pair c_de c_bool) c_de (fun p => j_set_top (fst p) (snd p))
  \/ c = jmk (c_pair c_te c_bps) c_te (fun p => j_add_defs (fst p) (snd p))
  \/ c = jmk (c_pair c_te (c_list c_unit)) c_te
           (fun p => j_extra_fold (fst p) (snd p))
  \/ c = jmk (c_pair c_de c_unit) c_de
           (fun p => j_add_lifted (fst p) (snd p))
  \/ c = jmk c_bps c_bps j_extra_params.

(* THE FIRST STATE: no variable and no name. THE STATE OF THE START OF
   THE CALLER: the state after the first variable is made. *)
Definition jfirst : jstate := (0, []).
Definition jsv : jstate := (1, []).

(* VALUES OF THE START: the typing environment that defines nothing
   and has no equation; the one parameter, OF THE VARIABLE THAT THE
   MAKER MAKES FROM THE FIRST STATE, with a subkind that says
   something. *)
Definition jte0 : jte := Jte [] [].
Definition jv0 : jvar := Jvar 0.
Definition jp0 : jbp := Jbp jv0 KUseful.
Definition jparams0 : jbps := Jbps [jp0].

(* THE STATES: the set reached by the list from the first state, at
   which are seeded the empty environment, the type of the argument
   and the kind with a subkind that says something. NO VARIABLE AND
   NO PARAMETER IS SEEDED: a variable is held only where it was made,
   and a parameter only where it was made from a variable held. *)
Definition jstart (s : jstate) : Prop := s = jfirst.

Definition jseed (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_te => fun v => s = jfirst /\ v = jte0
    | o_ty => fun v => s = jfirst /\ v = TArg
    | o_ks => fun v => s = jfirst /\ v = KUseful
    | _ => fun _ => False
    end
  | oc1 _ _ _ _ => fun _ => False
  end.

Definition jstates : cstates jo jEl jo1 jEl1 jmachine :=
  creached_states jcalls jstart jseed.

(* ======================================================================== *)
(* 3. The readings and the views                                            *)
(* ======================================================================== *)

Definition mkvar (x : nat) : variable := Pos.of_succ_nat x.

(* The model's side: the variable that the first variable of the toy
   reads as, the kind of the naked immediates, the environment in
   which the variable is defined, and the argument, a constant. *)
Definition x0 : variable := 1%positive.
Definition kni : flambda_kind := Naked_number Kind_naked_immediate.

Definition tenv0 : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create x0 kni MM.normal.

Definition arg0 : simple := Const (Naked_immediate 7).

(* What the type of the argument reads as: the alias of the constant.
   What the alias of a name whose entry is the variable 0 reads as:
   the alias of the model's variable. *)
Definition ty_arg : flambda_type := this_naked_immediate 7.
Definition ty_new : flambda_type := alias_type_of kni (Var x0).

(* THE READING OF A TYPE READS THE STATE: the alias of a name reads
   through the table, and only where the entry of the name is the
   variable 0 (the model's side has one variable). *)
Definition read_ty (s : jstate) (ty : jty) : option flambda_type :=
  match ty with
  | TArg => Some ty_arg
  | TUnknown => Some (unknown kni)
  | TBottom => Some (bottom kni)
  | TAlias nm =>
    match nth_error (jnames s) (idx nm) with
    | Some 0 => Some ty_new
    | _ => None
    end
  end.

(* An environment of the toy is read where each name of its equations
   has its entry in the table of the state. *)
Definition env_ok (s : jstate) (te : jte) : Prop :=
  all (fun e : jnm * jty => idx (fst e) < length (jnames s)) (te_eqs te).

(* THE MODEL'S ENVIRONMENT OF AN ENVIRONMENT OF THE TOY: the empty one
   where it defines no variable, and the one in which the model's
   variable is defined where it defines one. *)
Definition menv (defs : list jvar) : Typing_env.t :=
  match defs with
  | [] => Typing_env.create
  | _ :: _ => tenv0
  end.

(* THE READINGS READ THE STATE: an environment of the toy reads, where
   the table has its names, as the model's environment of what it
   defines; a type reads as a type of the model, the alias of a name
   through the table. *)
Definition jreadings (s : jstate) : greadings unit jte jty unit jbv :=
  {| r_simple := fun _ => None;
     r_type := read_ty s;
     r_env := fun te tenv => env_ok s te /\ tenv = menv (te_defs te);
     r_type_of_variable := fun _ _ => None;
     r_accumulator := fun _ _ => False |}.

(* THE VIEW OF THE VARIABLES READS THE STATE: a variable has its entry
   where it is below the count of the variables made, and its entry
   is its number. The view of the names: the entry of the table of
   the names. *)
Definition jtv : gtable_view jmachine jvar nat :=
  Build_gtable_view jmachine jvar nat
    (fun s v => if vidx v <? jvars s then Some (vidx v) else None).

Definition jvr (d : nat) (x : variable) : Prop := x = mkvar d.

Definition jtn : gtable_view jmachine jnm nat :=
  Build_gtable_view jmachine jnm nat
    (fun s nm => nth_error (jnames s) (idx nm)).

Definition jnr (d : nat) (n : name) : Prop := n = Name_var (mkvar d).

(* THE READINGS OF THE PARAMETERS, OF NO STATE: the list of the
   parameters; the variable of a parameter (AN IDENTIFIER OF THE
   TOY); its kind with a subkind. *)
Definition jparams : gparam_readings jbps jbp jvar jks :=
  {| r_params := bps_list; r_param_id := bp_var; r_param_ks := bp_ks |}.

Definition jsubkind_of (ks : jks) : option (flambda_kind * param_subkind) :=
  Some (kni, (false, Subkind_anything)).

Definition jkind_of (k : jkd) : flambda_kind := kni.

(* ======================================================================== *)
(* 4. The invariant of the set reached                                      *)
(* ======================================================================== *)

(* The name of an alias has its entry in the table of the state. *)
Definition ty_ok (s : jstate) (ty : jty) : Prop :=
  match ty with
  | TAlias nm => idx nm < length (jnames s)
  | _ => True
  end.

(* The variable of a parameter was made. *)
Definition bp_ok (s : jstate) (p : jbp) : Prop :=
  vidx (bp_var p) < jvars s.

(* Every variable that an environment defines was made, and every
   name of its equations has its entry. *)
Definition te_inv (s : jstate) (te : jte) : Prop :=
  env_ok s te /\ all (fun v : jvar => vidx v < jvars s) (te_defs te).

Definition inv_I (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_nm => fun v => idx v < length (jnames s)
    | o_te => fun te => te_inv s te
    | o_ty => fun ty => ty_ok s ty
    | o_var => fun v => vidx v < jvars s
    | o_bp => fun p => bp_ok s p
    | o_bps => fun b => all (bp_ok s) (bps_list b)
    | o_de => fun d => te_inv s (de_te_of d)
    | o_use =>
      fun u => te_inv s (de_te_of (use_env u)) /\ all (ty_ok s) (use_tys u)
    | o_bv => fun b => vidx (bv_x b) < jvars s
    | o_bn => fun b => vidx (bn_x b) < jvars s
    | _ => fun _ => True
    end
  | oc1 _ _ _ _ => fun _ => True
  end.

Definition inv_J (s : jstate) : Prop := True.

Definition inv_K (s s' : jstate) : Prop :=
  jvars s <= jvars s' /\ exists r, jnames s' = jnames s ++ r.

Lemma inv_K_refl (s : jstate) : inv_K s s.
Proof. split; [lia | exists []; rewrite app_nil_r; reflexivity]. Qed.

Lemma env_ok_later (s s' : jstate) (te : jte) :
  inv_K s s' -> env_ok s te -> env_ok s' te.
Proof.
  intros [_ [r E]]. unfold env_ok. rewrite E.
  induction (te_eqs te) as [ | e l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [rewrite length_app; lia | exact (IH H2)].
Qed.

Lemma bps_ok_later (s s' : jstate) (l : list jbp) :
  inv_K s s' -> all (bp_ok s) l -> all (bp_ok s') l.
Proof.
  intros [Hv _]. unfold bp_ok.
  induction l as [ | p l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [lia | exact (IH H2)].
Qed.

Lemma te_inv_later (s s' : jstate) (te : jte) :
  inv_K s s' -> te_inv s te -> te_inv s' te.
Proof.
  intros HK [He Hd]. split; [exact (env_ok_later s s' te HK He) | ].
  destruct HK as [Hv _]. revert Hd.
  induction (te_defs te) as [ | v l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [lia | exact (IH H2)].
Qed.

(* The state with one variable more comes after. *)
Lemma inv_K_var (s : jstate) : inv_K s (S (jvars s), jnames s).
Proof.
  split; [cbn; lia | exists []; cbn; rewrite app_nil_r; reflexivity].
Qed.

Lemma tys_ok_later (s s' : jstate) (l : list jty) :
  inv_K s s' -> all (ty_ok s) l -> all (ty_ok s') l.
Proof.
  intros [_ [r E]].
  induction l as [ | ty l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [ | exact (IH H2)].
  destruct ty as [ | | | nm]; cbn in *; try exact I.
  rewrite E, length_app. lia.
Qed.

(* THE EQUATION ON ONE PARAMETER RETURNS, from every state and with
   every fuel: the environment given with one equation more, of the
   new name, at the state in which the table of the names has that
   name. *)
Lemma j_eq_step_runs (te : jte) (p : jbp) (ty : jty) (n : nat) (s : jstate) :
  exists ty' : jty,
    j_eq_step te p ty n s
    = GReturned (Jte (te_defs te) ((Jnm (length (jnames s)), ty') :: te_eqs te))
        (jvars s, jnames s ++ [vidx (bp_var p)]).
Proof.
  unfold j_eq_step, jbind, j_name, j_kind, j_useful, j_raw, j_width,
    j_unknown, j_meet, j_bottom, j_add.
  destruct p as [x [ | ]]; cbn.
  - exists ty. reflexivity.
  - destruct (jnames s ++ [vidx x]); destruct ty; cbn; eexists; reflexivity.
Qed.

(* WHAT THE SITE KEEPS: where it returns, of
   an environment whose typing environment has only names of the
   table and variables that were made, the state after comes after
   and the typing environment of the environment answered is so
   there. It raises nothing. *)
Lemma j_map_site_inv (is_rec : bool) (b : jbps) (u : juse) (d : jde)
    (n : nat) (s : jstate) :
  te_inv s (de_te_of d) ->
  match j_map_site is_rec b u d n s with
  | GReturned d' s' => inv_K s s' /\ te_inv s' (de_te_of d')
  | GRaised _ _ => False
  | GOut_of_fuel => True
  end.
Proof.
  intro Hd.
  unfold j_map_site, j_add_eqs, jbind, jret, j_arg_types, j_to_list.
  destruct (bps_list b) as [ | p [ | p2 l]];
    destruct (use_tys u) as [ | ty [ | ty2 tys]]; try exact I.
  - split; [exact (inv_K_refl s) | exact Hd].
  - destruct (j_eq_step_runs (de_te_of d) p ty n s) as [ty' E]. rewrite E.
    assert (HK : inv_K s (jvars s, jnames s ++ [vidx (bp_var p)])).
    { split; [cbn; lia | exists [vidx (bp_var p)]; reflexivity]. }
    split; [exact HK | ].
    destruct (te_inv_later s _ _ HK Hd) as [He Hdf].
    split; [ | exact Hdf].
    split; [cbn; rewrite length_app; cbn; lia | exact He].
Qed.

(* THE INVARIANT: every variable reached was made, and so was the
   variable of every parameter reached and every variable that a
   typing environment reached defines; every name reached is an
   index of the table of the names, every typing environment reached
   has only such names, the name of every alias reached is such a
   name; the typing environment of an environment reached, and that
   of the environment of a use reached, are so, and so are the types
   of a use reached; THE VARIABLE OF A BOUND VARIABLE REACHED, AND
   THAT OF A BOUND NAME REACHED, WAS MADE; and a later state has the
   variables of an earlier one and a table of the names that extends
   the earlier one. *)
Lemma joint_invariant :
  (forall (q : jocode) (s : jstate) (v : jElq q),
     creached jcalls jstart jseed q s v -> inv_I q s v)
  /\ (forall s : jstate, cstate jcalls jstart jseed s -> inv_J s)
  /\ (forall s s' : jstate,
        cafter jcalls jstart jseed s s' -> inv_K s s').
Proof.
  apply (creached_invariant _ _ _ _ _ jcalls jstart jseed inv_I inv_J inv_K).
  - exact inv_K_refl.
  - intros s1 s2 s3 [H1 [r1 E1]] [H2 [r2 E2]]. split; [lia | ].
    exists (r1 ++ r2). rewrite E2, E1, app_assoc. reflexivity.
  - intros [o | e a] s s' v Hv HK; [ | exact I].
    pose proof HK as [Hvars [r E]].
    destruct o; cbn in *; try exact I.
    + exact (te_inv_later s s' v HK Hv).
    + destruct v as [ | | | nm]; cbn in *; try exact I.
      rewrite E, length_app. lia.
    + exact (bps_ok_later s s' _ HK Hv).
    + unfold bp_ok in *. lia.
    + rewrite E, length_app. lia.
    + lia.
    + exact (te_inv_later s s' _ HK Hv).
    + split; [exact (te_inv_later s s' _ HK (proj1 Hv)) | ].
      exact (tys_ok_later s s' _ HK (proj2 Hv)).
    + lia.
    + lia.
  - intros s _. exact I.
  - intros [o | e a] s v Hv; [ | destruct Hv].
    destruct o; cbn in *; try exact I; try (destruct Hv; fail).
    + destruct Hv as [_ ->]. split; exact I.
    + destruct Hv as [_ ->]. exact I.
  - intros c x n s Hc _ Hx.
    pose proof (inv_K_refl s) as Hsame.
    destruct Hc
      as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [->
         | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [->
         | [-> | [-> | [-> | [-> | [-> | [-> | [->
         | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [->
         | ->]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]];
      cbn in *.
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [ | ]].
      * split; [cbn; lia | exists [vidx (bp_var x)]; reflexivity].
      * cbn. rewrite length_app. cbn. lia.
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | ]].
      destruct Hx as [[[Hte Hdf] Hnm] _].
      split; [split; [exact Hnm | exact Hte] | exact Hdf].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [ | cbn; lia]].
      split; [cbn; lia | exists []; rewrite app_nil_r; reflexivity].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj2 Hx)]].
    + split; [exact I | split; [exact (inv_K_var s) | ]].
      exact (te_inv_later s _ _ (inv_K_var s) (proj2 Hx)).
    + destruct x as [[extra d] b]. destruct Hx as [[_ Hd] Hb].
      unfold j_define_answer in *.
      destruct b as [[ | p [ | p2 l]]]; cbn in *;
        [split; [exact I | split; [exact Hsame | exact Hd]] | | exact I].
      destruct d as [[[ | v defs] eqs] r]; cbn in *; [ | exact I].
      destruct p as [[[ | i]] ks]; cbn in *; [ | exact I].
      split; [exact I | split; [exact Hsame | ]].
      split; [exact (proj1 Hd) | split; [exact (proj1 Hb) | exact I]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (conj Hx I)]].
    + split; [exact I | split; [exact Hsame | exact (proj1 (proj1 Hx))]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + destruct x as [[te bn] k]. destruct Hx as [[Hte Hbn] _].
      unfold j_add_definition_answer in *.
      destruct te as [[ | v defs] eqs]; cbn in *; [ | exact I].
      destruct bn as [[[ | i]] [ | ]]; cbn in *; try exact I.
      split; [exact I | split; [exact Hsame | ]].
      split; [exact (proj1 Hte) | split; [exact Hbn | exact I]].
    + destruct x as [[[is_rec b] u] d]. destruct Hx as [_ Hd]. cbn in *.
      pose proof (j_map_site_inv is_rec b u d n s Hd) as H.
      destruct (j_map_site is_rec b u d n s) as [d' s' | e s' | ];
        [exact (conj I H) | destruct H | exact I].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact (proj2 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj2 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + destruct x as [te b]. destruct b as [[ | p l]]; cbn in *;
        [ | exact I].
      split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + destruct x as [te l]. destruct l as [ | a l]; cbn in *; [ | exact I].
      split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
Qed.

(* ======================================================================== *)
(* 5. What the invariant gives, in the forms of the class                   *)
(* ======================================================================== *)

Ltac in_jcalls := repeat (first [left; reflexivity | right]); reflexivity.

Lemma j_ok_first : gok jstates jfirst.
Proof.
  exact (@cstate_start _ _ _ _ _ jcalls jstart jseed jfirst eq_refl).
Qed.

Lemma j_stays_later (s s' : jstate) : gstays jstates s s' -> inv_K s s'.
Proof. intro H. exact (proj2 (proj2 joint_invariant) s s' H). Qed.

Lemma j_same_or_ok (s s' : jstate) :
  gstays jstates s s' -> s' = s \/ gok jstates s.
Proof.
  intro H. exact (cafter_same_or_reached _ _ _ _ _ jcalls jstart jseed s s' H).
Qed.

Lemma j_stays_refl (s : jstate) : gstays jstates s s.
Proof. exact (cafter_refl _ _ _ _ _ jcalls jstart jseed s). Qed.

Lemma j_stays_trans (s1 s2 s3 : jstate) :
  gstays jstates s1 s2 -> gstays jstates s2 s3 -> gstays jstates s1 s3.
Proof. exact (cafter_trans _ _ _ _ _ jcalls jstart jseed s1 s2 s3). Qed.

Lemma j_held_nm (s : jstate) (v : jnm) :
  gok jstates s -> gheld jstates s v -> idx v < length (jnames s).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_nm) s v (H Hs)).
Qed.

Lemma j_held_te_inv (s : jstate) (te : jte) :
  gok jstates s -> gheld jstates s te -> te_inv s te.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_te) s te (H Hs)).
Qed.

Lemma j_held_te (s : jstate) (te : jte) :
  gok jstates s -> gheld jstates s te -> env_ok s te.
Proof. intros Hs H. exact (proj1 (j_held_te_inv s te Hs H)). Qed.

Lemma j_held_de (s : jstate) (d : jde) :
  gok jstates s -> gheld jstates s d -> te_inv s (de_te_of d).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_de) s d (H Hs)).
Qed.

Lemma j_held_use (s : jstate) (u : juse) :
  gok jstates s -> gheld jstates s u ->
  te_inv s (de_te_of (use_env u)) /\ all (ty_ok s) (use_tys u).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_use) s u (H Hs)).
Qed.

Lemma j_held_ty (s : jstate) (ty : jty) :
  gok jstates s -> gheld jstates s ty -> ty_ok s ty.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_ty) s ty (H Hs)).
Qed.

Lemma j_held_var (s : jstate) (v : jvar) :
  gok jstates s -> gheld jstates s v -> vidx v < jvars s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_var) s v (H Hs)).
Qed.

Lemma j_held_bp (s : jstate) (p : jbp) :
  gok jstates s -> gheld jstates s p -> bp_ok s p.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_bp) s p (H Hs)).
Qed.

Lemma j_held_bps (s : jstate) (b : jbps) :
  gok jstates s -> gheld jstates s b -> all (bp_ok s) (bps_list b).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_bps) s b (H Hs)).
Qed.

(* A call of the list that returns from a state with [ok] that holds
   its input: the state after has [ok] and holds the answer, holds
   what the state before held, and comes after. *)
Lemma j_returns_held (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  m_run jmachine _ (ccall_run c x) n s = GReturned r s' ->
  gok jstates s' /\ cheld jstates (ccall_out c) s' r
  /\ cgrows jstates s s' /\ gstays jstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed c x Hc n s
       Hok Hx) as H.
  unfold gwp in H. rewrite E in H. exact H.
Qed.

(* ======================================================================== *)
(* 6. The model's side of the toy                                           *)
(* ======================================================================== *)

Lemma mkvar_0 : mkvar 0 = x0.
Proof. reflexivity. Qed.

Lemma tenv0_fits : typing_env_fits tenv0.
Proof.
  split;
    [exact
       (add_variable_definition_invariant Typing_env.create x0 kni MM.normal
          create_invariant eq_refl) | ].
  split;
    [exact
       (add_variable_definition_types_well_formed Typing_env.create x0 kni
          MM.normal create_types_well_formed) | ].
  split;
    [exact
       (add_variable_definition_kinded Typing_env.create x0 kni MM.normal
          eq_refl eq_refl create_kinded) | ].
  split;
    [exact
       (add_variable_definition_equations_kinded Typing_env.create x0 kni
          MM.normal eq_refl create_equations_kinded) | ].
  intros _ n ty mode Hlookup. cbv in Hlookup.
  destruct n as [y | sy]; [ | discriminate Hlookup].
  destruct y; try discriminate Hlookup.
  injection Hlookup as <- _. reflexivity.
Qed.

Lemma tenv0_kept : typing_env_kept tenv0 tenv0.
Proof. exact (kept_refl tenv0 tenv0_fits). Qed.

Lemma tenv0_has_x0 : Typing_env.mem None tenv0 (Name_var x0) = true.
Proof. reflexivity. Qed.

(* What a type of the toy reads as, at a state, fits the model's
   environment and is of the kind of the naked immediates. The alias
   of the model's variable fits because the environment has the
   variable, at that kind. *)
Lemma read_ty_sound (s : jstate) (ty : jty) (t : flambda_type) :
  read_ty s ty = Some t ->
  type_fits tenv0 t /\ FlambdaTypeGrammar.kind t = kni.
Proof.
  destruct ty as [ | | | nm]; cbn [read_ty].
  - intro E. injection E as <-. split; [ | reflexivity].
    split; [reflexivity | ]. split; [intros x Hx; destruct Hx | ].
    split; [ | intros sm km Hin; destruct Hin].
    intros sm km Hin. destruct Hin as [E | []]. injection E as <- <-.
    reflexivity.
  - intro E. injection E as <-. split; [ | reflexivity].
    apply names_nothing_fits; [ | reflexivity].
    repeat split; intros sm km Hin; destruct Hin.
  - intro E. injection E as <-. split; [ | reflexivity].
    exact (bottom_fits tenv0 kni).
  - destruct (nth_error (jnames s) (idx nm)) as [[ | d] | ]; intro E;
      try discriminate E.
    injection E as <-. split; [ | reflexivity].
    split; [reflexivity | ].
    split; [intros x [<- | []]; reflexivity | ].
    split; [ | intros sm km Hin; destruct Hin].
    intros sm km Hin. destruct Hin as [E | []]. injection E as <- <-.
    eexists. reflexivity.
Qed.

(* What the two aliases carry: the constant, and the model's
   variable. *)
Lemma arg_alias : get_alias_opt ty_arg = Some arg0.
Proof. reflexivity. Qed.

Lemma new_alias : get_alias_opt ty_new = Some (Var x0).
Proof. reflexivity. Qed.

Lemma extended_refl (tenv : Typing_env.t) (valuation : env) :
  extended_from tenv valuation valuation.
Proof. intros x _. reflexivity. Qed.

Lemma no_new_refl (tenv : Typing_env.t) : no_new_name tenv tenv.
Proof. intros n H. exact H. Qed.

(* THE MODEL'S SIDE OF THE DEFINITION OF A VARIABLE. The definition
   [tag_free] and the seven lemmas from [tag_names_unknown] to
   [create_fits] ARE THE FIRST WRITER'S TEXT, REPEATED HERE:
   BindingToyModel.v has the same eight (the same text outside
   comments and blanks). *)

(* No type of the environment has a name under a [Get_tag] relation. *)
Definition tag_free (tenv : Typing_env.t) : Prop :=
  forall (n : name) (ty : flambda_type)
    (mode : Binding_time.With_name_mode.t),
    Keyed.lookup name_eqb n (Typing_env.names_to_types tenv)
    = Some (ty, mode) ->
    tag_names ty = [].

Lemma tag_names_unknown (k : flambda_kind) : tag_names (unknown k) = [].
Proof. destruct k as [ | [] | | ]; reflexivity. Qed.

(* The definition of a variable is free of tags where the environment
   is. *)
Lemma defined_tag_free (tenv : Typing_env.t) (x : variable)
    (k : flambda_kind) :
  tag_free tenv -> tag_free (variable_defined tenv x k).
Proof.
  intros Htf n ty mode Hl. unfold variable_defined in Hl.
  rewrite add_variable_definition_lookup in Hl.
  destruct (name_eqb n (Name_var x)).
  - injection Hl as <- _. apply tag_names_unknown.
  - exact (Htf n ty mode Hl).
Qed.

(* An environment that is free of tags asks nothing of a valuation. *)
Lemma tag_free_tags (valuation : env) (tenv : Typing_env.t) :
  tag_free tenv -> tags_of_blocks valuation tenv.
Proof.
  intros Htf n ty mode Hl x w Hx. rewrite (Htf n ty mode Hl) in Hx.
  destruct Hx.
Qed.

(* The definition loses no valuation. *)
Lemma defined_ok (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  typing_env_invariant tenv ->
  tag_free tenv ->
  Typing_env.mem None tenv (Name_var x) = false ->
  forall (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    kind_of_value v = k ->
    typing_env_satisfied_strictly statics ((x, v) :: valuation)
      (variable_defined tenv x k)
    /\ (tags_of_blocks valuation tenv ->
        tags_of_blocks ((x, v) :: valuation) (variable_defined tenv x k)).
Proof.
  intros [Hwf _] Htf Hmem statics valuation v Hsat Hkind. split.
  - exact (add_variable_definition_satisfied_bind (fun _ => False) statics
             valuation tenv x k MM.normal v Hsat
             (well_formed_not_mentioned tenv x Hwf Hmem) Hkind).
  - intros _. apply tag_free_tags. exact (defined_tag_free tenv x k Htf).
Qed.

(* The definition keeps an environment that fits. *)
Lemma defined_kept (tenv : Typing_env.t) (x : variable) (k : flambda_kind) :
  Typing_env.mem None tenv (Name_var x) = false ->
  typing_env_fits tenv ->
  typing_env_kept tenv (variable_defined tenv x k).
Proof.
  intros Hmem Hfits.
  destruct (add_variable_definition_keeps (Meet_env.create tenv) x k
              MM.normal Hfits Hmem) as [Hext Hfits'].
  pose proof (meet_env_extends_tenv _ _ Hext) as Htenv.
  change (tenv_extends tenv (variable_defined tenv x k)) in Htenv.
  split; [exact Hfits' | ]. split; [ | split].
  - intros ty Hty. exact (tenv_extends_type_fits _ _ ty Htenv Hty).
  - exact (proj1 (proj2 (proj2 (proj2 (proj2 Htenv))))).
  - intros n Hn. exact (tenv_extends_mem _ _ n Htenv Hn).
Qed.

Lemma create_tag_free : tag_free Typing_env.create.
Proof. intros n ty mode Hl. destruct n; discriminate Hl. Qed.

Lemma create_fits : typing_env_fits Typing_env.create.
Proof.
  split; [exact create_invariant | ].
  split; [exact create_types_well_formed | ].
  split; [exact create_kinded | ].
  split; [exact create_equations_kinded | ].
  intros _ n ty mode Hl. destruct n; discriminate Hl.
Qed.

(* THE MODEL'S ENVIRONMENT OF THE TOY IS THE EMPTY ONE WITH THE MODEL'S
   VARIABLE DEFINED, and THE PARAMETER IS DEFINED IN IT, from the
   empty one ([params_defined], SimplifyJoinDefineSpec.v): by the
   landed lemmas of one definition after the others
   ([params_defined_nil], [params_defined_snoc],
   SimplifyJoinDefineProofs.v) and the lemmas above. This is of the
   model alone. *)
Lemma tenv0_is_defined : tenv0 = variable_defined Typing_env.create x0 kni.
Proof. reflexivity. Qed.

Lemma create_has_not_x0 :
  Typing_env.mem None Typing_env.create (Name_var x0) = false.
Proof. reflexivity. Qed.

Lemma create_x0_defined :
  params_defined Typing_env.create [x0] [kni] tenv0.
Proof.
  apply
    (params_defined_snoc Typing_env.create Typing_env.create tenv0 [] [] x0
       kni).
  - exact (proj1 create_invariant).
  - exact (params_defined_nil Typing_env.create create_fits).
  - split;
      [exact (defined_kept Typing_env.create x0 kni eq_refl create_fits) | ].
    split;
      [exact
         (defined_ok Typing_env.create x0 kni create_invariant
            create_tag_free eq_refl)
      | ].
    split; [intro sm; reflexivity | intro n; reflexivity].
Qed.

(* Each of the two environments of the model fits, and is kept by
   itself. *)
Lemma menv_fits (defs : list jvar) : typing_env_fits (menv defs).
Proof. destruct defs; [exact create_fits | exact tenv0_fits]. Qed.

Lemma menv_kept (defs : list jvar) :
  typing_env_kept (menv defs) (menv defs).
Proof. exact (kept_refl (menv defs) (menv_fits defs)). Qed.

(* The type of the argument fits the empty environment too: it is the
   alias of a constant. *)
Lemma ty_arg_fits_create : type_fits Typing_env.create ty_arg.
Proof.
  split; [reflexivity | ]. split; [intros x Hx; destruct Hx | ].
  split; [ | intros sm km Hin; destruct Hin].
  intros sm km Hin. destruct Hin as [E | []]. injection E as <- <-.
  reflexivity.
Qed.

(* ======================================================================== *)
(* 7. The laws at the toy                                                   *)
(* ======================================================================== *)

(* THE READINGS FOLLOW THE STATES: THE LAW THAT THE TWO STATEMENTS OF
   THE EQUATIONS TAKE, in the kit's form over a machine
   ([gtype_env_follow],
   SimplifyStateLawsMachineSpec.v), at the toy's codes (the toy has
   no accumulator and no simple: their code is that of the type of
   one value; the code of a bound variable is the toy's). The
   reading of a type held and
   the readings of an environment held are the same at a later
   state: at a reached state the name of an alias held, and every
   name of an environment held, has its entry, and a later table
   keeps the entries. EACH CAN FAIL OF A VALUE THAT IS NOT HELD (not:
   it fails of every such value): the alias of a name that the table
   does not have yet reads as nothing before the name is made and as
   a type after ([joint_reading_of_the_new]). *)
Lemma j_type_follows (s s' : jstate) (ty : jty) :
  gstays jstates s s' -> gheld jstates s ty ->
  r_type (jreadings s') ty = r_type (jreadings s) ty.
Proof.
  intros Hst Hty.
  destruct (j_same_or_ok s s' Hst) as [-> | Hok]; [reflexivity | ].
  pose proof (j_held_ty s ty Hok Hty) as Hi.
  destruct (j_stays_later s s' Hst) as [_ [r E]].
  change (read_ty s' ty = read_ty s ty).
  destruct ty as [ | | | nm]; try reflexivity.
  cbn in Hi. cbn [read_ty].
  rewrite E, (nth_error_app1 (jnames s) r Hi). reflexivity.
Qed.

Lemma j_env_follows (s s' : jstate) (te : jte) (tenv : Typing_env.t) :
  gstays jstates s s' -> gheld jstates s te ->
  (r_env (jreadings s') te tenv <-> r_env (jreadings s) te tenv).
Proof.
  intros Hst Hte.
  destruct (j_same_or_ok s s' Hst) as [-> | Hok]; [apply iff_refl | ].
  pose proof (j_held_te s te Hok Hte) as He.
  pose proof (j_stays_later s s' Hst) as HK.
  cbn. split; intros [_ ->]; (split; [ | reflexivity]).
  - exact He.
  - exact (env_ok_later s s' te HK He).
Qed.

Definition joint_type_env_follow_statement : Prop :=
  gtype_env_follow jo jEl jo1 jEl1 jmachine c_unit c_te c_ty c_unit c_bv
    jstates jreadings.

Theorem joint_type_env_follow : joint_type_env_follow_statement.
Proof.
  constructor.
  - exact j_type_follows.
  - exact j_env_follows.
Qed.

(* THE TWO VIEWS FOLLOW THE STATES. *)
Definition joint_views_follow_statement : Prop :=
  gview_follows jstates jtv /\ gview_follows jstates jtn.

Theorem joint_views_follow : joint_views_follow_statement.
Proof.
  split.
  - intros s s' Hst i d H. destruct (j_stays_later s s' Hst) as [Hv _].
    revert H.
    change
      ((if vidx i <? jvars s then Some (vidx i) else None) = Some d ->
       (if vidx i <? jvars s' then Some (vidx i) else None) = Some d).
    destruct (Nat.ltb_spec (vidx i) (jvars s)) as [L | L];
      [ | intro H; discriminate H].
    intro H.
    destruct (Nat.ltb_spec (vidx i) (jvars s')) as [L' | L'];
      [exact H | lia].
  - intros s s' Hst i d H. destruct (j_stays_later s s' Hst) as [_ [r E]].
    unfold jnames in E. cbn in H |- *. unfold jnames in H |- *. rewrite E.
    rewrite nth_error_app1; [exact H | ].
    apply nth_error_Some. rewrite H. discriminate.
Qed.

(* THE LAWS OF [cstays] OF THE SET, and every call of the list keeps
   the states. *)
Definition joint_stays_laws_statement : Prop := cstays_laws jstates.

Theorem joint_stays_laws : joint_stays_laws_statement.
Proof. exact (creached_stays_laws _ _ _ _ jmachine jcalls jstart jseed). Qed.

Definition joint_calls_keep_statement : Prop :=
  forall (c : jcall) (x : El jEl jEl1 (ccall_in c)),
    jcalls c ->
    ccall_keeps jstates (ccall_in c) (ccall_out c) x (ccall_run c x).

Theorem joint_calls_keep : joint_calls_keep_statement.
Proof. exact (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed). Qed.

(* ======================================================================== *)
(* 8. The four groups of claims at the toy                                  *)
(* ======================================================================== *)

Definition joint_parameter_claims_statement : Prop :=
  gparameter_claims jo jEl jo1 jEl1 jmachine jstates c_bps c_bp c_ks c_kd
    jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name
    j_kind j_raw j_bottom.

Theorem joint_parameter_claims : joint_parameter_claims_statement.
Proof.
  constructor.
  - intros params' n s _ _. unfold gwp. cbn. reflexivity.
  - intros p n s _ _. unfold gwp. cbn. intros x [d [Hd Hx]].
    change
      ((if vidx (bp_var p) <? jvars s then Some (vidx (bp_var p)) else None)
       = Some d)
      in Hd.
    destruct (vidx (bp_var p) <? jvars s); [ | discriminate Hd].
    injection Hd as <-. unfold jvr in Hx. subst x.
    exists (vidx (bp_var p)). split; [ | reflexivity]. cbn.
    rewrite nth_error_app2; [ | lia]. rewrite Nat.sub_diag. reflexivity.
  - intros p n s _ _. unfold gwp. cbn. reflexivity.
  - intros ks k sk Hk n s _ _. unfold gwp. cbn.
    injection Hk as <- _. reflexivity.
  - intros k' n s _ _. unfold gwp. cbn. reflexivity.
Qed.

Definition joint_subkind_claims_statement : Prop :=
  gsubkind_claims jo jEl jo1 jEl1 jmachine jstates c_am c_mw c_ks jreadings
    jsubkind_of JMw64 j_unknown.

Theorem joint_subkind_claims : joint_subkind_claims_statement.
Proof.
  constructor. intros am ks k sk Hk n s _ _. unfold gwp. cbn.
  injection Hk as <- <-. exists (unknown kni).
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [repeat split; intros sm km Hin; destruct Hin | ].
  split; [reflexivity | ].
  intros statics valuation v Hkv _.
  exact (proj2 (unknown_satisfied statics valuation v kni) Hkv).
Qed.

Definition joint_meet_claims_statement : Prop :=
  gmeet_claims jo jEl jo1 jEl1 jmachine jstates c_te c_ty jreadings j_meet.

Theorem joint_meet_claims : joint_meet_claims_statement.
Proof.
  constructor.
  - intros te ty1 ty2 tenv t1 t2 n s _ _. unfold gwp. cbn.
    intros (Hte & Ht1 & Ht2 & Hwf) ty te' E.
    destruct (j_meet_ok_is te te' ty1 ty2 ty E) as [-> ->].
    exists tenv, t2. split; [exact Hte | ]. split; [exact Ht2 | ].
    intros statics valuation v (Hvalid & Hsat & Htags & Htags1 & Htags2)
      Hv1 Hv2.
    exists valuation.
    split; [exact (extended_refl tenv valuation) | ].
    split; [exact Hsat | split; [exact Hv2 | ]].
    split; [exact Htags | exact Htags2].
  - intros te ty1 ty2 tenv t1 t2 n s _ _. unfold gwp. cbn.
    intros (_ & Ht1 & Ht2 & _) E statics valuation v _ [Hv1 Hv2].
    destruct (j_meet_bottom_is te ty1 ty2 E) as [-> | ->].
    + injection Ht1 as <-.
      exact (bottom_satisfied statics valuation v kni Hv1).
    + injection Ht2 as <-.
      exact (bottom_satisfied statics valuation v kni Hv2).
Qed.

Definition joint_equation_claims_statement : Prop :=
  gequation_claims jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty jreadings
    jtn jnr j_add.

Theorem joint_equation_claims : joint_equation_claims_statement.
Proof.
  constructor. intros te nm ty tenv n t fuel s _ _. unfold gwp. cbn.
  intros (Hte & Hnm & Hty & Hfits & Htfits). exists tenv.
  split.
  - destruct Hte as [He ->]. split; [ | reflexivity].
    split; [ | exact He].
    destruct Hnm as [d [Hd _]]. cbn in Hd |- *.
    apply nth_error_Some. rewrite Hd. discriminate.
  - split; [ | intro sm; reflexivity].
    intros statics valuation w Hvalid Hsat Htags Httags Hw Hsatw.
    exists valuation.
    split; [exact (extended_refl tenv valuation) | ].
    split; [exact Hsat | exact Htags].
Qed.

(* ======================================================================== *)
(* 9. The two nests at the toy                                              *)
(* ======================================================================== *)

(* The two nests of the equations, at the toy's machine, states,
   codes, readings and calls. *)
Definition jloop_asks (te : jte) (params : list jbp) (tys : list jty)
    (s0 : jstate) : Prop :=
  gloop_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bp c_nm c_ks
    c_kd c_mw c_am unit unit jbv jreadings j_name j_kind j_useful j_raw
    j_width JMw64 j_unknown j_meet j_bottom j_add te params tys s0.

Definition jloop_adds (te : jte) (params : list jbp) (tys : list jty)
    (s0 : jstate) : Prop :=
  gloop_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bp
    c_nm c_ks c_kd c_mw c_am unit unit jbv jreadings j_name j_kind j_useful
    j_raw j_width j_unknown j_meet j_bottom j_add te params tys s0.

(* A state that follows the state after a name was made has a name. *)
Lemma j_nonempty_after (nv : nat) (names : list nat) (s' : jstate)
    (v : nat) :
  gstays jstates (nv, names ++ [v]) s' -> snd s' <> [].
Proof.
  intros H E. destruct (j_stays_later _ _ H) as [_ [r Hr]].
  unfold jnames in Hr. cbn [snd] in Hr. rewrite E in Hr.
  destruct names; discriminate Hr.
Qed.

(* What the toy's meet and equation keep, and that they add no name:
   an environment of the toy and the one that an equation answers
   from it read as the same environment of the model, and the meet
   answers the environment given. WHAT THE MEET KEEPS IS OF AN
   ENVIRONMENT THAT DEFINES A VARIABLE: every type of the toy that
   reads, reads as a type that fits the model's environment with the
   variable, of one kind; the alias of the model's variable does not
   fit the empty one. *)
Lemma j_meet_keeps (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  te_defs te <> [] ->
  gmeet_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty unit unit
    jbv jreadings j_meet te ty1 ty2 s0.
Proof.
  intros Hd n s _ _ _. unfold gwp. cbn.
  intros ty te' tenv tenv' t1 t E [_ ->] [_ ->] H1 H2.
  destruct (j_meet_ok_is te te' ty1 ty2 ty E) as [_ ->].
  destruct (read_ty_sound s ty1 t1 H1) as [_ K1].
  destruct (read_ty_sound s ty t H2) as [F2 K2].
  destruct (te_defs te) as [ | v defs]; [exfalso; exact (Hd eq_refl) | ].
  split; [exact tenv0_kept | ]. split; [exact F2 | ].
  rewrite K1. exact K2.
Qed.

Lemma j_equation_keeps (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
    jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn. intros tenv tenv' [_ ->] [_ ->].
  exact (menv_kept (te_defs te)).
Qed.

(* THE TWO PREMISES OF THE SIMPLES HOLD OF THE TOY'S MEET AND OF ITS
   EQUATION, of each reading: an environment of the toy and the one
   that the call answers read as the same environment of the model. *)
Lemma j_meet_terms (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  gmeet_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty jreadings
    j_meet te ty1 ty2 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros tenv t1 t2 [[_ ->] _] ty te' tenv' t E [_ ->] _.
  destruct (j_meet_ok_is te te' ty1 ty2 ty E) as [_ ->].
  intro x. reflexivity.
Qed.

Lemma j_equation_terms (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
    jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros tenv tenv' t [_ ->] _ _ _ [_ ->] x. reflexivity.
Qed.

Lemma j_meet_adds (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  gmeet_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty unit
    unit jbv jreadings j_meet te ty1 ty2 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros ty te' tenv tenv' E [_ ->] [_ ->].
  destruct (j_meet_ok_is te te' ty1 ty2 ty E) as [_ ->].
  exact (no_new_refl (menv (te_defs te))).
Qed.

Lemma j_equation_adds (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty
    c_nm unit unit jbv jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn. intros tenv tenv' [_ ->] [_ ->].
  exact (no_new_refl (menv (te_defs te))).
Qed.

(* THE FIRST NEST HOLDS AT THE TOY, OF EVERY ENVIRONMENT THAT DEFINES A
   VARIABLE, of all parameters and types, anchored at any state:
   level by level. THE LEVEL OF THE WIDTH
   NEEDS ITS ANCHOR: the state at which the width is asked follows the
   state after the name of the parameter was made, so its table has a
   name ([j_nonempty_after]). *)
Lemma jloop_asks_holds (params : list jbp) :
  forall (tys : list jty) (te : jte) (s0 : jstate),
    te_defs te <> [] -> jloop_asks te params tys s0.
Proof.
  unfold jloop_asks.
  induction params as [ | param params IH]; intros tys te s0 Hd;
    [destruct tys; exact I | ].
  destruct tys as [ | ty tys]; [exact I | ].
  cbn [gloop_asks_calls].
  assert
    (Hstep :
      forall (te1 : jte) (nm : jnm) (ty1 : jty) (sa : jstate),
        te_defs te1 <> [] ->
        gequation_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
          jreadings j_add te1 nm ty1 sa
        /\ gequation_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm
             c_ty jreadings j_add te1 nm ty1 sa
        /\ glater_ok jstates sa (te1, nm, ty1) (j_add te1 nm ty1)
             (fun _ te' sb =>
                gloop_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty
                  c_bp c_nm c_ks c_kd c_mw c_am unit unit jbv jreadings
                  j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet
                  j_bottom j_add te' params tys sb)).
  { intros te1 nm ty1 sa Hd1.
    split; [exact (j_equation_keeps te1 nm ty1 sa) | ].
    split; [exact (j_equation_terms te1 nm ty1 sa) | ].
    intros n s _ _ _. unfold gwp. cbn.
    exact (IH tys (Jte (te_defs te1) ((nm, ty1) :: te_eqs te1)) s Hd1). }
  intros n [nv names] _ _ _. unfold gwp. cbn.
  intros n1 s1 _ Hst1 _. unfold gwp. cbn.
  intros n2 s2 _ Hst2 _. unfold gwp. cbn.
  destruct (bp_ks param).
  - exact (Hstep te _ ty s2 Hd).
  - intros n3 s3 _ Hst3 _. unfold gwp. cbn.
    intros n4 s4 _ Hst4 _.
    assert (Hne : snd s4 <> []).
    { apply (j_nonempty_after nv names s4 (vidx (bp_var param))).
      exact
        (j_stays_trans _ _ _
           (j_stays_trans _ _ _ (j_stays_trans _ _ _ Hst1 Hst2) Hst3) Hst4). }
    destruct s4 as [nv4 [ | a names4]]; [exfalso; exact (Hne eq_refl) | ].
    unfold gwp. cbn. split; [reflexivity | ].
    intros n5 s5 _ _ _. unfold gwp. cbn.
    split; [exact (j_meet_keeps te TUnknown ty s5 Hd) | ].
    split; [exact (j_meet_terms te TUnknown ty s5) | ].
    intros n6 s6 _ _ _. unfold gwp. cbn.
    destruct ty as [ | | | nm]; cbn.
    + exact (Hstep te _ TArg s6 Hd).
    + exact (Hstep te _ TUnknown s6 Hd).
    + intros n7 s7 _ _ _. unfold gwp. cbn.
      exact (Hstep te _ TBottom s7 Hd).
    + exact (Hstep te _ (TAlias nm) s6 Hd).
Qed.

(* THE SECOND NEST HOLDS AT THE TOY, of every environment. *)
Lemma jloop_adds_holds (params : list jbp) :
  forall (tys : list jty) (te : jte) (s0 : jstate),
    jloop_adds te params tys s0.
Proof.
  unfold jloop_adds.
  induction params as [ | param params IH]; intros tys te s0;
    [destruct tys; exact I | ].
  destruct tys as [ | ty tys]; [exact I | ].
  cbn [gloop_adds_no_name_calls].
  assert
    (Hstep :
      forall (te1 : jte) (nm : jnm) (ty1 : jty) (sa : jstate),
        gequation_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te
          c_ty c_nm unit unit jbv jreadings j_add te1 nm ty1 sa
        /\ glater_ok jstates sa (te1, nm, ty1) (j_add te1 nm ty1)
             (fun _ te' sb =>
                gloop_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates
                  c_te c_ty c_bp c_nm c_ks c_kd c_mw c_am unit unit jbv
                  jreadings j_name j_kind j_useful j_raw j_width j_unknown
                  j_meet j_bottom j_add te' params tys sb)).
  { intros te1 nm ty1 sa. split; [exact (j_equation_adds te1 nm ty1 sa) | ].
    intros n s _ _ _. unfold gwp. cbn. exact (IH tys _ s). }
  intros n s _ _ _. unfold gwp. cbn.
  intros n1 s1 _ _ _. unfold gwp. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn.
  destruct (bp_ks param).
  - exact (Hstep te _ ty s2).
  - intros n3 s3 _ _ _. unfold gwp. cbn.
    intros n4 s4 _ _ _. unfold gwp. cbn.
    intros n5 s5 _ _ _. unfold gwp. cbn.
    split; [exact (j_meet_adds te TUnknown ty s5) | ].
    intros n6 s6 _ _ _. unfold gwp. cbn.
    destruct ty as [ | | | nm]; cbn.
    + exact (Hstep te _ TArg s6).
    + exact (Hstep te _ TUnknown s6).
    + intros n7 s7 _ _ _. unfold gwp. cbn.
      exact (Hstep te _ TBottom s7).
    + exact (Hstep te _ (TAlias nm) s6).
Qed.

(* ======================================================================== *)
(* 10. The model's side of the start, and the laws of what is held          *)
(* ======================================================================== *)

(* The model's side of the start: the one parameter is the variable
   [x0], of the kind of the naked immediates with a subkind that says
   anything; its argument is the constant. *)
Definition jkinds0 : list (flambda_kind * param_subkind) :=
  [(kni, (false, Subkind_anything))].

(* (i) THE LAWS OF WHAT IS HELD, at the toy's states and types: by
   computation. *)
Definition joint_held_laws_statement : Prop :=
  forall s : jstate,
    gheld jstates s tt
    /\ (forall b : bool, gheld jstates s b)
    /\ (forall (te : jte) (nm : jnm),
          gheld jstates s (te, nm)
          <-> gheld jstates s te /\ gheld jstates s nm)
    /\ gheld jstates s (@nil jty)
    /\ (forall (ty : jty) (l : list jty),
          gheld jstates s (ty :: l)
          <-> gheld jstates s ty /\ gheld jstates s l)
    /\ gheld jstates s (@None jam)
    /\ (forall a : jam, gheld jstates s (Some a) <-> gheld jstates s a)
    /\ (forall (a b : jcode) (x : El jEl jEl1 a) (y : El jEl jEl1 b),
          cheld jstates (c_pair a b) s (x, y)
          <-> cheld jstates a s x /\ cheld jstates b s y).

Theorem joint_held_laws : joint_held_laws_statement.
Proof.
  intro s.
  pose proof (cheld_laws _ _ _ _ jmachine jstates s)
    as (_ & _ & _ & _ & _ & H & _).
  split; [exact I | split; [intro b; exact I | ]].
  split; [intros te nm; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intros ty l; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intro a; split; intro Hv; exact Hv | exact H].
Qed.

(* ======================================================================== *)
(* 10a. The variable is made, then the parameter and the parameters         *)
(* ======================================================================== *)

(* What is seeded is held at the first state. *)
Lemma j_held_te0 : gheld jstates jfirst jte0.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_te) jfirst jte0 (conj eq_refl eq_refl)).
Qed.

Lemma j_held_targ : gheld jstates jfirst TArg.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_ty) jfirst TArg (conj eq_refl eq_refl)).
Qed.

Lemma j_held_useful : gheld jstates jfirst KUseful.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_ks) jfirst KUseful (conj eq_refl eq_refl)).
Qed.

(* The maker of a variable, from the first state, and the two
   constructors at the state after: each from a state of the set that
   holds its input. *)
Lemma j_path0 :
  gok jstates jsv /\ gstays jstates jfirst jsv
  /\ gheld jstates jsv jv0 /\ gheld jstates jsv KUseful
  /\ gheld jstates jsv jp0 /\ gheld jstates jsv jparams0
  /\ gheld jstates jsv jte0 /\ gheld jstates jsv TArg.
Proof.
  destruct (j_returns_held (jmk c_unit c_var j_new_var) tt 0 jfirst jsv jv0
              ltac:(in_jcalls) j_ok_first I eq_refl)
    as (Hok & Hv & Hg & Hst).
  pose proof (Hg c_ks KUseful j_held_useful) as Hks.
  pose proof (Hg c_te jte0 j_held_te0) as Hte.
  pose proof (Hg c_ty TArg j_held_targ) as Hty.
  destruct (j_returns_held
              (jmk (c_pair c_var c_ks) c_bp
                 (fun p => j_mk_param (fst p) (snd p)))
              (jv0, KUseful) 0 jsv jsv jp0 ltac:(in_jcalls) Hok
              (conj Hv Hks) eq_refl)
    as (_ & Hp & _ & _).
  destruct (j_returns_held (jmk (c_list c_bp) c_bps j_mk_params) [jp0] 0 jsv
              jsv jparams0 ltac:(in_jcalls) Hok (conj Hp I) eq_refl)
    as (_ & Hps & _ & _).
  split; [exact Hok | split; [exact Hst | split; [exact Hv | ]]].
  split; [exact Hks | split; [exact Hp | split; [exact Hps | ]]].
  split; [exact Hte | exact Hty].
Qed.

Lemma j_ok_sv : gok jstates jsv.
Proof. exact (proj1 j_path0). Qed.

Lemma j_held_te0_sv : gheld jstates jsv jte0.
Proof. destruct j_path0 as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.

Lemma j_held_start : gheld jstates jsv (jte0, jparams0, [TArg]).
Proof.
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & Hte & Hty).
  split; [split; [exact Hte | exact Hps] | ].
  split; [exact Hty | exact I].
Qed.

(* (a) AND (b), THE NATIVE FORM, FOR THE READINGS OF THE PARAMETERS. The
   three readings of the parameters ([r_params], [r_param_id],
   [r_param_ks]: [jparams]) ARE OF NO STATE, and the first two answer
   values of the toy. For them (a) and (b) say:
   - A CALL OF THE LIST, RUN FROM A STATE OF THE SET THAT HOLDS ITS
     INPUT, ANSWERS AN IDENTIFIER THAT DID NOT READ BEFORE AND READS
     AFTER: the maker of a variable, from the first state, answers
     the variable 0; the view of the variables does not read it at
     the first state and reads it, at the state after, as the model's
     variable [x0].
   - AT THE STATE BEFORE, the variable, the parameter that carries it
     and the parameters that have that parameter ARE NOT HELD (by the
     invariant).
   - AT THE STATE AFTER, the two constructors answer, at that same
     state, the parameter and the parameters, WHICH ARE HELD THERE;
     and [r_param_id] ANSWERS, OF THAT PARAMETER, THE NEW VARIABLE,
     and [r_params], of those parameters, the list that has that
     parameter.
   [r_param_ks] answers a kind with a subkind, which carries no
   variable and no name: it is not a carrier. *)
Definition joint_variable_made_statement : Prop :=
  gok jstates jfirst /\ gheld jstates jfirst tt
  /\ gnew_at jtv jfirst jv0
  /\ ~ gheld jstates jfirst jv0 /\ ~ gheld jstates jfirst jp0
  /\ ~ gheld jstates jfirst jparams0
  /\ m_run jmachine _ (j_new_var tt) 0 jfirst = GReturned jv0 jsv
  /\ gok jstates jsv /\ gstays jstates jfirst jsv /\ gheld jstates jsv jv0
  /\ greads_at jtv jvr jsv jv0 x0
  /\ gheld jstates jsv (jv0, KUseful)
  /\ m_run jmachine _ (j_mk_param jv0 KUseful) 0 jsv = GReturned jp0 jsv
  /\ gheld jstates jsv jp0
  /\ gheld jstates jsv [jp0]
  /\ m_run jmachine _ (j_mk_params [jp0]) 0 jsv = GReturned jparams0 jsv
  /\ gheld jstates jsv jparams0
  /\ r_param_id jparams jp0 = jv0
  /\ r_params jparams jparams0 = [jp0].

Theorem joint_variable_made : joint_variable_made_statement.
Proof.
  destruct j_path0 as (Hok & Hst & Hv & Hks & Hp & Hps & _ & _).
  split; [exact j_ok_first | split; [exact I | split; [reflexivity | ]]].
  split.
  { intro H. pose proof (j_held_var jfirst jv0 j_ok_first H) as L.
    cbn in L. lia. }
  split.
  { intro H. pose proof (j_held_bp jfirst jp0 j_ok_first H) as L.
    cbv in L. lia. }
  split.
  { intro H. pose proof (j_held_bps jfirst jparams0 j_ok_first H) as [L _].
    cbv in L. lia. }
  split; [reflexivity | split; [exact Hok | split; [exact Hst | ]]].
  split; [exact Hv | split; [exists 0; split; reflexivity | ]].
  split; [exact (conj Hv Hks) | split; [reflexivity | split; [exact Hp | ]]].
  split; [exact (conj Hp I) | split; [reflexivity | split; [exact Hps | ]]].
  split; reflexivity.
Qed.

(* ======================================================================== *)
(* 10b. What the equations take of the laws and of the claims               *)
(* ======================================================================== *)

(* WHAT BOTH STATEMENTS OF THE EQUATIONS TAKE OF THE LAWS AND OF THE
   CLAIMS, at the toy. THE CALLER HANDS IT ON. *)
Lemma joint_groups :
  gequations_groups jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv jvar nat nat jreadings
    jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name j_kind
    j_raw JMw64 j_unknown j_meet j_bottom j_add.
Proof.
  split; [exact joint_type_env_follow | ].
  split; [exact (proj1 joint_views_follow) | ].
  split; [exact (proj2 joint_views_follow) | ].
  split; [exact joint_meet_claims | ].
  split.
  { exact
      (gequation_claims_give_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         joint_equation_claims). }
  split; [exact joint_subkind_claims | exact joint_parameter_claims].
Qed.

(* ======================================================================== *)
(* 11. What the caller adds: the readings of a text, the claims, the laws   *)
(* ======================================================================== *)

(* THE THREE READINGS OF A TEXT, AT THE TOY, ARE OF NO STATE: each
   answers a part of a value of the toy (the typing environment of
   an environment; the environment and the types of a use). THEIR
   ANSWERS ARE VALUES OF THE TOY THAT CAN CARRY AN IDENTIFIER. *)
Definition jde_te (s : jstate) (d : jde) : jte := de_te_of d.
Definition ju_env (s : jstate) (u : juse) : jde := use_env u.
Definition ju_tys (s : jstate) (u : juse) : list jty := use_tys u.

(* THE TWO CLAIMS OF THE PARTS OF A USE. *)
Definition joint_parts_claims_statement : Prop :=
  guse_parts_claims jo jEl jo1 jEl1 jmachine jstates c_ty c_de c_use ju_env
    ju_tys j_env_at_use j_arg_types.

Theorem joint_parts_claims : joint_parts_claims_statement.
Proof.
  constructor; intros use n s _ _; unfold gwp; cbn; reflexivity.
Qed.

(* THE FIVE LAWS OF THE READINGS OF A TEXT. The two that say "follows
   the states" hold because the readings are of no state. The three
   that say "gives a value held": the part is answered, at the same
   state, by a call of the list (the projection of the typing
   environment; the two calls on a use). *)
Definition joint_text_laws_statement : Prop :=
  guse_text_laws jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_de c_use jde_te
    ju_env ju_tys.

Theorem joint_text_laws : joint_text_laws_statement.
Proof.
  constructor.
  - intros s s' d _ _. reflexivity.
  - intros s s' u _ _. reflexivity.
  - intros s d Hok Hd.
    exact
      (proj1
         (proj2
            (j_returns_held (jmk c_de c_te j_de_te) d 0 s s (de_te_of d)
               ltac:(in_jcalls) Hok Hd eq_refl))).
  - intros s u Hok Hu.
    exact
      (proj1
         (proj2
            (j_returns_held (jmk c_use c_de j_env_at_use) u 0 s s (use_env u)
               ltac:(in_jcalls) Hok Hu eq_refl))).
  - intros s u Hok Hu.
    exact
      (proj1
         (proj2
            (j_returns_held (jmk c_use (c_list c_ty) j_arg_types) u 0 s s
               (use_tys u) ltac:(in_jcalls) Hok Hu eq_refl))).
Qed.

(* THE REPLAY HISTORY KEEPS THE TYPING ENVIRONMENT (the call changes
   the state: it makes a variable). *)
Definition joint_replay_keeps_statement : Prop :=
  gwith_replay_keeps_te jo jEl jo1 jEl1 jmachine jstates c_te c_de c_rh
    jde_te j_with_replay.

Theorem joint_replay_keeps : joint_replay_keeps_statement.
Proof. intros replay denv n s _ _. unfold gwp. cbn. reflexivity. Qed.

(* THE OWED STATEMENT OF THE DEFINITION OF THE PARAMETERS, SUPPLIED AT
   THE TOY ([gdefine_params_gives], SimplifyJoinUseEnvPremiseSpec.v).
   IT IS NOT THE STATEMENT ABOUT THE COMPILER'S FUNCTION: it is of the
   toy's definition, which returns only of no parameter and of the
   one parameter of the variable 0 in an environment that defines no
   variable. Of no parameter the environment is the one given. Of
   that parameter: the environment given reads as the empty one of
   the model (it defines no variable), the parameter reads, through
   the view of the variables, as the model's variable, and the
   environment answered reads as the model's environment in which
   THAT VARIABLE IS DEFINED ([create_x0_defined], of the model
   alone). *)
Definition joint_define_gives_statement : Prop :=
  gdefine_params_gives jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_ks c_unit c_unit c_bv c_de jvar nat jreadings jparams jtv jvr
    jsubkind_of jde_te j_define.

Theorem joint_define_gives : joint_define_gives_statement.
Proof.
  intros denv params' tenv params kinds Hfits Hnodup Hfresh n s Hok
    [Hread [Hp Hk]] Hheld.
  unfold gwp.
  change (m_run jmachine _ (j_define false denv params') n s)
    with (j_define false denv params' n s).
  unfold j_define, j_define_answer.
  destruct params' as [[ | p [ | p2 l]]]; cbn [bps_list];
    [ | | exact I].
  - cbn in Hp, Hk. inversion Hp. inversion Hk. subst.
    exists tenv. split; [exact Hread | exact (params_defined_nil tenv Hfits)].
  - destruct denv as [[[ | v defs] eqs] r]; cbn [de_te_of te_defs];
      [ | exact I].
    destruct p as [[[ | i]] ks]; cbn [bp_var vidx]; [ | exact I].
    cbn in Hk, Hread.
    change
      (Forall2 (fun p x => greads_at jtv jvr s (bp_var p) x)
         [Jbp (Jvar 0) ks] params)
      in Hp.
    inversion Hp as [ | p0 x l0 l1 [d [Hd Hx]] Hrest]. subst.
    inversion Hrest. subst.
    inversion Hk as [ | p1 k l2 l3 Hk1 Hkrest]. subst.
    inversion Hkrest. subst.
    change ((if 0 <? jvars s then Some 0 else None) = Some d) in Hd.
    destruct (0 <? jvars s); [ | discriminate Hd].
    injection Hd as <-. unfold jvr in Hx. subst x.
    injection Hk1 as <-.
    destruct Hread as [He ->].
    exists tenv0. split; [split; [exact He | reflexivity] | ].
    exact create_x0_defined.
Qed.

(* THE FOUR CALLS OF THE CALLER BEFORE THE EQUATIONS KEEP THE STATES:
   each is a call of the list. *)
Lemma j_call_keeps_g (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s : jstate) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  gwp jmachine (ccall_run c x)
    (fun a s' =>
       gok jstates s' /\ cheld jstates (ccall_out c) s' a
       /\ cgrows jstates s s' /\ gstays jstates s s')
    (fun _ s' =>
       gok jstates s' /\ True /\ cgrows jstates s s' /\ gstays jstates s s')
    n s.
Proof.
  intros Hc Hok Hx. pose proof (joint_calls_keep c x Hc n s Hok Hx) as H.
  unfold gwp in *.
  destruct (m_run jmachine _ (ccall_run c x) n s) as [a s' | e s' | ];
    [exact H | | exact I].
  destruct H as [H1 [H2 H3]]. exact (conj H1 (conj I (conj H2 H3))).
Qed.

Definition joint_use_calls_keep_statement : Prop :=
  guse_calls_keep jo jEl jo1 jEl1 jmachine jstates c_ty c_bps c_de c_use c_rh
    j_env_at_use j_arg_types j_with_replay j_define.

Theorem joint_use_calls_keep : joint_use_calls_keep_statement.
Proof.
  split; [ | split; [ | split]].
  - intros use n s.
    exact
      (j_call_keeps_g (jmk c_use c_de j_env_at_use) use n s ltac:(in_jcalls)).
  - intros use n s.
    exact
      (j_call_keeps_g (jmk c_use (c_list c_ty) j_arg_types) use n s
         ltac:(in_jcalls)).
  - intros replay denv n s.
    exact
      (j_call_keeps_g
         (jmk (c_pair (c_option (c_pair c_rh c_bool)) c_de) c_de
            (fun p => j_with_replay (fst p) (snd p)))
         (replay, denv) n s ltac:(in_jcalls)).
  - intros denv params' n s Hok [Hd Hp].
    exact
      (j_call_keeps_g
         (jmk (c_pair (c_pair c_bool c_de) c_bps) c_de
            (fun p => j_define (fst (fst p)) (snd (fst p)) (snd p)))
         (false, denv, params') n s ltac:(in_jcalls) Hok
         (conj (conj I Hd) Hp)).
Qed.

(* ======================================================================== *)
(* 12. The start of the caller, and its premise up to the equations         *)
(* ======================================================================== *)

(* THE INPUTS OF THE CALLER AT THE TOY: no history; the parameters of
   the variable that the maker made ([jparams0]); the use whose
   environment has the empty typing environment and whose one
   argument has the type of the argument. And what the calls of the
   caller answer of them: the environment with its history set, and
   THE ENVIRONMENT IN WHICH THE PARAMETER IS DEFINED, whose typing
   environment defines the variable of the parameter. THE STATE AT
   WHICH THE EQUATIONS ARE CALLED ([jsw]) IS NOT THE STATE OF THE START
   ([jsv]): the setting of the history made a variable. *)
Definition jsw : jstate := (2, []).
Definition jde0 : jde := Jde jte0 false.
Definition juse0 : juse := Juse jde0 [TArg] true.
Definition jde1 : jde := Jde jte0 true.
Definition jte2 : jte := Jte [jv0] [].
Definition jde2 : jde := Jde jte2 true.

(* The two constructors, at the state after the variable was made:
   the environment and the use are held there. *)
Lemma j_path_use : gheld jstates jsv jde0 /\ gheld jstates jsv juse0.
Proof.
  destruct j_path0 as (Hok & _ & _ & _ & _ & _ & Hte & Hty).
  destruct (j_returns_held (jmk c_te c_de j_mk_denv) jte0 0 jsv jsv jde0
              ltac:(in_jcalls) Hok Hte eq_refl)
    as (_ & Hd & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_de (c_list c_ty)) c_bool) c_use
                 (fun p => j_mk_use (fst (fst p)) (snd (fst p)) (snd p)))
              (jde0, [TArg], true) 0 jsv jsv juse0 ltac:(in_jcalls) Hok
              (conj (conj Hd (conj Hty I)) I) eq_refl)
    as (_ & Hu & _ & _).
  exact (conj Hd Hu).
Qed.

(* The nest of the caller, at the toy's machine, states, codes,
   readings and calls. *)
Definition juse_asks (replay : option (jrh * bool)) (params' : jbps)
    (use : juse) (s0 : jstate) : Prop :=
  guse_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp c_nm
    c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh jvar jreadings
    jparams jde_te j_name j_kind j_useful j_raw j_width JMw64 j_unknown
    j_meet j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
    replay params' use s0.

(* THE NEST OF THE CALLER HOLDS AT THE TOY, of the use and of the
   parameters of the start, of any history, anchored at any state:
   the four calls answer the
   environment of the use, that environment with its history set,
   THE ENVIRONMENT THAT DEFINES THE VARIABLE OF THE PARAMETER, and the
   types of the use; and the two nests of the equations hold of the
   typing environment of that environment ([jloop_asks_holds], which
   asks an environment that defines a variable; [jloop_adds_holds]).
   THE TWO NESTS OF THE EQUATIONS ARE PROVED OF THE TOY'S CALLS, AT
   THIS LEVEL OF THE CALLER'S NEST: at the toy they are supplied, as
   the caller of the caller would have to supply them. *)
Lemma juse_asks_holds (replay : option (jrh * bool)) (s0 : jstate) :
  juse_asks replay jparams0 juse0 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros n1 s1 _ _ _. unfold gwp. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn.
  intros n3 s3 _ _ _. unfold gwp. cbn.
  split.
  - exact
      (jloop_asks_holds [jp0] [TArg] jte2 s3
         (fun E : te_defs jte2 = [] => nil_cons (eq_sym E))).
  - exact (jloop_adds_holds [jp0] [TArg] jte2 s3).
Qed.

(* THE START CONDITION OF THE CALLER, AT THE STATE AFTER THE VARIABLE WAS
   MADE: the typing environment of the environment of the use reads
   as THE EMPTY ENVIRONMENT OF THE MODEL; its type reads as the alias
   of the argument; the parameter reads as the model's variable,
   through the view that reads the new variable there; the inputs
   fit (the empty environment fits and does not know the model's
   variable; the argument, a constant, may occur in terms; the type
   fits it); and the nest. *)
Definition joint_use_start_statement : Prop :=
  guse_env_start jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp c_nm
    c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh jvar nat
    jreadings jparams jtv jvr jsubkind_of jde_te ju_env ju_tys j_name j_kind
    j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom j_add
    j_env_at_use j_arg_types j_with_replay j_define None jparams0 juse0
    Typing_env.create [arg0] [x0] jkinds0 jsv.

Theorem joint_use_start : joint_use_start_statement.
Proof.
  split; [split; [exact I | reflexivity] | ].
  split.
  { constructor; [ | constructor]. exists ty_arg. split; reflexivity. }
  split.
  { split.
    - constructor; [ | constructor]. exists 0. split; reflexivity.
    - constructor; [reflexivity | constructor]. }
  split; [ | exact (juse_asks_holds None jsv)].
  split; [exact create_fits | ].
  split; [constructor; [intros [] | constructor] | ].
  split; [constructor; [reflexivity | constructor] | ].
  split; [constructor; [reflexivity | constructor] | ].
  constructor; [ | constructor]. intros t Ht. injection Ht as <-.
  split; [exact ty_arg_fits_create | reflexivity].
Qed.

(* WHAT THE CALLER TAKES OF THE LAWS AND OF THE CLAIMS, at the toy: what
   the equations take, and what the caller adds. *)
Lemma joint_use_groups :
  guse_env_groups jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp c_nm
    c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh jvar nat nat
    jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of jde_te ju_env
    ju_tys j_to_list j_name j_kind j_raw JMw64 j_unknown j_meet j_bottom
    j_add j_env_at_use j_arg_types j_with_replay j_define.
Proof.
  split; [exact joint_groups | ].
  split; [exact joint_parts_claims | ].
  split; [exact joint_text_laws | ].
  split; [exact joint_replay_keeps | exact joint_define_gives].
Qed.

(* THE PREMISE OF THE CALLER OF BEFORE, UP TO THE EQUATIONS
   ([guse_env_premise], SimplifyJoinUseEnvPremiseSpec.v: the
   definition whose instance at the machine of the text is ONE
   CONJUNCT of the packaged premise of the statement of the caller;
   the other is the guarded form of a claim of text,
   [guse_map_runs_function]), AT THE TOY, for the inputs of the
   start, AT THE STATE AFTER THE VARIABLE WAS MADE. IT HOLDS. Here it
   is proved by hand, as in the Example of the caller; it is derived
   from the premise with the definition in the section 22. *)
Definition joint_use_premise_statement : Prop :=
  guse_env_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh jvar nat
    nat jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of jde_te ju_env
    ju_tys j_to_list j_name j_kind j_useful j_raw j_width JMw64 j_unknown
    j_meet j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
    None jparams0 juse0 Typing_env.create [arg0] [x0] jkinds0 jsv.

Theorem joint_use_premise : joint_use_premise_statement.
Proof.
  split; [exact joint_use_groups | ].
  split; [exact j_ok_sv | ].
  split; [ | exact joint_use_start].
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & _ & _).
  destruct j_path_use as [_ Hu].
  exact (conj (conj I Hps) Hu).
Qed.

(* THE CALLER'S PREMISE UP TO THE EQUATIONS IS FALSE AT THE FIRST STATE,
   of those parameters, whatever the use and the model's side: the
   variable of the parameter does not read there. The premise holds
   at the later start BECAUSE the variable was made. *)
Definition joint_use_premise_false_before_statement : Prop :=
  forall (replay : option (jrh * bool)) (use : juse)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)),
    ~ guse_env_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
        c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh jvar
        nat nat jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of
        jde_te ju_env ju_tys j_to_list j_name j_kind j_useful j_raw j_width
        JMw64 j_unknown j_meet j_bottom j_add j_env_at_use j_arg_types
        j_with_replay j_define replay jparams0 use tenv_use args params
        kinds jfirst.

Theorem joint_use_premise_false_before :
  joint_use_premise_false_before_statement.
Proof.
  intros replay use tenv_use args params kinds
    (_ & _ & _ & (_ & _ & [Hp _] & _)).
  inversion Hp as [ | p x l l' [d [Hd _]] _]. discriminate Hd.
Qed.

(* ======================================================================== *)
(* 13. The premise of the equations, derived at the state of their call     *)
(* ======================================================================== *)

(* THE FOUR CALLS OF THE CALLER RETURN, from the state of the start, one
   after the other: the environment of the use, at that state; that
   environment with its history set, AT A LATER STATE ([jsw]: a
   variable was made); then, at that later state, THE ENVIRONMENT IN
   WHICH THE PARAMETER IS DEFINED, and the types of the use. *)
Definition joint_use_runs_statement : Prop :=
  m_run jmachine _ (j_env_at_use juse0) 0 jsv = GReturned jde0 jsv
  /\ m_run jmachine _ (j_with_replay None jde0) 0 jsv = GReturned jde1 jsw
  /\ m_run jmachine _ (j_define false jde1 jparams0) 0 jsw
     = GReturned jde2 jsw
  /\ m_run jmachine _ (j_arg_types juse0) 0 jsw = GReturned [TArg] jsw
  /\ jsw <> jsv.

Theorem joint_use_runs : joint_use_runs_statement.
Proof.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [reflexivity | intro E; discriminate E].
Qed.

(* THE WHOLE PREMISE OF THE SECOND STATEMENT OF THE EQUATIONS
   ([gequations_names_premise], which has that of the first), AT THE
   STATE OF THEIR CALL ([jsw], NOT THE STATE OF THE START), FOR THE
   TYPING ENVIRONMENT OF THE ENVIRONMENT THAT THE DEFINITION ANSWERED:
   DERIVED, BY THE THEOREM OF THE
   COMPOSITION ([guse_gives_equations_premise],
   SimplifyJoinUseEnvPremiseLemmas.v), from the caller's premise up to
   the equations ([joint_use_premise]), the laws of [stays] of the
   set, the keeping of the four calls and the four runs. IT IS NOT
   PROVED AGAIN BY HAND. The theorem gives an environment of the
   model in which the
   parameter is defined; at the toy it is the model's environment
   with the variable (the reading of the toy's environment says
   which). *)
Definition joint_callee_premise_derived_statement : Prop :=
  params_defined Typing_env.create [x0] (map fst jkinds0) tenv0
  /\ gequations_names_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty
       c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv jvar nat nat
       jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list
       j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom
       j_add (jde_te jsw jde2) jparams0 [TArg] tenv0 [x0] jkinds0 [arg0] jsw.

Theorem joint_callee_premise_derived : joint_callee_premise_derived_statement.
Proof.
  destruct
    (guse_gives_equations_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty
       c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use
       c_rh jvar nat nat jreadings jparams jtv jvr jtn jnr jsubkind_of
       jkind_of jde_te ju_env ju_tys j_to_list j_name j_kind j_useful j_raw
       j_width JMw64 j_unknown j_meet j_bottom j_add j_env_at_use
       j_arg_types j_with_replay j_define joint_stays_laws
       joint_use_calls_keep None jparams0 juse0 Typing_env.create [arg0]
       [x0] jkinds0 jsv joint_use_premise 0 0 0 0 jde0 jde1 jde2 [TArg] jsv
       jsw jsw jsw eq_refl eq_refl eq_refl eq_refl)
    as (tenv1 & Hdefined & Hcallee).
  pose proof Hcallee as (_ & _ & _ & ((Hread & _) & _)).
  destruct Hread as [_ E]. cbn in E. subst tenv1.
  exact (conj Hdefined Hcallee).
Qed.

(* So the whole premise of the first statement of the equations
   holds there too: it is a part of that of the second. *)
Definition joint_callee_first_premise_derived_statement : Prop :=
  gequations_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv jvar nat nat jreadings
    jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name j_kind
    j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom j_add
    (jde_te jsw jde2) jparams0 [TArg] tenv0 [x0] jkinds0 [arg0] jsw.

Theorem joint_callee_first_premise_derived :
  joint_callee_first_premise_derived_statement.
Proof.
  destruct joint_callee_premise_derived
    as (_ & G & Hok & Hheld & Hstart & _).
  exact (conj G (conj Hok (conj Hheld Hstart))).
Qed.

(* THE PREMISE OF THE EQUATIONS IS FALSE OF THE CALLER'S OWN ENVIRONMENT,
   BEFORE THE DEFINITION OF THE PARAMETERS: of the typing environment
   of the environment of the use, of those parameters, AT EVERY STATE
   and whatever the types and the rest of the model's side. That
   typing environment reads only as the empty environment of the
   model, which does not know the model's variable, and the premise
   asks that the environment knows each parameter. So the caller's
   walk is needed: the premise of the equations holds of the
   environment that the definition answers, and not of the one that
   the caller starts from. *)
Definition joint_callee_premise_false_before_definition_statement : Prop :=
  forall (tys : list jty) (tenv : Typing_env.t)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple)
    (s : jstate),
    ~ gequations_names_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty
        c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv jvar nat
        nat jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list
        j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom
        j_add (jde_te jsv (ju_env jsv juse0)) jparams0 tys tenv [x0] kinds
        args s.

Theorem joint_callee_premise_false_before_definition :
  joint_callee_premise_false_before_definition_statement.
Proof.
  intros tys tenv kinds args s
    (_ & _ & _ & ((Hread & _ & _ & Hfit & _) & _)).
  destruct Hread as [_ ->]. destruct Hfit as (_ & Hmem & _).
  inversion Hmem as [ | x l Hx _].
  change (false = true) in Hx. discriminate Hx.
Qed.

(* ======================================================================== *)
(* 14. The calls run in order, and the maker of a name is among them        *)
(* ======================================================================== *)

(* The state after the name of the parameter is made, the new name,
   the environment that the equation answers, and the type that is
   the alias of the new name. *)
Definition s1 : jstate := (2, [0]).
Definition jnm0 : jnm := Jnm 0.
Definition jte3 : jte := Jte [jv0] [(jnm0, TArg)].
Definition jty1 : jty := TAlias jnm0.

(* The four calls of the caller, from the state of the start, each
   from a state of the set that holds its input; and the projection
   of the typing environment of the environment that the definition
   answered. The setting of the history ends at the later state
   [jsw]; the two calls after it, and the projection, are made
   there. *)
Lemma j_path_caller :
  gok jstates jsw /\ gstays jstates jsv jsw
  /\ gheld jstates jsv jde0 /\ gheld jstates jsv juse0
  /\ gheld jstates jsw jde1 /\ gheld jstates jsw jparams0
  /\ gheld jstates jsw juse0 /\ gheld jstates jsw jde2
  /\ gheld jstates jsw jte2 /\ gheld jstates jsw [TArg]
  /\ gheld jstates jsw jp0 /\ gheld jstates jsw TArg
  /\ gheld jstates jsw jde0.
Proof.
  destruct j_path0 as (Hok & _ & _ & _ & Hp & Hps & _ & Hty).
  destruct j_path_use as [Hd0 Hu].
  destruct (j_returns_held
              (jmk (c_pair (c_option (c_pair c_rh c_bool)) c_de) c_de
                 (fun p => j_with_replay (fst p) (snd p)))
              (None, jde0) 0 jsv jsw jde1 ltac:(in_jcalls) Hok (conj I Hd0)
              eq_refl)
    as (Hokw & Hd1 & Hg & Hst).
  pose proof (Hg c_bps jparams0 Hps) as Hpsw.
  pose proof (Hg c_use juse0 Hu) as Huw.
  pose proof (Hg c_bp jp0 Hp) as Hpw.
  pose proof (Hg c_ty TArg Hty) as Htyw.
  pose proof (Hg c_de jde0 Hd0) as Hd0w.
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_bool c_de) c_bps) c_de
                 (fun p => j_define (fst (fst p)) (snd (fst p)) (snd p)))
              (false, jde1, jparams0) 0 jsw jsw jde2 ltac:(in_jcalls) Hokw
              (conj (conj I Hd1) Hpsw) eq_refl)
    as (_ & Hd2 & _ & _).
  destruct (j_returns_held (jmk c_de c_te j_de_te) jde2 0 jsw jsw jte2
              ltac:(in_jcalls) Hokw Hd2 eq_refl)
    as (_ & Hte2 & _ & _).
  destruct (j_returns_held (jmk c_use (c_list c_ty) j_arg_types) juse0 0 jsw
              jsw [TArg] ltac:(in_jcalls) Hokw Huw eq_refl)
    as (_ & Htys & _ & _).
  split; [exact Hokw | split; [exact Hst | split; [exact Hd0 | ]]].
  split; [exact Hu | split; [exact Hd1 | split; [exact Hpsw | ]]].
  split; [exact Huw | split; [exact Hd2 | split; [exact Hte2 | ]]].
  split; [exact Htys | split; [exact Hpw | split; [exact Htyw | ]]].
  exact Hd0w.
Qed.

Lemma j_ok_sw : gok jstates jsw.
Proof. exact (proj1 j_path_caller). Qed.

(* The calls of the nest of the equations, in its order, from the
   state of their call, each from a state of the set that holds its
   input. *)
Lemma j_path :
  gok jstates s1 /\ gstays jstates jsw s1
  /\ gheld jstates s1 jnm0 /\ gheld jstates s1 jp0
  /\ gheld jstates s1 KUseful /\ gheld jstates s1 JKd
  /\ gheld jstates s1 jte2 /\ gheld jstates s1 JMw64
  /\ gheld jstates s1 TUnknown /\ gheld jstates s1 TArg
  /\ gheld jstates s1 jte3 /\ gheld jstates s1 jty1
  /\ gheld jstates s1 jde0.
Proof.
  destruct j_path_caller
    as (Hok0 & _ & _ & _ & _ & _ & _ & _ & Hte2 & _ & Hp & Hty0 & Hd0).
  destruct (j_returns_held (jmk c_bp c_nm j_name) jp0 0 jsw s1 jnm0
              ltac:(in_jcalls) Hok0 Hp eq_refl)
    as (Hok & Hnm & Hg & Hst).
  pose proof (Hg c_bp jp0 Hp) as Hp1.
  pose proof (Hg c_te jte2 Hte2) as Hte.
  pose proof (Hg c_ty TArg Hty0) as Hty.
  pose proof (Hg c_de jde0 Hd0) as Hd01.
  destruct (j_returns_held (jmk c_bp c_ks j_kind) jp0 0 s1 s1 KUseful
              ltac:(in_jcalls) Hok Hp1 eq_refl)
    as (_ & Hks & _ & _).
  destruct (j_returns_held (jmk c_ks c_kd j_raw) KUseful 0 s1 s1 JKd
              ltac:(in_jcalls) Hok Hks eq_refl)
    as (_ & Hkd & _ & _).
  destruct (j_returns_held (jmk c_te c_mw j_width) jte2 0 s1 s1 JMw64
              ltac:(in_jcalls) Hok Hte eq_refl)
    as (_ & Hmw & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair (c_option c_am) c_mw) c_ks) c_ty
                 (fun p => j_unknown (fst (fst p)) (snd (fst p)) (snd p)))
              (None, JMw64, KUseful) 0 s1 s1 TUnknown ltac:(in_jcalls) Hok
              (conj (conj I Hmw) Hks) eq_refl)
    as (_ & Hun & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_te c_nm) c_ty) c_te
                 (fun p => j_add (fst (fst p)) (snd (fst p)) (snd p)))
              (jte2, jnm0, TArg) 0 s1 s1 jte3 ltac:(in_jcalls) Hok
              (conj (conj Hte Hnm) Hty) eq_refl)
    as (_ & Hte3 & _ & _).
  destruct (j_returns_held (jmk c_nm c_ty j_alias) jnm0 0 s1 s1 jty1
              ltac:(in_jcalls) Hok Hnm eq_refl)
    as (_ & Hty1 & _ & _).
  split; [exact Hok | split; [exact Hst | split; [exact Hnm | ]]].
  split; [exact Hp1 | split; [exact Hks | split; [exact Hkd | ]]].
  split; [exact Hte | split; [exact Hmw | split; [exact Hun | ]]].
  split; [exact Hty | split; [exact Hte3 | split; [exact Hty1 | ]]].
  exact Hd01.
Qed.

(* (a): THE CALLS OF THE CALLER'S NEST RUN IN ITS ORDER AND RETURN, each
   from a state of the set that holds its input, AND THE MAKER OF A
   NAME IS AMONG THEM. From the state of the start: the environment
   of the use, at that state; its history set, which ends AT A LATER
   STATE (a variable was made); then, at that later state, THE
   DEFINITION OF THE PARAMETER and the types of the use. Then the
   calls of the nest of the equations, on the typing environment of
   the environment that the definition answered: the list of the
   parameters; THE NAME OF THE PARAMETER, WHICH ADDS A NAME TO THE
   TABLE OF THE NAMES AND ANSWERS THE NEW NAME, which reads as nothing
   before and as the name of the model's variable after; then, at
   the state after, the kind, the test of the subkind (true), the
   kind of the subkind, the width (the 64-bit one), the unknown
   type, the meet (the type of the argument and the environment
   given) and the equation, whose answer carries the variable
   defined and the new name. *)
Definition joint_calls_asked_statement : Prop :=
  gok jstates jsv /\ gheld jstates jsv (@None (jrh * bool), jparams0, juse0)
  /\ m_run jmachine _ (j_env_at_use juse0) 0 jsv = GReturned jde0 jsv
  /\ gheld jstates jsv (@None (jrh * bool), jde0)
  /\ m_run jmachine _ (j_with_replay None jde0) 0 jsv = GReturned jde1 jsw
  /\ gok jstates jsw /\ gstays jstates jsv jsw
  /\ gheld jstates jsw (jde1, jparams0)
  /\ m_run jmachine _ (j_define false jde1 jparams0) 0 jsw
     = GReturned jde2 jsw
  /\ gheld jstates jsw jde2 /\ gheld jstates jsw juse0
  /\ m_run jmachine _ (j_arg_types juse0) 0 jsw = GReturned [TArg] jsw
  /\ gheld jstates jsw (jde_te jsw jde2, jparams0, [TArg])
  /\ m_run jmachine _ (j_to_list jparams0) 0 jsw = GReturned [jp0] jsw
  /\ gheld jstates jsw jp0
  /\ m_run jmachine _ (j_name jp0) 0 jsw = GReturned jnm0 s1
  /\ gok jstates s1 /\ gstays jstates jsw s1 /\ gheld jstates s1 jnm0
  /\ gnew_at jtn jsw jnm0
  /\ greads_at jtn jnr s1 jnm0 (Name_var x0)
  /\ gheld jstates s1 jp0
  /\ m_run jmachine _ (j_kind jp0) 0 s1 = GReturned KUseful s1
  /\ gheld jstates s1 KUseful
  /\ m_run jmachine _ (j_useful KUseful) 0 s1 = GReturned true s1
  /\ m_run jmachine _ (j_raw KUseful) 0 s1 = GReturned JKd s1
  /\ gheld jstates s1 jte2
  /\ m_run jmachine _ (j_width jte2) 0 s1 = GReturned JMw64 s1
  /\ gheld jstates s1 (@None jam, JMw64, KUseful)
  /\ m_run jmachine _ (j_unknown None JMw64 KUseful) 0 s1
     = GReturned TUnknown s1
  /\ gheld jstates s1 (jte2, TUnknown, TArg)
  /\ m_run jmachine _ (j_meet jte2 TUnknown TArg) 0 s1
     = GReturned (PB.Ok (TArg, jte2)) s1
  /\ gheld jstates s1 (jte2, jnm0, TArg)
  /\ m_run jmachine _ (j_add jte2 jnm0 TArg) 0 s1 = GReturned jte3 s1
  /\ gheld jstates s1 jte3.

Theorem joint_calls_asked : joint_calls_asked_statement.
Proof.
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & _ & _).
  destruct j_path_caller
    as (Hokw & Hstw & Hd0 & Hu & Hd1 & Hpsw & Huw & Hd2 & Hte2 & Htys & Hpw
        & _).
  destruct j_path
    as (Hok & Hst & Hnm & Hp1 & Hks & Hkd & Hte & Hmw & Hun & Hty & Hte3
        & _).
  split; [exact j_ok_sv | split; [exact (conj (conj I Hps) Hu) | ]].
  split; [reflexivity | split; [exact (conj I Hd0) | ]].
  split; [reflexivity | split; [exact Hokw | split; [exact Hstw | ]]].
  split; [exact (conj Hd1 Hpsw) | split; [reflexivity | ]].
  split; [exact Hd2 | split; [exact Huw | split; [reflexivity | ]]].
  split; [exact (conj (conj Hte2 Hpsw) Htys) | ].
  split; [reflexivity | split; [exact Hpw | split; [reflexivity | ]]].
  split; [exact Hok | split; [exact Hst | split; [exact Hnm | ]]].
  split; [reflexivity | ].
  split; [exists 0; split; reflexivity | ].
  split; [exact Hp1 | split; [reflexivity | split; [exact Hks | ]]].
  split; [reflexivity | split; [reflexivity | split; [exact Hte | ]]].
  split; [reflexivity | ].
  split; [exact (conj (conj I Hmw) Hks) | split; [reflexivity | ]].
  split; [exact (conj (conj Hte Hun) Hty) | split; [reflexivity | ]].
  split; [exact (conj (conj Hte Hnm) Hty) | ].
  split; [reflexivity | exact Hte3].
Qed.

(* ======================================================================== *)
(* 15. (b), the native form, for the three readings of a text               *)
(* ======================================================================== *)

(* Two more uses of the toy: one whose environment is the one in which
   the parameter is defined; one whose argument has the type that is
   the alias of the new name. *)
Definition juse2 : juse := Juse jde2 [TArg] true.
Definition juse3 : juse := Juse jde0 [jty1] true.

(* (b), THE NATIVE FORM, FOR THE THREE READINGS OF A TEXT ([jde_te],
   [ju_env], [ju_tys]). THEY ARE OF NO STATE, so what (b) asks of them
   is said with what is held, as for the readings of the parameters
   ([joint_variable_made]).
   - [jde_te]. THE VARIABLE IS MADE BY THE MAKER OF A VARIABLE, from
     the first state ([joint_variable_made]: it did not read before
     and reads after). AT THE STATE BEFORE, the typing environment
     that defines it, the environment that has that typing
     environment and the use that has that environment ARE NOT HELD
     (by the invariant). AFTER IT, at the state at which the
     definition of the parameter returns, the environment that it
     answers is held, and [jde_te] ANSWERS, OF THAT ENVIRONMENT, A
     TYPING ENVIRONMENT THAT DEFINES THE NEW VARIABLE, which is held.
   - [ju_env]. At that state, a constructor answers the use of that
     environment, which is held there, and [ju_env] ANSWERS, OF THAT
     USE, THE ENVIRONMENT WHOSE TYPING ENVIRONMENT DEFINES THE NEW
     VARIABLE.
   - [ju_tys]. THE NAME IS MADE BY THE MAKER OF A NAME, a call of the
     nest of the equations ([joint_calls_asked]: it did not read
     before and reads after). AT THE STATE BEFORE, the use whose
     type is the alias of the new name IS NOT HELD. AT THE STATE
     AFTER, a constructor answers that use, which is held there, and
     [ju_tys] ANSWERS, OF THAT USE, THE TYPE THAT IS THE ALIAS OF THE
     NEW NAME. *)
Definition joint_texts_native_statement : Prop :=
  ~ gheld jstates jfirst jte2 /\ ~ gheld jstates jfirst jde2
  /\ ~ gheld jstates jfirst juse2
  /\ gok jstates jsw /\ gheld jstates jsw jde2
  /\ jde_te jsw jde2 = jte2 /\ te_defs jte2 = [jv0]
  /\ gheld jstates jsw jte2
  /\ gheld jstates jsw (jde2, [TArg])
  /\ m_run jmachine _ (j_mk_use jde2 [TArg] true) 0 jsw
     = GReturned juse2 jsw
  /\ gheld jstates jsw juse2
  /\ ju_env jsw juse2 = jde2
  /\ te_defs (jde_te jsw (ju_env jsw juse2)) = [jv0]
  /\ ~ gheld jstates jsw juse3
  /\ gok jstates s1 /\ gheld jstates s1 (jde0, [jty1])
  /\ m_run jmachine _ (j_mk_use jde0 [jty1] true) 0 s1
     = GReturned juse3 s1
  /\ gheld jstates s1 juse3
  /\ ju_tys s1 juse3 = [TAlias jnm0].

Theorem joint_texts_native : joint_texts_native_statement.
Proof.
  destruct j_path_caller
    as (Hok0 & _ & _ & _ & _ & _ & _ & Hd2 & Hte2 & _ & _ & Hty0 & _).
  destruct j_path
    as (Hok & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hty1 & Hd01).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_de (c_list c_ty)) c_bool) c_use
                 (fun p => j_mk_use (fst (fst p)) (snd (fst p)) (snd p)))
              (jde2, [TArg], true) 0 jsw jsw juse2 ltac:(in_jcalls) Hok0
              (conj (conj Hd2 (conj Hty0 I)) I) eq_refl)
    as (_ & Hu2 & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_de (c_list c_ty)) c_bool) c_use
                 (fun p => j_mk_use (fst (fst p)) (snd (fst p)) (snd p)))
              (jde0, [jty1], true) 0 s1 s1 juse3 ltac:(in_jcalls) Hok
              (conj (conj Hd01 (conj Hty1 I)) I) eq_refl)
    as (_ & Hu3 & _ & _).
  split.
  { intro H. pose proof (j_held_te_inv jfirst jte2 j_ok_first H) as [_ [L _]].
    cbn in L. lia. }
  split.
  { intro H. pose proof (j_held_de jfirst jde2 j_ok_first H) as [_ [L _]].
    cbn in L. lia. }
  split.
  { intro H.
    pose proof (j_held_use jfirst juse2 j_ok_first H) as [[_ [L _]] _].
    cbn in L. lia. }
  split; [exact Hok0 | split; [exact Hd2 | split; [reflexivity | ]]].
  split; [reflexivity | split; [exact Hte2 | ]].
  split; [exact (conj Hd2 (conj Hty0 I)) | split; [reflexivity | ]].
  split; [exact Hu2 | split; [reflexivity | split; [reflexivity | ]]].
  split.
  { intro H. pose proof (j_held_use jsw juse3 j_ok_sw H) as [_ [L _]].
    cbn in L. lia. }
  split; [exact Hok | split; [exact (conj Hd01 (conj Hty1 I)) | ]].
  split; [reflexivity | split; [exact Hu3 | reflexivity]].
Qed.

(* ======================================================================== *)
(* 16. The readings with model answers, and what is not held before         *)
(* ======================================================================== *)

(* THE MODEL-IMAGE FORM, FOR THE READINGS WHOSE ANSWERS ARE OF THE MODEL
   ([r_env], [r_type], the view of the names). IT IS NOT (b).
   - THE READING OF AN ENVIRONMENT CHANGES WITH THE DEFINITION: the
     typing environment of the environment of the use (at the state
     of the start) and of that environment with its history set (at
     the later state) reads as THE EMPTY ENVIRONMENT OF THE MODEL,
     and the typing environment of the environment that the
     definition answered reads as THE MODEL'S ENVIRONMENT IN WHICH THE
     MODEL'S VARIABLE IS DEFINED; the second knows that variable and
     the first does not.
   - THE NEW NAME. Before the maker of the name, the type of the
     argument reads as the model's alias of the constant; after it,
     the alias of the new name is held and READS AS THE MODEL'S ALIAS
     OF THE MODEL'S VARIABLE; at the state before it reads as
     nothing. The environment that the equation answers carries the
     new name: it reads at the state after and as nothing at the
     state before. What was held before reads after as it read. *)
Definition joint_reading_of_the_new_statement : Prop :=
  r_env (jreadings jsv) (jde_te jsv jde0) Typing_env.create
  /\ r_env (jreadings jsw) (jde_te jsw jde1) Typing_env.create
  /\ r_env (jreadings jsw) (jde_te jsw jde2) tenv0
  /\ Typing_env.mem None Typing_env.create (Name_var x0) = false
  /\ Typing_env.mem None tenv0 (Name_var x0) = true
  /\ gheld jstates jsw TArg
  /\ r_type (jreadings jsw) TArg = Some ty_arg
  /\ get_alias_opt ty_arg = Some arg0
  /\ gok jstates s1 /\ gheld jstates s1 jnm0
  /\ m_run jmachine _ (j_alias jnm0) 0 s1 = GReturned jty1 s1
  /\ gheld jstates s1 jty1
  /\ r_type (jreadings s1) jty1 = Some ty_new
  /\ get_alias_opt ty_new = Some (Var x0)
  /\ greads_at jtn jnr s1 jnm0 (Name_var x0)
  /\ r_type (jreadings jsw) jty1 = None
  /\ (forall n : name, ~ greads_at jtn jnr jsw jnm0 n)
  /\ r_type (jreadings s1) TArg = Some ty_arg
  /\ gheld jstates s1 jte3
  /\ r_env (jreadings s1) jte3 tenv0
  /\ (forall tenv : Typing_env.t, ~ r_env (jreadings jsw) jte3 tenv)
  /\ r_env (jreadings s1) jte2 tenv0.

Theorem joint_reading_of_the_new : joint_reading_of_the_new_statement.
Proof.
  destruct j_path_caller
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hty0 & _).
  destruct j_path
    as (Hok & _ & Hnm & _ & _ & _ & _ & _ & _ & _ & Hte3 & Hty1 & _).
  split; [split; [exact I | reflexivity] | ].
  split; [split; [exact I | reflexivity] | ].
  split; [split; [exact I | reflexivity] | ].
  split; [reflexivity | split; [reflexivity | ]].
  split; [exact Hty0 | split; [reflexivity | ]].
  split; [reflexivity | split; [exact Hok | split; [exact Hnm | ]]].
  split; [reflexivity | split; [exact Hty1 | split; [reflexivity | ]]].
  split; [reflexivity | split; [exists 0; split; reflexivity | ]].
  split; [reflexivity | ].
  split; [intros n [d [H _]]; discriminate H | ].
  split; [reflexivity | split; [exact Hte3 | ]].
  split; [split; [cbn; split; [lia | exact I] | reflexivity] | ].
  split; [intros tenv [[H _] _]; cbn in H; lia | ].
  split; [exact I | reflexivity].
Qed.

(* (ii), FOR THE NAMES: WHAT THE MAKER OF A NAME MAKES IS NOT HELD BEFORE
   IT RAN: neither the new name, nor the environment that carries it,
   nor the alias of it, at the state at which the equations are
   called. A closed proof, by the invariant. (For the variable:
   [joint_variable_made] and [joint_texts_native].) *)
Definition joint_new_not_held_before_statement : Prop :=
  ~ gheld jstates jsw jnm0 /\ ~ gheld jstates jsw jte3
  /\ ~ gheld jstates jsw jty1.

Theorem joint_new_not_held_before : joint_new_not_held_before_statement.
Proof.
  split; [ | split].
  - intro H. pose proof (j_held_nm jsw jnm0 j_ok_sw H) as L.
    cbn in L. lia.
  - intro H. pose proof (j_held_te jsw jte3 j_ok_sw H) as [L _].
    cbn in L. lia.
  - intro H. pose proof (j_held_ty jsw jty1 j_ok_sw H) as L.
    cbn in L. lia.
Qed.

(* ======================================================================== *)
(* 17. A level of the first nest of the equations, off its anchor           *)
(* ======================================================================== *)

(* THE LEVEL OF THE WIDTH OF THE FIRST NEST OF THE EQUATIONS, ANCHORED
   WHERE THE NEST ANCHORS IT (the state after the name was made): from
   every state that follows, the width is the 64-bit one. *)
Definition joint_width_level_statement : Prop :=
  glater_ok jstates s1 jte2 (j_width jte2) (fun _ w _ => w = JMw64).

Theorem joint_width_level : joint_width_level_statement.
Proof.
  intros n s _ Hst _.
  pose proof (j_nonempty_after 2 [] s 0 Hst) as Hne.
  destruct s as [nv [ | a names]]; [exfalso; exact (Hne eq_refl) | ].
  unfold gwp. cbn. reflexivity.
Qed.

(* THE SAME LEVEL, ANCHORED AT THE STATE OF THE CALL OF THE EQUATIONS, IS
   FALSE, whatever is asked after it: that state has [ok], follows
   itself and holds the typing environment, and the width that it
   answers is not the 64-bit one. WHAT IS REFUTED is the level "the
   width is the 64-bit one" of the first nest with that anchor, with
   any continuation. NEITHER WHOLE NEST IS NEGATED, and nothing is
   shown of an anchor of the caller's own four levels. *)
Definition joint_unscoped_false_statement : Prop :=
  forall R : jstate -> jmw -> jstate -> Prop,
    ~ glater_ok jstates jsw jte2 (j_width jte2)
        (fun s w s' => w = JMw64 /\ R s w s').

Theorem joint_unscoped_false : joint_unscoped_false_statement.
Proof.
  intros R H.
  destruct j_path_caller as (_ & _ & _ & _ & _ & _ & _ & _ & Hte2 & _).
  pose proof (H 0 jsw j_ok_sw (j_stays_refl jsw) Hte2) as L.
  unfold gwp in L. cbn in L. destruct L as [E _]. discriminate E.
Qed.

(* ======================================================================== *)
(* 18. The definition of the parameters: its readings and its text          *)
(* ======================================================================== *)

(* THE READING OF A VARIABLE AT A STATE: the model's variable of its
   number. IT IS OF NO STATE. Its answer is of the model: it is no
   carrier. *)
Definition jVs (s : jstate) (v : jvar) : variable := mkvar (vidx v).

(* THE RECORD OF THE TEXT OF AN ENVIRONMENT, AT A STATE: its typing
   environment and its flag. IT IS OF NO STATE. Its answer is a value
   of the toy that can carry an identifier. The typing environment of
   a record of the text: its first part. *)
Definition jde_text (s : jstate) (d : jde) : jte * bool :=
  (de_te_of d, de_replayed d).

Definition jdet_te (t : jte * bool) : jte := fst t.

(* THE TEXT OF THE DEFINITION AT THE TOY. IT IS NOT A CALL OF THE LIST: it
   is made of calls of the list. THE STEP, on a record of the text and
   one parameter, in the order of the function that the text of the
   definition gives its fold ([define_step],
   SimplifyJoinDefineStatesSpec.v): the variable and the debugging
   identifier of the parameter; the bound variable made of them at
   the normal mode; the kind with a subkind of the parameter; the
   kind of it; then the bound name of the bound variable and the
   definition of it in the typing environment of the record. It
   answers the record with the typing environment that the definition
   answered. The two projections of a bound variable are calls of the
   list that the step does not make: the group of the claims of a
   definition names them. *)
Definition j_step (extra : bool) (t : jte * bool) (p : jbp)
    : m_comp jmachine (jte * bool) :=
  jbind (j_var_and_uid p)
    (fun vu =>
       jbind (j_bv_create (fst vu) (snd vu) true)
         (fun bv =>
            jbind (j_kind p)
              (fun ks =>
                 jbind (j_raw ks)
                   (fun k =>
                      jbind (j_create_var bv)
                        (fun bn =>
                           jbind (j_add_definition (fst t) bn k)
                             (fun te' => jret (te', snd t))))))).

(* THE FOLD FROM THE FIRST ELEMENT: the step on the first parameter,
   then the fold of the rest from what it answers. *)
Fixpoint j_fold_text (extra : bool) (t : jte * bool) (l : list jbp)
    : m_comp jmachine (jte * bool) :=
  match l with
  | [] => jret t
  | p :: l' => jbind (j_step extra t p) (fun t' => j_fold_text extra t' l')
  end.

(* THE FOLD OF THE TEXT, AT THE TOY: of no parameter, the record given;
   of one parameter, the step on it. OF TWO PARAMETERS OR MORE IT DOES
   NOT RETURN, with any fuel. IT IS NOT THE FOLD FROM THE FIRST ELEMENT:
   the claim of text says that it returns as that one, where it
   returns. *)
Definition j_fold (extra : bool) (t : jte * bool) (l : list jbp)
    : m_comp jmachine (jte * bool) :=
  match l with
  | [] => jret t
  | [p] => j_step extra t p
  | _ :: _ :: _ => fun _ _ => GOut_of_fuel
  end.

(* THE TEXT OF THE DEFINITION: the list of the parameters, then the
   fold of the text over it. THE DEFINITION ITSELF ([j_define]) IS A
   CALL OF THE LIST, WITH ITS OWN ANSWER: it is not defined as this
   text. *)
Definition j_define_text (extra : bool) (t : jte * bool) (b : jbps)
    : m_comp jmachine (jte * bool) :=
  jbind (j_to_list b) (fun l => j_fold extra t l).

(* ======================================================================== *)
(* 19. The eight parts of what the definition takes                         *)
(* ======================================================================== *)

(* THE LAW OF THE TEXT: the record of the text of an environment held
   is held. Its typing environment is answered, at the same state, by
   a call of the list (the projection); a flag is held at every
   state. NEW AT THIS TOY. *)
Definition joint_de_text_held_statement : Prop :=
  creading_held jstates c_de c_det jde_text.

Theorem joint_de_text_held : joint_de_text_held_statement.
Proof.
  intros s d Hok Hd.
  split; [ | exact I].
  exact
    (proj1
       (proj2
          (j_returns_held (jmk c_de c_te j_de_te) d 0 s s (de_te_of d)
             ltac:(in_jcalls) Hok Hd eq_refl))).
Qed.

(* THE READING OF A VARIABLE AT A STATE IS THE READING THROUGH THE VIEW.
   NEW AT THIS TOY. *)
Definition joint_variables_by_view_statement : Prop :=
  gvariables_by_view jo jEl jo1 jEl1 jmachine jstates jVs jtv jvr.

Theorem joint_variables_by_view : joint_variables_by_view_statement.
Proof.
  intros s v x _ [d [Hd Hx]].
  change ((if vidx v <? jvars s then Some (vidx v) else None) = Some d) in Hd.
  destruct (vidx v <? jvars s); [ | discriminate Hd].
  injection Hd as <-. unfold jvr in Hx. subst x. reflexivity.
Qed.

(* THE CLAIMS OF A DEFINITION: THE FIRST WRITER'S GROUP
   ([gdefinitions_claims], SimplifyDefinitionsMachineSpec.v), at the
   toy's five calls. NEW AT THIS TOY.
   - A bound variable made of a variable at the normal mode reads,
     from the states after, as what the variable read as: its first
     projection answers the variable, its second the mode, and the
     reading of a variable is of no state.
   - THE DEFINITION, where it returns: the bound name is of the
     variable 0 at the normal mode and the environment given defines
     no variable, so that one reads as the empty environment of the
     model; the environment answered reads as the model's environment
     in which the model's variable is defined, WHICH HAS THE FOUR
     PROPERTIES of a definition, by the first writer's lemmas of the
     model ([defined_ok], [defined_kept]) and by computation. *)
Definition joint_definitions_claims_statement : Prop :=
  gdefinitions_claims jo jEl jo1 jEl1 jmachine jstates c_te c_bv c_var c_uid
    c_bn c_kd jreadings jVs jkind_of true j_bv_create j_bv_var j_bv_mode
    j_create_var j_add_definition.

Theorem joint_definitions_claims : joint_definitions_claims_statement.
Proof.
  constructor.
  - intros v uid n s _ _. unfold gwp. cbn.
    split; intros n1 s1 _ _ _; unfold gwp; cbn; reflexivity.
  - intros te x k tenv x_m s0 [Hvar _] n s Hok Hst Hx.
    pose proof (Hvar n s Hok Hst Hx) as Hxm.
    unfold gwp in Hxm |- *.
    change (jVs s (bv_x x) = x_m) in Hxm.
    change
      (glater_ok jstates s (te, Jbn (bv_x x) (bv_normal x), k)
         (j_add_definition te (Jbn (bv_x x) (bv_normal x)) k)
         (fun s2 te' s' =>
            r_env (jreadings s2) te tenv ->
            Typing_env.mem None tenv (Name_var x_m) = false ->
            exists tenv' : Typing_env.t,
              r_env (jreadings s') te' tenv'
              /\ definition_holds tenv x_m (jkind_of k) tenv')).
    intros n1 s1 _ _ _. unfold gwp.
    change
      (m_run jmachine _ (j_add_definition te (Jbn (bv_x x) (bv_normal x)) k)
         n1 s1)
      with (j_add_definition te (Jbn (bv_x x) (bv_normal x)) k n1 s1).
    unfold j_add_definition, j_add_definition_answer.
    destruct te as [[ | v defs] eqs]; cbn [te_defs]; [ | exact I].
    destruct x as [[[ | i]] [ | ]]; cbn [bn_x bn_normal bv_x bv_normal vidx];
      try exact I.
    cbn [te_eqs].
    intros [He ->] _.
    change (x0 = x_m) in Hxm. subst x_m.
    exists tenv0. split; [split; [exact He | reflexivity] | ].
    split;
      [exact
         (defined_ok Typing_env.create x0 kni create_invariant
            create_tag_free eq_refl)
      | ].
    split; [intro sm; reflexivity | ].
    split; [intro nm; reflexivity | ].
    intros _. exact (defined_kept Typing_env.create x0 kni eq_refl create_fits).
Qed.

(* THE VARIABLE OF A PARAMETER: the first part of what the call answers
   is the identifier of the variable of the parameter. NEW AT THIS
   TOY. *)
Definition joint_param_variable_claims_statement : Prop :=
  gparam_variable_claims jo jEl jo1 jEl1 jmachine jstates c_bps c_bp c_ks
    jparams j_var_and_uid.

Theorem joint_param_variable_claims : joint_param_variable_claims_statement.
Proof. constructor. intros p n s _ _. unfold gwp. cbn. reflexivity. Qed.

(* THE TWO CLAIMS OF TEXT. NEW AT THIS TOY. EACH IS OF A RUN THAT RETURNS,
   ONE WAY.
   - The definition, where it returns, returns as its text: of no
     parameter both answer what they were given; of the one
     parameter of the variable 0 in an environment that defines no
     variable, the calls of the step return in their order and the
     definition of the step answers the typing environment of the
     environment that the call of the list answers. THE CONVERSE IS
     NOT SAID.
   - The fold of the text, where it returns, returns as the fold from
     the first element. (The fold of the text does not return of two
     parameters; the fold from the first element is not so
     limited.) *)
Definition joint_define_text_claims_statement : Prop :=
  gdefine_text_claims jo jEl jo1 jEl1 jmachine jstates c_bps c_bp c_de c_det
    jde_text j_define j_define_text j_fold j_fold_text.

Theorem joint_define_text_claims : joint_define_text_claims_statement.
Proof.
  constructor.
  - intros extra denv b n s a s' _ _ E.
    change (j_define extra denv b n s = GReturned a s') in E.
    change
      (j_define_text extra (jde_text s denv) b n s
       = GReturned (jde_text s' a) s').
    unfold j_define, j_define_answer in E.
    unfold j_define_text, jbind, j_to_list.
    destruct b as [[ | p [ | p2 l]]]; cbn [bps_list] in *;
      [ | | discriminate E].
    + injection E as <- <-. reflexivity.
    + destruct denv as [[[ | v defs] eqs] r]; cbn [de_te_of te_defs] in E;
        [ | discriminate E].
      destruct p as [[[ | i]] ks]; cbn [bp_var vidx] in E;
        [ | discriminate E].
      injection E as <- <-. reflexivity.
  - intros extra t l n s a s' _ _ E.
    change (j_fold extra t l n s = GReturned a s') in E.
    change (j_fold_text extra t l n s = GReturned a s').
    destruct l as [ | p [ | p2 l]].
    + exact E.
    + cbn [j_fold] in E. cbn [j_fold_text]. unfold jbind. rewrite E.
      reflexivity.
    + discriminate E.
Qed.

(* THE EIGHT PARTS OF WHAT THE DEFINITION TAKES ([gdefine_groups],
   SimplifyJoinDefineMachineSpec.v), AT THE TOY. THREE WERE AT THE TOY OF
   THE CALLER: the law of the readings (here at the code of the toy's
   bound variable), that the view of the variables follows the
   states, and the claims of the parameters. FIVE ARE NEW: the law of
   the text, the reading of a variable, the claims of a definition,
   the variable of a parameter and the two claims of text. *)
Definition joint_define_groups_statement : Prop :=
  gdefine_groups jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp c_nm
    c_ks c_kd c_unit c_unit c_bv c_de c_det c_var c_uid c_bn nat nat bool
    jreadings jparams jtv jvr jtn jnr jVs jsubkind_of jkind_of true jde_text
    j_to_list j_name j_kind j_raw j_bottom j_var_and_uid j_bv_create j_bv_var
    j_bv_mode j_create_var j_add_definition j_define j_define_text j_fold
    j_fold_text.

Theorem joint_define_groups : joint_define_groups_statement.
Proof.
  split; [exact joint_type_env_follow | ].
  split; [exact joint_de_text_held | ].
  split; [exact (proj1 joint_views_follow) | ].
  split; [exact joint_variables_by_view | ].
  split; [exact joint_definitions_claims | ].
  split; [exact joint_parameter_claims | ].
  split; [exact joint_param_variable_claims | exact joint_define_text_claims].
Qed.

(* ======================================================================== *)
(* 20. The whole premise of the definition, at the state of its call        *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE DEFINITION OF THE PARAMETERS
   ([gdefine_premise], SimplifyJoinDefineMachineSpec.v: the definition
   whose instance at the machine of Simplify's Rocq text is the
   premise of the statement of the definition), AT THE TOY, AT THE
   STATE AT WHICH THE CALLER CALLS THE DEFINITION ([jsw], after the
   setting of the history made a variable), of the environment that
   the caller gives it ([jde1]) and of the parameters of the start.
   IT HOLDS: the typing environment of the record of the text of that
   environment reads as the empty environment of the model, which
   fits and does not know the model's variable; the parameter reads
   as the model's variable. IT IS PROVED HERE OF THE TOY; it is not
   derived from the caller's premise by a theorem. *)
Definition joint_define_premise_statement : Prop :=
  gdefine_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp c_nm
    c_ks c_kd c_unit c_unit c_bv c_de c_det c_var c_uid c_bn nat nat bool
    jreadings jparams jtv jvr jtn jnr jVs jsubkind_of jkind_of true jde_text
    jdet_te j_to_list j_name j_kind j_raw j_bottom j_var_and_uid j_bv_create
    j_bv_var j_bv_mode j_create_var j_add_definition j_define j_define_text
    j_fold j_fold_text jde1 jparams0 Typing_env.create [x0] jkinds0 jsw.

Theorem joint_define_premise : joint_define_premise_statement.
Proof.
  destruct j_path_caller as (Hokw & _ & _ & _ & Hd1 & Hpsw & _).
  split; [exact joint_define_groups | ].
  split; [exact Hokw | ].
  split; [exact (conj Hd1 Hpsw) | ].
  split; [split; [exact I | reflexivity] | ].
  split.
  { split.
    - constructor; [ | constructor]. exists 0. split; reflexivity.
    - constructor; [reflexivity | constructor]. }
  split; [exact create_fits | ].
  split; [constructor; [intros [] | constructor] | ].
  constructor; [reflexivity | constructor].
Qed.

(* THE PREMISE OF THE DEFINITION IS FALSE AT THE FIRST STATE, of those
   parameters, whatever the environment and the model's side: the
   variable of the parameter does not read there. THE PARAMETERS ARE
   NOT HELD AT THE FIRST STATE ([joint_variable_made]): this is a fact
   of before and after the maker, and not a failure at inputs that
   are held. *)
Definition joint_define_premise_false_before_statement : Prop :=
  forall (denv : jde) (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)),
    ~ gdefine_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
        c_nm c_ks c_kd c_unit c_unit c_bv c_de c_det c_var c_uid c_bn nat
        nat bool jreadings jparams jtv jvr jtn jnr jVs jsubkind_of jkind_of
        true jde_text jdet_te j_to_list j_name j_kind j_raw j_bottom
        j_var_and_uid j_bv_create j_bv_var j_bv_mode j_create_var
        j_add_definition j_define j_define_text j_fold j_fold_text denv
        jparams0 tenv params kinds jfirst.

Theorem joint_define_premise_false_before :
  joint_define_premise_false_before_statement.
Proof.
  intros denv tenv params kinds (_ & _ & _ & (_ & [Hp _] & _)).
  inversion Hp as [ | p x l l' [d [Hd _]] _]. discriminate Hd.
Qed.

(* IT IS FALSE OF THE ENVIRONMENT THAT THE DEFINITION ANSWERED, of the
   model's variable, AT A STATE OF THE SET THAT HOLDS THAT ENVIRONMENT
   AND THE PARAMETERS (the state after the definition), whatever the
   model's environment and the kinds: that environment reads only as
   the model's environment in which the variable is defined, and the
   premise asks that the environment does not know the parameters. A
   parameter is not defined twice. THIS FAILURE IS AT INPUTS THAT ARE
   HELD. *)
Definition joint_define_premise_false_of_the_defined_statement : Prop :=
  gok jstates jsw /\ gheld jstates jsw (jde2, jparams0)
  /\ forall (tenv : Typing_env.t)
       (kinds : list (flambda_kind * param_subkind)),
       ~ gdefine_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
           c_bp c_nm c_ks c_kd c_unit c_unit c_bv c_de c_det c_var c_uid
           c_bn nat nat bool jreadings jparams jtv jvr jtn jnr jVs
           jsubkind_of jkind_of true jde_text jdet_te j_to_list j_name
           j_kind j_raw j_bottom j_var_and_uid j_bv_create j_bv_var
           j_bv_mode j_create_var j_add_definition j_define j_define_text
           j_fold j_fold_text jde2 jparams0 tenv [x0] kinds jsw.

Theorem joint_define_premise_false_of_the_defined :
  joint_define_premise_false_of_the_defined_statement.
Proof.
  destruct j_path_caller as (Hokw & _ & _ & _ & _ & Hpsw & _ & Hd2 & _).
  split; [exact Hokw | split; [exact (conj Hd2 Hpsw) | ]].
  intros tenv kinds (_ & _ & _ & (Hread & _ & _ & _ & Hfresh)).
  destruct Hread as [_ ->]. inversion Hfresh as [ | x l Hx _].
  change (true = false) in Hx. discriminate Hx.
Qed.

(* ======================================================================== *)
(* 21. The calls of the text of the definition run in order                 *)
(* ======================================================================== *)

(* The bound variable and the bound name of the variable of the
   parameter, at the normal mode. *)
Definition jbv0 : jbv := Jbv jv0 true.
Definition jbn0 : jbn := Jbn jv0 true.

(* The calls of the step of the text of the definition, from the state
   at which the caller calls the definition, each from a state of the
   set that holds its input. *)
Lemma j_path_define :
  gheld jstates jsw (jv0, JUid) /\ gheld jstates jsw jbv0
  /\ gheld jstates jsw jbn0 /\ gheld jstates jsw KUseful
  /\ gheld jstates jsw JKd /\ gheld jstates jsw jte0.
Proof.
  destruct j_path_caller
    as (Hokw & _ & _ & _ & Hd1 & _ & _ & _ & _ & _ & Hpw & _).
  destruct (j_returns_held (jmk c_bp (c_pair c_var c_uid) j_var_and_uid) jp0
              0 jsw jsw (jv0, JUid) ltac:(in_jcalls) Hokw Hpw eq_refl)
    as (_ & Hvu & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_var c_uid) c_bool) c_bv
                 (fun p => j_bv_create (fst (fst p)) (snd (fst p)) (snd p)))
              (jv0, JUid, true) 0 jsw jsw jbv0 ltac:(in_jcalls) Hokw
              (conj Hvu I) eq_refl)
    as (_ & Hbv & _ & _).
  destruct (j_returns_held (jmk c_bv c_bn j_create_var) jbv0 0 jsw jsw jbn0
              ltac:(in_jcalls) Hokw Hbv eq_refl)
    as (_ & Hbn & _ & _).
  destruct (j_returns_held (jmk c_bp c_ks j_kind) jp0 0 jsw jsw KUseful
              ltac:(in_jcalls) Hokw Hpw eq_refl)
    as (_ & Hks & _ & _).
  destruct (j_returns_held (jmk c_ks c_kd j_raw) KUseful 0 jsw jsw JKd
              ltac:(in_jcalls) Hokw Hks eq_refl)
    as (_ & Hkd & _ & _).
  destruct (j_returns_held (jmk c_de c_te j_de_te) jde1 0 jsw jsw jte0
              ltac:(in_jcalls) Hokw Hd1 eq_refl)
    as (_ & Hte0 & _ & _).
  split; [exact Hvu | split; [exact Hbv | split; [exact Hbn | ]]].
  split; [exact Hks | split; [exact Hkd | exact Hte0]].
Qed.

(* (a), FOR THE DEFINITION: THE CALLS OF ITS TEXT RUN IN THE ORDER OF THE
   TEXT AND RETURN, each from a state of the set that holds its input,
   AT THE STATE AT WHICH THE CALLER CALLS THE DEFINITION: the list of
   the parameters; the variable and the debugging identifier of the
   parameter; the bound variable made of them at the normal mode
   (its two projections answer the variable and the normal mode); the
   kind with a subkind and its kind; the bound name; THE DEFINITION OF
   THE BOUND NAME in the typing environment of the record, which
   answers the typing environment that defines the variable. THE TEXT
   RETURNS THE RECORD OF THE TEXT OF THE ENVIRONMENT THAT THE CALL OF THE
   LIST RETURNS. No call of the definition changes the state. *)
Definition joint_define_calls_asked_statement : Prop :=
  gok jstates jsw /\ gheld jstates jsw (jde1, jparams0)
  /\ m_run jmachine _ (j_to_list jparams0) 0 jsw = GReturned [jp0] jsw
  /\ gheld jstates jsw jp0
  /\ m_run jmachine _ (j_var_and_uid jp0) 0 jsw = GReturned (jv0, JUid) jsw
  /\ gheld jstates jsw (jv0, JUid)
  /\ m_run jmachine _ (j_bv_create jv0 JUid true) 0 jsw = GReturned jbv0 jsw
  /\ gheld jstates jsw jbv0
  /\ m_run jmachine _ (j_bv_var jbv0) 0 jsw = GReturned jv0 jsw
  /\ m_run jmachine _ (j_bv_mode jbv0) 0 jsw = GReturned true jsw
  /\ m_run jmachine _ (j_kind jp0) 0 jsw = GReturned KUseful jsw
  /\ gheld jstates jsw KUseful
  /\ m_run jmachine _ (j_raw KUseful) 0 jsw = GReturned JKd jsw
  /\ m_run jmachine _ (j_create_var jbv0) 0 jsw = GReturned jbn0 jsw
  /\ gheld jstates jsw (jte0, jbn0, JKd)
  /\ m_run jmachine _ (j_add_definition jte0 jbn0 JKd) 0 jsw
     = GReturned jte2 jsw
  /\ gheld jstates jsw jte2
  /\ m_run jmachine _ (j_define_text false (jde_text jsw jde1) jparams0) 0
       jsw
     = GReturned (jde_text jsw jde2) jsw
  /\ m_run jmachine _ (j_define false jde1 jparams0) 0 jsw
     = GReturned jde2 jsw.

Theorem joint_define_calls_asked : joint_define_calls_asked_statement.
Proof.
  destruct j_path_caller
    as (Hokw & _ & _ & _ & Hd1 & Hpsw & _ & _ & Hte2 & _ & Hpw & _).
  destruct j_path_define as (Hvu & Hbv & Hbn & Hks & Hkd & Hte0).
  split; [exact Hokw | split; [exact (conj Hd1 Hpsw) | ]].
  split; [reflexivity | split; [exact Hpw | split; [reflexivity | ]]].
  split; [exact Hvu | split; [reflexivity | split; [exact Hbv | ]]].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact Hks | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact (conj (conj Hte0 Hbn) Hkd) | split; [reflexivity | ]].
  split; [exact Hte2 | split; reflexivity].
Qed.

(* (b), THE NATIVE FORM, FOR THE RECORD OF THE TEXT ([jde_text]), AND (ii)
   FOR THE VALUES OF THE DEFINITION. [jde_text] is of no state, so (b)
   is said with what is held. THE VARIABLE IS MADE BY THE MAKER OF A
   VARIABLE, from the first state ([joint_variable_made]). AT THE
   STATE BEFORE, the bound variable and the bound name of that
   variable, and the record of the text of the environment that
   defines it, ARE NOT HELD (by the invariant). AT THE STATE AT WHICH
   THE DEFINITION RETURNS ([jsw], which is after the state of the
   start of the caller), the bound variable and the bound name are
   held, the environment that the definition answers is held, and
   [jde_text] ANSWERS, OF THAT ENVIRONMENT, A RECORD WHOSE TYPING
   ENVIRONMENT DEFINES THE NEW VARIABLE, which is held there.
   THE READING OF A VARIABLE ([jVs]) answers a variable of the model:
   it is no carrier; of the new variable it answers the model's
   variable (the model-image form). *)
Definition joint_definition_native_statement : Prop :=
  ~ gheld jstates jfirst jbv0 /\ ~ gheld jstates jfirst jbn0
  /\ ~ gheld jstates jfirst (jde_text jfirst jde2)
  /\ gok jstates jsw /\ gheld jstates jsw jbv0 /\ gheld jstates jsw jbn0
  /\ gheld jstates jsw jde2
  /\ jde_text jsw jde2 = (jte2, true)
  /\ te_defs (jdet_te (jde_text jsw jde2)) = [jv0]
  /\ gheld jstates jsw (jde_text jsw jde2)
  /\ jVs jsw jv0 = x0.

Theorem joint_definition_native : joint_definition_native_statement.
Proof.
  destruct j_path_caller
    as (Hokw & _ & _ & _ & _ & _ & _ & Hd2 & Hte2 & _).
  destruct j_path_define as (_ & Hbv & Hbn & _).
  split.
  { intro H.
    pose proof (proj1 joint_invariant (oc0 _ _ o_bv) jfirst jbv0
                  (H j_ok_first))
      as L.
    cbn in L. lia. }
  split.
  { intro H.
    pose proof (proj1 joint_invariant (oc0 _ _ o_bn) jfirst jbn0
                  (H j_ok_first))
      as L.
    cbn in L. lia. }
  split.
  { intros [H _].
    pose proof (j_held_te_inv jfirst jte2 j_ok_first H) as [_ [L _]].
    cbn in L. lia. }
  split; [exact Hokw | split; [exact Hbv | split; [exact Hbn | ]]].
  split; [exact Hd2 | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact (conj Hte2 I) | reflexivity].
Qed.

(* ======================================================================== *)
(* 22. The premise of the caller with the premise of the definition         *)
(* ======================================================================== *)

(* THE PREMISE OF THE CALLER UP TO THE EQUATIONS, WITH WHAT THE DEFINITION
   TAKES IN THE PLACE OF THE OWED STATEMENT
   ([guse_env_premise_with_definition],
   SimplifyJoinUseEnvDefinePremiseSpec.v: the definition whose
   instance at the machine of Simplify's Rocq text is ONE CONJUNCT OF
   THE PACKAGED PREMISE of the statement of the caller with the
   definition; the other is the guarded form of a claim of text,
   below), AT THE TOY, for the inputs of the start, AT THE STATE AFTER
   THE VARIABLE WAS MADE. IT HOLDS. Its reading of the typing
   environment of an environment is the first part of the record of
   the text; at the toy that is the reading [jde_te] of before. *)
Definition joint_use_premise_with_definition_statement : Prop :=
  guse_env_premise_with_definition jo jEl jo1 jEl1 jmachine jstates c_te c_ty
    c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh
    c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv jvr jtn jnr
    jVs jsubkind_of jkind_of true jde_text jdet_te ju_env ju_tys j_to_list
    j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom
    j_add j_env_at_use j_arg_types j_with_replay j_define j_var_and_uid
    j_bv_create j_bv_var j_bv_mode j_create_var j_add_definition
    j_define_text j_fold j_fold_text None jparams0 juse0 Typing_env.create
    [arg0] [x0] jkinds0 jsv.

Theorem joint_use_premise_with_definition :
  joint_use_premise_with_definition_statement.
Proof.
  split.
  { split; [exact joint_groups | ].
    split; [exact joint_parts_claims | ].
    split; [exact joint_text_laws | ].
    split; [exact joint_replay_keeps | exact joint_define_groups]. }
  split; [exact j_ok_sv | ].
  split; [ | exact joint_use_start].
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & _ & _).
  destruct j_path_use as [_ Hu].
  exact (conj (conj I Hps) Hu).
Qed.

(* IT IS FALSE AT THE FIRST STATE, of those parameters, whatever the
   use and the model's side: the variable of the parameter does not
   read there. The parameters are not held at the first state: a
   fact of before and after the maker, as above. *)
Definition joint_use_premise_with_definition_false_before_statement
    : Prop :=
  forall (replay : option (jrh * bool)) (use : juse)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)),
    ~ guse_env_premise_with_definition jo jEl jo1 jEl1 jmachine jstates c_te
        c_ty c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de
        c_use c_rh c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv
        jvr jtn jnr jVs jsubkind_of jkind_of true jde_text jdet_te ju_env
        ju_tys j_to_list j_name j_kind j_useful j_raw j_width JMw64
        j_unknown j_meet j_bottom j_add j_env_at_use j_arg_types
        j_with_replay j_define j_var_and_uid j_bv_create j_bv_var j_bv_mode
        j_create_var j_add_definition j_define_text j_fold j_fold_text
        replay jparams0 use tenv_use args params kinds jfirst.

Theorem joint_use_premise_with_definition_false_before :
  joint_use_premise_with_definition_false_before_statement.
Proof.
  intros replay use tenv_use args params kinds
    (_ & _ & _ & (_ & _ & [Hp _] & _)).
  inversion Hp as [ | p x l l' [d [Hd _]] _]. discriminate Hd.
Qed.

(* THE THEOREM OF THE COMPOSITION OF THE CALLER WITH THE DEFINITION, AT THE
   TOY: the instance of [guse_definition_gives_premise_statement]
   (SimplifyJoinUseEnvDefinePremiseSpec.v), by the theorem
   ([guse_definition_gives_premise],
   SimplifyJoinUseEnvDefinePremiseLemmas.v). WHERE THE OWED STATEMENT
   HOLDS OF THE TOY, the premise with the definition gives the
   caller's premise of before. OVER A MACHINE THE THEOREM TAKES THE OWED
   STATEMENT AS A PREMISE AND DOES NOT USE THE EIGHT PARTS; the theorem
   that gives the owed statement from the eight parts
   ([define_params_gives], SimplifyJoinDefineStatesProofs.v) is of the
   machine of Simplify's Rocq text, whose text it walks, AND IS NOT
   APPLIED HERE. *)
Definition joint_definition_gives_premise_statement : Prop :=
  guse_definition_gives_premise_statement jo jEl jo1 jEl1 jmachine jstates
    c_te c_ty c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de
    c_use c_rh c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv jvr
    jtn jnr jVs jsubkind_of jkind_of true jde_text jdet_te ju_env ju_tys
    j_to_list j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet
    j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
    j_var_and_uid j_bv_create j_bv_var j_bv_mode j_create_var
    j_add_definition j_define_text j_fold j_fold_text.

Theorem joint_definition_gives_premise :
  joint_definition_gives_premise_statement.
Proof.
  exact
    (guse_definition_gives_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty
       c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use
       c_rh c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv jvr
       jtn jnr jVs jsubkind_of jkind_of true jde_text jdet_te ju_env ju_tys
       j_to_list j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet
       j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
       j_var_and_uid j_bv_create j_bv_var j_bv_mode j_create_var
       j_add_definition j_define_text j_fold j_fold_text).
Qed.

(* THE CALLER'S PREMISE OF BEFORE ([joint_use_premise_statement], above),
   DERIVED: from the premise with the definition
   ([joint_use_premise_with_definition]) and the owed statement at the
   toy ([joint_define_gives], which is proved of the model alone), by
   the theorem above. (It was proved by hand above,
   [joint_use_premise]; here it is derived.) *)
Theorem joint_use_premise_from_definition : joint_use_premise_statement.
Proof.
  exact
    (joint_definition_gives_premise joint_define_gives None jparams0 juse0
       Typing_env.create [arg0] [x0] jkinds0 jsv
       joint_use_premise_with_definition).
Qed.

(* ======================================================================== *)
(* 23. The site, and the two conjuncts of the packaged premise              *)
(* ======================================================================== *)

(* THE SITE RUNS THE EQUATIONS: THE GUARDED FORM OF THE CLAIM OF TEXT
   ([guse_map_runs_function], SimplifyJoinUseEnvPremiseSpec.v: "the
   call that is given the function runs the function"), at the toy's
   site, a call of the list, and at the toy's equations. The toy's
   site is given no function; the claim is of the site and of the
   equations as two computations. Where the site returns, the
   types of the arguments were answered at the state of the call,
   the equations returned from there, and the typing environment of
   the environment answered is what they answered. *)
Definition joint_map_runs_function_statement : Prop :=
  guse_map_runs_function jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
    c_de c_use jde_te j_arg_types j_map_site j_add_eqs.

Theorem joint_map_runs_function : joint_map_runs_function_statement.
Proof.
  intros is_rec b u d d' n s s' _ _ E.
  change (j_map_site is_rec b u d n s = GReturned d' s') in E.
  unfold j_map_site, jbind, jret, j_arg_types in E.
  exists (use_tys u), s.
  destruct (j_add_eqs (de_te_of d) is_rec b (use_tys u) n s)
    as [te' s2 | e s2 | ] eqn:Ea; try discriminate E.
  injection E as <- <-. exists te'.
  split; [reflexivity | split; [exact Ea | reflexivity]].
Qed.

(* THE TWO CONJUNCTS OF THE PACKAGED PREMISE OF THE STATEMENT OF THE
   CALLER WITH THE DEFINITION, AT THE TOY. At the machine of Simplify's
   Rocq text the packaged premise
   ([port_use_env_whole_premise_with_definition],
   SimplifyJoinUseEnvDefinePortSpec.v) is the conjunction of the
   instances of these two definitions: the guarded form of the claim
   of text, and the premise up to the equations with what the
   definition takes. BOTH HOLD AT THE TOY, of the toy's site. *)
Definition joint_use_whole_premise_statement : Prop :=
  joint_map_runs_function_statement
  /\ joint_use_premise_with_definition_statement.

Theorem joint_use_whole_premise : joint_use_whole_premise_statement.
Proof.
  exact (conj joint_map_runs_function joint_use_premise_with_definition).
Qed.

(* ======================================================================== *)
(* 24. The run of the site, and the premise of the equations at their call  *)
(* ======================================================================== *)

(* The environment that the site answers: the typing environment that
   the equation answered, with the history set. *)
Definition jde3 : jde := Jde jte3 true.

(* THE THREE CALLS OF THE CALLER BEFORE THE SITE, THEN THE SITE, RETURN,
   from the state of the start, one after the other. THE SITE IS RUN
   FROM A STATE OF THE SET THAT HOLDS ITS INPUTS, AND IT CHANGES THE
   STATE: its equations make a name ([s1]). The state after is of the
   set and holds the environment answered. *)
Definition joint_site_runs_statement : Prop :=
  m_run jmachine _ (j_env_at_use juse0) 0 jsv = GReturned jde0 jsv
  /\ m_run jmachine _ (j_with_replay None jde0) 0 jsv = GReturned jde1 jsw
  /\ m_run jmachine _ (j_define false jde1 jparams0) 0 jsw
     = GReturned jde2 jsw
  /\ gok jstates jsw /\ gheld jstates jsw (false, jparams0, juse0, jde2)
  /\ m_run jmachine _ (j_map_site false jparams0 juse0 jde2) 0 jsw
     = GReturned jde3 s1
  /\ gok jstates s1 /\ gheld jstates s1 jde3 /\ jsw <> s1.

Theorem joint_site_runs : joint_site_runs_statement.
Proof.
  destruct j_path_caller
    as (Hokw & _ & _ & _ & _ & Hpsw & Huw & Hd2 & _).
  assert (Hin : gheld jstates jsw (false, jparams0, juse0, jde2))
    by exact (conj (conj (conj I Hpsw) Huw) Hd2).
  destruct (j_returns_held
              (jmk (c_pair (c_pair (c_pair c_bool c_bps) c_use) c_de) c_de
                 (fun p =>
                    j_map_site (fst (fst (fst p))) (snd (fst (fst p)))
                      (snd (fst p)) (snd p)))
              (false, jparams0, juse0, jde2) 0 jsw s1 jde3 ltac:(in_jcalls)
              Hokw Hin eq_refl)
    as (Hok1 & Hd3 & _ & _).
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact Hokw | split; [exact Hin | split; [reflexivity | ]]].
  split; [exact Hok1 | split; [exact Hd3 | intro E; discriminate E]].
Qed.

(* THE WHOLE PREMISE OF THE SECOND STATEMENT OF THE EQUATIONS, AT THE
   STATE AT WHICH THE SITE CALLS THEM, DERIVED BY THE SECOND THEOREM OF
   THE COMPOSITION OF THE CALLER ([guse_site_gives_equations_premise],
   SimplifyJoinUseEnvPremiseLemmas.v): from the caller's premise up to
   the equations, ITSELF DERIVED from the premise with the definition
   ([joint_use_premise_from_definition]); the guarded form of the
   claim of text at the toy's site ([joint_map_runs_function]); the
   laws of [stays] of the set, the keeping of the four calls; and the
   run of the three calls and of the site. The theorem gives the run
   of the types of the arguments and THE RUN OF THE EQUATIONS, which
   returned what the typing environment of the environment that the
   site answered is, and their whole premise at the state of their
   call. IT IS NOT PROVED AGAIN BY HAND. *)
Definition joint_site_callee_premise_derived_statement : Prop :=
  m_run jmachine _ (j_arg_types juse0) 0 jsw = GReturned [TArg] jsw
  /\ m_run jmachine _ (j_add_eqs (jde_te jsw jde2) false jparams0 [TArg]) 0
       jsw
     = GReturned (jde_te s1 jde3) s1
  /\ params_defined Typing_env.create [x0] (map fst jkinds0) tenv0
  /\ gequations_names_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty
       c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv jvar nat nat
       jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list
       j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom
       j_add (jde_te jsw jde2) jparams0 [TArg] tenv0 [x0] jkinds0 [arg0] jsw.

Theorem joint_site_callee_premise_derived :
  joint_site_callee_premise_derived_statement.
Proof.
  destruct
    (guse_site_gives_equations_premise jo jEl jo1 jEl1 jmachine jstates c_te
       c_ty c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de
       c_use c_rh jvar nat nat jreadings jparams jtv jvr jtn jnr jsubkind_of
       jkind_of jde_te ju_env ju_tys j_to_list j_name j_kind j_useful j_raw
       j_width JMw64 j_unknown j_meet j_bottom j_add j_env_at_use
       j_arg_types j_with_replay j_define j_map_site j_add_eqs
       joint_stays_laws joint_use_calls_keep joint_map_runs_function None
       false jparams0 juse0 Typing_env.create [arg0] [x0] jkinds0 jsv
       joint_use_premise_from_definition 0 0 0 0 jde0 jde1 jde2 jde3 jsv jsw
       jsw s1 eq_refl eq_refl eq_refl eq_refl)
    as (tys & s4 & tenv1 & Harg & Heqs & Hdefined & Hcallee).
  change (GReturned [TArg] jsw = GReturned tys s4) in Harg.
  injection Harg as <- <-.
  pose proof Hcallee as (_ & _ & _ & ((Hread & _) & _)).
  destruct Hread as [_ E]. cbn in E. subst tenv1.
  split; [reflexivity | split; [exact Heqs | ]].
  exact (conj Hdefined Hcallee).
Qed.

(* ======================================================================== *)
(* 25. One inlinable use: the eight claims, the law and the conditions      *)
(* ======================================================================== *)

(* THE EIGHT CLAIMS OF THE UNIT OF ONE INLINABLE USE ([gone_use_claims],
   SimplifyJoinHandlerOneUseMachineSpec.v), AT THE TOY, every field.
   The reading of the typing environment of the text of an
   environment is the first part of the record of the text
   ([jdet_te] of [jde_text]). The projection answers it; the setting
   of a typing environment answers an environment that has it; EACH
   OF THE FOUR SETTERS ANSWERS THE ENVIRONMENT GIVEN; the definitions
   of parameters return only of no parameter; the fold over no
   parameter returns only of no extra argument, at the state of the
   call. *)
Definition joint_one_use_claims_statement : Prop :=
  gone_use_claims jo jEl jo1 jEl1 jmachine jstates c_te c_bps c_bp c_ks c_de
    c_det c_var c_unit c_unit c_unit jparams jde_text jdet_te j_de_te
    j_with_te j_set_ist j_set_iht j_set_dbg j_set_top j_add_defs
    j_extra_fold.

Theorem joint_one_use_claims : joint_one_use_claims_statement.
Proof.
  constructor.
  - intros d n s _ _. unfold gwp. cbn. reflexivity.
  - intros d te n s _ _. unfold gwp. cbn. reflexivity.
  - intros d i n s _ _. unfold gwp. cbn. reflexivity.
  - intros t d n s _ _. unfold gwp. cbn. reflexivity.
  - intros d from n s _ _. unfold gwp. cbn. reflexivity.
  - intros d b n s _ _. unfold gwp. cbn. reflexivity.
  - intros te b Hnone n s _ _.
    destruct b as [[ | p l]]; cbn in Hnone; [ | discriminate Hnone].
    unfold gwp. cbn. reflexivity.
  - intros te l n s _ _.
    destruct l as [ | a l]; unfold gwp; cbn; [ | exact I].
    split; reflexivity.
Qed.

(* THE NEW LAW OF A READING: the environment of the text of a use held
   is the same at a later state. AT THE TOY THE READING IS OF NO STATE:
   the law holds by that and is not exercised. *)
Definition joint_u_env_follows_statement : Prop :=
  creading_follows jstates c_use ju_env.

Theorem joint_u_env_follows : joint_u_env_follows_statement.
Proof. intros s s' u _ _. reflexivity. Qed.

(* THE THREE CONDITIONS ON THE CALLER, at the toy's machine, states,
   codes, readings and calls. The environment of what the toy's
   environment of a use answers is that answer. *)
Definition juse_inlinable (use : juse) (s0 : jstate) : Prop :=
  guse_inlinable_from jo jEl jo1 jEl1 jmachine jstates c_use c_bool
    j_use_kind true use s0.

Definition jno_extra (extra : jbps) (s0 : jstate) : Prop :=
  gno_extra_params_from jo jEl jo1 jEl1 jmachine jstates c_bps c_bp c_ks
    c_var c_bps jparams j_extra_params extra s0.

Definition jone_use_asks (replay : option (jrh * bool)) (params' : jbps)
    (use : juse) (lifted : unit) (s0 : jstate) : Prop :=
  gone_use_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
    c_unit c_unit c_bv c_de c_use c_rh c_det c_unit jreadings jde_text
    jdet_te j_with_te j_add_lifted jde (fun d : jde => d) j_use_env_text
    replay params' use lifted s0.

(* THE THREE CONDITIONS AT THE TOY. The first holds of every use whose
   kind is the inlinable one; the second, of what has no parameter;
   THE THIRD HOLDS OF EVERY INPUT, anchored at any state: the addition
   of the lifted constants answers the environment given at the
   state of the call, so the reading of before is the reading of
   after. Each holds from every state: NOTHING IS SHOWN OF AN ANCHOR. *)
Definition joint_one_use_conditions_statement : Prop :=
  (forall (use : juse) (s0 : jstate),
     use_inl use = true -> juse_inlinable use s0)
  /\ (forall (extra : jbps) (s0 : jstate),
        bps_list extra = [] -> jno_extra extra s0)
  /\ (forall (replay : option (jrh * bool)) (params' : jbps) (use : juse)
        (lifted : unit) (s0 : jstate),
        jone_use_asks replay params' use lifted s0).

Theorem joint_one_use_conditions : joint_one_use_conditions_statement.
Proof.
  split; [ | split].
  - intros use s0 E n s _ _ _. unfold gwp. cbn. exact E.
  - intros extra s0 E n s _ _ _. unfold gwp. cbn. exact E.
  - intros replay params' use lifted s0 n s _ _ _. unfold gwp.
    destruct (m_run jmachine _ (j_use_env_text replay params' use) n s)
      as [d s1' | e s1' | ]; [ | exact I | exact I].
    intros te n1 s2 _ _ _. unfold gwp. cbn.
    intros _ n2 s3 _ _ _. unfold gwp. cbn.
    intros tenv H. exact H.
Qed.

(* ======================================================================== *)
(* 26. One inlinable use: the whole premise, at an eligible state           *)
(* ======================================================================== *)

(* The parameters that are none (the extra parameters and arguments
   of the start), held at the state after the variable was made: the
   constructor of the parameters answers them there. *)
Definition jno_params : jbps := Jbps [].

Lemma j_held_no_params : gheld jstates jsv jno_params.
Proof.
  exact
    (proj1
       (proj2
          (j_returns_held (jmk (c_list c_bp) c_bps j_mk_params) [] 0 jsv
             jsv jno_params ltac:(in_jcalls) j_ok_sv I eq_refl))).
Qed.

(* THE WHOLE PREMISE OF THE STATEMENT OF ONE INLINABLE USE
   ([ghandler_one_use_premise],
   SimplifyJoinHandlerOneUseMachineSpec.v: the definition whose
   instance at the machine of Simplify's Rocq text is the one premise
   on the compiler's side of the two theorems of the case; the
   separate hypothesis of the model alone, good gives use_good, is
   no part of it and is of no machine), at the toy's machine,
   states, codes, readings and calls. The extra parameters and
   arguments are parameters; the lifted constants, the inlining
   state, the tracker and an extra argument are of the type of one
   value; the kind of a use is a boolean. *)
Definition jhandler_premise (replay : option (jrh * bool)) (params' : jbps)
    (use : juse) (env_at_fork : jde) (lifted : unit) (extra : jbps)
    (tenv_use : Typing_env.t) (args : list simple) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (s : jstate) : Prop :=
  ghandler_one_use_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
    c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh c_det
    c_var c_uid c_bn c_bps c_unit c_unit c_unit c_bool c_unit nat nat bool
    jreadings jparams jtv jvr jtn jnr jVs jsubkind_of jkind_of true jde_text
    jdet_te ju_env ju_tys j_to_list j_name j_kind j_useful j_raw j_width
    JMw64 j_unknown j_meet j_bottom j_add j_env_at_use j_arg_types
    j_with_replay j_define j_var_and_uid j_bv_create j_bv_var j_bv_mode
    j_create_var j_add_definition j_define_text j_fold j_fold_text
    j_map_site j_add_eqs j_de_te j_with_te j_set_ist j_set_iht j_set_dbg
    j_set_top j_add_defs j_extra_fold j_add_lifted j_extra_params j_use_kind
    true jde (fun d : jde => d) j_use_env_text replay params' use
    env_at_fork lifted extra tenv_use args params kinds s.

(* IT HOLDS AT THE TOY, FOR THE INPUTS OF THE START, AT THE STATE AFTER THE
   MAKER OF A VARIABLE RAN ([jsv]): a state of the set that holds the
   inputs (no history, the parameters of the variable made, the use
   of the start, which is inlinable; the environment of the use as
   the environment of the fork, the lifted constants, and no extra
   parameter). ITS EIGHT PARTS: the guarded form of the claim of text
   and the premise of the caller with the definition (the two
   definitions of what the environment of a use takes, as in the
   section 23); the eight claims; the law; what the state holds; the
   three conditions. *)
Definition joint_handler_premise_statement : Prop :=
  jhandler_premise None jparams0 juse0 jde0 tt jno_params Typing_env.create
    [arg0] [x0] jkinds0 jsv.

Theorem joint_handler_premise : joint_handler_premise_statement.
Proof.
  destruct joint_one_use_conditions as (Hc & Hd & He).
  split; [exact joint_map_runs_function | ].
  split; [exact joint_use_premise_with_definition | ].
  split; [exact joint_one_use_claims | ].
  split; [exact joint_u_env_follows | ].
  split; [exact (conj (conj (proj1 j_path_use) I) j_held_no_params) | ].
  split; [exact (Hc juse0 jsv eq_refl) | ].
  split; [exact (Hd jno_params jsv eq_refl) | ].
  exact (He None jparams0 juse0 tt jsv).
Qed.

(* ======================================================================== *)
(* 27. One inlinable use: the whole premise fails at an eligible state      *)
(* ======================================================================== *)

(* The use of the start with the other kind: it is not inlinable. The
   constructor of a use answers it at the state after the variable
   was made, where it is held. *)
Definition juse_ni : juse := Juse jde0 [TArg] false.

Lemma j_held_use_ni : gheld jstates jsv juse_ni.
Proof.
  destruct j_path0 as (Hok & _ & _ & _ & _ & _ & _ & Hty).
  destruct j_path_use as [Hd _].
  exact
    (proj1
       (proj2
          (j_returns_held
             (jmk (c_pair (c_pair c_de (c_list c_ty)) c_bool) c_use
                (fun p => j_mk_use (fst (fst p)) (snd (fst p)) (snd p)))
             (jde0, [TArg], false) 0 jsv jsv juse_ni ltac:(in_jcalls) Hok
             (conj (conj Hd (conj Hty I)) I) eq_refl))).
Qed.

(* THE WHOLE PREMISE IS FALSE AT AN ELIGIBLE STATE AND AT INPUTS HELD. At
   the state of the section 26, which has [gok], of the use that
   differs from the use of the start BY ITS KIND ALONE, which is held
   there with the other inputs: the getter of its kind returns and
   does not answer the inlinable kind, so THE FIRST CONDITION ON THE
   CALLER FAILS, and with it the whole premise, whatever the history,
   the environment of the fork, the lifted constants, the extra
   parameters and the model's side. (Of the use of the start, at the
   same state, the whole premise holds: [joint_handler_premise].)
   THIS IS A FAILURE AT INPUTS HELD, and not a fact of before and
   after a maker. *)
Definition joint_handler_premise_false_of_not_inlinable_statement : Prop :=
  gok jstates jsv
  /\ gheld jstates jsv (@None (jrh * bool), jparams0, juse_ni)
  /\ gheld jstates jsv (jde0, tt, jno_params)
  /\ m_run jmachine _ (j_use_kind juse_ni) 0 jsv = GReturned false jsv
  /\ forall (replay : option (jrh * bool)) (env_at_fork : jde)
       (lifted : unit) (extra : jbps) (tenv_use : Typing_env.t)
       (args : list simple) (params : list variable)
       (kinds : list (flambda_kind * param_subkind)),
       ~ jhandler_premise replay jparams0 juse_ni env_at_fork lifted extra
           tenv_use args params kinds jsv.

Theorem joint_handler_premise_false_of_not_inlinable :
  joint_handler_premise_false_of_not_inlinable_statement.
Proof.
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & _ & _).
  split; [exact j_ok_sv | ].
  split; [exact (conj (conj I Hps) j_held_use_ni) | ].
  split; [exact (conj (conj (proj1 j_path_use) I) j_held_no_params) | ].
  split; [reflexivity | ].
  intros replay env_at_fork lifted extra tenv_use args params kinds
    (_ & _ & _ & _ & _ & Hinl & _).
  pose proof (Hinl 0 jsv j_ok_sv (j_stays_refl jsv) j_held_use_ni) as H.
  unfold gwp in H. cbn in H. discriminate H.
Qed.

(* ======================================================================== *)
(* 28. One inlinable use: the calls run in order; the native form           *)
(* ======================================================================== *)

(* THE CALLS OF THE CASE RUN IN THE ORDER OF THE TEXT AND RETURN, from the
   state of the start, each from a state of the set that holds its
   input: the kind of the use (the inlinable one); THE TOY'S
   ENVIRONMENT OF A USE, WHICH ENDS AT A LATER STATE ([s1]: the setting
   of the history made a variable and the site made a name); the
   typing environment of the environment that it answered; the
   extra parameters (none), the definitions of them, their list, and
   the fold of no extra argument over it; the typing environment set
   again; the lifted constants; the four setters, with the
   environment of the fork where the text gives it. AT THE END the
   typing environment of the text of the environment reads, at that
   state, as THE MODEL'S ENVIRONMENT IN WHICH THE VARIABLE IS DEFINED.
   (THE TOY RUNS NO GETTER OF THE EXTRA ARGUMENTS, NO LOOKUP AND NO
   GETTER OF THE FORK: the premise over a machine names none.)
   AND (b), THE NATIVE FORM, FOR THE ONE READING THAT IS NEW, the
   environment of what the environment of a use answers ([use3_env]
   of the premise; at the toy what is answered is the environment):
   the environment answered is a value of the toy THAT CARRIES THE
   VARIABLE MADE BEFORE THE START AND THE NAME MADE INSIDE THE RUN (its
   typing environment defines the one and has an equation of the
   other); it is held at the state after and (ii) IS NOT HELD AT THE
   STATE OF THE START, where the name has no entry. *)
Definition joint_handler_calls_asked_statement : Prop :=
  gok jstates jsv /\ gheld jstates jsv juse0
  /\ m_run jmachine _ (j_use_kind juse0) 0 jsv = GReturned true jsv
  /\ gheld jstates jsv (@None (jrh * bool), jparams0, juse0)
  /\ m_run jmachine _ (j_use_env_text None jparams0 juse0) 0 jsv
     = GReturned jde3 s1
  /\ jsv <> s1 /\ gok jstates s1 /\ gstays jstates jsv s1
  /\ gheld jstates s1 jde3 /\ ~ gheld jstates jsv jde3
  /\ te_defs (jdet_te (jde_text s1 ((fun d : jde => d) jde3))) = [jv0]
  /\ te_eqs (jdet_te (jde_text s1 ((fun d : jde => d) jde3)))
     = [(jnm0, TArg)]
  /\ m_run jmachine _ (j_de_te jde3) 0 s1 = GReturned jte3 s1
  /\ gheld jstates s1 jno_params
  /\ m_run jmachine _ (j_extra_params jno_params) 0 s1
     = GReturned jno_params s1
  /\ gheld jstates s1 (jte3, jno_params)
  /\ m_run jmachine _ (j_add_defs jte3 jno_params) 0 s1 = GReturned jte3 s1
  /\ m_run jmachine _ (j_to_list jno_params) 0 s1 = GReturned [] s1
  /\ gheld jstates s1 (jte3, @nil unit)
  /\ m_run jmachine _ (j_extra_fold jte3 []) 0 s1 = GReturned jte3 s1
  /\ gheld jstates s1 (jde3, jte3)
  /\ m_run jmachine _ (j_with_te jde3 jte3) 0 s1 = GReturned jde3 s1
  /\ gheld jstates s1 (jde3, tt)
  /\ m_run jmachine _ (j_add_lifted jde3 tt) 0 s1 = GReturned jde3 s1
  /\ m_run jmachine _ (j_set_ist jde3 tt) 0 s1 = GReturned jde3 s1
  /\ gheld jstates s1 (tt, jde3)
  /\ m_run jmachine _ (j_set_iht tt jde3) 0 s1 = GReturned jde3 s1
  /\ gheld jstates s1 (jde3, jde0)
  /\ m_run jmachine _ (j_set_dbg jde3 jde0) 0 s1 = GReturned jde3 s1
  /\ gheld jstates s1 (jde3, true)
  /\ m_run jmachine _ (j_set_top jde3 true) 0 s1 = GReturned jde3 s1
  /\ r_env (jreadings s1) (jdet_te (jde_text s1 jde3)) tenv0.

Theorem joint_handler_calls_asked : joint_handler_calls_asked_statement.
Proof.
  destruct j_path0 as (Hok & _ & _ & _ & _ & Hps & _ & _).
  destruct j_path_use as [_ Hu].
  destruct j_path_caller as (_ & Hstw & _).
  destruct j_path
    as (Hok1 & Hst1 & _ & _ & _ & _ & _ & _ & _ & _ & Hte3 & _ & Hd01).
  destruct joint_site_runs as (_ & _ & _ & _ & _ & _ & _ & Hd3 & _).
  assert (Hnp : gheld jstates s1 jno_params).
  { exact
      (proj1
         (proj2
            (j_returns_held (jmk (c_list c_bp) c_bps j_mk_params) [] 0 s1 s1
               jno_params ltac:(in_jcalls) Hok1 I eq_refl))). }
  split; [exact Hok | split; [exact Hu | split; [reflexivity | ]]].
  split; [exact (conj (conj I Hps) Hu) | split; [reflexivity | ]].
  split; [intro E; discriminate E | split; [exact Hok1 | ]].
  split; [exact (j_stays_trans jsv jsw s1 Hstw Hst1) | ].
  split; [exact Hd3 | ].
  split.
  { intro H. pose proof (j_held_de jsv jde3 Hok H) as [[L _] _].
    cbn in L. lia. }
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact Hnp | split; [reflexivity | ]].
  split; [exact (conj Hte3 Hnp) | split; [reflexivity | ]].
  split; [reflexivity | split; [exact (conj Hte3 I) | ]].
  split; [reflexivity | split; [exact (conj Hd3 Hte3) | ]].
  split; [reflexivity | split; [exact (conj Hd3 I) | ]].
  split; [reflexivity | split; [reflexivity | ]].
  split; [exact (conj I Hd3) | split; [reflexivity | ]].
  split; [exact (conj Hd3 Hd01) | split; [reflexivity | ]].
  split; [exact (conj Hd3 I) | split; [reflexivity | ]].
  split; [split; [cbn; lia | exact I] | reflexivity].
Qed.

(* ======================================================================== *)
(* 29. One inlinable use: the lemma that carries a premise, applied         *)
(* ======================================================================== *)

(* THE GENERIC LEMMA THAT CARRIES A PREMISE TO A LATER STATE IS APPLIED AT
   THE TOY ([guse_env_premise_later],
   SimplifyJoinHandlerOneUsePremiseLemmas.v; at the machine of
   Simplify's Rocq text the two theorems of one inlinable use apply
   it, because the text asks the kind of the use before it calls
   the environment of a use). IT IS NOT A THEOREM OF THE CASE: nothing
   of [one_use_made] or of [use_made] comes from it. What the
   environment of a use takes, shown at the state of the start
   ([jsv], [joint_use_premise_with_definition]), HOLDS AT THE LATER
   STATE [jsw], which is of the set and holds the three inputs: by
   that lemma, from the laws of [stays] of the set and the new law.
   IT IS NOT PROVED AGAIN BY HAND. (At the toy the getter of the kind
   of a use answers at the state of the call; the later state here
   is the one after the setting of the history.) *)
Definition joint_use_premise_later_statement : Prop :=
  jsv <> jsw
  /\ guse_env_premise_with_definition jo jEl jo1 jEl1 jmachine jstates c_te
       c_ty c_bps c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de
       c_use c_rh c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv
       jvr jtn jnr jVs jsubkind_of jkind_of true jde_text jdet_te ju_env
       ju_tys j_to_list j_name j_kind j_useful j_raw j_width JMw64 j_unknown
       j_meet j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
       j_var_and_uid j_bv_create j_bv_var j_bv_mode j_create_var
       j_add_definition j_define_text j_fold j_fold_text None jparams0
       juse0 Typing_env.create [arg0] [x0] jkinds0 jsw.

Theorem joint_use_premise_later : joint_use_premise_later_statement.
Proof.
  destruct j_path_caller
    as (Hokw & Hstw & _ & _ & _ & Hpsw & Huw & _).
  split; [intro E; discriminate E | ].
  exact
    (guse_env_premise_later jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
       c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_bv c_de c_use c_rh
       c_det c_var c_uid c_bn nat nat bool jreadings jparams jtv jvr jtn jnr
       jVs jsubkind_of jkind_of true jde_text jdet_te ju_env ju_tys
       j_to_list j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet
       j_bottom j_add j_env_at_use j_arg_types j_with_replay j_define
       j_var_and_uid j_bv_create j_bv_var j_bv_mode j_create_var
       j_add_definition j_define_text j_fold j_fold_text joint_stays_laws
       joint_u_env_follows None jparams0 juse0 Typing_env.create [arg0] [x0]
       jkinds0 jsv jsw joint_use_premise_with_definition Hstw Hokw
       (conj (conj I Hpsw) Huw)).
Qed.

(* ======================================================================== *)
(* 30. The maker of a variable is a creator                                 *)
(* ======================================================================== *)

(* The view that says only that a variable was made: one description. *)
Definition jtv_made : gtable_view jmachine jvar unit :=
  Build_gtable_view jmachine jvar unit
    (fun s v => if vidx v <? jvars s then Some tt else None).

(* THE MAKER OF A VARIABLE IS A CREATOR, FROM EVERY STATE OF THE SET. It
   stands for [Variable.create] of the compiler, which makes an entry
   of the table of the variables (the head says where).
   - IN THE KIT'S FORM ([gcreates_fresh], SimplifyCodesSpec.v), of the
     view that says only that a variable was made ([jtv_made]): the
     call keeps the states, and where it returns the variable
     answered is new at the state of the call, has its entry at the
     state after, and every entry of before is kept. THE KIT'S FORM
     NAMES ONE DESCRIPTION, THE SAME FROM EVERY STATE, for what the
     call answers. In the view that the premises read ([jtv]) the
     description of a variable is its number: a variable keeps its
     description at the states after, and THE NUMBER OF THE VARIABLE
     NEWLY ANSWERED VARIES WITH THE STATE OF THE CALL. So the form
     with one fixed description was not established uniformly for
     [jtv]: the form as it is written is of [jtv_made].
   - OF THE VIEW THAT THE PREMISES READ ([jtv]), with the description
     of the variable answered: it is new at the state of the call,
     its entry at the state after is its number, every entry of
     before is kept, and it reads there as the model's variable of
     its number. *)
Definition joint_new_var_creator_statement : Prop :=
  gcreates_fresh jstates jtv_made tt (j_new_var tt) tt
  /\ gif_returns_ok jstates tt (j_new_var tt)
       (fun s v s' =>
          gnew_at jtv s v /\ glookup jtv s' v = Some (vidx v)
          /\ gtable_grows jtv s s'
          /\ greads_at jtv jvr s' v (mkvar (vidx v))).

(* The maker of a variable, from a state: in a view of the variables
   whose entry of a variable made is a function of its number, the
   variable answered is new at the state, has its entry at the state
   after, and every entry of before is kept. *)
Lemma j_new_var_fresh (D : Type) (f : nat -> D) (s : jstate) :
  let t :=
    Build_gtable_view jmachine jvar D
      (fun s v => if vidx v <? jvars s then Some (f (vidx v)) else None)
  in
  gnew_at t s (Jvar (jvars s))
  /\ glookup t (S (jvars s), jnames s) (Jvar (jvars s)) = Some (f (jvars s))
  /\ gtable_grows t s (S (jvars s), jnames s).
Proof.
  intro t. unfold gnew_at, gtable_grows.
  change (glookup t s (Jvar (jvars s)))
    with (if jvars s <? jvars s then Some (f (jvars s)) else None).
  change (glookup t (S (jvars s), jnames s) (Jvar (jvars s)))
    with (if jvars s <? S (jvars s) then Some (f (jvars s)) else None).
  split; [ | split].
  - destruct (Nat.ltb_spec (jvars s) (jvars s)) as [L | L];
      [lia | reflexivity].
  - destruct (Nat.ltb_spec (jvars s) (S (jvars s))) as [L | L];
      [reflexivity | lia].
  - intros i d.
    change (glookup t s i)
      with (if vidx i <? jvars s then Some (f (vidx i)) else None).
    change (glookup t (S (jvars s), jnames s) i)
      with (if vidx i <? S (jvars s) then Some (f (vidx i)) else None).
    destruct (Nat.ltb_spec (vidx i) (jvars s)) as [L | L];
      [ | intro H; discriminate H].
    destruct (Nat.ltb_spec (vidx i) (S (jvars s))) as [L' | L'];
      [intro H; exact H | lia].
Qed.

Theorem joint_new_var_creator : joint_new_var_creator_statement.
Proof.
  split; [split | ].
  - intros n s.
    exact
      (j_call_keeps_g (jmk c_unit c_var j_new_var) tt n s ltac:(in_jcalls)).
  - intros n s _ _. unfold gwp.
    exact (j_new_var_fresh unit (fun _ => tt) s).
  - intros n s _ _. unfold gwp.
    pose proof (j_new_var_fresh nat (fun i => i) s) as H. cbv zeta in H.
    destruct H as (H1 & H2 & H3).
    change (m_run jmachine _ (j_new_var tt) n s)
      with (GReturned (Jvar (jvars s)) (S (jvars s), jnames s)
            : gresult jstate jvar).
    cbv beta iota.
    split; [exact H1 | split; [exact H2 | split; [exact H3 | ]]].
    exists (jvars s). split; [exact H2 | reflexivity].
Qed.
