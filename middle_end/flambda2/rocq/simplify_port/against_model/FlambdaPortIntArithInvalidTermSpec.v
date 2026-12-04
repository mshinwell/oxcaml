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


(* Where the ported Simplify answers Invalid for an integer operation on
   two tagged immediates, a [Let] of the model is equivalent to [Invalid]:
   the fourth conclusion of the model's [let_int_arith_tagged_statement],
   AS A COROLLARY ABOUT TERMS OF THE MODEL.

   This file is to be reviewed: the two relations of the reading, the two
   clauses of the prover's contract, the model's conclusion as it is
   written here, the claim about the declared [SPR.create_invalid], and
   the six statements. The proofs are in
   FlambdaPortIntArithInvalidTermProofs.v. Read README.md of this folder,
   FlambdaPortIntArithTableSpec.v and FlambdaPortIntArithInvalidSpec.v
   first: this file uses their definitions and premises as they are, and
   exports the second, which exports the first. This file follows no file
   of the compiler.

   THE MODEL'S SIDE. deprecated/simplify/FlambdaSimplifyArithSpec.v,
   [let_int_arith_tagged_statement], its fourth conclusion. For two
   arguments [arg1], [arg2] of the model that have the types [ty1],
   [ty2] in a typing environment [tenv] of the model:

     if [results (fun _ _ r => r = None)], then
     [expr_equivalent_under tenv (Let x declared arith body) Invalid],

   where [arith] is the operation on the two arguments, and [results] is
   over the numbers that the two arguments may be
   ([possible_tagged_immediate tenv ty i]: [i] is in the range of the
   tagged immediates, and is among the numbers that the model's prover
   [Provers.meet_equals_tagged_immediates] answers for [ty], where it
   answers numbers; no number, where it answers that there is none).
   THE MODEL PROVES THAT STATEMENT ([let_int_arith_tagged] of
   deprecated/simplify/FlambdaSimplifyArithProofs.v). Three theorems of this
   file (1, 2 and 3 below) use it as it is and end with ITS conclusion. They
   are the first of this folder that end with a conclusion of the model
   about terms.

   THE PORT'S SIDE. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates
   ([Binary_int_arith_tagged_immediate]), as in
   FlambdaPortIntArithInvalidSpec.v. It asks a prover about the type of
   each argument, in the typing environment of its environment. THREE
   CASES ARE HERE:
   - the right argument has known numbers and the left is not known (the
     case of [simplify_invalid_is_sound_statement], which is used). The
     statement is ON THE CONDITION THAT THE RUN RETURNS AN Invalid
     RESULT, and nothing here says that it does;
   - the prover of the left argument answers [Invalid];
   - the prover of the right argument answers [Invalid]. In these two
     cases the statements about the model are for EVERY run that
     returns, whatever it returns; and two statements about the port
     alone say that the result is Invalid, under one more claim about
     the compiler that is not proved.
   NOT HERE: both arguments have known numbers; and the step with the
   left argument known, of which FlambdaPortIntArithInvalidSpec.v says
   why nothing is stated.

   WHAT IS NEW: THE CROSSING OF TYPES, OF TYPING ENVIRONMENTS AND OF THE
   PROVER (the fourth way of README.md). decl/ has the compiler's types
   ([T.t]), its typing environments ([T.Typing_env.t]) and the prover
   that [simplify] calls as declared entries: Rocq knows their types and
   no more. The model has types ([flambda_type]), typing environments
   ([Typing_env.t]) and a prover of its own.
   - ONE READING THAT THE READER GIVES, UNDER ONE NUMBERING OF THE NAMES:
     a type [numbering] and two relations that take a numbering first,
     [env_reads n te tenv] (the compiler's typing environment [te] reads
     as the model's [tenv]) and [type_reads n ty ty_m] (the same of a
     type). They are relations, not functions: a value of the compiler
     may have no reading, and two may have the same. They are variables:
     each statement is for every type of numberings and every two
     relations, and requires that ITS OWN inputs are related at ONE [n].
   - THE SHARED [n] RECORDS THAT ONE NAMESPACE IS MEANT. IT PROVES NO
     COHERENCE: two relations that a reader gives may ignore [n], or
     disagree. No law of coherence is a premise here, and the proofs
     need none.
   - THE READING THAT IS MEANT is not in Rocq. It is the converter of the
     model's tests with its numbering of names
     (middle_end/flambda2/tests/semantics/types/type_converter.ml and
     model_names.ml, in OCaml), and for a typing environment the replay
     of provers_of_compilations.ml of the same folder. They are named
     here as what is meant. No statement here says that the two
     relations are those.
   - NO READING OF A [Simple.t]. The statements need none: the
     model's conclusion needs the two model types that the compiler's
     two types read as, and not a reading of the compiler's two
     arguments. THAT IS NOT A THEOREM THAT THE PORT'S ANSWER DOES NOT
     DEPEND ON ITS ARGUMENTS: none is proved here, and none is needed.
     WHAT IT COSTS: the model's arguments [arg1_m] and [arg2_m] of a
     statement are ANY two simples of the model that have the two model
     types in [tenv] (below, under WHAT IS NOT SAID).

   THE PROVER'S CONTRACT: TWO CLAUSES, EACH A CLAIM ABOUT THE COMPILER'S
   TYPES LIBRARY THAT IS NOT PROVED. Neither is a claim about a function
   of Simplify. Both are about the declared entry that the ported code
   calls, [Number_adjuncts.For_tagged_immediates.unboxed_prover] of decl/
   ([Tagged.prover_lhs] and [Tagged.prover_rhs] are both that entry), on
   a typing environment and a type that READ as [tenv] and [ty_m] at
   [n]. Each says what holds IF THE CALL RETURNS:
   - [known_result_covers n value nums known]: if the answer is
     [Known_result nums], every number that is possible in the model
     ([possible_tagged_immediate tenv ty_m i]) is [value c] for a [c] of
     [known];
   - [invalid_has_none n]: if the answer is [Invalid], no number is
     possible in the model.
   Nothing is asked of the answer [Need_meet]. THE DIRECTION: on what
   reads, the model's prover knows at least what the compiler's knows.
   The model's theorem is about the numbers of the MODEL's prover, and
   the ported code looked at the compiler's numbers: so the model's must
   be among them. Where the model's prover does not know, or stops
   ([None]), every number in range is possible: the first clause then
   allows [Known_result nums] only if the readings of [known] are the
   whole range, and the second forbids [Invalid]. Each clause says of
   an answer no more than the proofs use: that the two provers give the
   same answer would be a stronger contract, and it is not asked. EACH
   CLAUSE IS SAID FOR ALL INPUTS THAT READ: it is a contract of the
   declared entry, not of one call, and so it is more than one statement
   uses. It is not the weakest premise that would do. Each of 1, 2 and 3
   has the one clause that its proof uses.

   ONE [nums] AND ONE [known]. The first statement fixes one set [nums]
   and one list [known], and has for THAT pair: the rule of the fold
   ([fold_visits .. nums known]), that the numbers of [known] are
   compatible, and the clause [known_result_covers n value nums known].
   [known] IS NOT A LIST THAT THE FOLD MAKES: the rule of the fold is a
   proposition about a set and a list that the reader gives, and it
   names no list. THE CLAUSE HAS [value], [nums] AND [known] ONLY, over
   the same [Num.t] and [Num.Set_.t]. The fold, [compatible] and the
   machine width are not in it: they are in the premises of
   [simplify_invalid_is_sound_statement], for the same [value], [nums]
   and [known]. No second list is chosen for the prover. The equation
   [answer = Known_result nums] of the clause is Rocq's equality on the
   declared type of the sets: it is not an equality of two sets by their
   numbers, and it shows nothing of the numbers of [nums].

   WHAT IS STATED. 1, 2 and 3 are for every numbering, every two
   relations and every [n]. 4, 5 and 6 are about the port alone.
   1. [term_invalid_right_known_statement]. The premises of
      [simplify_invalid_is_sound_statement] as they are (its seven
      premises and its five premises of THE CASE: the prover of the left
      argument answers [Need_meet], the prover of the right
      [Known_result nums]); the clause [known_result_covers] for the
      same [value], [nums] and [known]; THE READING (the typing
      environment [te] that [simplify] reads, and the two types that it
      is given, read as [tenv], [ty1_m], [ty2_m] at [n]); THE MODEL'S
      PREMISES for two simples [arg1_m], [arg2_m] of the model
      ([argument_type] and [well_formed_input], for each). THEN: if the
      ported [simplify] returns a result that is Invalid
      ([is_invalid_result]), [model_let_is_invalid tenv op arg1_m
      arg2_m]: for every [x], [declared] and [body], the model's [Let]
      of the operation on [arg1_m] and [arg2_m] is equivalent to
      [Invalid] under [tenv].
   2. [term_invalid_left_prover_statement], 3.
      [term_invalid_right_prover_statement]. Where the prover of the
      left argument, or of the right, answers [Invalid]: ON EVERY RUN
      OF [simplify] THAT RETURNS, WHATEVER IT RETURNS,
      [model_let_is_invalid tenv op arg1_m arg2_m]. They have no
      premise that the result is Invalid: the model's conclusion has no
      premise about what Simplify answers, and the proof needs none.
      (The same two sentences WITH that premise, which is the form of
      1, follow from 2 and 3 at once. 1 keeps the premise: its proof
      uses it.) THEIR CASE IS THEIR OWN: three premises (what
      [DA.denv], [DE.typing_env] and that prover return, if they
      return). It is not the case of 1: the premise of 1 about the left
      prover and that of 2 hold together only if that prover's call
      never returns. They have the clause [invalid_has_none], the
      reading and the model's premises. They do not have the fold, the
      table, the four contracts of the numbers or [create].
      TWO STATEMENTS AND NOT ONE WITH A DISJUNCTION: each then has the
      one premise of its case, and a disjunction of two premises that
      are each said for every state would not be the claim that, on one
      run, one of the two provers answered [Invalid].
   4. [answers_invalid_left_prover_statement], 5.
      [answers_invalid_right_prover_statement]: THE OTHER HALF, ABOUT
      THE PORT ALONE. They have no reading and nothing of the model. In
      the same two cases (the same three premises), and under ONE CLAIM
      ABOUT THE COMPILER THAT IS NOT PROVED ([create_invalid_is_invalid]:
      the declared [SPR.create_invalid], if it returns, returns an
      Invalid result): if [simplify] returns, its result is Invalid
      ([is_invalid_result]). Nothing is assumed of the two declared
      functions that [simplify] calls there before it ([T.bottom],
      [DA.add_variable]), nor of the other prover.
   6. [ported_create_invalid_holds_statement]: the PORTED text of
      [create_invalid] (Simplify_primitive_result.v, over the record of
      that file) has that claim. That shows why the claim is believed.
      It does not prove it of the declared function, which is the one
      that [simplify] calls.

   WHAT THE TWO HALVES GIVE TOGETHER, where a prover answers [Invalid].
   The model's Spec says of Simplify (the head of
   deprecated/simplify/FlambdaSimplifyArithSpec.v), in these words:

     Where either answers that the type has no tagged immediate, the
     term is [Invalid].

   4 and 5 say that the ported [simplify], if it returns, answers
   Invalid there. 2 and 3 say that the model's [Let] is equivalent to
   [Invalid] there. THEY ARE TWO THEOREMS WITH DIFFERENT PREMISES. 4 and
   5 have the claim on [SPR.create_invalid], and no reading. 2 and 3
   have the reading, a clause of the prover's contract and the model's
   premises, and no claim on [SPR.create_invalid]. No statement here
   has both conclusions, and neither proof uses the other.

   A PREMISE THAT THE PROOFS DO NOT USE: THE READING OF THE OTHER TYPE.
   In 1, that [arg1_ty] reads as [ty1_m]: every number that is possible
   on the left is in range, whatever the type is. In 2, that [arg2_ty]
   reads as [ty2_m]; in 3, that [arg1_ty] reads as [ty1_m]: the other
   side has no possible number. They are kept so that each statement is
   about the two types that read. Without them the statements would be
   stronger.

   THE PROOF IS NOT A CIRCLE. On a run of [simplify] that returns an
   Invalid result, [simplify_invalid_is_sound] gives: no result for
   every [c] of [known] and every left number in range. Each right
   number that is possible in the model is [value c] for a [c] of THE
   SAME [known] (the clause, on the prover's call of that run). Each
   left number that is possible is in range (the definition of
   [possible_tagged_immediate]). That is the model's premise [results
   (fun _ _ r => r = None)], and the model's theorem gives the
   conclusion. Nothing of the model's premise or conclusion is taken
   under the name of a contract. In 2 and 3 the clause leaves no
   possible number on one side, and the model's premise holds of
   nothing. 4, 5 and 6 use nothing of the model.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: the numbering, the two relations and [n]; the
     machine width, [value], [compatible], [nums], [known] (as in the
     two files before); the model's [tenv], [ty1_m], [ty2_m], [arg1_m],
     [arg2_m].
   - CLAIMS ABOUT THE COMPILER THAT ARE NOT PROVED: in 1, the four
     contracts of the table, the rule of the fold and
     [create_is_not_invalid] (FlambdaPortIntArithInvalidSpec.v says
     what each is, and what each is not); one clause of the prover's
     contract in each of 1, 2 and 3; in 4 and 5,
     [create_invalid_is_invalid].
   - A CONDITION ON WHAT THE READER GIVES: every number of [known] is
     compatible (in 1); the inputs are related at [n] (in 1, 2 and 3).
   - THE PREMISES THAT SELECT THE CASE: five in 1, three in each of 2,
     3, 4 and 5. Each says what one call of [simplify] returns on its
     arguments IF IT RETURNS, for every state and every fuel.
   - THREE PREMISES OF THE MODEL (in 1, 2 and 3), kept apart from the
     claims about the compiler, and written with the model's own
     predicates:
     [argument_type tenv arg_m ty_m] (the type is what the model's
     [simplify_simple] answers for the argument at the normal name
     mode); [well_formed_input tenv ty_m]; and, INSIDE THE CONCLUSION,
     strict satisfaction ([env_satisfies_strictly], in
     [expr_equivalent_under]). Nothing here shows that the caller of
     [simplify] gives such arguments, nor that the environments of
     Simplify have these properties.

   WHAT KIND OF EVIDENCE EACH CLAIM ABOUT THE COMPILER HAS.
   - The four contracts of the table: what
     FlambdaPortIntArithTableSpec.v says (they have a model, so they are
     no contradiction; that does not show them true of the compiler).
   - The rule of the fold: none.
   - [create_is_not_invalid]: proved of the PORTED text of the function
     ([ported_create_is_not_invalid]); that does not discharge the claim
     on the declared function.
   - [create_invalid_is_invalid]: the same. It is proved of the PORTED
     text of the function (statement 6); that does not discharge the
     claim on the declared function.
   - The two clauses of the prover's contract: COMPARED BY THE MODEL'S
     TESTS, FOR THE CONCRETE READING THAT THE TESTS USE AND ON WHAT THEY
     RAN. Not for any relations, readings of numbers or lists that a
     reader may give.
     WHO HAS CONFIRMED WHAT. A reader of the model's tests read an
     earlier form of what is said here of the tests, and corrected it:
     what is said of them below is from that answer. A reader of the
     model's typing environment read, in the compiler, that the declared
     entry is the types library's [meet_equals_tagged_immediates]
     (number_adjuncts.ml), and read the functions of that prover in
     provers.ml beside the model's (types/provers/FlambdaProvers.v): the
     same cases, in the same order, with the same answers, but for the
     differences that the head of the model's file lists and for one fold
     that runs in another order on the two sides (that the answer does
     not depend on that order is its reasoning, and not a theorem). It
     did not read what those functions call outside provers.ml, the
     expansion of a head among them. WHAT IS SAID HERE OF THE MODEL'S
     PROVERS HAS NO SUCH CONFIRMATION.
     WHAT THE TESTS USE, each trusted and not verified (the files are in
     middle_end/flambda2/tests/semantics/types/; rocq/TRUST-LEDGER.md, at
     the root of the repository, has the list): the converter of types
     (type_converter.ml), the numbering of names (model_names.ml), the
     numbers (model_numbers.ml); the normal form of a type and of a set,
     by which two answers are found the same (model_type.ml); the
     conversion of answers (prover_answers.ml); the table of the provers
     (prover_table.ml): that an entry calls the function of the compiler
     that it names and the model's with the same arguments, and its
     guard, which decides what a stop is (that a caught stop comes from
     the compiler's function is trusted); the replay and its gate
     (provers_of_compilations.ml), as the reading of an ENVIRONMENT; and
     Rocq's extraction: the model's side that runs is the OCaml that is
     extracted from the model, not the Rocq term.
     WHAT IS COMPARED, for this prover. Two answers are the same when
     they have the same constructor and, for [Known_result], the same
     numbers as sets; a caught stop of the compiler and [None] of the
     model are the same answer. That is a stronger sentence than the
     clauses. NO RECORDED RUN HAS SEEN A STOP OF THIS PROVER, NOR [None]
     OF THE MODEL'S: both answered on every input.
     provers_of_compilations.ml compares on environments that Simplify
     computed for listed units, replayed: THREE answers, in Simplify's
     environment, in the compiler's own replay of it, and in the model's
     replay. provers_difftest.ml compares on generated environments, and
     THERE THE CONVERTER RUNS THE OTHER WAY: the type is generated as a
     type of the model, and the compiler's is made from it. The two
     differences that that test records are not of this prover. With the
     kind checks off, which is the setting of every run that asks this
     prover, the compiler answers [Invalid] for a type that is not of
     kind value: so an [Invalid] that was compared is not always of a
     variant.
     HOW MUCH. The README of the tests
     (provers_of_compilations.README.md) has totals of its runs for all
     the provers together. The share of this prover in those runs is in
     no committed file, nor is how many of its answers there were
     [Known_result] or [Invalid], which are the only answers of which the
     clauses say something. The expected files of the two tests have
     counts for this prover, by kind of answer, on what is run again with
     the tests: a shorter list of units, and the generated cases.
     WHAT THAT EVIDENCE IS NOT. The replayed environments are SNAPSHOTS
     that Simplify reports at the start of a continuation handler that it
     simplifies and at the end of a unit: not a point where Simplify
     called a prover.
     THE QUESTIONS ARE ABOUT THE NAMES OF A SNAPSHOT. For each name they
     are the type that Simplify would give a prover for that name as an
     argument (the alias of its canonical simple, which may be a
     constant), the alias of the name, and the type that the environment
     stores for it. No question is one that Simplify asked, and none is
     at the place of a call. An argument that is written as a constant in
     the term is not asked.
     THE READING OF AN ENVIRONMENT IS A PROCEDURE WITH A CHECK, not a
     function. The environment is made again in the model by the model's
     own functions, and it counts as the reading only if a finite gate
     lets it in (the machine width; six readers of an environment, asked
     of every name; whether it is bottom). So a statement that means that
     reading by [env_reads] is about environments that the gate lets in.
     An environment can be lost whole, for a type with no reading among
     other reasons.
     NO TEST OF THESE EVALUATES A PREDICATE OF A SPEC FILE. The evidence
     is about the answers of the model's prover, from which
     [possible_tagged_immediate] is defined; it is not about that
     predicate.
     THE UNITS OF THE REPLAY ARE TEXTS OF FLAMBDA (.fl files). None comes
     through the front end of the compiler, and there is no .cmx file of
     another unit.
     The comparison does not show [argument_type], [well_formed_input] or
     strict satisfaction, nor that the compiler's answer is right. And
     the snapshots come through a hook of the compiler that is not
     confirmed (the model's decision D33).

   WHAT IS NOT SAID.
   - FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
     POISON EXEMPT. The model's conclusion is about the states of the
     MODEL's machine that satisfy [tenv] STRICTLY: every name that has a
     value has the type that the environment gives it, with no
     exemption. The model says of its statements of this kind (the head
     of deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v, the model's
     decision D26), in these words:

       After the unboxing of variants the environments that Simplify
       builds are satisfied only with poison exempt, and these
       statements do not apply there.

     So 1, 2 and 3 say nothing of such a state. What is left
     out, by the model's [exempt_by_poison]
     (types/env/FlambdaTypingEnvSpec.v): a state in which a name that
     holds poison has a type that poison has not, or in which a name
     has as its type an [Is_int] or a [Get_tag] relation on a name that
     holds poison. STRICT IS NOT FREE OF POISON. The same file says, in
     these words:

       To be strictly satisfied is not to be free of poison. A name may
       hold poison where its type admits it: the unknown type, an alias
       of a name that holds it, the type of the values that are not
       null.

     This is a limit of the model's theorem. It is not a limit of the
     port's proof, and it is not to be lost at the crossing.
     STRICT SATISFACTION IS INSIDE [expr_equivalent_under]: it is said
     for every state of the model's machine (variables, continuations,
     statics, heap, record of reads). It is not about the state of the
     port's monad ([ocaml_state]), which is the compiler's own state
     while it compiles. The two are not the same thing, and no premise
     here ties them.
   - A COROLLARY ABOUT TERMS OF THE MODEL. NOT ABOUT THE IMAGE OF THE
     ACTUAL ARGUMENTS. [arg1_m] and [arg2_m] are any two simples of the
     model that have the model types [ty1_m] and [ty2_m] in [tenv].
     Nothing says that they are readings of the [arg1] and [arg2] that
     [simplify] was given. Nothing says that the [Let] of the conclusion
     is a reading of the term that the compiler had before Simplify.
     AND NOT ABOUT THE [Let] THAT THE COMPILER BUILDS: [simplify] returns
     a part of a term (a result and a new environment), and the
     conclusion is for every [x], [declared] and [body] of the model.
     What [Simplify_let_expr] and [Expr_builder] make of the result is
     not here. A statement about the image of the actual arguments needs
     a reading of [Simple.t] and the caller of [simplify].
   - FOUR THINGS, KEPT APART, of 1, 2 and 3.
     1. The conditional theorem, for the relations that are given: YES.
     2. That related inputs exist: NOT SHOWN. The relations are
        variables; with relations that relate nothing, each of the
        three says nothing.
     3. That the other premises hold together, with calls that return:
        NOT SHOWN. Each premise of a case and each clause of the
        prover's contract says what a call returns if it returns; it
        holds of a call that never returns (FlambdaPortIntArithInvalidSpec.v
        has the instance of the two provers, which are one declared
        entry). And a typing environment of the model may have no state
        that satisfies it strictly: the conclusion then holds of
        nothing.
     4. That the two relations are the converter and the replay of the
        model's tests: NOT SHOWN. Rocq does not have them. They are
        named above, by file.
   - [well_formed_input] IS ABOUT EVERY TYPE OF THE ENVIRONMENT, not only
     the argument's: it is [types_well_formed tenv] and
     [type_well_formed ty_m]. The model says that Simplify makes no such
     test (the head of deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v), and
     that the premise asks more of a type than the compiler checks
     (types/provers/FlambdaProversSpec.v, at [well_formed_input]; the
     model's decision D32). WHAT EVIDENCE IT HAS, as a reader of the
     model's tests words it (one count of units is left out here):
     CHECKED, NOT COMPARED, BY THE MODEL'S TEST types_of_compilations.ml
     (middle_end/flambda2/tests/semantics/types/), AND ONLY TYPE BY TYPE.
     For each snapshot that Simplify reports for the units of the test's
     list that it simplifies (texts of Flambda, default flags), and for
     each variable that the snapshot's levels define and each symbol that
     it defines, the type that the compiler's [find] gives is taken to
     the model by the trusted converter, and the model's extracted
     [type_well_formed] is run on it. It is true of all 3691 (each
     different type of a name once; the count is in the expected file of
     the test, types_of_compilations.expected, in its line of
     [type_well_formed], where the word agree means that the predicate is
     true: the compiler has no such test to agree with). The test makes
     no environment of the model: it does not evaluate
     [types_well_formed] of any environment, nor [type_well_formed] of
     the type that a prover is asked. So it is evidence for one
     ingredient of [well_formed_input], on snapshots, and not for the
     premise.
   - IN 1, NOTHING THAT [simplify_invalid_is_sound_statement] DOES NOT
     SAY: one direction, not completeness. AND IN ALL: not which runs
     take a case; nothing of the answers with a term, nor of the type
     that the result variable gets.
   - IN 1, NOT THAT [simplify] RETURNS AN Invalid RESULT. Where the
     port's text takes the Invalid way, it ends with the declared
     [SPR.create_invalid]. 1 has no claim on that entry: it says what
     holds IF the result is Invalid ([is_invalid_result]). In the two
     other cases 4 and 5 say that the result is Invalid, under
     [create_invalid_is_invalid]: a claim, not a theorem.
   - NOT THE COMPILER'S 31-BIT IMMEDIATES. The model is of the 64-bit
     target only: [possible_tagged_immediate] and the operation are at
     the width of the model's tagged immediates ([tagged_width]). An
     environment of another machine width than the model's has no
     reading that is meant.
   - NOTHING NEW ABOUT DIVISION BY ZERO. That [Div] and [Mod] have no
     result on a zero divisor is the model's choice (decision D14, at
     [eval_int_arith]; FlambdaPortIntArithInvalidSpec.v quotes it). In
     1 the conclusion agrees with the model because of that choice, and
     only under it.
   - NOT THAT THE MODEL IS THE COMPILER. 1, 2 and 3 are about the
     model's definitions, which the model's files give as to be
     reviewed against the compiler. And they stand on three choices of
     the model that are marked for the human: D14 (no result on a zero
     divisor), D26 (strict satisfaction, and poison), D32 (what is
     asked of a well-formed type). A list of what a theorem rests on
     does not show those.
   - NOTHING OF A RUN OF [simplify] THAT RAISES OR IS OUT OF FUEL, AND
     NOTHING OF THE COMPILER'S STATE. Each statement is of the form
     [if_returns]. A premise that says what a call returns if it returns
     does not show that the call returns: the proofs take the prover's
     return from the run of [simplify] that returns, and assume no
     termination.
   - That the extracted OCaml does what the Rocq text of the port says
     is not proved here (GUIDE.md of the port, section 8).

   REACH OF [term_invalid_left_prover] and [term_invalid_right_prover]:
   SAYS NOTHING OF THE COMPILER UNDER ANY READING SATISFYING THE STATED
   COVERAGE AND CONDITIONS: each of them assumes the premise
   [invalid_has_none] (coverage and conditions: the alias of the tagged
   1 and the empty environment, related at the statement's chosen
   numbering index), which fails as specified in its entry (README.md,
   the section CLAIMS THAT DO NOT HOLD OF THE COMPILER). A reading
   outside an entry's coverage and conditions is not classified by that
   entry; another entry may still apply. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvRefinementSpec FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Number_adjuncts
  Or_invalid Simple Simplified_named Simplify_primitive_result
  Target_system.
From SimplifyPortAgainstModel Require Export FlambdaPortIntArithInvalidSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* EACH NAME OF THE MODEL IS WRITTEN WITH ITS FILE, but those of
   deprecated/simplify/FlambdaSimplifyArithSpec.v ([possible_tagged_immediate])
   and the constructors of the model's primitives, which are written with
   [Model] as in FlambdaPortIntArithTableSpec.v:
   - [FlambdaModel]: terms/FlambdaModel.v ([variable], [simple], [expr],
     [Let], [Prim], [Invalid]);
   - [FlambdaKindModel]: terms/FlambdaKindModel.v ([flambda_kind],
     [Standard_tagged_immediate]);
   - [FlambdaTypeGrammar.flambda_type]: types/grammar/FlambdaTypeGrammar.v;
   - [FlambdaTypingEnv.Typing_env.t]: types/env/FlambdaTypingEnv.v;
   - [FlambdaSimplifyPrimitivesSpec.argument_type],
     [FlambdaProversSpec.well_formed_input],
     [FlambdaTypingEnvRefinementSpec.expr_equivalent_under]: the model's
     three predicates, as they are.
   The short names [P], [Tagged], [Num], [Model], [DA], [DE], [T], [Named],
   [SPR] are those of the two files before: [T] is decl/Flambda2_types.v
   of the port, so [T.t] and [T.Typing_env.t] are the COMPILER's; [SPR] is
   decl/Simplify_primitive_result.v. *)

(* ======================================================================== *)
(* One reading, and the two clauses of the prover's contract                *)
(* ======================================================================== *)

Section One_reading.

  (* THE READER GIVES THESE THREE. A type of numberings of the names, and
     for each numbering what a typing environment and a type of the
     compiler read as in the model. Nothing is assumed of them. *)
  Variable numbering : Type.
  Variable env_reads :
    numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop.
  Variable type_reads :
    numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop.

  (* A CLAIM ABOUT THE COMPILER'S TYPES LIBRARY THAT IS NOT PROVED. The
     declared prover of the tagged immediates, on a typing environment
     and a type that read as [tenv] and [ty_m] at [n]: if it returns the
     answer [Known_result nums], every number that is possible in the
     model for [ty_m] is the reading of a number of [known]. It is said
     for one set [nums] and one list [known]. Nothing is said of another
     answer, of the state, of an exception or of a run out of fuel. *)
  Definition known_result_covers (n : numbering) (value : Num.t -> Z)
      (nums : Num.Set_.t) (known : list Num.t) : Prop :=
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      env_reads n te tenv ->
      type_reads n ty ty_m ->
      if_returns
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun answer =>
           answer = T.Known_result nums ->
           forall i : Z,
             possible_tagged_immediate tenv ty_m i ->
             exists c : Num.t, In c known /\ value c = i).

  (* A CLAIM ABOUT THE COMPILER'S TYPES LIBRARY THAT IS NOT PROVED. The
     same prover, on the same inputs: if it returns the answer [Invalid],
     no number is possible in the model for [ty_m]. *)
  Definition invalid_has_none (n : numbering) : Prop :=
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      env_reads n te tenv ->
      type_reads n ty ty_m ->
      if_returns
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun answer =>
           answer = T.Invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i).

End One_reading.

(* ======================================================================== *)
(* The model's conclusion                                                   *)
(* ======================================================================== *)

(* The conclusion of the fourth part of the model's
   [let_int_arith_tagged_statement], at the port's operation read as the
   model's ([int_arith_op_of_port]) and at two simples of the model: for
   every variable, every declared kind and every body, the [Let] of the
   operation on the two simples is equivalent to [Invalid] under [tenv].
   [expr_equivalent_under] is the model's: for every state of the model's
   machine that satisfies [tenv] strictly. *)
Definition model_let_is_invalid (tenv : FlambdaTypingEnv.Typing_env.t)
    (op : P.binary_int_arith_op) (arg1_m arg2_m : FlambdaModel.simple)
    : Prop :=
  forall (x : FlambdaModel.variable)
    (declared : FlambdaKindModel.flambda_kind) (body : FlambdaModel.expr),
    FlambdaTypingEnvRefinementSpec.expr_equivalent_under tenv
      (FlambdaModel.Let x declared
         (FlambdaModel.Prim
            (Model.Binary
               (Model.Int_arith FlambdaKindModel.Standard_tagged_immediate
                  (int_arith_op_of_port op)))
            [arg1_m; arg2_m])
         body)
      FlambdaModel.Invalid.

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], in the
   case of [simplify_invalid_is_sound_statement]. The premises before THE
   PROVER are those of that statement, and THE CASE is its case; [te] is
   the typing environment that [simplify] reads. If [simplify] returns an
   Invalid result, the model's [Let] is equivalent to [Invalid] under
   [tenv], for any two simples of the model that have the model types
   [ty1_m] and [ty2_m] there. *)
Definition term_invalid_right_known_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    create_is_not_invalid ->
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* THE PROVER, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* THE CASE. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        (* THE READING, at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          (* THE MODEL'S PREMISES. *)
          forall arg1_m arg2_m : FlambdaModel.simple,
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
            FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
            FlambdaProversSpec.well_formed_input tenv ty1_m ->
            FlambdaProversSpec.well_formed_input tenv ty2_m ->
            if_returns
              (SimplifyPort.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r =>
                 is_invalid_result r ->
                 model_let_is_invalid tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 2 and 3. A prover answers that the type has no tagged immediate          *)
(* ======================================================================== *)

(* The same [simplify], where the prover of the LEFT argument answers
   [Invalid]. THE CASE is three premises: what [DA.denv], [DE.typing_env]
   and that prover return, if they return. If [simplify] returns,
   WHATEVER IT RETURNS, the model's [Let] is equivalent to [Invalid]
   under [tenv]. *)
Definition term_invalid_left_prover_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering),
    (* THE PROVER. *)
    invalid_has_none numbering env_reads type_reads n ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
      (* THE CASE. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Invalid) ->
      (* THE READING, at [n]. *)
      forall (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
        env_reads n te tenv ->
        type_reads n arg1_ty ty1_m ->
        type_reads n arg2_ty ty2_m ->
        (* THE MODEL'S PREMISES. *)
        forall arg1_m arg2_m : FlambdaModel.simple,
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaProversSpec.well_formed_input tenv ty1_m ->
          FlambdaProversSpec.well_formed_input tenv ty2_m ->
          if_returns
            (SimplifyPort.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun _ => model_let_is_invalid tenv op arg1_m arg2_m).

(* The same, where the prover of the RIGHT argument answers [Invalid].
   Nothing is asked of what the prover of the left argument answers. *)
Definition term_invalid_right_prover_statement : Prop :=
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (n : numbering),
    (* THE PROVER. *)
    invalid_has_none numbering env_reads type_reads n ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
      (* THE CASE. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Invalid) ->
      (* THE READING, at [n]. *)
      forall (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
        env_reads n te tenv ->
        type_reads n arg1_ty ty1_m ->
        type_reads n arg2_ty ty2_m ->
        (* THE MODEL'S PREMISES. *)
        forall arg1_m arg2_m : FlambdaModel.simple,
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaProversSpec.well_formed_input tenv ty1_m ->
          FlambdaProversSpec.well_formed_input tenv ty2_m ->
          if_returns
            (SimplifyPort.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun _ => model_let_is_invalid tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 4, 5 and 6. The other half: the port answers Invalid there               *)
(* ======================================================================== *)

(* A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED: the declared
   [SPR.create_invalid], if it returns, returns an Invalid result. *)
Definition create_invalid_is_invalid : Prop :=
  forall dacc : DA.t,
    if_returns (SPR.create_invalid dacc) is_invalid_result.

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the prover of the LEFT argument answers [Invalid]: the case of 2. If
   [simplify] returns, its result is Invalid. Nothing of the model and no
   reading is here. *)
Definition answers_invalid_left_prover_statement : Prop :=
  create_invalid_is_invalid ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
    (* THE CASE. *)
    if_returns (DA.denv dacc) (fun d => d = denv) ->
    if_returns (DE.typing_env denv) (fun e => e = te) ->
    if_returns (Tagged.prover_lhs te arg1_ty)
      (fun answer => answer = T.Invalid) ->
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc
         original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
      is_invalid_result.

(* The same, where the prover of the RIGHT argument answers [Invalid]:
   the case of 3. Nothing is asked of what the prover of the left
   argument answers. *)
Definition answers_invalid_right_prover_statement : Prop :=
  create_invalid_is_invalid ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
    (* THE CASE. *)
    if_returns (DA.denv dacc) (fun d => d = denv) ->
    if_returns (DE.typing_env denv) (fun e => e = te) ->
    if_returns (Tagged.prover_rhs te arg2_ty)
      (fun answer => answer = T.Invalid) ->
    if_returns
      (SimplifyPort.Simplify_binary_primitive
         .Binary_int_arith_tagged_immediate.simplify op dacc
         original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
      is_invalid_result.

(* The port's text of [create_invalid] (Simplify_primitive_result.v, over
   the record of that file) has the claim: if it returns, the result is
   [Simplified] of a record whose [simplified_named] is [Invalid]. *)
Definition ported_create_invalid_holds_statement : Prop :=
  forall dacc : DA.t,
    if_returns (SimplifyPort.Simplify_primitive_result.create_invalid dacc)
      (fun r =>
         match r with
         | SimplifyPort.decl.Simplified_named.Simplified simplified =>
           SimplifyPort.Simplify_primitive_result.simplified_named
             simplified
           = SimplifyPort.decl.Or_invalid.Invalid
         | SimplifyPort.decl.Simplified_named.Rewritten _ => False
         end).
