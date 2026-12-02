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


(* WHAT THE PORTED SIMPLIFY RETURNS for an integer operation on two tagged
   immediates, where the rule of the fold of the known numbers of one
   argument is given for the list of ONE number (the rule does not say
   that the set has one number), the other is not known, and the call
   of the port's table on that number, if it returns, returns [Exactly]
   a number: a result that is the term of a simple that A RELATION OF
   THE READER relates to such a number. And that answer TOGETHER WITH
   the model's refinement of FlambdaPortIntArithExactlySpec.v, on one
   run, UNDER ONE NEW PREMISE: a law between relations of the reader,
   which nothing supplies.

   This file is to be reviewed: the one new definition (the law) and
   the four statements. The proofs are in
   FlambdaPortIntArithExactlyResultProofs.v. Read first: README.md of
   this folder; FlambdaPortIntArithExactlySpec.v, of which this file
   uses the model's conclusion and the premises of the two statements
   as they are; FlambdaPortIntArithExactlyKernelSpec.v, of which it
   uses the reader's relation [num_simple], the seven premises of the
   kernel and the kernel itself; and
   FlambdaPortIntArithOtherSideResultSpec.v, of which it uses
   [is_simple_result] and, as a variable of the same form as in its
   statements 6 and 7, [simple_reads], and of whose statements 2, 3, 6
   and 7 its four statements have the forms. This file exports
   the first two of the three, and the second exports the third. This
   file follows no file of the compiler.

   WHAT THE FILES BEFORE THIS ONE LEFT OPEN.
   FlambdaPortIntArithExactlySpec.v says what the model's [Let] refines
   where the table answers [Exactly], and nothing of what [simplify]
   returns. FlambdaPortIntArithExactlyKernelSpec.v says what the port's
   check returns on the set of the one element [Exactly i], and nothing
   of [simplify] or of a fold. This file says what [simplify] returns,
   in a narrower case than the first of the two (the rule of the fold
   for the list of ONE number), and then has the two halves on one run.
   Its statements 1 and 2 are about the port alone: nothing of the
   model and no reading into the model is in them.

   NO NEW CLAIM ABOUT THE COMPILER IS IN THIS FILE. The claims about the
   compiler in its statements are those of the files before: the seven
   premises of the kernel and the rule of the fold; in 3 and 4 also the
   four contracts of the table and the clause of the prover. No claim
   about a comparison is made. THERE IS ONE NEW PREMISE, in 3 and 4
   only, and it is not about the compiler alone: THE LAW, below. AND
   THAT NO CLAIM IS NEW DOES NOT MEAN THAT NOTHING IS ASSUMED: the
   contracts and claims of the files before are in each statement,
   whole, and a reader of a theorem reads them there.

   THE PORT'S SIDE: THE PATH. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates, as in the
   files before. Where the prover of one argument answers known numbers
   and the prover of the other does not know, [simplify] gives the
   declared fold of the set of known numbers a function that asks the
   table about the number that it is given, and puts a possible result
   into a set ([simplify_only_one_side_known]). For the answer
   [Exactly e] the possible result is [Exactly e], and the function
   calls the port's [add] of it to the set so far. ON THE EMPTY SET
   [add] computes the set of that one element, and it calls nothing:
   no comparison. Then [simplify_check_possible_results] looks at the
   set. On the set of the one element [Exactly e] that is the kernel
   of FlambdaPortIntArithExactlyKernelSpec.v, whose head has the path
   call by call.

   A PROPERTY OF A NUMBER, IN 1 AND 2 ([number_has]). The sixth premise
   of THE CASE says of the call of the table on the known number [c]:
   if it returns, it returns [Exactly e] for a number [e] with
   [number_has e]. The conclusion says that the number of the simple
   has that property. [number_has] is ANY property of a number: the
   reader chooses it. WHY A PROPERTY, and not the equation
   [value e = result] of FlambdaPortIntArithExactlySpec.v: the port's
   half needs nothing of a reading of a number as an integer, and so 1
   and 2 name no [value] and no [result]. With the property
   [fun e => value e = result] the premise is the sixth premise of
   that file at the one number [c]: that is how 3 and 4 use 1 and 2.
   With a property that every number has, 1 says only that the result
   is the term of a simple that [num_simple] relates to some number.
   WHAT 1 AND 2 SAY OF THE NUMBER [e] OF THEIR CONCLUSION: it has the
   property, and [num_simple] relates it to the simple of the result.
   NOT that it is the number of an answer that the table gave on this
   run: the rule of the fold says nothing of the calls of the step.

   ONE KNOWN NUMBER, AND WHY. The rule of the fold is given for the
   list of the one number [c]. WHAT THE PORT'S [add] COMPUTES: on the
   EMPTY set, [add] of [Exactly e] is the set of that one element. On
   a set that has a number [Exactly e'] already, [add] of [Exactly e]
   compares the two by the DECLARED comparison of numbers; only if
   that returned 0 would the set stay a set of one element. Of a set
   of two numbers the port's text of the check makes the declared set
   of the two numbers, and, if that set answers no one number, gives
   [original_term] to the declared [SPR.create]: no contract here says
   what that maker returns of an arbitrary term. So THIS ARGUMENT
   does not reach two known numbers that both have the answer
   [Exactly]: its invariant says nothing of the set after a second
   number. One premise that could carry it further is a claim about
   the declared comparison of numbers; another is a law of what the
   declared maker returns of [original_term]. Neither is stated, and
   this file does not say that one of them is needed. THE PORT'S
   TABLE HAS SUCH A CASE: the signed [Mod] with the two divisors 1
   and -1, each with the answer of a zero (the list in the head of
   FlambdaPortIntArithExactlySpec.v; it is a reading of the port's
   text). That case is not reached here.
   WHAT THE RULE GIVES FOR ONE NUMBER, as in
   FlambdaPortIntArithOtherSideResultSpec.v: of a fold that returns,
   the accumulator has the invariant for a list that is [c] in some
   order, and that is the list of [c] itself. It does not say that the
   set [nums] has one number, that the step was called once, nor which
   calls of the table the fold made. THE INVARIANT OF THE PROOF is for
   ANY list seen, as the rule asks: nothing seen, the accumulator is
   the empty set; one number seen, it is the set of the one element
   [Exactly e] for a number [e] that has the property; two or more
   seen, nothing is said. A step keeps it. From nothing seen: the
   number is [c]; if its call of the table returns, the answer is
   [Exactly e] and [e] has the property (THE CASE), and [add] on the
   empty set computes the set of that one element. From one or more
   seen: there is nothing to show, so no claim about the comparison is
   needed.

   THE LAW ([constants_read_as_constants]): THE ONE NEW PREMISE, in 3
   and 4 only. It is about three things that the reader gives:
   [simple_reads] at [n], [value], and [num_simple]. It says: for
   every number [e] and every simple [s] of the compiler,
     if [num_simple e s],
     then [simple_reads n s (Const (Tagged_immediate (value e)))].
   In words: a simple that [num_simple] relates to a number reads, at
   [n], as the model's constant of the tagged immediate that the
   number reads as. CONSTANTS READ AS CONSTANTS.
   - WHAT KIND OF PREMISE IT IS. It is not a claim about a declared
     function of the compiler, and it is not a premise of the model.
     It names no declared function. It is A CONDITION ON WHAT THE
     READER GIVES: that three of the reader's things agree. IT IS THE
     FIRST LAW OF COHERENCE BETWEEN TWO RELATIONS OF THE READER in
     this folder: between [num_simple] and [simple_reads], with the
     reading [value]. Each contract or claim of the files before that
     has a relation of the reader is about a declared function. Until
     this file no proof used a premise about [simple_reads]:
     statements 6 and 7 of FlambdaPortIntArithOtherSideResultSpec.v
     have two, that it relates the two arguments of [simplify] to two
     simples of the model, and their proofs do not use them. The one
     [n] of the relations of the reading records what is meant and
     proves no coherence.
   - NOTHING SUPPLIES IT. No definition of [num_simple], of
     [simple_reads] or of [value] is in Rocq, and no statement says
     that the law holds of the ones that are meant. It is a premise
     and not a theorem. A list of what a theorem rests on does not
     show it.
   - ONE DIRECTION, AND AT THE ONE [n]. It does not say that a simple
     that reads as that constant is a simple of the number; not that
     [num_simple] relates a number to some simple; and nothing of a
     simple that [num_simple] relates to no number (a variable, a
     symbol, another constant). Nor that the simple has no other
     reading: [simple_reads] is a relation, and not a function. It is
     at the one [n] of the statement, and not for every numbering.
   - FOR EVERY NUMBER, compatible or not. The proofs use it at the
     number [e] of the conclusion of 1 (or 2). No premise says that
     that number is compatible: the equation [value e = result] does
     not. So with a law for the compatible numbers only THESE PROOFS
     would have no instance of it. That is said of the proofs as they
     are: it is not said that the number could not be shown
     compatible in another way.
   - THE SAME [value] is in the four contracts of the table, in the
     clause of the prover and in the sixth premise of THE CASE. So
     the law asks that the reading of a number that those have is the
     one that the reading of a simple gives to a constant.
   - TWO INSTANCES THAT SAY LITTLE. With a [simple_reads] that relates
     everything the law holds, and 3 says of the simple only that
     there is one. With a [num_simple] that relates nothing the law
     holds, and then, under the two claims of the kernel that have
     [num_simple], the check never returns (the head of
     FlambdaPortIntArithExactlyKernelSpec.v).
   - EVIDENCE, for the three that are meant: READ, WITH A BOUND. Each
     line that is named is of the file as this tree has it.
     THE SIMPLE THAT IS MEANT for a number [e] is [Simple.const] of
     [Reg_width_const.tagged_immediate e]
     (middle_end/flambda2/simplify/number_adjuncts.ml, line 256 and
     lines 288 to 289; the head of
     FlambdaPortIntArithExactlyKernelSpec.v has the rest).
     THE READING OF A SIMPLE THAT IS MEANT is [simple_to_model] of the
     converter of the model's tests
     (middle_end/flambda2/tests/semantics/types/type_converter.ml; the
     head of FlambdaPortIntArithOtherSideResultSpec.v says what it
     is). In it a constant goes to [Const] of [const_to_model] of it
     (line 451); [const_to_model] sends a constant whose description
     is [Tagged_immediate i] to the model's [Tagged_immediate] of
     [z_of_target_int i] (line 388); and [z_of_target_int i] is
     [N.z_of_int64] of [Target_ocaml_int.to_int64 i] (lines 172 to
     173). So, for those two, the law asks that [value e] is
     [z_of_target_int e] FOR EACH NUMBER [e] THAT THE RELATION THAT IS
     MEANT RELATES TO A SIMPLE, IF what was not read is as it is taken
     to be. It is not an equality of two functions on every number:
     the law asks nothing of a number that [num_simple] relates to no
     simple.
     THE SAME CONVERTER READS THE NUMBERS OF A TYPE WITH THE SAME
     FUNCTION. In [head_of_kind_naked_immediate_to_model] (lines 546
     to 556) a set of numbers that is known goes to the list of
     [z_of_target_int] of its elements (line 555). So the reading of
     a type that is meant turns the numbers of a type with that same
     function. The clause of the prover has the same [value], between
     the numbers that the compiler's prover answers and the numbers
     that are possible for the model type. HOW A TYPE OF TAGGED
     IMMEDIATES COMES TO THAT HEAD WAS NOT READ.
     THE BOUND. Each line that is named was read by the writer of
     this file AND BY TWO SECOND READERS, who found that the lines say
     what this head says of them; lines 546 to 556 by the writer and
     by one of the two. No tool compares the law with them. NOT READ,
     by any of the three: the table of constants
     (that the description of the constant that
     [Reg_width_const.tagged_immediate e] made is [Tagged_immediate e]);
     the compiler's [Simple.pattern_match'], by which the converter
     finds that a simple is a constant; what [N.z_of_int64] calls in
     model_numbers.ml of the tests; and [Target_ocaml_int.to_int64].
     The converter is OCaml of the model's tests: trusted, and not
     verified. Rocq does not have it.

   WHAT IS STATED.
   1. [gives_exactly_right_known_statement]. ABOUT THE PORT ALONE. For
      every relation [num_simple] and every property [number_has] of a
      number, under the seven premises of the kernel and the rule of
      the fold for the list of ONE number [c]: where the prover of the
      left argument does not know, the prover of the right answers the
      set [nums], and the call of [op_lhs_unknown] on [c], if it
      returns, returns [Exactly e] for a number [e] with [number_has e]
      (THE CASE, six premises): if [simplify] returns [r], THERE ARE A
      NUMBER [e] AND A SIMPLE [s] with [number_has e] and
      [num_simple e s], and [r] is the term of [s]
      ([is_simple_result s r]).
   2. [gives_exactly_left_known_statement]. The mirror: the prover of
      the left argument answers the set [nums], that of the right does
      not know, the table is [op_rhs_unknown], and the conclusion is
      the same.
   3. BOTH TOGETHER ([both_exactly_right_known_statement]). Under the
      premises of 1 with the property [fun e => value e = result],
      those of the first statement of FlambdaPortIntArithExactlySpec.v
      at the list of the one number [c], AND THE LAW: if [simplify]
      returns [r], THERE IS A SIMPLE [s] of which [r] is the term and
      which reads, at [n], as the model's constant
      [Const (Tagged_immediate result)], AND the model's [Let] of the
      operation on [arg1_m] and [arg2_m] refines the [Let] of that
      constant under [tenv] ([model_let_is_the_constant]).
   4. [both_exactly_left_known_statement]. The mirror, with
      [op_rhs_unknown] and the second statement of that file.

   IN ALL FOUR THE RESULT OF THE RUN IS LOOKED AT. That is the
   difference from FlambdaPortIntArithExactlySpec.v, where a run that
   returns is there only for the calls before the fold and the fold.

   BOTH TOGETHER: WHAT 3 AND 4 SAY, AND WHAT THEY DO NOT.
   - THE TWO HALVES ARE TIED ONLY BY THE LAW. The port's half (1 or 2)
     gives a number [e] with [value e = result] and a simple that
     [num_simple] relates to [e], of which the result is the term.
     The model's half gives the refinement to the [Let] of the
     constant [result]. The integer [result] is in both. THAT THE
     SIMPLE OF THE PORT'S HALF READS AS THE CONSTANT OF THE MODEL'S
     HALF IS THE LAW, and nothing else gives it. Without the law the
     statement would be two facts about one run, with the integer in
     common and no reading of the simple.
   - [simple_reads] IS IN THE LAW AND IN THE CONCLUSION, and nowhere
     else. ANY TWO SIMPLES OF THE MODEL THAT HAVE [argument_type] FOR
     THE TWO MODEL TYPES are in the source of the refinement, as in
     FlambdaPortIntArithExactlySpec.v: [arg1_m] and [arg2_m] may occur
     in terms (each is bound in [tenv] at the normal name mode), and
     the two model types are the types that [tenv] answers for them at
     that mode. NOTHING TIES THEM TO THE [arg1] AND [arg2] THAT
     [simplify] WAS GIVEN.
     Statements 6 and 7 of FlambdaPortIntArithOtherSideResultSpec.v
     have two premises [simple_reads] that say which simples of the
     model they are about: their target names one of them. Here the
     target names neither, and the two premises are not written: with
     them the statement would say less, and the proofs would not use
     them.
   - WHAT THE PROOFS USE. 3 follows from 1, from the first theorem of
     FlambdaPortIntArithExactlyProofs.v on the same run, and from the
     law at the number of 1. As in FlambdaPortIntArithExactlySpec.v,
     the proof of 3 does not use that [arg1_ty] reads as [ty1_m], and
     the proof of 4 does not use that [arg2_ty] reads as [ty2_m]: they
     are kept so that each statement is about the two types that read.
   - IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. The
     [Let] is of the model, for every variable, declared kind and body
     of the model: nothing says that it is a reading of the term that
     the compiler had, nor of the one that it builds from the result.
     Its source is about any two simples of the model that have
     [argument_type] for the two model types (above). The reading of
     the simple of the result is a relation of the reader, tied to the
     port's half by a law that is a premise. Nothing ties
     [simple_reads] to [type_reads] or to the model's [argument_type].
     With a [num_simple] that relates nothing, [simplify] does not
     return in the case under the premises of 3: 1 says so, and 3 then
     says nothing.
   - EVERY LIMIT OF THE MODEL'S HALF IS A LIMIT OF 3 AND 4. WHERE THEY
     ARE: the head of FlambdaPortIntArithExactlySpec.v, at WHAT IS NOT
     SAID and at WHAT IS ASSUMED. FIRST: NOTHING OF A STATE THAT
     SATISFIES THE ENVIRONMENT ONLY WITH POISON EXEMPT (the model's
     decision D26). THEN: what is asked of the types of the
     environment ([types_well_formed tenv], the model's decision D32).
     AND: the 64-bit target, and the four things that are kept apart.
     [result] need not be in the range of the tagged immediates:
     nothing asks it, here or there.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: in 1 and 2, the relation [num_simple], the
     property [number_has], the machine width, [nums], [c]; in 3 and 4
     the relation [num_simple], the numbering, the three relations of
     the reading and [n], the machine width, [value], [compatible],
     [nums], [c], [result], and the model's [tenv], two types and two
     simples.
   - CONTRACTS AND CLAIMS THAT ARE NOT PROVED, ALL OF THE FILES BEFORE.
     In all four: the seven premises of the kernel (the two contracts
     of contracts/List.v of the port, the two claims on the makers,
     and the three claims of FlambdaPortIntArithExactlyKernelSpec.v,
     two of them with [num_simple]), and the rule of the fold for the
     list of [c]. In 3 and 4 also: the four contracts of the table and
     the clause [known_result_covers] of the prover's contract, for
     the list of [c]. What evidence each has is said where it is
     defined.
   - A NEW PREMISE THAT IS NOT PROVED, in 3 and 4: the law.
   - THE PREMISES THAT SELECT THE CASE: six, as in the files before,
     the sixth for the one number [c]. Each says what one call returns
     IF IT RETURNS, for every state and every fuel, and holds of a
     call that never returns. No theorem here says which inputs of
     [simplify] are in the case.
   - IN 3 AND 4, A CONDITION ON WHAT THE READER GIVES ([c] is
     compatible; the inputs are related at [n]) AND THE PREMISES OF
     THE MODEL ([argument_type] twice, [types_well_formed tenv]), as
     in FlambdaPortIntArithExactlySpec.v.
   NOT ASSUMED IN 1 AND 2: the four contracts of the table, the clause
   of the prover, the law, and anything of the model. The premise of
   the case says what the table returns; what that answer means for
   the numbers is not needed to say what [simplify] returns.

   WHAT IS NOT SAID.
   - NOT THAT [simplify] RETURNS, and not which runs take the case.
   - NOT MORE THAN ONE KNOWN NUMBER: not the signed [Mod] with the two
     divisors 1 and -1; not the wider case with [Invalid] among the
     answers; and not the case in which both arguments have known
     numbers.
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the [dacc]
     that comes back, of [try_reify], of the cost or of the free names
     ([is_simple_result] says nothing of them). On this path the type
     is what the declared [these_unboxed] returns of the declared set
     of the number, and no claim is made of it.
   - NOT WHAT THE SIMPLE IS. In 1 and 2: only that the reader's
     relation relates to it a number that has the property. In 3 and
     4: only that it reads, at [n], as the model's constant; the
     number and [num_simple] are not in their conclusion. Not that it
     is a constant of the compiler, and not which of the two ways of
     the check made it.
   - NOT THE CONVERSE: not that a result that is the term of such a
     simple comes from this case.
   - NOT THAT THE LAW IS TRUE of the relations that are meant; not
     that a contract or a claim is true; and NOT THAT A DECLARED
     FUNCTION IS ITS PORTED TEXT.
   - NOT THAT THE TWO HALVES OF 3 AND 4 ARE TIED BY ANYTHING BUT THE
     LAW (BOTH TOGETHER, above).
   - FOUR THINGS, KEPT APART (of 3 and 4), as in the files before: the
     conditional theorem, yes; that related inputs exist, not shown;
     that the premises hold together with calls that return, not
     shown; that the relations are the converter and the replay of the
     model's tests, not shown.
   - Each statement is of the form [if_returns]: nothing of a run that
     raises or is out of fuel, and nothing of the compiler's state.
     That the extracted OCaml does what the Rocq text of the port says
     is not proved here (GUIDE.md of the port, section 8). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithExactlySpec FlambdaPortIntArithExactlyKernelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. Those of the model are written with their files, as in
   FlambdaPortIntArithExactlySpec.v: [FlambdaModel.simple] is the
   model's type of a simple, [FlambdaModel.Const] its constructor of a
   simple that is a constant, and [FlambdaModel.Tagged_immediate] the
   model's constant of a tagged immediate. [Simple.t] is the COMPILER's
   type (decl/Simple.v). The short names [P], [Tagged], [Num], [DA],
   [DE], [T], [Named], [SPR] are those of the files before.
   [SimplifyPort.contracts.List] is the port's file of the contracts of
   [List], written whole. [is_simple_result] and the two claims on the
   makers are of FlambdaPortIntArithOtherSideResultSpec.v;
   [simple_reads] is a variable of statements 3 and 4 here, as of
   statements 6 and 7 there;
   [set_of_one_number], [term_of_a_number] and [constant_of_a_number]
   are of FlambdaPortIntArithExactlyKernelSpec.v;
   [model_let_is_the_constant] is of FlambdaPortIntArithExactlySpec.v. *)

(* ======================================================================== *)
(* 1 and 2. What [simplify] returns in the case: the port alone             *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the rule of the fold of the known numbers of the right argument is
   given for the list of the ONE number [c], the left is not known, and
   the call of [op_lhs_unknown] on [c], if it returns, returns
   [Exactly e] for a number [e] that has the property
   [number_has]. If [simplify] returns [r], there are a number [e] that
   has the property and a simple [s] that [num_simple] relates to [e],
   and [r] is the term of [s]. For every relation [num_simple] and
   every property [number_has]. Nothing of the model and no reading
   into the model is here. The first seven premises are those of the
   kernel; the rule of the fold is for the list of the one number. *)
Definition gives_exactly_right_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* THE CASE. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Need_meet) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Known_result nums) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      if_returns (Tagged.op_lhs_unknown machine_width op c)
        (fun a =>
           exists e : Num.t,
             a = SimplifyPort.Simplify_binary_primitive.Exactly e
             /\ number_has e) ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).

(* The mirror: the rule of the fold of the known numbers of the left
   argument is given for the list of the one number [c], the right is
   not known, and the call of [op_rhs_unknown] on [c], if it returns,
   returns [Exactly e] for a number [e] that has the property. The
   conclusion is the same. *)
Definition gives_exactly_left_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* THE CASE. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Known_result nums) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Need_meet) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      if_returns (Tagged.op_rhs_unknown machine_width op c)
        (fun a =>
           exists e : Num.t,
             a = SimplifyPort.Simplify_binary_primitive.Exactly e
             /\ number_has e) ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).

(* ======================================================================== *)
(* The law: constants read as constants                                     *)
(* ======================================================================== *)

(* A PREMISE THAT IS NOT PROVED, ABOUT THREE THINGS THAT THE READER
   GIVES: the reading of a simple at [n], the reading of a number as an
   integer, and the relation between a number and a simple of the
   compiler. A simple that [num_simple] relates to the number [e] reads,
   at [n], as the model's constant of the tagged immediate [value e].
   One direction; for every number; at the one [n]. Nothing supplies
   it. *)
Definition constants_read_as_constants (numbering : Type)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering) (value : Num.t -> Z)
    (num_simple : Num.t -> Simple.t -> Prop) : Prop :=
  forall (e : Num.t) (s : Simple.t),
    num_simple e s ->
    simple_reads n s
      (FlambdaModel.Const (FlambdaModel.Tagged_immediate (value e))).

(* ======================================================================== *)
(* 3 and 4. Both together: the port's answer and the model's refinement     *)
(* ======================================================================== *)

(* The premises of 1 with the property [fun e => value e = result], those
   of [term_exactly_right_known_statement] at the list of the one number
   [c], and the law. If [simplify] returns [r]: there is a simple of
   which [r] is the term and which reads, at [n], as the model's
   constant of the tagged immediate [result], AND the model's [Let] of
   the operation on [arg1_m] and [arg2_m] refines the [Let] of that
   constant under [tenv]. [arg1_m] and [arg2_m] are any two simples of
   the model that may occur in terms of [tenv] (each is bound at the
   normal name mode) and whose types, as [tenv] answers them at that
   mode, are the two model types ([argument_type], twice). *)
Definition both_exactly_right_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    (* THE LAW, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* THE PROVER, for the same [value] and [nums], and the list of
         [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
        (result : Z),
        (* THE CASE. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns (Tagged.op_lhs_unknown machine_width op c)
          (fun a =>
             exists e : Num.t,
               a = SimplifyPort.Simplify_binary_primitive.Exactly e
               /\ value e = result) ->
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
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (SimplifyPort.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 (exists s : Simple.t,
                    is_simple_result s r
                    /\ simple_reads n s
                         (FlambdaModel.Const
                            (FlambdaModel.Tagged_immediate result)))
                 /\ model_let_is_the_constant tenv op arg1_m arg2_m result).

(* The mirror: the rule of the fold of the known numbers of the left
   argument is given for the list of the one number [c], the table is
   [op_rhs_unknown], and the premises are those of 2 and of
   [term_exactly_left_known_statement]. The conclusion is the same. *)
Definition both_exactly_left_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    (* THE LAW, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* THE PROVER, for the same [value] and [nums], and the list of
         [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
        (result : Z),
        (* THE CASE. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Need_meet) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns (Tagged.op_rhs_unknown machine_width op c)
          (fun a =>
             exists e : Num.t,
               a = SimplifyPort.Simplify_binary_primitive.Exactly e
               /\ value e = result) ->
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
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (SimplifyPort.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 (exists s : Simple.t,
                    is_simple_result s r
                    /\ simple_reads n s
                         (FlambdaModel.Const
                            (FlambdaModel.Tagged_immediate result)))
                 /\ model_let_is_the_constant tenv op arg1_m arg2_m result).
