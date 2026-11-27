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


(* WHAT THE PORT'S CHECK OF THE POSSIBLE RESULTS RETURNS ON THE SET OF THE
   ONE NUMBER [Exactly i], for an integer operation on two tagged
   immediates: a result that is the term of a simple that A RELATION OF
   THE READER relates to the number [i]. ABOUT THE PORT ALONE.

   This file is to be reviewed: the three new claims and the one
   statement. The proofs are in FlambdaPortIntArithExactlyKernelProofs.v.
   Read first: README.md of this folder;
   FlambdaPortIntArithOtherSideResultSpec.v, of which this file uses the
   definition of a result that is the term of a simple
   ([is_simple_result]) and the two claims on the makers as they are; and
   of the port contracts/README.md and contracts/List.v, of which it
   uses the two contracts. This file follows no file of the compiler.

   NOTHING OF THE MODEL IS IN THIS FILE, AND NO READING OF A CONSTANT INTO
   THE MODEL. The statement is about a definition of the port and about
   declared functions. (The file loads
   FlambdaPortIntArithOtherSideResultSpec.v, which loads files of the
   model; it names nothing of them.)

   WHAT IT IS FOR. Where one argument has known numbers and the port's
   table answers [Exactly e] (FlambdaPortIntArithExactlySpec.v), the
   fold of [simplify] puts the possible result [Exactly e] into a set,
   and [simplify_check_possible_results] looks at the set. That file
   says what the model's [Let] refines, and nothing of what [simplify]
   returns. THIS FILE IS THE PIECE THAT THE NEXT STEP NEEDS TO SAY WHAT
   IT RETURNS: what the check returns on the set of the one element
   [Exactly i]. It is to that step what statement 1 of
   FlambdaPortIntArithOtherSideResultSpec.v (the kernel on the set of
   the one element [Simple s]) is to its statements 2 and 3. No
   statement here is about [simplify] or about a fold. That a simple of
   the constant of a number reads as a constant of the model is not
   said here: it is for the step after, as a premise with a name.

   THE PORT'S SIDE: THE PATH. [simplify_check_possible_results] of
   Simplify_binary_primitive.v at the tagged immediates (its lines 496
   to 550), on the set of the one element [Exactly i]. The port's set of
   possible results is a list: the set is written here as the list of
   that one element. The port's text does this:
   - the set is not empty, and its one element is [Exactly i] (the
     port's own functions on its own list: Rocq computes them);
   - a call of the port's [N.term i], which at the tagged immediates is
     the declared [term_unboxed i]. ITS VALUE IS USED ON ONE OF THE TWO
     WAYS BELOW ONLY, and the call is made on both;
   - the declared [List.filter_map] over the set, with the function that
     keeps the elements that are numbers: on this set it should return
     the list of [i];
   - the declared [List.length] of the set and of that list: they
     should be 1 and 1. They are compared. BECAUSE THEY ARE EQUAL the
     port takes the way that statement 1 of
     FlambdaPortIntArithOtherSideResultSpec.v does not take;
   - the declared [of_list] of the sets of numbers, of that list: a set
     of numbers, of a declared type;
   - the port's [N.these] of that set (lines 800 to 812 of the same
     file). It calls four declared functions: [these_unboxed] of the
     set, for the type; [get_singleton] of the set; and, if that
     answers a number, [to_const] of the number and [Simple.const] of
     the constant. It returns the type, and a simple or none;
   - the declared [DA.add_variable]: nothing is needed of it;
   - the term. THE FIRST WAY, a simple was answered: the declared
     [Named.create_simple] of it, and the declared [SPR.create] of what
     that returns. THE SECOND WAY, none was answered: the declared
     [SPR.create] of what the call of [term_unboxed i] returned.
   THE CHECK MAKES NO EXPLICIT CALL OF A COMPARISON OF NUMBERS ON THIS
   PATH. The test on the two lengths is a comparison of two integers of
   Rocq. What a declared function calls inside is not said.

   [num_simple] IS THE READER'S. It is a variable of the statement,
     [num_simple : Num.t -> Simple.t -> Prop],
   between a number of the compiler and a [Simple.t] of the compiler,
   read: the simple is a simple of the constant of the number.
   - IT IS A RELATION THAT MAY HOLD. Nothing is assumed of it but the
     two claims below that have it, and NOTHING IS SUPPLIED FOR IT: no
     definition of it is in Rocq, and no statement says that it is the
     relation that is meant.
   - WHY A RELATION AND NOT A FUNCTION. A constant of the compiler is a
     number in a table that a reference holds
     (middle_end/flambda2/identifiers/int_ids.ml, its lines 361 to 378,
     as this tree has it; the table itself was not read). So this file
     does not fix one simple for a number, the same in every state.
     THAT IS A CAUTION: the lines that were read do not show that two
     states give two simples. The relation may relate several simples
     to one number, and one simple to several numbers.
   - THE SIMPLE OF THE TERM AND THE SIMPLE OF THE CONSTANT ARE NOT ASKED
     TO BE ONE SIMPLE. The first way returns the term of the simple that
     [Simple.const] returned; the second way returns the term of the
     simple that is in what [term_unboxed] returned. The statement says
     of each that the relation relates the number to it, and no more.
   - WITH A RELATION THAT RELATES EVERYTHING the statement says only
     that the result is the term of some simple. WITH A RELATION THAT
     RELATES NOTHING the two claims that have it can hold only if
     [term_unboxed i] never returns, and if [to_const i] AND THEN
     [Simple.const] of its constant never both return ([to_const]
     alone may return). The statement then says that the check never
     returns: [term_unboxed i] is called on both ways.

   THE PREMISES ABOUT OCaml'S [List]: THE TWO CONTRACTS OF THE PORT, and
   not the two claims of FlambdaPortIntArithOtherSideResultSpec.v.
   [length_is_its_text] and [filter_map_is_its_text] of the port's
   contracts/List.v say that the declared [List.length] and
   [List.filter_map] run as a text that that file gives (an equality of
   runs; the file says what that is and what stays trusted). WHY THE
   CONTRACTS: on this path the function that the filter is given
   returns a number on the element. The claim [filter_map_of_none] is
   about a function that returns none, and says nothing here. The
   contract gives what is needed: the proof uses the contract itself,
   and Rocq computes what the text returns on the port's own function
   and the list of the one element. (A theorem of that file,
   [filter_map_returns_what_is_kept], states the law in general; this
   proof does not use it.) No new claim about a list is made. A
   CONTRACT IS STRONGER THAN A CLAIM ON WHAT IS RETURNED; that it is
   true of OCaml's function is proved nowhere.

   THE TWO LANDED CLAIMS ON THE MAKERS, as they are:
   [create_simple_is_simple] and [create_of_simple_is_simple] of
   FlambdaPortIntArithOtherSideResultSpec.v. The head of that file says
   what evidence each has.

   THE THREE NEW CLAIMS, each a named proposition and a premise, and
   none a theorem. WHAT EVIDENCE EACH HAS, AND ITS BOUND. Each line
   that is named is of the file as this tree has it. EACH WAS READ BY
   THE WRITER OF THIS FILE AND BY A SECOND READER, who found that the
   lines say what this head says of them, within the bounds that it
   says. NO TOOL COMPARES THESE CLAIMS WITH THE LINES THAT SUPPORT THEM,
   and no new check is added for them. A guard of a donor's text that
   the port has still applies where a file is registered: `make follows`
   of the port stops if middle_end/flambda2/simplify/number_adjuncts.ml
   changes, since that file is the donor of the ported
   Number_adjuncts.v. THAT GUARD IS OF THE BYTES OF A FILE, and not of
   a claim.
   - [set_of_one_number]: the declared [of_list] of the sets of numbers
     of the tagged immediates, of the list of the one number [i], if it
     returns, returns a set of which the declared [get_singleton], FROM
     EVERY STATE AND FOR EVERY FUEL, if it returns, answers no number or
     the number [i]. A claim about the compiler, over OCaml's standard
     library. IT IS IN THE FORM THAT HOLDS ACROSS A CALL: in the port's
     text the declared [these_unboxed] is called between the two, so a
     claim about the two calls one after the other would not do. A
     RESTRICTED FORM THAT IS ENOUGH: it does not say that the answer is
     the number; the second way of the path closes the other answer.
     EVIDENCE: READ, WITH A BOUND.
     middle_end/flambda2/algorithms/container_types.ml: the compiler's
     sets are [Set.Make] of OCaml's standard library with functions
     written on top (lines 268 to 270); [of_list] of a list of one
     element is [singleton] of it (lines 278 to 282); [get_singleton]
     (lines 299 to 312) answers none for an empty set, and else runs
     [fold] with a function that raises an exception of its own at a
     second element, answers [choose_opt] of the set if the fold ends,
     and none if the exception came. The numbers of the tagged
     immediates have their sets from that functor
     (middle_end/flambda2/numbers/target_ocaml_int.ml, lines 601 to
     613; middle_end/flambda2/simplify/number_adjuncts.ml, line 199).
     Of [Set.Make], in THIS TREE's stdlib/set.ml: [singleton] (line
     148), [is_empty] (line 249), [fold] (lines 385 to 388),
     [choose_opt], which is [min_elt_opt] (lines 433 and 186 to 189).
     By those texts the answer is the number [i]; the claim asks less.
     THE BOUND. Of [Set.Make], only THIS TREE's stdlib/set.ml was read.
     WHICH implementation of [Set.Make] a build of the compiler links
     was not identified and not read. What is known: decl/ declares
     the values of the standard library from the compiled interface of
     the library of the OCaml that built the compiler (PROVENANCE.md of
     the port, the last section).
   - [term_of_a_number num_simple]: the declared [term_unboxed i] of the
     tagged immediates, if it returns, returns the named [Simple s] for
     a simple [s] with [num_simple i s]. A claim about the compiler and
     about the reader's relation: it says that the call returns what
     the relation relates to the number. EVIDENCE, for the relation
     that is meant: READ. number_adjuncts.ml, lines 288 to 289: the
     function is [Named.create_simple] of [Simple.const] of
     [Reg_width_const.tagged_immediate] of the number. Of the three:
     middle_end/flambda2/terms/flambda.ml, line 1398 (the constructor
     [Simple], as the head of FlambdaPortIntArithOtherSideResultSpec.v
     says); int_ids.ml, line 743 ([const] is the identity) and line 378
     ([tagged_immediate] makes the constant by an insertion into the
     table: lines 366 and 374); and
     middle_end/flambda2/identifiers/reg_width_const.ml, line 17, which
     says that [Reg_width_const] is that module of constants. THE TABLE
     WAS NOT READ (middle_end/flambda2/algorithms/table_by_int_id.ml).
     AND THE PORT HAS THE TEXT OF THE FUNCTION: the ported
     Number_adjuncts.v (its lines 438 to 441) is the port's
     transcription of lines 288 to 289, over those three declared
     functions. THAT DOES NOT MAKE THE CLAIM: the path calls the
     DECLARED [term_unboxed], over the declared type of the numbers,
     and nothing says that a declared function is its ported text.
   - [constant_of_a_number num_simple]: the declared [to_const i] and
     then the declared [Simple.const] of the constant THAT THAT CALL
     RETURNED, if both return, return a simple [s] with [num_simple i
     s]. It is about the two calls one after the other, as the port's
     text has them (its lines 807 and 808): nothing is said of
     [Simple.const] of a constant in another state. A claim about the
     compiler and about the reader's relation. EVIDENCE, for the
     relation that is meant: READ. number_adjuncts.ml, line 256
     ([to_const] is [Reg_width_const.tagged_immediate]); int_ids.ml,
     line 743 and line 378, as above. The table was not read. The
     ported Number_adjuncts.v has [to_const] as that one call (its
     lines 374 to 375); the same bound: the path calls the declared
     one.

   WHAT IS STATED: ONE STATEMENT, THE KERNEL
   ([check_of_one_number_statement]). For every relation [num_simple],
   under the two contracts, the two landed claims on the makers and the
   three new claims: the port's [simplify_check_possible_results] at
   the tagged immediates, on the set of the one element [Exactly i], if
   it returns [r], THERE IS A SIMPLE [s] WITH [num_simple i s] OF WHICH
   [r] IS THE TERM ([is_simple_result s r]). For every [i], every value
   of the variables of [simplify] that the definition takes, and ANY
   function in the place of [result_invalid]: the path does not call
   it.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: the relation [num_simple].
   - CONTRACTS THAT ARE NOT PROVED OF OCaml: the two of contracts/List.v.
   - CLAIMS THAT ARE NOT PROVED: the two landed ones on the makers, and
     the three new ones above.
   NOT ASSUMED: the four contracts of the port's table, the rule of the
   fold, a contract on a comparison, anything of [these_unboxed] or of
   [DA.add_variable], and anything of the model.

   WHAT IS NOT SAID.
   - NOT THAT THE CHECK RETURNS, and nothing of [simplify]: no statement
     here says that a run of [simplify] reaches this set.
   - NOT WHICH OF THE TWO WAYS IS TAKEN. The readings above say the
     first; the statement does not.
   - NOT WHAT THE SIMPLE IS. Only that the reader's relation relates
     the number to it. NOT THAT IT READS AS A CONSTANT OF THE MODEL.
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the [dacc]
     that comes back, of [try_reify], of the cost or of the free names
     ([is_simple_result] says nothing of them).
   - NOT A SET OF MORE THAN ONE ELEMENT, and not the six other kinds of
     integer.
   - NOT THAT A CONTRACT OR A CLAIM IS TRUE, not that the library that
     a build links is this tree's text, and NOT THAT A DECLARED
     FUNCTION IS ITS PORTED TEXT.
   - The statement is of the form [if_returns]: nothing of a run that
     raises or is out of fuel, and nothing of the compiler's state.
     That the extracted OCaml does what the Rocq text of the port says
     is not proved here (GUIDE.md of the port, section 8). *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda_kind Flambda_primitive Number_adjuncts
  Simple Simplify_primitive_result.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithOtherSideResultSpec.
Import ListNotations.

(* THE NAMES. [Tagged_arith] is the port's module of the tagged
   immediates and [Possible_result] its possible results; [SPR], [DA],
   [DE], [K], [Named] are modules of decl/; [P] and [Num] are of
   FlambdaPortIntArithTableSpec.v: the short names of the files before.
   [Num] is the declared module of the numbers of the tagged
   immediates. [SimplifyPort.contracts.List] is the port's file of the
   contracts of [List]; it is written whole, since this folder also
   sees the declared [List] and Rocq's. [SimplifyPort.decl.Simple] is
   the declared file of the simples, written whole where a function of
   it is named: a possible result and a named have a constructor of
   that name. [is_simple_result], [create_simple_is_simple] and
   [create_of_simple_is_simple] are of
   FlambdaPortIntArithOtherSideResultSpec.v, as they are. *)

(* ======================================================================== *)
(* The three new claims                                                     *)
(* ======================================================================== *)

(* A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED: the declared [of_list]
   of the sets of numbers of the tagged immediates, of the list of the
   one number [i], if it returns, returns a set of which the declared
   [get_singleton], from every state and for every fuel, if it returns,
   answers no number or the number [i]. Nothing is said of [of_list] of
   another list. *)
Definition set_of_one_number : Prop :=
  forall i : Num.t,
    if_returns (Num.Set_.of_list [i])
      (fun nums : Num.Set_.t =>
         if_returns (Num.Set_.get_singleton nums)
           (fun answer : option Num.t => answer = None \/ answer = Some i)).

(* A CLAIM ABOUT THE COMPILER AND THE READER'S RELATION THAT IS NOT
   PROVED: the declared [term_unboxed] of the tagged immediates, of the
   number [i], if it returns, returns the named [Simple s] for a simple
   [s] that the relation relates to [i]. *)
Definition term_of_a_number (num_simple : Num.t -> Simple.t -> Prop)
    : Prop :=
  forall i : Num.t,
    if_returns
      (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.term_unboxed
         i)
      (fun named : Named.t =>
         exists s : Simple.t,
           named = SimplifyPort.decl.Flambda.Simple s /\ num_simple i s).

(* A CLAIM ABOUT THE COMPILER AND THE READER'S RELATION THAT IS NOT
   PROVED: the declared [to_const] of the number [i], and then the
   declared [Simple.const] of the constant that that call returned, if
   both return, return a simple that the relation relates to [i]. The
   two calls one after the other, as the port's text has them. *)
Definition constant_of_a_number (num_simple : Num.t -> Simple.t -> Prop)
    : Prop :=
  forall i : Num.t,
    if_returns (bind (Num.to_const i) SimplifyPort.decl.Simple.const)
      (fun s : Simple.t => num_simple i s).

(* ======================================================================== *)
(* The kernel: the set of the one element [Exactly i]                       *)
(* ======================================================================== *)

(* The port's [simplify_check_possible_results] at the tagged
   immediates, on the set of the one element [Exactly i] (the port's set
   is a list). For every relation [num_simple], under the two contracts
   of [List], the two landed claims on the makers and the three new
   claims: if it returns [r], there is a simple that the relation
   relates to [i] and of which [r] is the term. The eight parameters
   before the set are the variables of [simplify] that the port's
   definition takes; [result_invalid] is ANY function. *)
Definition check_of_one_number_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) (denv : DE.t) (kind : K.t)
    (result_invalid : unit -> M SPR.t) (i : Num.t),
    if_returns
      (Tagged_arith.simplify_check_possible_results op dacc original_term
         dbg result_var denv kind result_invalid
         [Possible_result.Exactly i])
      (fun r : SPR.t =>
         exists s : Simple.t, num_simple i s /\ is_simple_result s r).
