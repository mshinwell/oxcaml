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
   immediates, where, FOR EACH ARGUMENT, THE RULE OF THE FOLD OF ITS
   KNOWN NUMBERS IS GIVEN FOR THE LIST OF ONE NUMBER (the rule does not
   say that the set has one number), each [cardinal], if it returns,
   returns at most 10, and the port's own operation on the two numbers,
   if it returns, returns a number: a result that is the term of a
   simple that A RELATION OF THE READER relates to such a number. ABOUT
   THE PORT ALONE: nothing of the model is named, and no constant is
   read into the model.

   This file is to be reviewed: the one new definition (a claim about
   two declared functions) and the one statement. The proof is in
   FlambdaPortIntArithBothKnownProofs.v. Read first: README.md of this
   folder; FlambdaPortIntArithExactlyKernelSpec.v, of which this file
   uses the reader's relation [num_simple], the seven premises of the
   kernel and the kernel itself; FlambdaPortIntArithExactlyResultSpec.v,
   of whose statement 1 the statement here has the form;
   FlambdaPortIntArithOtherSideResultSpec.v, for [is_simple_result];
   and FlambdaPortIntArithInvalidSpec.v, for the rule of the fold
   ([fold_visits]). This file exports the first of the four; through
   it Rocq has the third and the fourth. It does not load the second.
   This file follows no file of the compiler.

   WHAT THE FILES BEFORE THIS ONE LEFT OPEN.
   FlambdaPortIntArithExactlyResultSpec.v says what [simplify] returns
   where, for ONE argument, the rule of the fold of its known numbers
   is given for the list of one number, and the other is not known.
   Its head names, as not said, the case in which both arguments have
   known numbers. This file says it for ONE NUMBER ON EACH SIDE, and
   for the port alone. That answer together with a conclusion of the
   model is not here: it needs what the port's operation on two numbers
   means for the model's operation, and this file says nothing of that.

   THE PORT'S SIDE: THE PATH. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates, as in the
   files before: its first case, where the prover of each argument
   answers known numbers. THERE IS NO CALL OF THE PORT'S TABLE ON THIS
   PATH: the table is for one unknown argument. Call by call:
   - [ok_to_evaluate]: the port's own text at the integers. It answers
     yes and calls nothing; Rocq computes it.
   - TWO ASSERTIONS that the sets are not empty: the declared
     [is_empty] of each set, and the kit's assertion of the opposite.
     If [is_empty] answers that a set is empty the assertion raises,
     and the run does not return. So NO CLAIM ABOUT [is_empty] IS
     NEEDED: of a run that returns, both answered no.
   - THE BOUND: the declared [cardinal] of the first set, and, if that
     is not more than the port's [max_num_possible_results] (10), the
     declared [cardinal] of the second. If either is more than 10,
     [simplify] returns what [simplify_result_unknown] returns. THE
     CASE, below, has a premise for each.
   - The declared [cross_product] of the two sets: a set of pairs.
   - The declared fold of that set of pairs, from the empty set of
     possible results, with a function that, for a pair of numbers,
     asks the declared [DE.machine_width], calls the port's [op] on
     the two numbers and, if [op] answers a number [e], calls the
     port's [add] of the possible result [Exactly e] to the set so
     far. If [op] answers no number the set stays as it is. ON THE
     EMPTY SET [add] computes the set of that one element, and it
     calls nothing: no comparison.
   - Then [simplify_check_possible_results] looks at the set. On the
     set of the one element [Exactly e] that is the kernel of
     FlambdaPortIntArithExactlyKernelSpec.v, whose head has the path
     call by call.

   THE PORT'S [op], AND WHAT THIS FILE DOES NOT SAY OF IT. [op] is the
   port's own text ([Int_ops_for_binary_arith]). For each operation it
   calls ONE declared function of the numbers: ten in all. Six of them
   return a number IF THEY RETURN, and the port then wraps it in
   [Some]. The four of division and remainder return an optional
   number, if they return: so they may return none. Nothing here says
   that one of the ten returns. THIS FILE MAKES NO CLAIM ABOUT THOSE
   TEN FUNCTIONS. The last premise of THE CASE says what the call of
   [op] on the pair returns, if it returns: a number that has a
   property. What that number is for the integers that the two
   numbers read as is not needed to say what [simplify] returns.

   A PROPERTY OF A NUMBER ([number_has]), as in statement 1 of
   FlambdaPortIntArithExactlyResultSpec.v. The reader chooses it. The
   conclusion says that the number of the simple has that property.
   With a property that every number has, the statement says only that
   the result is the term of a simple that [num_simple] relates to
   some number. WHAT IS SAID OF THE NUMBER [e] OF THE CONCLUSION: it
   has the property, and [num_simple] relates it to the simple of the
   result. NOT that it is the number that [op] answered on this run:
   the rule of the fold says nothing of the calls of the step.

   ONE NUMBER ON EACH SIDE, AND WHY. The rule of the fold of the sets
   of numbers is given for each of the two sets, for the list of ONE
   number: [c1] for the first, [c2] for the second. THE LISTS ARE THE
   READER'S, as the list of FlambdaPortIntArithExactlyResultSpec.v is:
   the rule does not say that a set has one number. THE NEW CLAIM,
   below, then gives the rule of the fold OF PAIRS, for the set that
   [cross_product] returns and the list of the ONE PAIR [(c1, c2)].
   THE INVARIANT OF THE PROOF is for any list of pairs seen, as the
   rule asks: nothing seen, the set of possible results is empty; one
   pair seen, it is the set of the one element [Exactly e] for a
   number [e] that has the property; two or more seen, nothing is
   said. A step keeps it. From nothing seen: the pair is [(c1, c2)];
   if its call of [op] returns, it answers a number [e] that has the
   property (THE CASE), and [add] on the empty set computes the set of
   that one element. From one or more seen: there is nothing to show,
   so no claim about a comparison is needed.
   WITH MORE THAN ONE NUMBER ON A SIDE there is more than one pair.
   The port's [add] of a possible result to a set that is not empty
   compares it with the first by the port's comparison of possible
   results, which for two numbers is the DECLARED comparison of
   numbers. NO LAW OF THAT COMPARISON IS NEEDED IN THIS PROOF: [add]
   on the empty set computes without one, and after a second pair the
   invariant asks nothing. That is not a promise that no run makes a
   comparison: the rule of the fold says nothing of the calls of the
   step, and a fold that calls the step more often, and does not keep
   what those calls return, has the rule. The cases with a longer
   list are outside this statement.

   THE NEW CLAIM ([cross_product_of_one_number_each]): A CLAIM ABOUT
   THE COMPILER THAT IS NOT PROVED, about two declared functions. For
   two sets of numbers of which the declared fold has the rule for the
   list of one number each, [c1] and [c2]: the declared
   [cross_product] of the two sets, if it returns, returns a set of
   pairs of which the declared fold of pairs has the rule for the list
   of the one pair [(c1, c2)].
   - ITS FORM: THE RULE OF THE FOLD INSIDE AN [if_returns]. The rule
     ([fold_visits]) is a property of a set as a value: it speaks of
     the fold of that set from every state and for every fuel. So the
     claim, where it is assumed, can be used of the set that
     [cross_product] returned whatever is called between that call and
     the fold, and whatever the step of the fold calls: here the step
     calls the declared [DE.machine_width] and, through [op], a
     declared function of the numbers. THAT STRENGTH IS ASSUMED WITH
     THE CLAIM: it is not a theorem that a set which a declared
     function returned has the rule from every later state. A claim
     about the two calls one after the other, with one given step,
     would be weaker and would not fit the rule of the fold.
     [set_of_one_number] of FlambdaPortIntArithExactlyKernelSpec.v has
     the same form, for the same reason.
   - WHAT IT TAKES FROM THE TWO SETS: the rule of the fold for the two
     lists, and no more. It does not say which numbers a set holds.
   - IT DOES NOT FOLLOW FROM THE TWO RULES, and nothing here says that
     it does. The rule is about what a fold RETURNS: not about its
     calls, and not about which numbers a set holds. A fold of numbers
     that raises or is out of fuel on every run has the rule for
     every list, so for [c1] and for [c2] whatever the two are; and
     then the two rules say nothing that ties the set that
     [cross_product] returns to the pair [(c1, c2)]. That shows why
     the claim is a premise of its own. It is not a statement about
     the functions of the compiler.
   - WHAT IT DOES NOT SAY: that [cross_product] returns; anything of
     two sets of which a fold has the rule for a longer list; in which
     order a fold of pairs gives its pairs; that the declared
     [cross_product] is its ported text (the port has none: the entry
     is declared).
   - EVIDENCE: READ, WITH A BOUND. The lines are of this tree.
     middle_end/flambda2/numbers/target_ocaml_int.ml, lines 628 to
     632: [cross_product] is a fold of the first set, in which a fold
     of the second set calls the [add] of the set of pairs on the pair
     of the two elements; the first accumulator is the empty set of
     pairs. Lines 621 to 626 of that file: the pairs are pairs of two
     numbers, and their sets are [Container_types.Make] of the pairs;
     line 613: the sets of numbers are [Container_types.Make] of the
     numbers. middle_end/flambda2/simplify/number_adjuncts.ml, lines
     197 to 199: the numbers of the tagged immediates include that
     file, and lines 200 to 291 name no [cross_product] and no pair.
     middle_end/flambda2/algorithms/container_types.ml, lines 268 to
     270 and 316 to 321: the set of a [Container_types.Make] is
     [Set.Make] of OCaml's library with functions added (lines 271 to
     313), none of which is a [fold], an [add] or an [empty]: those
     three are the library's. stdlib/set.ml, in [Make] (line 77):
     [add] of an element to the empty set is the node of that one
     element (lines 136 to 137), before any comparison; [empty] is
     line 247; [fold] (lines 385 to 388) of the node of one element
     calls the function once, on that element.
     WHAT THE LINES GIVE, AND UNDER WHAT. For two sets that are each
     the library's set of ONE number, [c1] and [c2]: the two folds of
     [cross_product] call [add] once, on the pair of the two and the
     empty set of pairs; the result is the node of that one pair; and
     a fold of it calls its function once, on that pair. That is a
     reading of the native functions, for the ordinary finite sets
     that are meant. IT DOES NOT DISCHARGE THE CLAIM. The claim starts
     from the rule of the fold for [c1] and for [c2], and the rule
     does not say that a set holds one number. To pass from the rule
     to a set of one number, this is needed, and nothing here proves
     it: that the native fold with the step that notes each element
     returns, and returns the stored elements (with the rule, the
     first set then stores [c1] alone, and the second [c2] alone);
     and that the declared folds of the port, which are in the monad,
     do what those native folds do. So the claim stays a premise.
     THE BOUND. Each line that is named above was read by the writer
     of this file and by a second reader. No tool compares the claim
     with the lines. READ BY THE WRITER ONLY, and not by the second
     reader: the comparison of pairs (container_types.ml, lines 19 to
     24). The lines of [add] on the empty set and of [fold] that were
     read do not call it, and nothing here rests on it. NOT READ, by
     either: which implementation of [Set.Make] a build of the
     compiler links (stdlib/set.ml of this tree has the functions a
     second time, in [MakePortable], line 629); the order in which a
     fold of a set gives its elements, which matters only for more
     than one.

   THE TWO PREMISES ON [cardinal] SELECT THE CASE. Each says: the
   declared [cardinal] of the set, if it returns, returns at most 10.
   THE BOUND IS ON EACH SET, and not on a product: the port's text
   tests the first, and then the second (lines 696 to 701 of the
   ported file, which follow lines 245 to 247 of the compiler's
   simplify_binary_primitive.ml; 10 is the port's
   [max_num_possible_results], line 459, the compiler's line 133).
   THE 10 IS WRITTEN AS A NUMBER, so that the reader sees the scope of
   the statement. No check of its own watches the port's bound. The
   proof uses that Rocq computes the port's bound to 10: if the port's
   bound changes, the proof may have to change. With a greater bound
   of the port the two premises would still be enough for the
   statement.
   IF A CALL OF [cardinal] THAT A RUN REACHES RETURNS MORE THAN 10,
   the branch of the bound calls [simplify_result_unknown] (lines 702
   to 703; the compiler's line 248), and THIS FILE SAYS NOTHING OF
   THAT. It is said of a call that is reached and that returns. It
   is not what follows where a premise does not hold: a premise is
   for every state and every fuel, so it can fail at a state or a
   fuel that is not of the run, and a run need not reach the call or
   return from it. OUTSIDE ITS PREMISES THE STATEMENT GIVES NO
   CONCLUSION. The two are not claims about [cardinal]: no premise
   says that the [cardinal] of a set of one number is 1, and none
   that a [cardinal] is not negative. What the two calls returned on
   one run does not give a premise: each is for every state and
   every fuel.

   WHAT IS STATED.
   1. [gives_number_both_known_statement]. ABOUT THE PORT ALONE. For
      every relation [num_simple] and every property [number_has] of a
      number, under the seven premises of the kernel, the new claim,
      and the rule of the fold for the list of ONE number for each of
      the two sets ([c1], [c2]): where the prover of each argument
      answers its set, each [cardinal], if it returns, returns at most
      10, and the call of the port's [op] on [c1] and [c2], if it
      returns, returns a number [e] with [number_has e] (THE CASE,
      eight premises): if [simplify] returns [r], THERE ARE A NUMBER
      [e] AND A SIMPLE [s] with [number_has e] and [num_simple e s],
      and [r] is the term of [s] ([is_simple_result s r]).

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: the relation [num_simple], the property
     [number_has], the machine width, the two sets and the two numbers
     [c1] and [c2].
   - CONTRACTS AND CLAIMS THAT ARE NOT PROVED, OF THE FILES BEFORE: the
     seven premises of the kernel (the two contracts of
     contracts/List.v of the port, the two claims on the makers, and
     the three claims of FlambdaPortIntArithExactlyKernelSpec.v, two
     of them with [num_simple]); and the rule of the fold of the sets
     of numbers, twice, each for the list of one number. What evidence
     each has is said where it is defined.
   - ONE NEW CLAIM THAT IS NOT PROVED:
     [cross_product_of_one_number_each], above.
   - THE PREMISES THAT SELECT THE CASE: eight. What [DA.denv],
     [DE.typing_env], the two provers, the two [cardinal] and
     [DE.machine_width] return, and what the port's [op] returns on
     the pair. Each says what one call returns IF IT RETURNS, for
     every state and every fuel, and holds of a call that never
     returns. No theorem here says which inputs of [simplify] are in
     the case.
   NOT ASSUMED: any claim about the ten declared functions of the
   numbers that [op] calls, BEYOND THE EIGHTH PREMISE OF THE CASE, which
   says what the one that [op] calls returns on [c1] and [c2], if it
   returns (through [op]: a number that has the property, and so, of a
   division or a remainder, not none); anything of a comparison; the
   four contracts of the port's table; the clause of the prover;
   anything of the model.

   WHAT IS NOT SAID.
   - NOT THAT [simplify] RETURNS, and not which runs take the case.
   - NOT MORE THAN ONE NUMBER ON A SIDE (above): an [add] to a set
     that is not empty calls the port's comparison, which for two
     numbers is the declared one, and no law of it is here.
   - NOT THAT THE SET OF A PROVER HAS ONE NUMBER: the two lists are
     the reader's, and the rule of the fold does not say which numbers
     a set holds.
   - NOT THE CASE IN WHICH [op] ANSWERS NO NUMBER. One of the four
     declared functions of division and remainder may return none.
     WHAT WAS READ OF THAT: in the compiler's number_adjuncts.ml,
     lines 216 to 229, each of the four is ONE WRAPPER around a
     function of the numbers. The wrapper asserts that the two
     numbers have the same machine width; it answers none where the
     [equal] of the numbers answers yes on the second number and the
     [zero] of the machine width of the first; otherwise it answers
     [Some] of the result of the function, if that function returns.
     Read by the writer of this file and by a second reader. NOT
     READ: that [equal], that [zero], the four functions, and the
     representation of the numbers under them. So this is no
     contract, and no claim about the numbers for which a division
     answers none.
     THE NEIGHBOUR, NOT STATED. Where [op] answers no number the step
     of the one pair leaves the set as it is, and the check of the
     empty set answers what [simplify_result_invalid] returns. A
     statement that the result is then Invalid would need the same
     claim and rules, THE CASE with the other answer of [op], and the
     claim [create_invalid_is_invalid] of
     FlambdaPortIntArithInvalidTermSpec.v; it would not need the
     kernel. It is not stated.
   - NOT THE CASE IN WHICH A [cardinal] IS MORE THAN 10 (above).
   - NOTHING OF THE MODEL: not that the number of the result is the
     model's result of the operation on what the two numbers read as,
     and not that the simple reads as a constant of the model. Both
     need premises that are not here.
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the [dacc]
     that comes back, of [try_reify], of the cost or of the free names
     ([is_simple_result] says nothing of them).
   - NOT WHAT THE SIMPLE IS: only that the reader's relation relates
     to it a number that has the property. Not that it is a constant
     of the compiler, and not which of the two ways of the check made
     it.
   - NOT THE CONVERSE: not that a result that is the term of such a
     simple comes from this case.
   - NOT THAT A CONTRACT OR A CLAIM IS TRUE, and NOT THAT A DECLARED
     FUNCTION IS ITS PORTED TEXT.
   - The statement is of the form [if_returns]: nothing of a run that
     raises or is out of fuel, and nothing of the compiler's state.
     That the extracted OCaml does what the Rocq text of the port says
     is not proved here (GUIDE.md of the port, section 8). *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.contracts Require List.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Simple Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithExactlyKernelSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. The short names [P], [Tagged], [Num], [DA], [DE], [T],
   [Named], [SPR] are those of the files before. [Num] is the declared
   module of the numbers of the tagged immediates: [Num.cross_product],
   [Num.Set_] (its sets) and [Num.Pair.Set_] (the sets of its pairs)
   are declared entries. [Tagged.op] is the port's own text.
   [SimplifyPort.contracts.List] is the port's file of the contracts of
   [List], written whole. [fold_visits] is the rule of the fold of
   FlambdaPortIntArithInvalidSpec.v; [is_simple_result] and the two
   claims on the makers are of
   FlambdaPortIntArithOtherSideResultSpec.v; [set_of_one_number],
   [term_of_a_number] and [constant_of_a_number] are of
   FlambdaPortIntArithExactlyKernelSpec.v. *)

(* ======================================================================== *)
(* The new claim                                                            *)
(* ======================================================================== *)

(* A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED, about two declared
   functions of the numbers of the tagged immediates. For two sets of
   which the declared fold has the rule for the list of the one number
   [c1] and for the list of the one number [c2]: the declared
   [cross_product] of the two, if it returns, returns a set of pairs of
   which the declared fold of pairs has the rule for the list of the
   one pair [(c1, c2)]. The rule is asked of the returned set from
   every state and for every fuel. Nothing is said of two sets with
   longer lists. *)
Definition cross_product_of_one_number_each : Prop :=
  forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
    if_returns (Num.cross_product nums1 nums2)
      (fun all_pairs : Num.Pair.Set_.t =>
         fold_visits (Num.t * Num.t)%type Num.Pair.Set_.t
           (@Num.Pair.Set_.fold) all_pairs [(c1, c2)]).

(* ======================================================================== *)
(* What [simplify] returns in the case: the port alone                      *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the rule of the fold of the known numbers of the left argument is
   given for the list of the ONE number [c1], that of the right
   argument for the list of the ONE number [c2], each [cardinal], if it
   returns, returns at most 10, and the call of the port's [op] on [c1]
   and [c2], if it returns, returns a number [e] that has the property
   [number_has]. If [simplify] returns [r], there are a number [e] that
   has the property and a simple [s] that [num_simple] relates to [e],
   and [r] is the term of [s]. For every relation [num_simple] and
   every property [number_has]. Nothing of the model is here. The first
   seven premises are those of the kernel; the eighth is the new claim;
   the rule of the fold is for the list of the one number, for each of
   the two sets. *)
Definition gives_number_both_known_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
    forall (op : P.binary_int_arith_op) (dacc : DA.t)
      (original_term : Named.t) (dbg : Debuginfo.t)
      (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
      (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t)
      (number_has : Num.t -> Prop),
      (* THE CASE. *)
      if_returns (DA.denv dacc) (fun d => d = denv) ->
      if_returns (DE.typing_env denv) (fun e => e = te) ->
      if_returns (Tagged.prover_lhs te arg1_ty)
        (fun answer => answer = T.Known_result nums1) ->
      if_returns (Tagged.prover_rhs te arg2_ty)
        (fun answer => answer = T.Known_result nums2) ->
      if_returns (Num.Set_.cardinal nums1) (fun n => n <= 10) ->
      if_returns (Num.Set_.cardinal nums2) (fun n => n <= 10) ->
      if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
      if_returns (Tagged.op machine_width op c1 c2)
        (fun a => exists e : Num.t, a = Some e /\ number_has e) ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (fun r : SPR.t =>
           exists (e : Num.t) (s : Simple.t),
             number_has e /\ num_simple e s /\ is_simple_result s r).
