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
   immediates, where EACH argument has ONE known number, TOGETHER WITH
   THE MODEL'S REFINEMENT, on one run. If [simplify] returns [r], there
   is an integer [result] such that [r] is the term of a simple that
   reads, at [n], as the model's constant of the tagged immediate
   [result], AND the model's [Let] of the operation on two arguments of
   the model refines the [Let] of that constant. UNDER NO NEW CLAIM
   ABOUT THE COMPILER, and with no new definition: the contracts, the
   claims, the clause of the prover and the law are those of the files
   before this one. So are the premises of the case, one of them in a
   weaker form (below, WHAT IS ASSUMED).

   EVERY RESULT OF THIS FILE IS FOR THE 64-BIT MACHINE WIDTH ONLY. The
   equation [machine_width = Target_system.Machine_width.mk_Sixty_four]
   is a premise of both statements, and the first premise of each of
   the ten claims on the numbers that they have. HERE THE EQUATION SAYS
   TWO THINGS (below, THE EQUATION OF THE MACHINE WIDTH HERE): it lets
   the proof use the ten claims; and, with the premise of the case on
   the call of the declared [DE.machine_width], it says that IF THAT
   CALL RETURNS, ITS ANSWER IS THE MAKER. It does not say that the
   call is made on a run. A 32-bit target is outside both theorems. It
   is the model's decision D17, which is open (DECISIONS.md of the
   model, line 61).

   THAT NO CLAIM IS NEW DOES NOT MEAN THAT NOTHING IS ASSUMED. The
   contracts, the claims, the clause, the law and the premises of the
   case are in each statement, whole, and a reader of a theorem reads
   them there. WHAT IS ASSUMED, below, has each with the file that
   defines it and has its evidence.

   This file is to be reviewed: the two statements. It has no
   definition but them. The proofs are in
   FlambdaPortIntArithTwoNumbersResultProofs.v. Read first: README.md
   of this folder; FlambdaPortIntArithBothKnownSpec.v, for what
   [simplify] returns in the case, about the port alone, and for its
   path call by call; FlambdaPortIntArithTwoNumbersSpec.v, for the ten
   claims, the equation, the cover and the property
   [model_let_is_the_number]; FlambdaPortIntArithExactlyResultSpec.v,
   for the law [constants_read_as_constants] and for the form of the
   conclusion (its statements 3 and 4); and
   FlambdaPortIntArithInvalidTermSpec.v, for the clause of the prover
   ([known_result_covers]). This file exports the first three; through
   them Rocq has the fourth. This file follows no file of the compiler.

   WHAT THE FILES BEFORE THIS ONE LEFT OPEN.
   FlambdaPortIntArithBothKnownSpec.v says what [simplify] returns
   where each argument has one known number: the term of a simple that
   a relation of the reader relates to a number that has a property of
   the reader. It names nothing of the model.
   FlambdaPortIntArithTwoNumbersSpec.v says what the port's [op] on two
   numbers is for the model's operation and for the model's [Let], and
   nothing of [simplify]. Each says that a statement with the two
   together is not in it. THIS FILE HAS THE TWO TOGETHER.

   THE TWO HALVES, AND WHAT TIES THEM. Both are about one run of
   [simplify] that returns.
   - THE PORT'S HALF is the theorem of
     FlambdaPortIntArithBothKnownSpec.v, with ITS PROPERTY OF A NUMBER
     NO LONGER THE READER'S: it is [model_let_is_the_number value op
     c1 c2] of FlambdaPortIntArithTwoNumbersSpec.v. That theorem asks,
     as the eighth premise of its case, that the call of the port's
     [op] on [c1] and [c2], if it returns, returns a number that has
     the property. Statement 3 of FlambdaPortIntArithTwoNumbersSpec.v
     gives the property of a number that [op] returned, under the
     equation, the ten claims and that [c1] and [c2] are compatible.
     THAT [op] RETURNS [Some] OF A NUMBER, if it returns, is a premise
     of the case in statement 1 of this file; in statement 2 it is the
     second theorem of that file, for the six operations that are no
     division and no remainder. So the port's half gives: a number [e]
     that has the property, and a simple [s] that [num_simple] relates
     to [e], of which the result is the term.
   - THE COVERS, ON THE RUN. The property of [e] asks two covers:
     that [c1] and [c2] are the covers of the two model types
     ([one_number_covers]). THE CLAUSE OF THE PROVER GIVES THEM, twice.
     The first four calls of [simplify] are [DA.denv], [DE.typing_env]
     and the prover of each argument. The premises of the case say
     that each call of a prover, if it returns, returns the known set;
     and the clause says that a call that returned the known set has
     the cover, for the list of the one number. So on a run of
     [simplify] that returns, both covers hold. The clause is an
     [if_returns]: without a run in which the prover returned it gives
     nothing.
   - THE MODEL'S HALF. With the two covers, the two arguments of the
     model that have the two model types, and the types of the
     environment well formed, the property of [e] is the model's
     refinement to the [Let] of the constant [value e]
     ([model_let_is_the_constant]).
   - THE LAW ties the simple to the constant: [s], which [num_simple]
     relates to [e], reads at [n] as the model's constant of the
     tagged immediate [value e]. THE TWO HALVES ARE TIED ONLY BY THE
     LAW AND BY THE COVERS. The integer [result] of the conclusion is
     [value e].

   THE INTEGER OF THE CONCLUSION ([result]): WHAT IS SAID OF IT, AND
   WHAT IS NOT. The conclusion says that there is one: A constant that
   the simple of the result reads as, at [n], is the constant of the
   model's refinement. It does not say that the simple has no other
   reading: [simple_reads] is a relation, and not a function. In
   statements 3 and 4 of FlambdaPortIntArithExactlyResultSpec.v the
   integer is given before the run, by a premise on the table. Here no
   premise gives it: the port's [op] is in the monad, and nothing says
   that two calls of it return the same number. WHAT THE PROOF HAS:
   [result] is the reading of a number that has the property and that
   [num_simple] relates to the simple. THE CONCLUSION DOES NOT SAY
   THAT: the number and [num_simple] are not in it. NOT SAID, by the
   conclusion or by the proof: that [result] is the reading of the
   number that [op] answered on this run (the rule of the fold says
   nothing of the calls of the step); that [result] is a result of the
   model's operation on what [c1] and [c2] read as (the model's first
   conclusion is for an operation that has no result, or the chosen
   one); that [result] is in the range of the tagged immediates.

   THE EQUATION OF THE MACHINE WIDTH HERE: TWO THINGS, AND A CAVEAT.
   - AS IN FlambdaPortIntArithTwoNumbersSpec.v: the equation is about
     the [machine_width] that the reader gives, it is the first premise
     of each of the ten claims, and it lets the proof use them. The
     maker is a declared value of decl/Target_system.v, of which Rocq
     knows the type and no more.
   - NEW HERE: THE CASE HAS THE PREMISE that the call of
     [DE.machine_width] of the environment, if it returns, returns
     [machine_width]. With the equation that says WHAT THAT CALL
     RETURNS, IF IT RETURNS: THE DECLARED MAKER, which the port's
     extraction replaces by the compiler's constructor [Sixty_four].
     So, in the case, a call of [DE.machine_width] of that environment
     that returns, returns the maker; and an environment of which that
     call can return a machine width that is not equal to the maker is
     not in the case. IT DOES NOT SAY THAT THE CALL IS MADE: that
     [simplify] returns, and the rule of the fold, are no evidence that
     the declared fold called the step that asks [DE.machine_width].
     That premise is of the case of FlambdaPortIntArithBothKnownSpec.v
     as it is: [DE.machine_width] is declared, and nothing says what it
     returns. It is for every state and every fuel, as each premise of
     the case.
   - THE CAVEAT STANDS. [value] and [compatible] stay the reader's,
     and nothing ties them to the equation or to what the environment
     answers. The equation gives no instance of a claim, and it does
     not prove that a compatible number is a number of 63 bits.

   THE PORT'S SIDE: THE PATH. As in
   FlambdaPortIntArithBothKnownSpec.v, whose head has it call by call.
   Where the prover of each argument answers known numbers, [simplify]
   asks [ok_to_evaluate], asserts of each set that it is not empty,
   calls the declared [cardinal] of the first set and, if that is not
   more than the port's bound (10), of the second, calls the declared
   [cross_product], and gives the declared fold of the set of pairs a
   function that asks [DE.machine_width], calls the port's [op] on the
   two numbers and, if [op] answers a number, adds it to the set so
   far. Then the check of the possible results looks at the set.
   THERE IS NO CALL OF THE PORT'S TABLE ON THIS PATH.

   WHAT IS STATED.
   1. [both_of_two_numbers_statement]. For every operation. Under the
      premises below, where the prover of each argument answers its
      set, each [cardinal], if it returns, returns at most 10, and THE
      CALL OF THE PORT'S [op] ON [c1] AND [c2], IF IT RETURNS, RETURNS
      [Some] OF A NUMBER (THE CASE, eight premises): if [simplify]
      returns [r], THERE IS AN INTEGER [result] such that there is a
      simple [s] of which [r] is the term and which reads, at [n], as
      the model's constant [Const (Tagged_immediate result)], AND the
      model's [Let] of the operation on [arg1_m] and [arg2_m] refines
      the [Let] of that constant under [tenv]
      ([model_let_is_the_constant]). It is the pair of conclusions of
      statements 3 and 4 of FlambdaPortIntArithExactlyResultSpec.v,
      for an integer that the conclusion says there is.
   2. [both_of_two_numbers_no_div_statement]. The same for the
      six operations that are no division and no remainder
      ([is_not_a_division]), WITHOUT THE PREMISE ON [op]: for those the
      port's text wraps what the declared function returned. Its case
      has seven premises.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: the relation [num_simple]; the numbering, the
     three relations of the reading ([env_reads], [type_reads],
     [simple_reads]) and [n]; the machine width, [value] and
     [compatible]; the two sets and the two numbers [c1] and [c2]; the
     operation and what [simplify] is given; and the model's [tenv],
     two types and two simples.
   - CONTRACTS AND CLAIMS THAT ARE NOT PROVED, ALL OF THE FILES BEFORE.
     What evidence each has is said where it is defined.
     THE SEVEN PREMISES OF THE KERNEL
     (FlambdaPortIntArithExactlyKernelSpec.v): the two contracts of
     contracts/List.v of the port, the two claims on the makers, and
     the three claims of the kernel, two of them with [num_simple].
     THE CLAIM [cross_product_of_one_number_each]
     (FlambdaPortIntArithBothKnownSpec.v).
     THE RULE OF THE FOLD of the sets of numbers
     (FlambdaPortIntArithInvalidSpec.v), twice: for the first set and
     the list of [c1], and for the second set and the list of [c2].
     THE TEN CLAIMS on the declared functions of the numbers
     (FlambdaPortIntArithTwoNumbersSpec.v), each after the equation.
     THE CLAUSE OF THE PROVER ([known_result_covers] of
     FlambdaPortIntArithInvalidTermSpec.v), TWICE: for the first set
     and the list of [c1], and for the second set and the list of
     [c2]. It is one claim about the declared prover of the tagged
     immediates, which the port calls for both arguments. THE SAME
     LIST is in the rule of the fold and in the clause, for each set;
     nothing says that a set has one number.
   - THE EQUATION OF THE MACHINE WIDTH.
   - THE LAW ([constants_read_as_constants] of
     FlambdaPortIntArithExactlyResultSpec.v): a condition on three
     things that the reader gives, which nothing supplies. The proof
     uses it at the number of the port's half, of which no premise
     says that it is compatible: as in that file, a law for the
     compatible numbers only would give this proof no instance.
   - A CONDITION ON WHAT THE READER GIVES: [c1] and [c2] are
     compatible; the typing environment and the two types read, at
     [n], as [tenv] and the two model types.
   - THE PREMISES THAT SELECT THE CASE: in 1, eight; in 2, seven, and
     that the operation is one of the six. The first seven are those
     of FlambdaPortIntArithBothKnownSpec.v. THE EIGHTH OF 1 is the
     eighth of that file without its property of a number: that the
     call of [op], if it returns, returns [Some] of a number. Each
     says what one call returns IF IT RETURNS, for every state and
     every fuel, and holds of a call that never returns. THE TWO ON
     [cardinal] have the 10 written as a number: the head of
     FlambdaPortIntArithBothKnownSpec.v says what the 10 is and what
     watches it. No theorem here says which inputs of [simplify] are
     in the case.
   - THE PREMISES OF THE MODEL: [argument_type] twice and
     [types_well_formed tenv], as in FlambdaPortIntArithExactlySpec.v.
   NOT ASSUMED: the four contracts of the port's table; anything of a
   comparison; that the two readings are in the range.

   WHAT IS NOT SAID.
   - IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. The
     [Let] is of the model, for every variable, declared kind and body
     of the model: nothing says that it is a reading of the term that
     the compiler had, nor of the one that it builds from the result.
     ITS SOURCE IS ABOUT ANY TWO SIMPLES OF THE MODEL that have the two
     model types in [tenv]: NOTHING TIES THEM TO THE [arg1] AND [arg2]
     THAT [simplify] WAS GIVEN. The reading of the simple of the result
     is a relation of the reader, tied to the port's half by a law
     that is a premise. Nothing ties [simple_reads] to [type_reads] or
     to the model's [argument_type].
   - NOT THAT [simplify] RETURNS, and not which runs take the case.
     With a [num_simple] that relates nothing, [simplify] does not
     return in the case under these premises, and the statements then
     say nothing.
   - NOTHING OF AN ANSWER [None] OF [op]: not that the term is then
     Invalid. In 1 the premise of the case is about THE CALL OF [op] ON
     [c1] AND [c2] THAT IT NAMES, for every state and every fuel: where
     that call can return [None] the premise does not hold, and so a
     division or a remainder whose declared function returns none is
     not here. That is the fourth conclusion of the model's statement
     and the model's decision D14; it is not stated. THE PREMISE IS NO
     EVIDENCE that, on a run, the declared fold called its step on the
     pair of [c1] and [c2], nor that it called its step on no other
     pair.
   - NOT MORE THAN ONE NUMBER ON A SIDE: the rule of the fold and the
     clause are for the list of one number, for each set.
   - NOT THE CASE IN WHICH A [cardinal] IS MORE THAN 10.
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the [dacc]
     that comes back, of [try_reify], of the cost or of the free
     names.
   - NOT WHAT THE SIMPLE IS: only that it reads, at [n], as the
     model's constant. Not that it is a constant of the compiler. NOT
     THE CONVERSE: not that a result that is the term of such a simple
     comes from this case.
   - NOT THAT THE MODEL'S OPERATION HAS A RESULT on what the two
     numbers read as, and not what [result] is (above).
   - NOT THAT THE LAW IS TRUE of the relations that are meant; not
     that a contract, a claim or the clause is true; NOT THAT THE
     CLAIMS ARE NOT EMPTY; and NOT THAT A DECLARED FUNCTION IS ITS
     PORTED TEXT.
   - EVERY LIMIT OF THE MODEL'S FIRST CONCLUSION IS A LIMIT OF BOTH
     STATEMENTS: nothing of a state that satisfies the environment
     only with poison exempt (the model's decision D26); what is asked
     of the types of the environment (D32); the 64-bit target (D17).
     The head of FlambdaPortIntArithExactlySpec.v has these.
   - FOUR THINGS, KEPT APART, as in the files before: the conditional
     theorem, yes; that related inputs exist, not shown; that the
     premises hold together with calls that return, not shown; that
     the relations are the converter and the replay of the model's
     tests, not shown.
   - NOT THE FORMS OF 31 AND OF 32 BITS, not the six other kinds of
     integer, and not the shifts.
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
  FlambdaPortIntArithExactlyResultSpec FlambdaPortIntArithBothKnownSpec
  FlambdaPortIntArithTwoNumbersSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. Those of the model are written with their files, as in
   FlambdaPortIntArithExactlyResultSpec.v. The short names [P],
   [Tagged], [Num], [DA], [DE], [T], [Named], [SPR] are those of the
   files before. [SimplifyPort.contracts.List] is the port's file of
   the contracts of [List], written whole. The seven premises of the
   kernel, [is_simple_result] and [simple_reads] are as in
   FlambdaPortIntArithExactlyResultSpec.v, and the law
   [constants_read_as_constants] is of that file;
   [cross_product_of_one_number_each] is of
   FlambdaPortIntArithBothKnownSpec.v; the ten claims and
   [is_not_a_division] are of FlambdaPortIntArithTwoNumbersSpec.v;
   [known_result_covers] is of FlambdaPortIntArithInvalidTermSpec.v;
   [fold_visits] is of FlambdaPortIntArithInvalidSpec.v;
   [model_let_is_the_constant] is of FlambdaPortIntArithExactlySpec.v.
   [Target_system.Machine_width.mk_Sixty_four] is the declared maker of
   decl/Target_system.v. *)

(* ======================================================================== *)
(* 1. Both together, where [op] answers a number                            *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], at a
   machine width that is equal to the maker, where the left argument
   has the ONE known number [c1], the right argument has the ONE known
   number [c2], both compatible, each [cardinal], if it returns,
   returns at most 10, and the call of the port's [op] on [c1] and
   [c2], if it returns, returns [Some] of a number. If [simplify]
   returns [r], there is an integer [result] such that: there is a
   simple of which [r] is the term and which reads, at [n], as the
   model's constant of the tagged immediate [result]; AND the model's
   [Let] of the operation on [arg1_m] and [arg2_m] refines the [Let] of
   that constant under [tenv]. [arg1_m] and [arg2_m] are any two
   simples of the model that have the two model types. The premises
   are those of [gives_number_both_known_statement], of statement 3 of
   FlambdaPortIntArithTwoNumbersSpec.v, the clause of the prover for
   each of the two sets, and the law. *)
Definition both_of_two_numbers_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* THE EQUATION OF THE MACHINE WIDTH, AND THE TEN CLAIMS. *)
    machine_width = Target_system.Machine_width.mk_Sixty_four ->
    add_is_sound machine_width value compatible ->
    sub_is_sound machine_width value compatible ->
    mul_is_sound machine_width value compatible ->
    and_is_sound machine_width value compatible ->
    or_is_sound machine_width value compatible ->
    xor_is_sound machine_width value compatible ->
    div_is_sound machine_width value compatible ->
    mod_is_sound machine_width value compatible ->
    unsigned_div_is_sound machine_width value compatible ->
    unsigned_mod_is_sound machine_width value compatible ->
    (* THE LAW, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
      compatible c1 ->
      compatible c2 ->
      (* THE PROVER, for the same [value]: for each set, and the list
         of its one number. *)
      known_result_covers numbering env_reads type_reads n value nums1
        [c1] ->
      known_result_covers numbering env_reads type_reads n value nums2
        [c2] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* THE CASE. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums1) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums2) ->
        if_returns (Num.Set_.cardinal nums1) (fun k => k <= 10) ->
        if_returns (Num.Set_.cardinal nums2) (fun k => k <= 10) ->
        if_returns (DE.machine_width denv) (fun w => w = machine_width) ->
        if_returns (Tagged.op machine_width op c1 c2)
          (fun a => exists e : Num.t, a = Some e) ->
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
                 exists result : Z,
                   (exists s : Simple.t,
                      is_simple_result s r
                      /\ simple_reads n s
                           (FlambdaModel.Const
                              (FlambdaModel.Tagged_immediate result)))
                   /\ model_let_is_the_constant tenv op arg1_m arg2_m
                        result).

(* ======================================================================== *)
(* 2. Both together, for the six operations that are no division            *)
(* ======================================================================== *)

(* The same for an operation that is no division and no remainder,
   without the premise of the case on the port's [op]: for those six,
   [op], if it returns, returns [Some] of a number, at any machine
   width and on any two numbers (the second theorem of
   FlambdaPortIntArithTwoNumbersSpec.v). The conclusion is the same. *)
Definition both_of_two_numbers_no_div_statement : Prop :=
  forall num_simple : Num.t -> Simple.t -> Prop,
  SimplifyPort.contracts.List.length_is_its_text ->
  SimplifyPort.contracts.List.filter_map_is_its_text ->
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  set_of_one_number ->
  term_of_a_number num_simple ->
  constant_of_a_number num_simple ->
  cross_product_of_one_number_each ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    (* THE EQUATION OF THE MACHINE WIDTH, AND THE TEN CLAIMS. *)
    machine_width = Target_system.Machine_width.mk_Sixty_four ->
    add_is_sound machine_width value compatible ->
    sub_is_sound machine_width value compatible ->
    mul_is_sound machine_width value compatible ->
    and_is_sound machine_width value compatible ->
    or_is_sound machine_width value compatible ->
    xor_is_sound machine_width value compatible ->
    div_is_sound machine_width value compatible ->
    mod_is_sound machine_width value compatible ->
    unsigned_div_is_sound machine_width value compatible ->
    unsigned_mod_is_sound machine_width value compatible ->
    (* THE LAW, for the same [value] and [num_simple], at [n]. *)
    constants_read_as_constants numbering simple_reads n value num_simple ->
    forall (nums1 nums2 : Num.Set_.t) (c1 c2 : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums1 [c1] ->
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums2 [c2] ->
      compatible c1 ->
      compatible c2 ->
      (* THE PROVER, for the same [value]: for each set, and the list
         of its one number. *)
      known_result_covers numbering env_reads type_reads n value nums1
        [c1] ->
      known_result_covers numbering env_reads type_reads n value nums2
        [c2] ->
      forall (op : P.binary_int_arith_op) (dacc : DA.t)
        (original_term : Named.t) (dbg : Debuginfo.t)
        (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
        (* THE OPERATION IS ONE OF THE SIX. *)
        is_not_a_division op ->
        (* THE CASE. *)
        if_returns (DA.denv dacc) (fun d => d = denv) ->
        if_returns (DE.typing_env denv) (fun e => e = te) ->
        if_returns (Tagged.prover_lhs te arg1_ty)
          (fun answer => answer = T.Known_result nums1) ->
        if_returns (Tagged.prover_rhs te arg2_ty)
          (fun answer => answer = T.Known_result nums2) ->
        if_returns (Num.Set_.cardinal nums1) (fun k => k <= 10) ->
        if_returns (Num.Set_.cardinal nums2) (fun k => k <= 10) ->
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
            FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
            if_returns
              (SimplifyPort.Simplify_binary_primitive
                 .Binary_int_arith_tagged_immediate.simplify op dacc
                 original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
              (fun r : SPR.t =>
                 exists result : Z,
                   (exists s : Simple.t,
                      is_simple_result s r
                      /\ simple_reads n s
                           (FlambdaModel.Const
                              (FlambdaModel.Tagged_immediate result)))
                   /\ model_let_is_the_constant tenv op arg1_m arg2_m
                        result).
