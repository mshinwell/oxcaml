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


(* THE PORT'S TABLE of an integer operation on two tagged immediates,
   where one argument has known numbers, the other is not known, and
   each call of the table on a known number, if it returns, returns
   [Exactly] a number that reads as one integer [result]: there a [Let]
   of the model REFINES the [Let] of the constant [result]. The FIRST
   conclusion of the model's [let_int_arith_tagged_statement], AS A
   COROLLARY ABOUT TERMS OF THE MODEL.

   THIS FILE SAYS NOTHING OF WHAT THE PORTED [simplify] RETURNS. Its two
   statements are about the port's TABLE and about the prover's clause,
   and they end with the model's refinement of terms. A run of
   [simplify] that returns is in them for one thing only: it shows that
   the calls of [simplify] before its fold returned and that the fold
   returned. The result of the run is not looked at. No statement here
   says that [simplify] answers a constant, nor that it answers
   anything.

   THE CONSTANT IS THE MODEL'S, AND NO CONSTANT OF THE COMPILER IS READ.
   [result] is an integer. The target of the refinement is the model's
   [Simple (Const (Tagged_immediate result))]. What ties [result] to
   the port is one equation in the premise that selects the case:
   [value e = result], for the number [e] of an answer [Exactly e] of
   the table, where [value] is the reading of a number as an integer
   that the reader gives (FlambdaPortIntArithTableSpec.v). The term
   that the compiler makes of such a number (by the declared [N.term],
   or by the declared [Simple.const]) is not in a statement, and
   nothing says that it reads as that constant of the model.

   A REFINEMENT, ONE WAY. The conclusion is the model's
   [expr_refines_under tenv source target], with the [Let] of the
   primitive as the source and the [Let] of the constant as the target.
   It is not the model's [expr_equivalent_under], and it is not an
   equality of two terms. The definition of this file is named
   [model_let_is_the_constant]: in that name the word IS stands for
   that refinement, and for no more.

   This file is to be reviewed: the model's conclusion as it is written
   here, and the two statements. The proofs are in
   FlambdaPortIntArithExactlyProofs.v. Read README.md of this folder
   and the four Spec files before this one first
   (FlambdaPortIntArithTableSpec.v, FlambdaPortIntArithInvalidSpec.v,
   FlambdaPortIntArithInvalidTermSpec.v,
   FlambdaPortIntArithOtherSideSpec.v): this file uses the definitions
   and premises of the first three as they are, and exports the third,
   which exports the two others. IT IS TO THE MODEL'S FIRST CONCLUSION
   WHAT FlambdaPortIntArithOtherSideSpec.v IS TO THE SECOND AND THE
   THIRD: the same premises but one, and another conclusion. The head
   of that file has in full what is short here. This file follows no
   file of the compiler.

   THE MODEL'S SIDE. deprecated/simplify/FlambdaSimplifyArithSpec.v,
   [let_int_arith_tagged_statement], its first conclusion. For two
   arguments [arg1], [arg2] of the model that have the types [ty1],
   [ty2] in a typing environment [tenv] of the model, and for every
   integer [result]:

     if [results (fun _ _ r => forall r', r = Some r' -> r' = result)],
     then [expr_refines_under tenv (Let x declared arith body)
        (Let x declared (Simple (Const (Tagged_immediate result)))
           body)].

   [arith] is the operation on the two arguments. [results] is over the
   numbers that THE MODEL'S PROVER LEAVES POSSIBLE for the two types
   ([possible_tagged_immediate tenv ty i]; the head of
   FlambdaPortIntArithOtherSideSpec.v says what that is). In words: if,
   on every two numbers that are possible so, the operation has no
   result or its result is [result], the [Let] of the primitive refines
   the [Let] of that constant. THE MODEL PROVES THAT STATEMENT
   ([let_int_arith_tagged] of deprecated/simplify/FlambdaSimplifyArithProofs.v).
   The two theorems of this file use it as it is and end with ITS
   conclusion.

   WHAT THE MODEL'S FIRST CONCLUSION COVERS THAT THIS FILE DOES NOT
   REACH. Two cases:
   - where BOTH arguments have known numbers (the operation on the
     pairs of numbers);
   - THE WIDER CASE of one argument known: some known numbers have the
     answer [Exactly], with one and the same number, and the others
     [Invalid] ([Mod] with the two divisors 0 and 1). The model's
     premise takes it as it is. It brings in the model's decision D14.
   AND THE MODEL'S STATEMENT IS WIDER THAN WHAT SIMPLIFY DOES. Its
   first conclusion asks nothing of how many numbers there are. Simplify
   computes the operation on the pairs only where each argument has no
   more than ten numbers. The head of the model's file says both.

   THE PORT'S SIDE. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates, as in the
   files before. Where the prover of one argument answers known numbers
   and the prover of the other does not know, it gives the declared
   fold of the set of known numbers a function that asks a table about
   the number that it is given: [op_lhs_unknown] where the right
   argument is known, [op_rhs_unknown] where the left is. One answer of
   the table is [Exactly e]: the result is the number [e], whatever the
   other argument is. THE LINES OF THE PORT'S TABLE THAT HAVE THAT
   ANSWER, as a reader finds them in the port's text, each with the
   number of the answer:
   - the right argument known: [Mul] and 0, a zero; [And] and 0, a
     zero; [Or] and -1, a minus one; [Mod] and 1, a zero; the signed
     [Mod] and -1, a zero;
   - the left argument known: [Mul] and 0, a zero; [And] and 0, a zero;
     [Or] and -1, a minus one.
   The number of an answer is what a call of the declared [Num.zero] or
   [Num.minus_one] returns, and a known number is compared with the
   declared [Num.zero], [Num.one] and [Num.minus_one] by the declared
   [Num.equal]: the four contracts of FlambdaPortIntArithTableSpec.v.
   In that list one operation has TWO known numbers with the answer of
   one and the same integer: the signed [Mod], with 1 and -1 on the
   right. NO STATEMENT SAYS ANY OF THIS: the list is a reading of the
   port's text.

   THE CASE: one argument has known numbers, the other is not known, AND
   EACH CALL OF THE TABLE ON A KNOWN NUMBER, IF IT RETURNS, RETURNS
   [Exactly e] FOR A NUMBER [e] WITH [value e = result]. The last is a
   premise, for each number of [known], every state and every fuel. It
   is in the place of the sixth premise of
   FlambdaPortIntArithOtherSideSpec.v, and of its kind; the five others
   are here too. IT IS AN ASSUMPTION, about a function of the port's
   own text and not about a declared function of the compiler. It is
   not the model's premise under another name: it names an answer of
   the table and the reading of one number, and what that answer means
   for the model's operation is a theorem about the table (its
   statement is in FlambdaPortIntArithTableSpec.v), under the four
   contracts.
   - ONE [result] FOR ALL THE NUMBERS OF [known], as the model's
     premise has one. The number [e] may be another at each call: the
     premise asks only that each reads as [result].
   - THE PREMISE NAMES [value], the reader's reading of a number. So
     it is about the port's text AND about that reading. With a reading
     that the four contracts hold of, the number that a call of
     [Num.zero] returns reads as 0, and the one of [Num.minus_one] as
     -1.
   WHAT THE PREMISE DOES NOT GIVE. It holds of a call that never
   returns, whatever the table is, and it asks nothing if [known] is
   empty: then it holds for every [result], and each statement gives
   the refinement for every [result]. WHY: on a run of [simplify] whose
   first calls return, the clause of the prover says that each integer
   that the known side may be is [value c] for a number [c] of [known]
   (THAT IS: each integer that is possible in the model on the known
   side, by the answer of the model's prover; it is not the values
   that the argument holds in a run);
   with no number in [known] there is no such integer, so the model's
   premise holds of every [result], and the model's theorem gives its
   conclusion for every [result]. That shows nothing of an empty set of
   the compiler, and no run that returns. So the premise may hold where
   no call of the table gave an answer, and nothing here shows an
   instance in which one did. No theorem here says which inputs of
   [simplify] are in the case, nor gives inputs for which the premises
   hold together with a run that returns.

   WHY THE CASE IS NOT SAID BY WHAT [simplify] RETURNS. As in
   FlambdaPortIntArithOtherSideSpec.v: from the shape of the result
   alone, under the contracts that this folder has, the model's premise
   does not follow. And what [simplify] returns on this path is not
   said by a statement of this folder: the port's check takes, on a set
   of numbers, a way that calls declared functions of which no claim is
   made here (among them [N.term], [Simple.const] and functions of the
   declared sets of numbers).

   WHAT IS STATED. For every numbering, every two relations and every
   [n].
   1. [term_exactly_right_known_statement]. The right argument has
      known numbers. The four contracts of the table, the rule of the
      fold, that the numbers of [known] are compatible, the clause
      [known_result_covers] of the prover's contract; THE CASE (six
      premises), for an integer [result]; THE READING (the typing
      environment [te] that [simplify] reads and the two types that it
      is given read as [tenv], [ty1_m], [ty2_m] at [n]); THE MODEL'S
      PREMISES for two simples [arg1_m], [arg2_m] of the model. THEN,
      ON EVERY RUN OF [simplify] THAT RETURNS, WHATEVER IT RETURNS:
      [model_let_is_the_constant tenv op arg1_m arg2_m result]. For
      every [x], [declared] and [body], the model's [Let] of the
      operation on [arg1_m] and [arg2_m] refines the [Let] of
      [Simple (Const (Tagged_immediate result))] under [tenv]. It is
      the model's FIRST conclusion.
   2. [term_exactly_left_known_statement]. The mirror: the left
      argument has known numbers, the table is [op_rhs_unknown], and
      the conclusion is the same.

   ON EVERY RUN THAT RETURNS, WHATEVER IT RETURNS. What is concluded of
   a run does not depend on the value that [simplify] returns, nor on
   the state that the port's monad returns. (The integer named [result]
   is in it: it is the integer of the statement, and not what a run
   returns.) So each statement says: if SOME run of [simplify] returns
   in the case, the model's refinement holds. The run shows that the
   calls before the fold returned, among them the five of which THE
   CASE has a premise, and that the fold returned. It does not show
   that the function that the fold is given was called on a number of
   [known], nor that a call of the table returned. The head of
   FlambdaPortIntArithOtherSideSpec.v says this in full, and it is the
   same here.

   ANY TWO SIMPLES OF THE MODEL. [arg1_m] and [arg2_m] are ANY two
   simples of the model that have the model types [ty1_m] and [ty2_m]
   in [tenv]. Nothing ties them to the [arg1] and [arg2] that
   [simplify] was given, and no reading of a [Simple.t] is here. They
   are in the SOURCE of the refinement only: the target names neither.

   THE READING (the fourth way of README.md), as in the two files
   before: a type [numbering] and two relations that take a numbering
   first, [env_reads n te tenv] and [type_reads n ty ty_m]. They are
   variables; nothing is assumed of them; the shared [n] records that
   one namespace is meant and proves no coherence. The reading that is
   meant is not in Rocq.
   A PREMISE THAT THE PROOFS DO NOT USE: THE READING OF THE OTHER TYPE.
   In 1, that [arg1_ty] reads as [ty1_m]: every number that is possible
   on the left is in range, whatever the type is. In 2, that [arg2_ty]
   reads as [ty2_m]. They are kept so that each statement is about the
   two types that read. Without them the statements would be stronger.

   HOW IT IS PROVED, AND WHY IT IS NOT A CIRCLE. THE PROPERTY OF A
   KNOWN NUMBER [c]: for every [j] in range, the model's operation on
   [j] and [value c] is [Some result] (in 2: on [value c] and [j]). On
   a run of [simplify] that returns, the port's fold over the known
   numbers returned. The rule of the fold is about a fold that RETURNS:
   an invariant that every step keeps holds of what it returns, for the
   numbers of [known] in some order. The invariant here: what the fold
   has so far is a set of possible results ([Some]), and every number
   of the list so far has the property. A step keeps it: if its call of
   the table returns, the answer is [Exactly e] with [value e = result]
   (THE CASE) and is sound (the theorem about the table, under the four
   contracts): the model's operation on [j] and [value c] is [Some
   (value e)], which is [Some result]. Nothing is asked of the set that
   a step returns. So, on that run, EVERY number of [known] has the
   property. The rule does not say that the step was called on each
   number, nor that a call returned. Each number that is possible in
   the model on the known side is [value c] for a number [c] of THE
   SAME [known] (the clause of the prover, on the prover's call of that
   run). Each number that is possible on the other side is in range.
   So, on every two numbers that are possible, the operation gives
   [result]. That is more than the model's premise asks, which also
   allows no result. The model's theorem gives the conclusion. Nothing
   of the model's premise or conclusion is taken under the name of a
   contract. NO CLAIM ABOUT A MAKER OF A RESULT OR OF A CONSTANT IS
   USED.

   WHAT THE PROOFS DO NOT NEED, AND WHAT THAT DOES NOT SAY.
   - NO CONTRACT ON A COMPARISON IS NEEDED. The step, for the answer
     [Exactly e], calls the port's [add] of a possible result. On a set
     that has an element already, [add] calls the port's comparison of
     two possible results, which for two numbers is the declared
     comparison of numbers. The proofs take whatever set [add] returns.
     That is not a claim that no comparison is called.
   - NO CLAIM ABOUT A FUNCTION OF A LIST IS NEEDED FOR THESE PROOFS.
     After its fold, [simplify] calls the port's check of the possible
     results, which calls declared functions of lists. What the check
     returns is not looked at. That is not a claim that they are not
     called. Of a run that returns: the calls of functions of lists
     that its path made, returned. Its path may make none: the check
     asks first whether the set is empty, and then takes the way of
     Invalid before any such call. THAT IS APART FROM THE CALLS OF THE
     TABLE BY THE FOLD, of which a run that returns shows nothing.
   - NOTHING IS ASKED OF [known] AND OF [result] but what the premises
     say. [known] may be empty. [result] need not be in the range of
     the tagged immediates: the model's first conclusion does not ask
     it either.

   WHAT IS ASSUMED, each a premise and none a theorem. NO NEW CLAIM
   ABOUT THE COMPILER IS IN THIS FILE: no contract on a declared
   function but the four contracts of the table, the rule of the fold
   and the clause of the prover, which the files before have. THERE IS
   A NEW PREMISE: the sixth of THE CASE. AND THAT NO CLAIM IS NEW DOES
   NOT MEAN THAT NOTHING IS ASSUMED: the claims of the files before and
   the premises that select the case are in each statement, whole, and
   a reader of a theorem reads them there.
   - THE READER CHOOSES: the numbering, the two relations and [n]; the
     machine width, [value], [compatible], [nums], [known]; [result];
     the model's [tenv], [ty1_m], [ty2_m], [arg1_m], [arg2_m].
   - CLAIMS ABOUT THE COMPILER THAT ARE NOT PROVED, all of the files
     before: the four contracts of the table and the rule of the fold
     (FlambdaPortIntArithTableSpec.v and FlambdaPortIntArithInvalidSpec.v
     say what each is, and what each is not); the clause
     [known_result_covers] of the prover's contract, a claim about the
     compiler's types library (FlambdaPortIntArithInvalidTermSpec.v).
     What kind of evidence each has is said in those files and in
     README.md.
   - A CONDITION ON WHAT THE READER GIVES: every number of [known] is
     compatible; the inputs are related at [n].
   - THE PREMISES THAT SELECT THE CASE: six. Each says what one call
     returns IF IT RETURNS, for every state and every fuel. THE SIXTH
     IS NEW IN THIS FILE: the answer of the table for each number of
     [known], and the reading of the number of that answer.
   - THE PREMISES OF THE MODEL, kept apart from the claims about the
     compiler and written with the model's own predicates:
     [argument_type tenv arg_m ty_m] for each of the two simples; ONE
     premise [types_well_formed tenv]; and, INSIDE THE CONCLUSION,
     strict satisfaction ([env_satisfies_strictly], in
     [expr_refines_under]). They are those of
     FlambdaPortIntArithOtherSideSpec.v, whose head says why
     [types_well_formed tenv] stands where the model's theorem has
     [well_formed_input] twice, which two results of the model that
     rests on (one of them a lemma of a Proofs file of the model, which
     the proofs of this folder name and no statement names), that
     nothing that the model asks of a well-formed type is taken away,
     and what evidence the premise has (for one ingredient of it, and
     not for the premise).
     [types_well_formed tenv] is about every type of the environment:
     the model says that it asks more of a type than the compiler
     checks (the model's decision D32). Nothing here shows that the
     caller of [simplify] gives arguments that have [argument_type],
     nor that the environments of Simplify have [types_well_formed].

   WHAT IS NOT SAID.
   - FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
     POISON EXEMPT. The model's conclusion is about the states of the
     MODEL's machine that satisfy [tenv] STRICTLY: every name that has a
     value has the type that the environment gives it, with no
     exemption. The model says that after the unboxing of variants the
     environments that Simplify builds are satisfied only with poison
     exempt, and that its statements do not apply there (the head of
     deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v, the model's decision
     D26). Strict is not free of poison: a name may hold poison where
     its type has it. FlambdaPortIntArithInvalidTermSpec.v has this
     limit with the model's own words; it is the same here. It is a
     limit of the model's theorem. It is not a limit of the port's
     proof, and it is not to be lost at the crossing. Strict
     satisfaction is said for every state of the model's machine; it is
     not about the state of the port's monad, and no premise ties the
     two.
   - NOT WHAT [simplify] RETURNS: not that it answers a constant, and
     not that it answers anything. (The first lines of this file.)
   - NO READING OF A CONSTANT. The target of the refinement is a
     constant of the model. No statement says that a constant of the
     compiler reads as it, and no relation between a [Simple.t] and a
     simple of the model is in this file.
   - A COROLLARY ABOUT TERMS OF THE MODEL. NOT ABOUT THE IMAGE OF THE
     ACTUAL ARGUMENTS, and not about the [Let] that the compiler builds:
     the conclusion is for every [x], [declared] and [body] of the
     model, and for any two simples of the model that have the two
     model types.
   - FOUR THINGS, KEPT APART. The conditional theorem, for the relations
     that are given: YES. That related inputs exist: NOT SHOWN; with
     relations that relate nothing, each statement says nothing. That
     the other premises hold together with calls that return: NOT
     SHOWN. That the two relations are the converter and the replay of
     the model's tests: NOT SHOWN; Rocq does not have them.
   - NOT WHICH RUNS TAKE THE CASE, and not for which known numbers the
     table answers [Exactly]: the list above is what the port's text
     shows to a reader, and no statement.
   - NOT THE OTHER ANSWERS OF THE TABLE that make another primitive:
     the negation and the bitwise complement of the other side. NOT
     WHERE BOTH ARGUMENTS HAVE KNOWN NUMBERS: there [simplify] computes
     the operation on pairs of numbers, by declared functions of which
     no claim is made here. AND NOT THE WIDER CASE in which some known
     numbers have the answer [Exactly], with one and the same number,
     and the others [Invalid] ([Mod] with the two divisors 0 and 1).
     The model's premise takes that wider case as it is (no result, or
     the one number); it is not stated here. It would bring in the zero
     divisor: that [Div] and [Mod] have no result on one is the model's
     choice (decision D14, at [eval_int_arith]). NO LINE OF THE TABLE
     WITH [Exactly] HAS A ZERO DIVISOR (the list above): where the
     premise of the case holds of calls that return, D14 is not met.
   - NOT THAT THE MODEL IS THE COMPILER. The two statements are about
     the model's definitions, which the model's files give as to be
     reviewed against the compiler. And they stand on choices of the
     model that are marked for the human: D26 (strict satisfaction, and
     poison) and D32 (what is asked of a well-formed type). D14 is in
     the model's operation as it is; the lines of the table with
     [Exactly] do not meet it. A list of what a theorem rests on does
     not show those.
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS.
   - The model is of the 64-bit target only: [possible_tagged_immediate]
     and the operation are at the width of the model's tagged
     immediates. Each statement is of the form [if_returns]: nothing of
     a run that raises or is out of fuel, and nothing of the compiler's
     state. That the extracted OCaml does what the Rocq text of the
     port says is not proved here (GUIDE.md of the port, section 8). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvRefinementSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_primitive Number_adjuncts
  Simple Target_system.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithInvalidTermSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. Those of the model are written with their files, as in
   FlambdaPortIntArithInvalidTermSpec.v. [FlambdaModel.Simple] is the
   model's constructor of a named, [FlambdaModel.Const] the model's
   constructor of a simple that is a constant, and
   [FlambdaModel.Tagged_immediate] the model's constant of a tagged
   immediate; [Simple.t] is the COMPILER's type (decl/Simple.v). The
   short names [P], [Tagged], [Num], [Model], [DA], [DE], [T], [Named]
   are those of the three files before. *)

(* ======================================================================== *)
(* The model's conclusion                                                   *)
(* ======================================================================== *)

(* The conclusion of the first part of the model's
   [let_int_arith_tagged_statement], at the port's operation read as the
   model's ([int_arith_op_of_port]), at two simples of the model and at
   an integer [result]: for every variable, every declared kind and
   every body, the [Let] of the operation on the two simples REFINES the
   [Let] of the constant [result] under [tenv]. One way: the first [Let]
   is the source, the second the target. [expr_refines_under] is the
   model's: for every state of the model's machine that satisfies [tenv]
   strictly. The constant is the model's tagged immediate of [result];
   nothing asks here that [result] is in the range of the tagged
   immediates. *)
Definition model_let_is_the_constant
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaModel.simple) (result : Z) : Prop :=
  forall (x : FlambdaModel.variable)
    (declared : FlambdaKindModel.flambda_kind) (body : FlambdaModel.expr),
    FlambdaTypingEnvRefinementSpec.expr_refines_under tenv
      (FlambdaModel.Let x declared
         (FlambdaModel.Prim
            (Model.Binary
               (Model.Int_arith FlambdaKindModel.Standard_tagged_immediate
                  (int_arith_op_of_port op)))
            [arg1_m; arg2_m])
         body)
      (FlambdaModel.Let x declared
         (FlambdaModel.Simple
            (FlambdaModel.Const (FlambdaModel.Tagged_immediate result)))
         body).

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the right argument has the known numbers [nums], the left is not
   known, and [op_lhs_unknown] answers, for every number of [known],
   [Exactly] a number that reads as [result]. The premises are those of
   [term_other_side_right_known_statement] but the sixth of THE CASE,
   with the integer [result]; [te] is the typing environment that
   [simplify] reads. On every run of [simplify] that returns, whatever
   it returns, the model's [Let] refines the [Let] of the constant
   [result] under [tenv], for any two simples of the model that have
   the model types [ty1_m] and [ty2_m] there. *)
Definition term_exactly_right_known_statement : Prop :=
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
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* THE PROVER, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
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
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_lhs_unknown machine_width op c)
             (fun a =>
                exists e : Num.t,
                  a = SimplifyPort.Simplify_binary_primitive.Exactly e
                  /\ value e = result)) ->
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
              (fun _ =>
                 model_let_is_the_constant tenv op arg1_m arg2_m result).

(* ======================================================================== *)
(* 2. The left argument has known numbers, the right is not known           *)
(* ======================================================================== *)

(* The mirror: the left argument has the known numbers [nums], the right
   is not known, and [op_rhs_unknown] answers, for every number of
   [known], [Exactly] a number that reads as [result]. The conclusion is
   the same. *)
Definition term_exactly_left_known_statement : Prop :=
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
    forall (nums : Num.Set_.t) (known : list Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums known ->
      (forall c : Num.t, In c known -> compatible c) ->
      (* THE PROVER, for the same [value], [nums] and [known]. *)
      known_result_covers numbering env_reads type_reads n value nums
        known ->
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
        (forall c : Num.t,
           In c known ->
           if_returns (Tagged.op_rhs_unknown machine_width op c)
             (fun a =>
                exists e : Num.t,
                  a = SimplifyPort.Simplify_binary_primitive.Exactly e
                  /\ value e = result)) ->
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
              (fun _ =>
                 model_let_is_the_constant tenv op arg1_m arg2_m result).
