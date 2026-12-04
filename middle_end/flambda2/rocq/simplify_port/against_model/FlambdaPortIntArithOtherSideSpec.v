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
   [The_other_side]: there a [Let] of the model REFINES the [Let] of
   the other argument. The second and the third conclusions of the
   model's [let_int_arith_tagged_statement], AS COROLLARIES ABOUT TERMS
   OF THE MODEL.

   THIS FILE SAYS NOTHING OF WHAT THE PORTED [simplify] RETURNS. Its two
   statements are about the port's TABLE and about the prover's clause,
   and they end with the model's refinement of terms. A run of
   [simplify] that returns is in them for one thing only: it shows that
   the calls of [simplify] before its fold returned (among them the two
   readers of an environment, the two provers and the reader of the
   machine width) and that the fold returned. It does not show that the
   table was called on a known number, nor that such a call returned:
   what is known of the table comes through the invariant of the fold
   (HOW IT IS PROVED, below), and not from a trace of calls. The result
   of the run is not looked at.

   A REFINEMENT, ONE WAY. The conclusion is the model's
   [expr_refines_under tenv source target], with the [Let] of the
   primitive as the source and the [Let] of the argument as the target.
   It is not the model's [expr_equivalent_under], which the fourth
   conclusion has, and it is not an equality of two terms. The two
   definitions of this file are named [model_let_is_its_first_argument]
   and [model_let_is_its_second_argument]: in those names the word IS
   stands for that refinement, and for no more.

   This file is to be reviewed: the model's two conclusions as they are
   written here, and the two statements. The proofs are in
   FlambdaPortIntArithOtherSideProofs.v. Read README.md of this folder
   and the three Spec files before this one first
   (FlambdaPortIntArithTableSpec.v, FlambdaPortIntArithInvalidSpec.v,
   FlambdaPortIntArithInvalidTermSpec.v): this file uses their
   definitions and premises as they are, and exports the third, which
   exports the two others. This file follows no file of the compiler.

   THE MODEL'S SIDE. deprecated/simplify/FlambdaSimplifyArithSpec.v,
   [let_int_arith_tagged_statement], its second and its third
   conclusion. For two arguments [arg1], [arg2] of the model that have
   the types [ty1], [ty2] in a typing environment [tenv] of the model:

     if [results (fun _ i2 r => forall r', r = Some r' -> r' = i2)], then
     [expr_refines_under tenv (Let x declared arith body)
        (Let x declared (Simple arg2) body)],

   and the same with [i1] and [arg1]. [arith] is the operation on the
   two arguments. [results] is over the numbers that THE MODEL'S PROVER
   LEAVES POSSIBLE for the two types ([possible_tagged_immediate tenv
   ty i]: [i] is in the range of the tagged immediates, and is among
   the numbers that the model's prover answers for [ty], where it
   answers numbers; no number, where it answers that there is none; any
   number in range, where it answers that it does not know
   ([Need_meet]) or gives no answer ([None])). It is not over the values
   that a type holds: that the values of an argument are among those
   numbers is inside the model's proof, and nothing here needs it. In
   words: if, on every two numbers that are possible so, the operation
   has no result or its result is the second number, the [Let] of the
   primitive refines the [Let] of the second argument. THE MODEL PROVES
   THAT STATEMENT ([let_int_arith_tagged] of
   deprecated/simplify/FlambdaSimplifyArithProofs.v). The two theorems of this
   file use it as it is and end with ITS conclusion.

   THE PORT'S SIDE. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates, as in the two
   files before. Where the prover of one argument answers known numbers
   and the prover of the other does not know, it gives the declared
   fold of the set of known numbers a function that asks a table about
   the number that it is given: [op_lhs_unknown] where the right
   argument is known, [op_rhs_unknown] where the left is. That is the
   port's text. The rule of the fold that this folder has does not say
   that the function is called on each number, nor how often (HOW IT IS
   PROVED, below). One answer of the table is [The_other_side]: the
   result is the other argument. THE LINES OF THE PORT'S TABLE THAT HAVE
   THAT ANSWER, as a reader finds them in the port's text:
   - the right argument known: [Add] and 0, [Sub] and 0, [Mul] and 1,
     [Div] and 1, [And] and -1, [Or] and 0, [Xor] and 0;
   - the left argument known: [Add] and 0, [Mul] and 1, [And] and -1,
     [Or] and 0, [Xor] and 0.
   The three numbers are the declared [Num.zero], [Num.one] and
   [Num.minus_one], and a known number is compared with them by the
   declared [Num.equal]: the four contracts of
   FlambdaPortIntArithTableSpec.v.

   THE CASE: one argument has known numbers, the other is not known, AND
   EACH CALL OF THE TABLE ON A KNOWN NUMBER, IF IT RETURNS, RETURNS
   [The_other_side]. The last is a premise, for each number of [known],
   every state and every fuel. It is of the kind of the five premises
   of THE CASE of [simplify_invalid_is_sound_statement], which are here
   too. IT IS AN ASSUMPTION, about a function of the port's own text
   and not about a declared function of the compiler. It is not the
   model's premise under another name: it names an answer of the table,
   and what that answer means for the numbers is a theorem about the
   table (its statement is in FlambdaPortIntArithTableSpec.v), under
   the four contracts.
   WHAT THE PREMISE DOES NOT GIVE. It holds of a call that never
   returns, whatever the table is, and it asks nothing if [known] is
   empty. So the premise may hold where no call of the table gave an
   answer, and nothing here shows an instance in which one did. No
   statement says for which operations and numbers the table answers
   so: the list above is a reading of the port's text. No theorem here
   says which inputs of [simplify] are in the case, nor gives inputs
   for which the premises hold together with a run that returns.

   WHY THE CASE IS NOT SAID BY WHAT [simplify] RETURNS. The first
   statement of FlambdaPortIntArithInvalidTermSpec.v has the form: if
   [simplify] returns a result of one kind, the model's conclusion
   holds. That form is not used here. FROM THE SHAPE OF THE RESULT
   ALONE, UNDER THE CONTRACTS THAT THIS FOLDER HAS, the model's premise
   does not follow. [simplify] returns a term that is a [Simple] on two
   paths: where the possible results are the one element that is the
   other argument, and where every known number gives one and the same
   number (the table's answer [Exactly]). On the second path the term
   is made by the declared [N.term], or is a constant made by the
   declared [Simple.const]; no contract here says that such a [Simple]
   is not the other argument of [simplify]; and what that path gives is
   the premise of the model's FIRST conclusion, about a number. This is
   not said to be impossible with stronger claims about the makers of a
   term and about the constants: none is made here.

   WHAT IS STATED. For every numbering, every two relations and every
   [n].
   1. [term_other_side_right_known_statement]. The right argument has
      known numbers. The four contracts of the table, the rule of the
      fold, that the numbers of [known] are compatible, the clause
      [known_result_covers] of the prover's contract; THE CASE (six
      premises); THE READING (the typing environment [te] that
      [simplify] reads and the two types that it is given read as
      [tenv], [ty1_m], [ty2_m] at [n]); THE MODEL'S PREMISES for two
      simples [arg1_m], [arg2_m] of the model. THEN, ON EVERY RUN OF
      [simplify] THAT RETURNS, WHATEVER IT RETURNS:
      [model_let_is_its_first_argument tenv op arg1_m arg2_m]. For every
      [x], [declared] and [body], the model's [Let] of the operation on
      [arg1_m] and [arg2_m] refines the [Let] of [Simple arg1_m] under
      [tenv]. It is the model's THIRD conclusion.
   2. [term_other_side_left_known_statement]. The mirror: the left
      argument has known numbers, the table is [op_rhs_unknown], and the
      conclusion is [model_let_is_its_second_argument]: the model's
      SECOND conclusion.

   ON EVERY RUN THAT RETURNS, WHATEVER IT RETURNS: WHAT THAT SAYS. The
   conclusion has no state and no result in it. So each statement says:
   if SOME run of [simplify] returns in the case, the model's refinement
   holds. WHAT THE RUN SHOWS: that the calls of [simplify] before its
   fold returned, among them the five of which THE CASE has a premise
   ([DA.denv], [DE.typing_env], the two provers, [DE.machine_width]),
   and that the fold returned. A premise of THE CASE and a clause of a
   contract say what a call returns IF it returns, and hold of a call
   that never returns: so the run is not an ornament. WHAT THE RUN DOES
   NOT SHOW: that the function that the fold is given was called on a
   number of [known], or that a call of the table returned. The rule of
   the fold is about the accumulator that the fold returns, and not
   about the calls of its step. The sixth premise of THE CASE, on the
   table, is used inside the invariant: IF a call of the table returns,
   its answer is [The_other_side]. What comes out is a fact about every
   number of [known], and no trace of calls. And nothing is said of
   what the run returns: not of the kind of the result, not of a simple
   in it, not of the type of the result variable, not of the [dacc]
   that comes back, and not of the [Let] that the caller builds.

   ANY TWO SIMPLES OF THE MODEL. [arg1_m] and [arg2_m] are ANY two
   simples of the model that have the model types [ty1_m] and [ty2_m]
   in [tenv], as in FlambdaPortIntArithInvalidTermSpec.v. Nothing ties
   them to the [arg1] and [arg2] that [simplify] was given: they are
   not said to be readings of them, and no reading of a [Simple.t] is
   here. That matters more here than in that file, because the target
   of the refinement NAMES one of the two simples. It is a simple of
   the model that has the model type; no statement says that it is a
   reading of the argument that the compiler puts where the primitive
   was.

   THE READING (the fourth way of README.md), as in
   FlambdaPortIntArithInvalidTermSpec.v: a type [numbering] and two
   relations that take a numbering first, [env_reads n te tenv] and
   [type_reads n ty ty_m]. They are variables; nothing is assumed of
   them; the shared [n] records that one namespace is meant and proves
   no coherence. The reading that is meant is not in Rocq.
   A PREMISE THAT THE PROOFS DO NOT USE: THE READING OF THE OTHER TYPE.
   In 1, that [arg1_ty] reads as [ty1_m]: every number that is possible
   on the left is in range, whatever the type is. In 2, that [arg2_ty]
   reads as [ty2_m]. They are kept so that each statement is about the
   two types that read. Without them the statements would be stronger.

   HOW IT IS PROVED, AND WHY IT IS NOT A CIRCLE. THE PROPERTY OF A
   KNOWN NUMBER [c]: for every [j] in range, the model's operation on
   [j] and [value c] is [Some j] (in 2: on [value c] and [j]). On a run
   of [simplify] that returns, the port's fold over the known numbers
   returned. The rule of the fold is about a fold that RETURNS: an
   invariant that every step keeps holds of what it returns, for the
   numbers of [known] in some order. The invariant here: what the fold
   has so far is a set of possible results ([Some]), and every number
   of the list so far has the property. A step keeps it: if its call of
   the table returns, the answer is [The_other_side] (THE CASE) and is
   sound (the theorem about the table, whose statement is in
   FlambdaPortIntArithTableSpec.v, under the four contracts), and that
   is the property for its number. Nothing is asked of the set that a
   step returns. So, on that run, EVERY number of [known] has the
   property. The rule does not say that the step was called on each
   number, nor that a call returned. Each number that is possible in
   the model on the known side is [value c] for a number [c] of THE
   SAME [known] (the clause of the prover, on the prover's call of that
   run). Each number that is possible on the other side is in range
   (the definition of [possible_tagged_immediate]). So, on every two
   numbers that are possible, the operation gives the number of the
   other side. That is more than the model's premise asks, which also
   allows no result. The model's theorem gives the conclusion. Nothing
   of the model's premise or conclusion is taken under the name of a
   contract. NO CLAIM ABOUT A MAKER OF A RESULT IS USED: not
   [create_is_not_invalid], which [simplify_invalid_is_sound_statement]
   has.

   WHAT IS ASSUMED, each a premise and none a theorem. NO NEW CLAIM
   ABOUT THE COMPILER IS IN THIS FILE. THAT DOES NOT MEAN THAT NOTHING
   IS ASSUMED: the claims of the files before and the premise that
   selects the case are in each statement, whole, and a reader of a
   theorem reads them there.
   - THE READER CHOOSES: the numbering, the two relations and [n]; the
     machine width, [value], [compatible], [nums], [known]; the model's
     [tenv], [ty1_m], [ty2_m], [arg1_m], [arg2_m].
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
     returns IF IT RETURNS, for every state and every fuel. The sixth
     is new in this file: the answer of the table for each number of
     [known].
   - THE PREMISES OF THE MODEL, kept apart from the claims about the
     compiler and written with the model's own predicates:
     [argument_type tenv arg_m ty_m] for each of the two simples; ONE
     premise [types_well_formed tenv]
     (types/env/FlambdaTypingEnvInvariantSpec.v: the model's test
     [type_well_formed] is true of the type of each name that the
     environment has); and, INSIDE THE CONCLUSION, strict satisfaction
     ([env_satisfies_strictly], in [expr_refines_under]).

   WHY [types_well_formed tenv] AND NOT [well_formed_input]. The model's
   theorem asks [well_formed_input tenv ty_m] for each of the two types:
   that is [types_well_formed tenv] and [type_well_formed ty_m]. The
   second half is not a premise here, because it follows from
   [argument_type]. WHERE IT COMES FROM, two results of the model:
   - a lemma of a Proofs file of the model, [type_simple_in_term_alias]
     of deprecated/simplify/FlambdaSimplifyProjectionsProofs.v: a type that has
     [argument_type] is the alias type of a simple. THAT LEMMA HAS NO
     STATEMENT IN A SPEC FILE OF THE MODEL. The proofs of this folder
     name it. No statement names it: the model's premises are written
     with [argument_type] and [types_well_formed], which are definitions
     of Spec files of the model;
   - the model's theorem [alias_type_of_well_formed] (its statement is
     in types/grammar/FlambdaTypeWellFormedSpec.v): an alias type is
     well formed.
   THESE STATEMENTS ASK THE SAME OF THE MODEL'S INPUTS as those of
   FlambdaPortIntArithInvalidTermSpec.v, in ONE premise where that file
   has [well_formed_input] twice. Fewer premises are written, and the
   fact for each of the two types is proved. Under the two premises
   [argument_type] the two forms are equivalent: this is not a stronger
   result, and nothing that the model asks of a well-formed type is
   taken away.
   WHAT STAYS. [types_well_formed tenv] is about every type of the
   environment. It is the half of which the model says that the premise
   asks more of a type than the compiler checks
   (types/provers/FlambdaProversSpec.v, at [well_formed_input]; the
   model's decision D32), and that Simplify makes no such test (the
   head of deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v).
   FlambdaPortIntArithInvalidTermSpec.v says both at
   [well_formed_input], and that limit is the same here. WHAT EVIDENCE
   IT HAS: the same file has it, in the words of a reader of the model's
   tests. A test of the model runs [type_well_formed] type by
   type on snapshots, and makes no environment of the model: it does
   not evaluate [types_well_formed] of any environment. So it is
   evidence for one ingredient of this premise, on snapshots, and not
   for the premise. Nothing here shows that the caller of [simplify]
   gives arguments that have [argument_type], nor that the environments
   of Simplify have [types_well_formed].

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
   - NOT WHAT [simplify] RETURNS: not that it answers the other
     argument, and not that it answers anything. (The first lines of
     this file.)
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
     table answers [The_other_side]: the list above is what the port's
     text shows to a reader, and no statement.
   - NOT THE OTHER ANSWERS OF THE TABLE: the number ([Exactly]), the
     negation and the bitwise complement of the other side. AND NOT THE
     WIDER CASE in which some known numbers have the answer
     [The_other_side] and the others [Invalid]. The head of the model's
     Spec has that wider case in one sentence, and the model's premise
     takes it as it is; it is not stated here. It would bring in the
     zero divisor: that [Div] and [Mod] have no result on one is the
     model's choice (decision D14, at [eval_int_arith]). In the list
     above no line with [The_other_side] has a zero divisor.
   - NOT THAT THE MODEL IS THE COMPILER. The two statements are about
     the model's definitions, which the model's files give as to be
     reviewed against the compiler. And they stand on choices of the
     model that are marked for the human: D26 (strict satisfaction, and
     poison) and D32 (what is asked of a well-formed type), and D14 in
     the model's operation as it is. A list of what a theorem rests on
     does not show those.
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
   model's constructor of a named; [Simple.t] is the COMPILER's type
   (decl/Simple.v). The short names [P], [Tagged], [Num], [Model], [DA],
   [DE], [T], [Named] are those of the three files before. *)

(* ======================================================================== *)
(* The model's two conclusions                                              *)
(* ======================================================================== *)

(* The conclusion of the third part of the model's
   [let_int_arith_tagged_statement], at the port's operation read as the
   model's ([int_arith_op_of_port]) and at two simples of the model: for
   every variable, every declared kind and every body, the [Let] of the
   operation on the two simples REFINES the [Let] of the FIRST simple
   under [tenv]. One way: the first [Let] is the source, the second the
   target. [expr_refines_under] is the model's: for every state of the
   model's machine that satisfies [tenv] strictly. *)
Definition model_let_is_its_first_argument
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaModel.simple) : Prop :=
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
      (FlambdaModel.Let x declared (FlambdaModel.Simple arg1_m) body).

(* The conclusion of the second part: the [Let] of the operation
   REFINES, one way, the [Let] of the SECOND simple. *)
Definition model_let_is_its_second_argument
    (tenv : FlambdaTypingEnv.Typing_env.t) (op : P.binary_int_arith_op)
    (arg1_m arg2_m : FlambdaModel.simple) : Prop :=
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
      (FlambdaModel.Let x declared (FlambdaModel.Simple arg2_m) body).

(* ======================================================================== *)
(* 1. The right argument has known numbers, the left is not known           *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the right argument has the known numbers [nums], the left is not
   known, and [op_lhs_unknown] answers [The_other_side] for every number
   of [known]. The premises before THE PROVER are those of
   [simplify_invalid_is_sound_statement] without the claim on
   [SPR.create]; the first five of THE CASE are its case; [te] is the
   typing environment that [simplify] reads. On every run of [simplify]
   that returns, whatever it returns, the model's [Let] refines the
   [Let] of its first argument under [tenv], for any two simples of the
   model that have the model types [ty1_m] and [ty2_m] there. *)
Definition term_other_side_right_known_statement : Prop :=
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
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
                a = SimplifyPort.Simplify_binary_primitive.The_other_side)) ->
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
                 model_let_is_its_first_argument tenv op arg1_m arg2_m).

(* ======================================================================== *)
(* 2. The left argument has known numbers, the right is not known           *)
(* ======================================================================== *)

(* The mirror: the left argument has the known numbers [nums], the right
   is not known, and [op_rhs_unknown] answers [The_other_side] for every
   number of [known]. The model's [Let] refines the [Let] of its second
   argument. *)
Definition term_other_side_left_known_statement : Prop :=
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
        (result_var : Bound_var.t) (denv : DE.t) (te : T.Typing_env.t),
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
                a = SimplifyPort.Simplify_binary_primitive.The_other_side)) ->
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
                 model_let_is_its_second_argument tenv op arg1_m arg2_m).
