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


(* THE PORT'S OPERATION ON TWO NUMBERS of the tagged immediates, AGAINST
   THE MODEL'S OPERATION: where the port's own [op] answers a number,
   every result of the model's [eval_int_arith] on what the two numbers
   read as is what that number reads as; and then a [Let] of the model
   REFINES the [Let] of that constant, where, for the type of each
   argument, no number is possible in the model but what its number
   reads as. The FIRST conclusion of the model's
   [let_int_arith_tagged_statement], for two numbers, AS A COROLLARY
   ABOUT TERMS OF THE MODEL.

   EACH OF THE TEN CLAIMS OF THIS FILE, AND EACH OF STATEMENTS 1 AND 3,
   IS FOR THE 64-BIT MACHINE WIDTH ONLY; statement 2, which says only
   that [op] answers a number, is at any machine width. The equation
   [machine_width = Target_system.Machine_width.mk_Sixty_four] is the first
   premise of each of the ten claims, and a premise of each statement
   that has a claim as a premise. It is not a new limit of the model:
   it is the model's decision D17, that the target has 64 bits, which
   is open (DECISIONS.md of the model, line 61). WHAT THE EQUATION DOES,
   AND WHAT IT DOES NOT, is said below, before the claims.

   THIS FILE SAYS NOTHING OF WHAT THE PORTED [simplify] RETURNS, and it
   has no call of a prover. Its statements are about the port's own
   [op], about ten declared functions of the numbers, and about the
   model's operation and terms. A statement that has [simplify] with
   these is for a later file.

   This file is to be reviewed: two forms of a claim, the ten claims,
   three small definitions and the three statements. The proofs are in
   FlambdaPortIntArithTwoNumbersProofs.v. Read first: README.md of this
   folder; FlambdaPortIntArithTableSpec.v, for the reader's [value] and
   [compatible], for the port's operation read as the model's
   ([int_arith_op_of_port]) and for its four claims on the
   numbers; FlambdaPortIntArithExactlySpec.v, for the model's
   conclusion [model_let_is_the_constant]; and
   FlambdaPortIntArithInvalidTermSpec.v, for the clause of the prover
   ([known_result_covers]), which is NOT a premise here (below: THE TWO
   COVERS). This file exports the second of the three; through it
   Rocq has the two others. This file follows no file of the compiler.

   WHAT THE FILES BEFORE THIS ONE LEFT OPEN.
   FlambdaPortIntArithBothKnownSpec.v says what [simplify] returns
   where, for each argument, the rule of the fold of its known numbers
   is given for the list of one number: the term of a simple that
   a relation of the reader relates to a number that has a property of
   the reader. It is about the port alone, and it makes no claim about
   the ten declared functions that the port's [op] calls. So it does
   not say what that number is for the model's operation. This file
   says it, for [op] alone.

   THE PORT'S SIDE. [op] of [Int_ops_for_binary_arith] of
   Simplify_binary_primitive.v, at the tagged immediates: the port's
   own text (its lines 824 to 842). It does not use the machine width
   that it is given. For each operation it calls ONE declared function
   of the numbers ([Number_adjuncts.For_tagged_immediates.Num] of
   decl/Number_adjuncts.v, lines 3110 to 3167):
   - [Add], [Sub], [Mul], [And], [Or], [Xor]: [Num.add], [Num.sub],
     [Num.mul], [Num.and_], [Num.or_], [Num.xor]. Each returns a number
     IF IT RETURNS, and the port then wraps it in [Some].
   - the signed [Div] and [Mod]: [Num.div], [Num.mod_]; the unsigned
     ones: [Num.unsigned_div], [Num.unsigned_mod]. Each returns an
     optional number, if it returns, and [op] answers what it returned.
   THE TEN ARE DECLARED: Rocq knows the type of each and no more. The
   port has a text of the module (the ported Number_adjuncts.v), and
   [op] does not call it. Nothing here says that a declared function is
   its ported text.

   THE MODEL'S SIDE.
   - semantics/FlambdaPrimitiveSpec.v, [eval_int_arith width op a b]:
     the model's integer operation, of type [option Z]. THIS FILE NAMES
     IT AND WRITES NO SENTENCE OF IT AGAIN. It is called at the width
     [tagged_width] of deprecated/simplify/FlambdaSimplifyArithSpec.v, which is
     the width of the model's tagged immediates, 63, and at the port's
     operation read as the model's. The model's division and remainder
     have NO RESULT on a zero divisor (the model's decision D14).
   - deprecated/simplify/FlambdaSimplifyArithSpec.v,
     [let_int_arith_tagged_statement], its first conclusion: if, on
     every two numbers that are possible for the two types
     ([possible_tagged_immediate]), the operation HAS NO RESULT OR ITS
     RESULT IS [result], the [Let] of the primitive refines the [Let]
     of the constant [result]. The head of
     FlambdaPortIntArithExactlySpec.v has it in full. THE MODEL PROVES
     THAT STATEMENT ([let_int_arith_tagged] of
     deprecated/simplify/FlambdaSimplifyArithProofs.v); statement 3 of this file
     uses it as it is and ends with ITS conclusion.

   THE EQUATION OF THE MACHINE WIDTH: WHAT IT DOES, AND WHAT IT DOES
   NOT.
   - THE NAME. [Target_system.Machine_width.mk_Sixty_four] is A MAKER
     OF decl/: a declared value of the declared type of the machine
     widths (decl/Target_system.v, in its module [Machine_width]). The
     port's extraction replaces it by the compiler's constructor
     [Sixty_four] of that type (utils/target_system.mli, line 52). THE
     NAME WITH [mk_] IS THE PORT'S, as the names of the other makers
     of decl/ are (decl/README.md); the compiler has no such name.
     Rocq knows the type of the maker and no more: not that it differs
     from the two other machine widths of the compiler, which decl/
     does not name. Where this file says THE 64-BIT MACHINE WIDTH, it
     means a machine width that is equal to this maker. Statements 1
     and 3 have the name, and IT IS ONE OF THE DECLARED NAMES in the
     list of what each of their two theorems rests on, as the target
     prints it. It is not in the list of the theorem of statement 2.
     It is a declared value, and not a claim.
   - WHAT IT DOES. A claim of this file begins
     [machine_width = Target_system.Machine_width.mk_Sixty_four -> ..]. At
     another machine width the claim says nothing, and so it is true
     there whatever the compiler does. A statement that has a claim as
     a premise has the equation as a premise also, and the command
     that prints a statement prints it: the reader of the statement
     sees the limit in the statement. IN STATEMENTS 1 AND 3 THE
     EQUATION DOES ONE THING ONLY: it lets the proof use the ten
     claims. The port's [op] ignores the machine width that it is
     given (line 824 of the ported file).
   - WHAT IT DOES NOT. IT FIXES THE CASE OF THIS INTERFACE, NOT THE
     WIDTH OF THE TWO NUMBERS. The ten declared functions take no
     machine width. [value] and [compatible] stay the reader's, and
     nothing ties them to the equation. The equation alone gives no
     instance of a claim, and it does not prove that a compatible
     number is a number of 63 bits. What is MEANT is said with the
     evidence, below.
   - WHY IT IS THERE. In the compiler a number has one of three forms,
     of 31, 32 and 63 bits, and an operation on two numbers of one form
     computes in that form (the lines are below). The model's operation
     here is at 63 bits. For the [value] and the [compatible] that are
     meant at one of the two other machine widths a claim without the
     equation WOULD BE FALSE of the compiler, by a reading: by lines
     113, 264 and 454 of target_ocaml_int.ml and lines 137 and 210 of
     one_bit_fewer.ml, if OCaml's functions of 32-bit integers are
     what their names say, the sum of the two numbers of the 31-bit
     form that read as 2^30 - 1 and as 1 reads as -2^30; and the
     model's sum at 63 bits is 2^30. The four claims on the numbers of
     FlambdaPortIntArithTableSpec.v ([zero_is_0], [one_is_1],
     [minus_one_is_m1], [equal_is_equality]) are made at every machine
     width: these ten are the first claims on the numbers that are
     made at one only.

   THE TEN CLAIMS. EACH IS A CLAIM ABOUT THE COMPILER THAT IS NOT
   PROVED. Each is a named proposition of this file and a premise of
   statements 1 and 3. None is a theorem.
   - [add_is_sound], [sub_is_sound], [mul_is_sound], [and_is_sound],
     [or_is_sound], [xor_is_sound]: about [Num.add], [Num.sub],
     [Num.mul], [Num.and_], [Num.or_], [Num.xor], with the port's
     [Add], [Sub], [Mul], [And], [Or], [Xor]. THE FORM
     ([result_is_sound]), after the equation of the machine width: on
     two compatible numbers [a] and [b] whose readings are in the
     range of [tagged_width]: if the call returns the number [c], then
     [eval_int_arith tagged_width OP (value a) (value b)
      = Some (value c)], where OP is the port's operation read as the
     model's.
   - [div_is_sound], [mod_is_sound], [unsigned_div_is_sound],
     [unsigned_mod_is_sound]: about [Num.div], [Num.mod_],
     [Num.unsigned_div], [Num.unsigned_mod], with the port's signed
     [Div] and [Mod] and the unsigned ones. THE FORM
     ([some_result_is_sound]), after the equation: on the same two
     numbers: if the call returns [Some c], then EVERY RESULT of
     [eval_int_arith tagged_width OP (value a) (value b)] is
     [value c].
   - WHAT THE FOUR DO NOT SAY. That the model's operation HAS a result
     where the declared function returns [Some c]: if the model has
     none, the claim holds, since there is no result to speak of. And
     NOTHING WHERE THE DECLARED FUNCTION RETURNS [None]. This weaker
     direction is what the model's first conclusion asks (no result,
     or the chosen result). It does not cover Invalid: a statement that
     needs a result of the model to exist, or that needs something of
     [None], must have it from another premise.
   - WHY [compatible], AND WHY THE RANGE. In the compiler each of the
     ten functions of target_ocaml_int.ml, on two numbers of different
     forms, ends in a fatal error (its dispatch; the lines are below).
     The four of division and remainder of the numbers of the tagged
     immediates are the wrappers of number_adjuncts.ml, and a wrapper
     FIRST ASSERTS that the two machine widths are equal (lines 216 to
     218): it may stop there, before the function under it is called.
     So the claims are made on the compatible numbers, as
     [equal_is_equality] is. The readings are asked to be in the range
     because the model's operation is the model's word only there: its
     unsigned reading of an integer is one only in the range. For the
     numbers that are meant every reading is in the range: the premise
     makes each claim a smaller one.
   - WHAT NO CLAIM SAYS. That a call returns: a function that never
     returns has its claim. That a call does not raise, and anything of
     the state. That the number that is returned is compatible.
     Anything of [Num.zero] or of [Num.equal], which the wrapper of the
     four calls in the compiler. NOT THAT THESE ARE THE WEAKEST CLAIMS
     THAT WOULD DO. Each of the ten is for one case of the port's
     [op].
   - EVIDENCE: READ, WITH A BOUND. The lines are of this tree.
     middle_end/flambda2/simplify/number_adjuncts.ml: lines 198 to 199,
     the numbers of the tagged immediates include [Target_ocaml_int];
     lines 200 to 291 define no [add], [sub], [mul], [and_], [or_] or
     [xor], so those six are the ones of that file; lines 216 to 229,
     each of the four of division is ONE WRAPPER around the function of
     that file: it asserts that the two numbers have the same machine
     width, answers none where the [equal] of the numbers answers yes
     on the second number and the [zero] of the machine width of the
     first, and otherwise answers [Some] of the result of the function.
     middle_end/flambda2/numbers/target_ocaml_int.ml: lines 19 to 22, a
     number has one of three forms, [Int31], [Int32] and [Int63], over
     a 32-bit, a 32-bit and a 64-bit integer of OCaml; lines 264 to
     265, the operations of [Int31] and of [Int63] are
     [One_bit_fewer.Make] of the 32-bit and of the 64-bit ones; lines
     272 to 275, the machine width of a number of the form [Int63] is
     [Sixty_four], and it is so of no other form; lines 452 to 562,
     each of the ten functions, on two numbers of one form, computes in
     that form, and on two numbers of different forms it is a fatal
     error; lines 232 to 256, the 64-bit operations and shifts are
     those of OCaml's [Int64] ([add], [sub], [mul], [rem],
     [unsigned_rem], [div], [unsigned_div], [logand], [logor],
     [logxor], [shift_left], [shift_right], [shift_right_logical]).
     middle_end/flambda2/numbers/one_bit_fewer.ml: lines 137 and 139,
     [sign_extend] and [zero_extend] are [shift_left] by one bit and
     then [shift_right] or [shift_right_logical] by one bit;
     lines 210 to 214, [add], [sub] and [mul] are [sign_extend] of the
     64-bit operation; line 217, [mod_] is the 64-bit one; line 222,
     [div] is [sign_extend] of the 64-bit one; lines 219 to 220 and 224
     to 225, [unsigned_mod] and [unsigned_div] are [sign_extend] of
     the 64-bit unsigned operation on the [zero_extend] of each; lines
     227 to 231, [and_], [or_] and [xor] are the 64-bit ones.
     WHAT THE LINES GIVE, AND UNDER WHAT. For two numbers of the form
     [Int63], and for the reading that is meant (the integer of the
     64-bit integer that holds the number), each of the ten has the
     shape of the model's sentence at 63 bits, and the four answer none
     only through the wrapper. THAT IS A READING, AND NOT A PROOF. It
     takes each function of OCaml's [Int64] to be what its name says,
     and it takes the comparison of each shape with the model's
     sentence (the wrap at 63 bits against the sign extension; the
     unsigned reading against the zero extension; the least integer
     divided by minus one) as an argument of arithmetic that nothing
     here proves. One of the two second readers of THE BOUND, below,
     compared, BY A CALCULATION of its own that is not in this tree, a
     transcription of these lines with the ten sentences of the model,
     on pairs in the range, and found no difference: that is a
     calculation, not a run of the compiler and not a proof.
     THE BOUND. Each line that is named was read for this file, AND BY
     TWO SECOND READERS, each in its own bounds.
     ONE OF THE TWO, THE ONE OF THE CALCULATION, read every line of
     number_adjuncts.ml, of target_ocaml_int.ml and of
     one_bit_fewer.ml that this evidence names, and line 52 of
     utils/target_system.mli. It listed most of them before this file
     was written. The others are in lines 200 to 215 and 230 to 291 of
     number_adjuncts.ml and in lines 251 to 256, 463 to 483 and 531 to
     562 of target_ocaml_int.ml: it opened those after, and it says
     that each is as is said here. THAT IS A READING ALSO, AND NOT A
     PROOF. Of the files of the port that this head names it says
     nothing. THE OTHER SECOND READER opened lines 198 to 291 of
     number_adjuncts.ml; lines 19 to 22, 113, 232 to 256, 264 to 265,
     272 to 275 and 452 to 562 of target_ocaml_int.ml; lines 137 to
     139 and 210 to 231 of one_bit_fewer.ml; and lines 49 to 52 of
     utils/target_system.mli. What it gives are OBSERVATIONS OF THE
     SHAPE OF THE SOURCE, WITH A BOUND: not a proof that the wrap is
     the same, nothing of what a build links, and not the claims for
     an actual [value] and [compatible]. It did not read or run the
     calculation of the other second reader, and it made no
     calculation and no test of its own. BOTH READINGS WERE MADE on
     earlier revisions of those files, and Git finds no difference
     between those revisions and the files of this tree. No tool
     compares a claim with the lines. NOT READ, BY ANY OF THE THREE:
     the functions of OCaml's [Int64] and [Int32]; the [equal] and the
     [zero] of the numbers; what a declared entry of the port is
     linked to in a build. NOT AUDITED: the arithmetic under the forms
     [Int31] and [Int32], beyond the one sum that is said above. The
     branches of the dispatch for two numbers of one of those forms
     are in lines 452 to 562, which were read.

   THE TWO COVERS ([one_number_covers]), in statement 3. The model's
   first conclusion is over the numbers that are possible for the two
   types. [one_number_covers value tenv ty c] says: every number that
   is possible in the model for the type [ty] in [tenv] is [value c].
   IT IS WHAT THE CLAUSE OF THE PROVER GIVES, at the list of the one
   number [c], of a call of the prover that returned the known set
   ([known_result_covers] of FlambdaPortIntArithInvalidTermSpec.v). THE
   CLAUSE ITSELF IS NOT A PREMISE HERE: it is about what a call of the
   prover returns, if it returns, and this file has no call of a
   prover. A cover is a condition inside the conclusion of statement 3:
   the reader, or a later statement that has a run of [simplify],
   supplies it. Nothing here says that a cover holds. A cover does not
   say that a number is possible: where no number is possible for a
   type, every number covers it, and the model's conclusion then holds
   of every constant.

   WHAT IS STATED.
   1. [op_of_two_numbers_statement]. THE PORT'S [op] IS SOUND FOR THE
      MODEL'S OPERATION ON TWO NUMBERS. At the 64-bit machine width,
      under the ten claims, for every operation and every two
      compatible numbers [c1] and [c2] whose readings are in the range
      of [tagged_width]: the call of [op] on them, if it returns
      [Some e], then every result of
      [eval_int_arith tagged_width (int_arith_op_of_port op)
         (value c1) (value c2)] is [value e]. Nothing is said of an
      answer [None].
   2. [op_answers_a_number_statement]. For the six operations that are
      no division and no remainder ([is_not_a_division]): the call of
      [op] on any two numbers, at any machine width, if it returns,
      returns [Some] of a number. UNDER NO CLAIM: it is the port's own
      text, which wraps what the declared function returned.
   3. [model_let_of_two_numbers_statement]. THE MODEL'S TERM. At the
      64-bit machine width, under the ten claims, for every operation
      and every two compatible numbers [c1] and [c2]: the call of [op]
      on them, if it returns [Some e], then [e] has the property
      [model_let_is_the_number value op c1 c2]: for every typing
      environment [tenv] of the model, every two types of the model of
      which [c1] and [c2] are the covers, and every two simples of the
      model that may occur in terms of [tenv] (each is bound at the
      normal name mode) and whose types, as [tenv] answers them at that
      mode, are those types ([argument_type], twice), if the types of
      [tenv] are well formed, the model's [Let] of the operation on the
      two simples REFINES the [Let] of the constant [value e]
      ([model_let_is_the_constant] of
      FlambdaPortIntArithExactlySpec.v). NO PREMISE ASKS THAT THE TWO
      READINGS ARE IN THE RANGE: a number that is possible in the
      model is in the range, and where a reading is out of the range no
      number is possible for its type.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: the machine width, [value] and [compatible],
     as in FlambdaPortIntArithTableSpec.v; the operation and the two
     numbers. In 3 also what is inside the property: the typing
     environment, the two types and the two simples of the model.
   - THE EQUATION OF THE MACHINE WIDTH, in 1 and 3.
   - TEN CLAIMS THAT ARE NOT PROVED, in 1 and 3: above.
   - IN 1 AND 3: that [c1] and [c2] are compatible. IN 1: that the two
     readings are in the range.
   - INSIDE THE PROPERTY OF 3: the two covers, and the premises of the
     model, as the statements of FlambdaPortIntArithExactlySpec.v
     have them ([argument_type] twice, [types_well_formed tenv]).
   NOT ASSUMED: the four claims on the numbers of
   FlambdaPortIntArithTableSpec.v; the clause of the prover; the rule
   of the fold; anything of [simplify], of a prover, of a comparison or
   of a set; in 2, nothing at all.

   WHAT IS NOT SAID.
   - NOT THAT A CLAIM IS TRUE of the compiler. AND NOT THAT THE CLAIMS
     ARE NOT EMPTY: no statement here gives a [value] and a
     [compatible] that have the ten claims and a compatible number.
     (The four claims on the numbers of FlambdaPortIntArithTableSpec.v
     have such a statement, [contracts_have_a_model_statement]; these
     ten have none.)
   - NOT THE FORMS OF 31 AND OF 32 BITS: at another machine width than
     the 64-bit one, 1 and 3 say nothing.
   - NOTHING OF AN ANSWER [None] of [op]: not that the model's
     operation then has no result, and not that the term is Invalid.
     That is the fourth conclusion of the model's statement and the
     model's decision D14; it is not stated here.
   - NOT THAT THE MODEL'S OPERATION HAS A RESULT where [op] answers a
     number. 1 says what every result is, and not that there is one.
   - NOT THAT [op] RETURNS, and nothing of a run that raises or is out
     of fuel: each statement is of the form [if_returns].
   - NOT MORE THAN ONE NUMBER ON A SIDE: 3 is for two types of each of
     which one number is the cover.
   - NOTHING OF [simplify], of a prover, of the set of possible
     results or of what the compiler builds: no statement here says
     that the compiler's rewriting is right. Not that the simple that
     the compiler makes of [e] reads as the constant [value e]: that
     is the law [constants_read_as_constants] of
     FlambdaPortIntArithExactlyResultSpec.v, a premise with a name,
     which is not here.
   - EVERY LIMIT OF THE MODEL'S FIRST CONCLUSION IS A LIMIT OF 3:
     nothing of a state that satisfies the environment only with
     poison exempt (the model's decision D26); what is asked of the
     types of the environment (the model's decision D32); the 64-bit
     target (D17); and any two simples of the model that have
     [argument_type] for the two types are in the source. The head of
     FlambdaPortIntArithExactlySpec.v has these.
   - NOT THE SIX OTHER KINDS OF INTEGER, and not the shifts.
   - That the extracted OCaml does what the Rocq text of the port says
     is not proved here (GUIDE.md of the port, section 8). *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaTypingEnvInvariantSpec FlambdaSimplifyPrimitivesSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
From SimplifyPort.decl Require Flambda_primitive Number_adjuncts Scalar
  Target_system.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithExactlySpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. The short names [P], [Tagged], [Num], [Model] are those
   of FlambdaPortIntArithTableSpec.v: [P.Add] is the port's operation,
   [Num] the declared module of the numbers of the tagged immediates,
   and [Tagged.op] the port's own text. [if_returns] is of
   FlambdaPortIntArithInvalidSpec.v. [eval_int_arith], [in_range],
   [tagged_width] and [possible_tagged_immediate] are the model's. The
   names of the model's terms and types are written with their files,
   as in FlambdaPortIntArithExactlySpec.v.
   [Target_system.Machine_width.mk_Sixty_four] is a declared maker of
   decl/Target_system.v: the head says what it is, and what Rocq knows
   of it. *)

(* ======================================================================== *)
(* The two forms of a claim                                                 *)
(* ======================================================================== *)

(* Of any function of the type of [Num.add] and of an operation of the
   port. On two compatible numbers whose readings are in the range of
   the model's tagged immediates: if the call returns the number [c],
   the model's operation on the two readings has the result [value c].
   Nothing is said of a call that does not return, of an exception or
   of the state. *)
Definition result_is_sound {num : Type} (value : num -> Z)
    (compatible : num -> Prop) (f : num -> num -> M num)
    (op : P.binary_int_arith_op) : Prop :=
  forall a b : num,
    compatible a ->
    compatible b ->
    in_range tagged_width (value a) = true ->
    in_range tagged_width (value b) = true ->
    if_returns (f a b)
      (fun c =>
         eval_int_arith tagged_width (int_arith_op_of_port op) (value a)
           (value b)
         = Some (value c)).

(* Of any function of the type of [Num.div]. On the same two numbers:
   if the call returns [Some c], every result of the model's operation
   on the two readings is [value c]. It does not say that the model's
   operation has a result, and it says nothing where the call returns
   [None]. *)
Definition some_result_is_sound {num : Type} (value : num -> Z)
    (compatible : num -> Prop) (f : num -> num -> M (option num))
    (op : P.binary_int_arith_op) : Prop :=
  forall a b : num,
    compatible a ->
    compatible b ->
    in_range tagged_width (value a) = true ->
    in_range tagged_width (value b) = true ->
    if_returns (f a b)
      (fun answer =>
         forall c : num,
           answer = Some c ->
           forall r : Z,
             eval_int_arith tagged_width (int_arith_op_of_port op)
               (value a) (value b)
             = Some r ->
             r = value c).

(* ======================================================================== *)
(* The ten claims                                                           *)
(* ======================================================================== *)

(* EACH IS A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED, about one
   declared function of the numbers of the tagged immediates. Each
   begins with the equation of the machine width: at another machine
   width it says nothing. [value] and [compatible] are the reader's. *)

Definition add_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.add P.Add.

Definition sub_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.sub P.Sub.

Definition mul_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.mul P.Mul.

Definition and_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.and_ P.And.

Definition or_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.or_ P.Or.

Definition xor_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  result_is_sound value compatible Num.xor P.Xor.

(* The four of division and remainder: where the call returns [Some]. *)

Definition div_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.div
    (P.Div Scalar.Signedness.Signed).

Definition mod_is_sound (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.mod_
    (P.Mod Scalar.Signedness.Signed).

Definition unsigned_div_is_sound
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.unsigned_div
    (P.Div Scalar.Signedness.Unsigned).

Definition unsigned_mod_is_sound
    (machine_width : Target_system.Machine_width.t) (value : Num.t -> Z)
    (compatible : Num.t -> Prop) : Prop :=
  machine_width = Target_system.Machine_width.mk_Sixty_four ->
  some_result_is_sound value compatible Num.unsigned_mod
    (P.Mod Scalar.Signedness.Unsigned).

(* ======================================================================== *)
(* 1. The port's [op] is sound for the model's operation on two numbers     *)
(* ======================================================================== *)

(* The port's [op] at the tagged immediates, at the 64-bit machine
   width, under the ten claims, on two compatible numbers whose
   readings are in the range: if the call returns [Some e], every
   result of the model's operation on the two readings is [value e].
   Nothing is said of an answer [None], and it is not said that the
   model's operation has a result. *)
Definition op_of_two_numbers_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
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
    forall (op : P.binary_int_arith_op) (c1 c2 : Num.t),
      compatible c1 ->
      compatible c2 ->
      in_range tagged_width (value c1) = true ->
      in_range tagged_width (value c2) = true ->
      if_returns (Tagged.op machine_width op c1 c2)
        (fun answer =>
           forall e : Num.t,
             answer = Some e ->
             forall r : Z,
               eval_int_arith tagged_width (int_arith_op_of_port op)
                 (value c1) (value c2)
               = Some r ->
               r = value e).

(* ======================================================================== *)
(* 2. For six operations the port's [op] answers a number                   *)
(* ======================================================================== *)

(* The six operations of the port that are no division and no
   remainder. *)
Definition is_not_a_division (op : P.binary_int_arith_op) : Prop :=
  match op with
  | P.Add | P.Sub | P.Mul | P.And | P.Or | P.Xor => True
  | P.Div _ | P.Mod _ => False
  end.

(* For those six, at any machine width and on any two numbers: the call
   of the port's [op], if it returns, returns [Some] of a number. No
   claim is a premise: the port's text wraps what the declared function
   returned. It is not said that the call returns. *)
Definition op_answers_a_number_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (op : P.binary_int_arith_op) (c1 c2 : Num.t),
    is_not_a_division op ->
    if_returns (Tagged.op machine_width op c1 c2)
      (fun answer => exists e : Num.t, answer = Some e).

(* ======================================================================== *)
(* 3. The model's term for two numbers                                      *)
(* ======================================================================== *)

(* THE COVER. Every number that is possible in the model for the type
   [ty_m] in [tenv] is the reading of the one number [c]. It is what
   the clause of the prover gives at the list of the one number, of a
   call of the prover that returned the known set. It does not say that
   a number is possible. *)
Definition one_number_covers (value : Num.t -> Z)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type) (c : Num.t) : Prop :=
  forall i : Z, possible_tagged_immediate tenv ty_m i -> value c = i.

(* A PROPERTY OF A NUMBER [e], for an operation and two numbers [c1]
   and [c2]. For every typing environment of the model, every two types
   of the model of which [c1] and [c2] are the covers there, and every
   two simples of the model that may occur in terms of the environment
   (each is bound at the normal name mode) and whose types, as the
   environment answers them at that mode, are those types
   ([argument_type], twice), if the types of the environment are well
   formed: the model's [Let] of the operation on the two simples
   refines the [Let] of the constant [value e]. In the name the word IS
   stands for that refinement, one way, as in
   [model_let_is_the_constant]. *)
Definition model_let_is_the_number (value : Num.t -> Z)
    (op : P.binary_int_arith_op) (c1 c2 e : Num.t) : Prop :=
  forall (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
    (* THE TWO COVERS. *)
    one_number_covers value tenv ty1_m c1 ->
    one_number_covers value tenv ty2_m c2 ->
    (* THE MODEL'S PREMISES. *)
    forall arg1_m arg2_m : FlambdaModel.simple,
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
      FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
      model_let_is_the_constant tenv op arg1_m arg2_m (value e).

(* The port's [op] at the tagged immediates, at the 64-bit machine
   width, under the ten claims, on two compatible numbers: if the call
   returns [Some e], the number [e] has the property above. The first
   conclusion of the model's [let_int_arith_tagged_statement], at the
   constant that [e] reads as. Nothing is said of an answer [None]. *)
Definition model_let_of_two_numbers_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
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
    forall (op : P.binary_int_arith_op) (c1 c2 : Num.t),
      compatible c1 ->
      compatible c2 ->
      if_returns (Tagged.op machine_width op c1 c2)
        (fun answer =>
           forall e : Num.t,
             answer = Some e ->
             model_let_is_the_number value op c1 c2 e).
