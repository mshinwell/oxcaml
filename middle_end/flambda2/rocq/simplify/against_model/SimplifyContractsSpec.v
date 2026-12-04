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


(* This file declares five groups of contracts: [numbers], [sets],
   [lists], [makers] and [provers]. Each field is an unproved claim about a
   declared function or constant of the compiler. A theorem assumes the
   groups that its proof uses, and its statement names them. README.md
   explains the terms reading, contract, model, Rocq text of Simplify and
   [if_returns].

   Descriptions of results below say what holds if the call returns. The
   evidence comments give the lines of the OCaml source that were read, or
   what a test compared. A file named without a folder is under
   middle_end/flambda2/ of this tree; stdlib/, optcomp/ and rocq/ are at
   its root. The file cites lines of the compiler but follows none of its
   files.

   The value of a number of the compiler is the integer that [value_of]
   gives it. The claims about numbers use [fits], a part of the readings
   that is meant to hold of the numbers of the 64-bit width: the claims on
   arithmetic and [Num.equal] assume that their arguments fit, and the
   claims on constants conclude that the constant fits. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.contracts Require List.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Number_adjuncts Or_invalid Scalar Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyAgainstModel Require Export
  FlambdaPortIntArithTwoNumbersResultSpec SimplifyReadingsSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* 1. The numbers                                                           *)
(* ======================================================================== *)

(* If [f] returns no number on two numbers that satisfy [compatible] and
   whose values are in the range of the tagged immediates, the model's
   operation [op] has no result on those values. *)
Definition none_is_no_result {num : Type} (value : num -> Z)
    (compatible : num -> Prop) (f : num -> num -> M (option num))
    (op : P.binary_int_arith_op) : Prop :=
  forall a b : num,
    compatible a ->
    compatible b ->
    in_range tagged_width (value a) = true ->
    in_range tagged_width (value b) = true ->
    if_returns (f a b)
      (fun answer =>
         answer = None ->
         eval_int_arith tagged_width (int_arith_op_of_port op) (value a)
           (value b)
         = None).

Record numbers (R : readings) : Prop := {
  (* [Num.zero] at the 64-bit width gives a number that fits and has the
     value 0, and keeps the state ([zero_is_0]). [Num.one] and
     [Num.minus_one] do the same for 1 and -1. *)
  (* Read: simplify/number_adjuncts.ml 201 to 205;
     numbers/target_ocaml_int.ml 295 to 311. *)
  num_zero :
    zero_is_0 Target_system.Machine_width.mk_Sixty_four (value_of R)
      (fits R);
  num_one :
    one_is_1 Target_system.Machine_width.mk_Sixty_four (value_of R)
      (fits R);
  (* CR mshinwell: this field cannot hold together with
     [make_constant_of_number] and [make_zero] of [makers], under any
     reading: in alternative calls from the same empty table of constants,
     the compiler gives the tagged -1 and the tagged 0 the same identifier
     (README.md, section "Claims that do not hold of the compiler"). *)
  num_minus_one :
    minus_one_is_m1 Target_system.Machine_width.mk_Sixty_four (value_of R)
      (fits R);
  (* [Num.equal] on two numbers that fit tells whether their values are
     equal; it keeps the state and raises nothing. *)
  (* Read: numbers/target_ocaml_int.ml 277 to 288. *)
  num_equal : equal_is_equality (value_of R) (fits R);
  (* [Num.compare] returns 0 only on two numbers with the same value. *)
  (* Read: numbers/target_ocaml_int.ml 277 to 286. *)
  num_compare :
    forall a b : Num.t,
      if_returns (Num.compare a b)
        (fun c => c = 0 -> value_of R a = value_of R b);
  (* On two numbers that fit and whose values are in the range of the
     tagged immediates, the number that each of these six functions returns
     has as value the result of the model's operation. *)
  (* Read: numbers/target_ocaml_int.ml 452 to 484 and 531 to 562;
     numbers/one_bit_fewer.ml 137 to 139 and 210 to 231. *)
  num_add : result_is_sound (value_of R) (fits R) Num.add P.Add;
  num_sub : result_is_sound (value_of R) (fits R) Num.sub P.Sub;
  num_mul : result_is_sound (value_of R) (fits R) Num.mul P.Mul;
  num_and : result_is_sound (value_of R) (fits R) Num.and_ P.And;
  num_or : result_is_sound (value_of R) (fits R) Num.or_ P.Or;
  num_xor : result_is_sound (value_of R) (fits R) Num.xor P.Xor;
  (* On two such numbers, a number that one of the four divisions returns
     has as value the result of the model's operation, where the model's
     operation has a result. *)
  (* Read: simplify/number_adjuncts.ml 216 to 229;
     numbers/target_ocaml_int.ml 485 to 530. *)
  num_div :
    some_result_is_sound (value_of R) (fits R) Num.div
      (P.Div Scalar.Signedness.Signed);
  num_mod :
    some_result_is_sound (value_of R) (fits R) Num.mod_
      (P.Mod Scalar.Signedness.Signed);
  num_unsigned_div :
    some_result_is_sound (value_of R) (fits R) Num.unsigned_div
      (P.Div Scalar.Signedness.Unsigned);
  num_unsigned_mod :
    some_result_is_sound (value_of R) (fits R) Num.unsigned_mod
      (P.Mod Scalar.Signedness.Unsigned);
  (* On two such numbers, if one of the four divisions returns no number,
     the model's operation has no result. *)
  (* Read: simplify/number_adjuncts.ml 216 to 221, which give no number
     where the second number is zero; the model's decision D14. *)
  num_div_none :
    none_is_no_result (value_of R) (fits R) Num.div
      (P.Div Scalar.Signedness.Signed);
  num_mod_none :
    none_is_no_result (value_of R) (fits R) Num.mod_
      (P.Mod Scalar.Signedness.Signed);
  num_unsigned_div_none :
    none_is_no_result (value_of R) (fits R) Num.unsigned_div
      (P.Div Scalar.Signedness.Unsigned);
  num_unsigned_mod_none :
    none_is_no_result (value_of R) (fits R) Num.unsigned_mod
      (P.Mod Scalar.Signedness.Unsigned)
}.

(* ======================================================================== *)
(* 2. The sets and their folds                                              *)
(* ======================================================================== *)

(* [fold_of_list] folds a list in the monad, from the first element to the
   last. *)
Fixpoint fold_of_list {E A : Type} (f : E -> A -> M A) (l : list E) (a : A)
    {struct l} : M A :=
  match l with
  | [] => ret a
  | e :: l => bind (f e a) (fun a' => fold_of_list f l a')
  end.

Record sets (R : readings) : Prop := {
  (* The fold of a set has the same run as the fold of its contents
     [contents_of], for every function, start, fuel and state. *)
  (* Read: stdlib/set.ml 385 to 388, in [Make] (line 77);
     algorithms/container_types.ml 268 to 270 and 316 to 319. *)
  set_fold :
    forall (A : Type) (f : Num.t -> A -> M A) (s : Num.Set_.t) (init : A)
      (n : nat) (st : ocaml_state),
      run (Num.Set_.fold f s init) n st
      = run (fold_of_list f (contents_of R s) init) n st;
  (* The fold of a set of pairs has the same run as the fold of its
     contents [pair_contents_of]. *)
  (* Read: the same lines; numbers/target_ocaml_int.ml 621 to 626. *)
  pair_set_fold :
    forall (A : Type) (f : Num.t * Num.t -> A -> M A) (s : Num.Pair.Set_.t)
      (init : A) (n : nat) (st : ocaml_state),
      run (Num.Pair.Set_.fold f s init) n st
      = run (fold_of_list f (pair_contents_of R s) init) n st;
  (* The set that [Num.cross_product] returns contains every pair of a
     number of the first set and a number of the second. *)
  (* Read: numbers/target_ocaml_int.ml 628 to 632. *)
  set_cross_product :
    forall s1 s2 : Num.Set_.t,
      if_returns (Num.cross_product s1 s2)
        (fun pairs =>
           forall c1 c2 : Num.t,
             In c1 (contents_of R s1) ->
             In c2 (contents_of R s2) ->
             In (c1, c2) (pair_contents_of R pairs));
  (* For each number of the list, the set that [Num.Set_.of_list] returns
     contains a number with the same value. *)
  (* Read: algorithms/container_types.ml 278 to 282. *)
  set_of_list :
    forall l : list Num.t,
      if_returns (Num.Set_.of_list l)
        (fun s =>
           forall c : Num.t,
             In c l ->
             exists c' : Num.t,
               In c' (contents_of R s) /\ value_of R c' = value_of R c);
  (* [Num.Set_.get_singleton] returns the number of a set whose contents
     are one number, and no number for any other set. *)
  (* Read: algorithms/container_types.ml 299 to 312. *)
  set_get_singleton :
    forall s : Num.Set_.t,
      if_returns (Num.Set_.get_singleton s)
        (fun answer =>
           match answer with
           | Some c => contents_of R s = [c]
           | None => forall c : Num.t, contents_of R s <> [c]
           end)
}.

(* ======================================================================== *)
(* 3. The two functions of List                                             *)
(* ======================================================================== *)

Record lists : Prop := {
  (* [List.length] runs as the text of the library's function. *)
  (* Read: stdlib/list.ml 25 to 29. The text is in contracts/List.v of the
     Rocq text of Simplify. *)
  list_length : Simplify.contracts.List.length_is_its_text;
  (* [List.filter_map] runs as the text of the library's function. *)
  (* Read: stdlib/list.ml 283 to 288; the text is in the same file. *)
  list_filter_map : Simplify.contracts.List.filter_map_is_its_text
}.

(* ======================================================================== *)
(* 4. The makers, and the type of the variable of a result                  *)
(* ======================================================================== *)

(* [s] has as reading the model's constant of the tagged immediate whose
   integer is the value of [i]. *)
Definition number_simple (R : readings) (i : Num.t) (s : Simple.t) : Prop :=
  simple_reads R s
    (FlambdaModel.Const (FlambdaModel.Tagged_immediate (value_of R i))).

(* A simplified term is the term that it was made of: the same simple, or
   the same primitive with the same debugging information. *)
Definition is_the_term (term : Named.t)
    (sn : Simplify.decl.Simplified_named.simplified_named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Simple s =>
    sn = Simplify.decl.Simplified_named.Simple s
  | Simplify.decl.Flambda.Prim prim dbg =>
    sn = Simplify.decl.Simplified_named.Prim prim dbg
  (* CR-someday mshinwell: for these three forms of the input term,
     [unary_arith_known_tagged_states_statement] does not say which term
     the result contains. *)
  | Simplify.decl.Flambda.Set_of_closures _ _
  | Simplify.decl.Flambda.Static_consts _
  | Simplify.decl.Flambda.Rec_info _ =>
    True
  end.

Record makers (R : readings) : Prop := {
  (* [Named.create_simple] returns the term of the simple. *)
  (* Read: terms/flambda.ml 1398. *)
  make_simple : create_simple_is_simple;
  (* [Named.create_prim] returns the term of the primitive, with the
     debugging information. *)
  (* Read: terms/flambda.ml 1402. *)
  make_prim :
    forall (prim : P.t) (dbg : Debuginfo.t),
      if_returns (Named.create_prim prim dbg)
        (fun term => term = Simplify.decl.Flambda.Prim prim dbg);
  (* [P.compare] returns 0 only on two primitives such that every reading
     of the first is a reading of the second. *)
  (* Read: terms/flambda_primitive.ml 2698 to 2760 (the constructors, then
     the primitives, then the simples). *)
  prim_compare :
    forall p1 p2 : P.t,
      if_returns (P.compare p1 p2)
        (fun c =>
           c = 0 ->
           forall d : FlambdaModel.named,
             primitive_reads R p1 d -> primitive_reads R p2 d);
  (* [term_unboxed] of a number gives the term of a simple that
     [number_simple] relates to the number. *)
  (* Read: simplify/number_adjuncts.ml 288 to 289. The reading of the
     constant follows tests/semantics/types/type_converter.ml 172 to 173,
     388 and 451, which have no counterpart in Rocq. *)
  make_term_of_number : term_of_a_number (number_simple R);
  (* The simple of the constant of a number, by [Num.to_const] and then
     [Simple.const], is also related to it by [number_simple]. *)
  (* Read: simplify/number_adjuncts.ml 256; the reading of the constant, as
     above. *)
  (* CR mshinwell: this field and [make_zero] cannot hold together with
     [make_naked_constant] of [result_makers], nor with
     [make_bool_constant] of [physical_equality], under any reading: in
     alternative calls from the same empty table of constants, the
     compiler gives the tagged 0 and the naked 0 the same identifier
     (README.md, section "Claims that do not hold of the compiler"). *)
  make_constant_of_number : constant_of_a_number (number_simple R);
  (* The simple of the integer 0 at the kind of the tagged immediates has
     as reading the model's constant 0. *)
  (* Read: term_basics/simple.ml 52 to 53;
     identifiers/reg_width_const.ml 182 to 184; the reading, as above. *)
  make_zero :
    forall machine_width : Target_system.Machine_width.t,
      if_returns (K.Standard_int.to_kind K.Standard_int.Tagged_immediate)
        (fun kind =>
           if_returns (Simple.const_int_of_kind machine_width kind 0)
             (fun s =>
                simple_reads R s
                  (FlambdaModel.Const (FlambdaModel.Tagged_immediate 0))));
  (* [SPR.create] returns a result that is not Invalid, with the
     accumulator given and a term of which [is_the_term] holds. *)
  (* Read: simplify/simplify_primitive_result.ml 27 to 33;
     simplify/simplified_named.ml 38 to 61. *)
  make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns (SPR.create term try_reify dacc)
        (fun r =>
           match r with
           | Simplify.decl.Simplified_named.Simplified simplified =>
             SPR.dacc simplified = dacc
             /\ match SPR.simplified_named simplified with
                | Simplify.decl.Or_invalid.Ok sn =>
                  is_the_term term
                    (Simplify.decl.Simplified_named.named sn)
                | Simplify.decl.Or_invalid.Invalid => False
                end
           | Simplify.decl.Simplified_named.Rewritten _ => False
           end);
  (* [SPR.create_invalid] returns an Invalid result. *)
  (* Read: simplify/simplify_primitive_result.ml 38 to 39. *)
  make_invalid : create_invalid_is_invalid;
  (* Suppose that [tenv], which is not bottom, is a reading of the
     accumulator ([accumulator_reads]), which has no type for [x]. If the
     input type has a reading [ty_m] that is no alias and
     [must_be_singleton ty_m = Some None], the type of [x] in the
     accumulator that [DA.add_variable] returns has the reading [ty_m]. The
     model's [must_be_singleton] follows the compiler's. *)
  (* Read: simplify/env/downwards_acc.ml 163; simplify/env/downwards_env.ml
     422 to 429 (the variable is defined, then its type added by a meet);
     types/env/meet_env.ml 78 to 100 (an alias to the constant replaces a
     type of one constant) and 279 to 305; types/env/typing_env.ml 472 (an
     environment that is bottom gives every name the bottom type) and 656
     to 659 (a variable already bound stops the compiler where invariants
     are checked); types/grammar/type_grammar.ml 5110 on. Not read: that
     meet, and what [DA.add_variable] does to a variable already bound.
     Tested on generated types, on a 64-bit target, by a test outside this
     tree, which found no failure. The compiler's and the model's
     [must_be_singleton] agreed on the generated types that had a
     reading. *)
  make_variable :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      accumulator_reads R dacc tenv ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      type_reads R ty ty_m ->
      FlambdaTypeGrammar.get_alias_opt ty_m = None ->
      FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
      if_returns (DA.add_variable dacc x ty)
        (fun dacc' =>
           exists ty' : T.t,
             type_of_variable R dacc' x = Some ty' /\ type_reads R ty' ty_m);
  (* The same, where [must_be_singleton ty_m = Some (Some c)]: the type of
     [x] has the reading [this_const c], the model's alias type of [c]. *)
  (* Read: types/env/meet_env.ml 78 to 100, which add an alias between the
     variable and the constant in place of the type. Tested on fixed and
     generated cases, on a 64-bit target, by a test outside this tree,
     which compared the type found with the model's [this_const c] and
     found no failure. *)
  make_variable_of_one_constant :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.const),
      accumulator_reads R dacc tenv ->
      FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
      type_of_variable R dacc x = None ->
      type_reads R ty ty_m ->
      FlambdaTypeGrammar.get_alias_opt ty_m = None ->
      FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
      if_returns (DA.add_variable dacc x ty)
        (fun dacc' =>
           exists ty' : T.t,
             type_of_variable R dacc' x = Some ty'
             /\ type_reads R ty' (FlambdaTypeGrammar.this_const c));
  (* [standard_int_or_float_kind] and [standard_int_kind] of the module of
     the tagged immediates are the kinds of the tagged immediates. *)
  (* Read: simplify/number_adjuncts.ml 278 and 280. *)
  kind_is_tagged :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Tagged_immediate;
  int_kind_is_tagged :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_kind
    = K.Standard_int.Tagged_immediate;
  (* The compiler's type of any tagged immediate has as reading the
     model's. *)
  (* Tested: the test runs the creator in the model and in the compiler and
     compares the two types (tests/semantics/types/types_difftest.ml 255 to
     260, 470, 629 and 1158; types_difftest.expected 137). *)
  type_any_tagged :
    type_reads R T.any_tagged_immediate
      FlambdaTypeGrammar.any_tagged_immediate;
  (* The type that [these_unboxed] gives for a set has as reading the
     model's type of the tagged immediates of the values of its contents,
     in the order of [contents_of]. *)
  (* Tested as the field before (the same file, 469 and 627 to 628; the
     expected file, 136). The tests compare types in a normal form of
     their own, and whether that form keeps the order of a list of numbers
     was not read. Read: simplify/number_adjuncts.ml 286. *)
  type_these :
    forall s : Num.Set_.t,
      if_returns
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .these_unboxed s)
        (fun ty =>
           type_reads R ty
             (FlambdaTypeGrammar.these_tagged_immediates
                (map (value_of R) (contents_of R s))))
}.

(* ======================================================================== *)
(* 5. The provers                                                           *)
(* ======================================================================== *)

(* [holds] constrains the answer of the prover of the tagged immediates,
   asked of a typing environment of which [tenv] is a reading and of a
   type with the reading [ty_m], where [well_formed_input] holds of [tenv]
   and [ty_m]. [possible_tagged_immediate] counts every tagged immediate in
   range as possible where the model's prover answers [Need_meet] or
   nothing. *)
Definition prover_answers (R : readings)
    (holds :
       FlambdaTypingEnv.Typing_env.t -> FlambdaTypeGrammar.flambda_type ->
       T.meet_shortcut Num.Set_.t -> Prop) : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (ty_m : FlambdaTypeGrammar.flambda_type),
    env_reads R te tenv ->
    type_reads R ty ty_m ->
    FlambdaProversSpec.well_formed_input tenv ty_m ->
    if_returns
      (Simplify.decl.Number_adjuncts.For_tagged_immediates
         .unboxed_prover te ty)
      (holds tenv ty_m).

Record provers (R : readings) : Prop := {
  (* Where the prover answers a set of numbers, every integer that is
     possible for the type in the model is the value of a number of the
     set. *)
  (* Tested: on environments that Simplify made and on generated ones, the
     answer is compared with that of the model's prover, a known set by
     its contents (tests/semantics/types/prover_answers.ml 54 to 57 and 151
     to 157; rocq/TRUST-LEDGER.md 3003 to 3006). Read:
     simplify/number_adjuncts.ml 282. *)
  (* CR mshinwell: this field and [prover_invalid] are each false of the
     compiler for a reading that covers its witness in README.md, section
     "Claims that do not hold of the compiler". For this field the reading gives
     the type the model's alias of the tagged 0 while the table of constants
     gives its identifier the tagged 4294967297, and the compiler answers the
     set of that one number, which does not cover the 0 of the model. For
     [prover_invalid] the reading gives the type the alias of the tagged 1 while
     the table gives its identifier the null constant, and the compiler answers
     Invalid although the 1 is possible in the model. *)
  prover_known :
    prover_answers R
      (fun tenv ty_m answer =>
         forall nums : Num.Set_.t,
           answer = T.Known_result nums ->
           forall i : Z,
             possible_tagged_immediate tenv ty_m i ->
             exists c : Num.t,
               In c (contents_of R nums) /\ value_of R c = i);
  (* Where the prover answers Invalid, no integer is possible for the type
     in the model. *)
  (* Tested as for [prover_known]: Invalid is compared with Invalid. *)
  (* CR mshinwell: this field is false of the compiler for a reading that covers
     its witness, which the CR at [prover_known] describes. *)
  prover_invalid :
    prover_answers R
      (fun tenv ty_m answer =>
         answer = T.Invalid ->
         forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.
