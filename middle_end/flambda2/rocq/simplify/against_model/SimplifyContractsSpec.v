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


(* THE CONTRACTS: every claim about the compiler that a theorem of this
   folder about a function of Simplify takes, under the readings of
   SimplifyReadingsSpec.v. Fixed once, IN FIVE GROUPS; a theorem takes
   the groups that its proof uses, and its statement shows them.

   A CONTRACT IS ASSUMED, NOT PROVED. Each speaks of a name that Rocq
   has as a declared name without a text: a function of the compiler
   that Simplify calls, or a constant of it. Each field has one line of
   what it says and one line of evidence: READ (the lines of the OCaml
   original that were read) or TESTED (what a test compared, and on
   what) or NONE. Evidence is not a proof. NO FIELD SAYS THAT A RESULT
   OF SIMPLIFY IS RIGHT, and none says that a function of Simplify does
   what the model's function does.

   THE LINES. A file without a folder before it is under
   middle_end/flambda2/ of the tree of this commit; stdlib/, optcomp/
   and rocq/ are at its root.

   NO MODEL. A group speaks of the declared names themselves, so Rocq
   can state no model of it. For the form of four claims of the numbers
   over any function, FlambdaPortIntArithTableProofs.v has one
   ([contracts_have_a_model]).

   BESIDE THEM, in the statement of each theorem and in no group: the
   model's premises on its own inputs. [argument_type], for each
   argument: it may occur in terms, and its type is the one that the
   environment answers for it at the normal name mode.
   [well_formed_input],
   for each type: the types of the environment and the type are well
   formed (types/provers/FlambdaProversSpec.v; decision D32 of the
   model: its well-formedness may be stricter than what the compiler
   checks). The theorem of the function that calls must give them.
   AND, for arithmetic, [width_is_64] of SimplifyReadingsSpec.v: the
   machine width of this run is the 64-bit one.
   AND, for arithmetic, [answer_fits] of the same file, for the type
   of each argument: the numbers that the prover answers on this run
   fit.
   AND the two premises of the claim of [DA.add_variable] ([makers],
   [make_variable]): the environment that the accumulator reads as is
   not bottom, and the accumulator has no type yet for the variable of
   the result. A TYPE THAT IS NO ALIAS BUT SHOWS ONE CONSTANT is not
   left out: the claim has two fields, one for a type that shows none
   ([make_variable]) and one for a type that shows one
   ([make_variable_of_one_constant]: the compiler then records an alias
   to the constant).

   THE WIDTH IN THE CLAIMS OF THE NUMBERS. The claims of the arithmetic
   have no premise on the machine width, as the ones in the tree had. [fits]
   is a reading that is given. IT IS MEANT TO BE: the number has the
   64-bit width. The claims of the constants, of the equality and of
   the arithmetic are ASSUMED of the numbers that fit. NOTHING PROVES
   that a number of a run fits, nor that [fits] is that test. The limit
   that the reader sees is in two premises of the statement:
   [width_is_64], which is about the width that the environment
   answers, where it answers; and [answer_fits], which says that the
   numbers that the prover answers on the run fit; together with this
   reading that is meant.

   LIMITS OF EVERY THEOREM OVER THEM: a run that is out of fuel or
   stops is not spoken of; the readings are given, not defined; that
   the OCaml which is extracted does what the Rocq text of Simplify
   says is not proved.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. *)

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

(* Of a function that may answer no number, on two numbers that fit and
   read in the range of the tagged immediates: where it returns no
   number, the model's operation has no result. *)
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
  (* [Num.zero] at the 64-bit width: a number that fits and reads as 0;
     the state is kept. So for 1 and for -1. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 201 to 205;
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
  (* [Num.equal] on two numbers that fit: whether they read as one
     integer; the state is kept and nothing is raised. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 277 to 288. *)
  num_equal : equal_is_equality (value_of R) (fits R);
  (* [Num.compare] returns 0 only on two numbers that read as one
     integer. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 277 to 286. *)
  num_compare :
    forall a b : Num.t,
      if_returns (Num.compare a b)
        (fun c => c = 0 -> value_of R a = value_of R b);
  (* Each of six functions, on two numbers that fit and read in range:
     the number returned reads as the result of the model's operation. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 452 to 484 and 531 to
     562; numbers/one_bit_fewer.ml 137 to 139 and 210 to 231. *)
  num_add : result_is_sound (value_of R) (fits R) Num.add P.Add;
  num_sub : result_is_sound (value_of R) (fits R) Num.sub P.Sub;
  num_mul : result_is_sound (value_of R) (fits R) Num.mul P.Mul;
  num_and : result_is_sound (value_of R) (fits R) Num.and_ P.And;
  num_or : result_is_sound (value_of R) (fits R) Num.or_ P.Or;
  num_xor : result_is_sound (value_of R) (fits R) Num.xor P.Xor;
  (* Each of the four divisions, on two such numbers: a number that is
     returned reads as the result of the model's operation, if the
     model has one. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 216 to 229;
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
  (* Each of the four, on two such numbers: where no number is
     returned, the model's operation has no result. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 216 to 221 (none where
     the second number is zero); the model: its decision D14. *)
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

(* The fold of a list in the monad: the function on each element in
   turn, from the first, each call on the result of the call before. *)
Fixpoint fold_of_list {E A : Type} (f : E -> A -> M A) (l : list E) (a : A)
    {struct l} : M A :=
  match l with
  | [] => ret a
  | e :: l => bind (f e a) (fun a' => fold_of_list f l a')
  end.

Record sets (R : readings) : Prop := {
  (* THE FOLD OF A SET RUNS AS THE FOLD OF ITS CONTENTS: with every
     function, start, fuel and state, the same end, value and state. *)
  (* ASSUMED. Read: stdlib/set.ml 385 to 388, in [Make] (77);
     algorithms/container_types.ml 268 to 270 and 316 to 319. *)
  set_fold :
    forall (A : Type) (f : Num.t -> A -> M A) (s : Num.Set_.t) (init : A)
      (n : nat) (st : ocaml_state),
      run (Num.Set_.fold f s init) n st
      = run (fold_of_list f (contents_of R s) init) n st;
  (* The same for the fold of a set of pairs. *)
  (* ASSUMED. Read: the same lines; numbers/target_ocaml_int.ml 621 to
     626. *)
  pair_set_fold :
    forall (A : Type) (f : Num.t * Num.t -> A -> M A) (s : Num.Pair.Set_.t)
      (init : A) (n : nat) (st : ocaml_state),
      run (Num.Pair.Set_.fold f s init) n st
      = run (fold_of_list f (pair_contents_of R s) init) n st;
  (* [Num.cross_product]: the set returned has every pair of a number of
     the first set and a number of the second. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 628 to 632. *)
  set_cross_product :
    forall s1 s2 : Num.Set_.t,
      if_returns (Num.cross_product s1 s2)
        (fun pairs =>
           forall c1 c2 : Num.t,
             In c1 (contents_of R s1) ->
             In c2 (contents_of R s2) ->
             In (c1, c2) (pair_contents_of R pairs));
  (* [Num.Set_.of_list]: for each number of the list, the set returned
     has a number that reads as the same integer. *)
  (* ASSUMED. Read: algorithms/container_types.ml 278 to 282. *)
  set_of_list :
    forall l : list Num.t,
      if_returns (Num.Set_.of_list l)
        (fun s =>
           forall c : Num.t,
             In c l ->
             exists c' : Num.t,
               In c' (contents_of R s) /\ value_of R c' = value_of R c);
  (* [Num.Set_.get_singleton]: a number is returned of a set whose
     contents are that one number, and none of any other set. *)
  (* ASSUMED. Read: algorithms/container_types.ml 299 to 312. *)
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
  (* ASSUMED. Read: stdlib/list.ml 25 to 29 (the text is in
     contracts/List.v of the Rocq text of Simplify). *)
  list_length : Simplify.contracts.List.length_is_its_text;
  (* [List.filter_map] runs as the text of the library's function. *)
  (* ASSUMED. Read: stdlib/list.ml 283 to 288 (the same file). *)
  list_filter_map : Simplify.contracts.List.filter_map_is_its_text
}.

(* ======================================================================== *)
(* 4. The makers, and the type of the variable of a result                  *)
(* ======================================================================== *)

(* A simple reads as the model's constant of the tagged immediate that a
   number reads as. *)
Definition number_simple (R : readings) (i : Num.t) (s : Simple.t) : Prop :=
  simple_reads R s
    (FlambdaModel.Const (FlambdaModel.Tagged_immediate (value_of R i))).

(* A simplified term is the term that it was made of: the same simple,
   or the same primitive with the same debugging information. Nothing is
   said of a term of another form. *)
Definition is_the_term (term : Named.t)
    (sn : Simplify.decl.Simplified_named.simplified_named) : Prop :=
  match term with
  | Simplify.decl.Flambda.Simple s =>
    sn = Simplify.decl.Simplified_named.Simple s
  | Simplify.decl.Flambda.Prim prim dbg =>
    sn = Simplify.decl.Simplified_named.Prim prim dbg
  | Simplify.decl.Flambda.Set_of_closures _ _
  | Simplify.decl.Flambda.Static_consts _
  | Simplify.decl.Flambda.Rec_info _ =>
    True
  end.

Record makers (R : readings) : Prop := {
  (* [Named.create_simple] returns the term of the simple. *)
  (* ASSUMED. Read: terms/flambda.ml 1398. *)
  make_simple : create_simple_is_simple;
  (* [Named.create_prim] returns the term of the primitive, with the
     debugging information. *)
  (* ASSUMED. Read: terms/flambda.ml 1402. *)
  make_prim :
    forall (prim : P.t) (dbg : Debuginfo.t),
      if_returns (Named.create_prim prim dbg)
        (fun term => term = Simplify.decl.Flambda.Prim prim dbg);
  (* [P.compare] returns 0 only on two primitives of which the second
     reads as every term that the first reads as. *)
  (* ASSUMED. Read: terms/flambda_primitive.ml 2698 to 2760 (the
     constructors, then the primitives, then the simples). *)
  prim_compare :
    forall p1 p2 : P.t,
      if_returns (P.compare p1 p2)
        (fun c =>
           c = 0 ->
           forall d : FlambdaModel.named,
             primitive_reads R p1 d -> primitive_reads R p2 d);
  (* The term of a number is the term of a simple that reads as the
     model's constant of the integer that the number reads as. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 288 to 289. The reading
     of the constant: tests/semantics/types/type_converter.ml 172 to
     173, 388 and 451, which Rocq does not have. *)
  make_term_of_number : term_of_a_number (number_simple R);
  (* The simple of the constant of a number reads so too. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 256; the reading of the
     constant, as above. *)
  (* CR mshinwell: this field and [make_zero] cannot hold together with
     [make_naked_constant] of [result_makers], nor with
     [make_bool_constant] of [physical_equality], under any reading: in
     alternative calls from the same empty table of constants, the
     compiler gives the tagged 0 and the naked 0 the same identifier
     (README.md, section "Claims that do not hold of the compiler"). *)
  make_constant_of_number : constant_of_a_number (number_simple R);
  (* The simple of the integer 0 at the kind of the tagged immediates
     reads as the model's constant 0. *)
  (* ASSUMED. Read: term_basics/simple.ml 52 to 53;
     identifiers/reg_width_const.ml 182 to 184. The reading: as above. *)
  make_zero :
    forall machine_width : Target_system.Machine_width.t,
      if_returns (K.Standard_int.to_kind K.Standard_int.Tagged_immediate)
        (fun kind =>
           if_returns (Simple.const_int_of_kind machine_width kind 0)
             (fun s =>
                simple_reads R s
                  (FlambdaModel.Const (FlambdaModel.Tagged_immediate 0))));
  (* [SPR.create] returns a result that is not Invalid, whose term is
     the term given (a simple or a primitive) and whose accumulator is
     the accumulator given. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 27 to 33;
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
  (* [SPR.create_invalid] returns a result whose field is Invalid. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 38 to 39. *)
  make_invalid : create_invalid_is_invalid;
  (* [DA.add_variable] with a type that reads as a type of the model
     that is no alias, on an accumulator that reads as an environment
     of the model that is not bottom and that has no type for the
     variable: the accumulator returned has, for the variable, a type
     that reads as that type of the model.
     NOT WHERE THE ENVIRONMENT IS BOTTOM. A typing environment of the
     compiler that is bottom answers the bottom type for every name
     (types/env/typing_env.ml 472), so the claim would be false there
     of a type that is not bottom. IT IS MEANT that the reading of an
     environment keeps the flag: an environment of the compiler that is
     bottom reads only as one of the model that is bottom. Nothing
     proves it.
     NOT FOR A VARIABLE THAT THE ACCUMULATOR HAS ALREADY. The compiler
     defines the variable and then adds the type by a meet
     (simplify/env/downwards_env.ml 422 to 426); it stops on a variable
     that is bound only where it checks its invariants
     (types/env/typing_env.ml 656 to 659).
     NOT FOR A TYPE THAT SHOWS ONE CONSTANT. Where the type is no alias
     but the compiler's [must_be_singleton] answers a constant for it
     (the tagged immediates of one number; a set of one naked number),
     the compiler records an alias to that constant in the place of the
     type (types/env/meet_env.ml 78 to 100; types/grammar/
     type_grammar.ml 5110 on), so the claim would be false there. The
     premise is on the model's [must_be_singleton], which follows the
     compiler's. THE FIELD AFTER THIS ONE says what the accumulator has
     in that case. *)
  (* ASSUMED. Read: simplify/env/downwards_acc.ml 163;
     simplify/env/downwards_env.ml 422 to 429; types/env/meet_env.ml
     78 to 100 and 279 to 305 (a type that is no alias is met with the
     type that the variable has); types/env/typing_env.ml 472 and 656
     to 659; types/grammar/type_grammar.ml 5110 on. NOT READ: that
     meet, and what [DA.add_variable] does to a variable that is bound.
     Tested: a test outside this tree ran the compiler's
     [DA.add_variable] on generated types, on a 64-bit target. Without
     the premise on [must_be_singleton] it found the case of the one
     constant. With the premise, 42685 generated cases hold and none
     fails. On the generated types that read, the compiler's and the
     model's [must_be_singleton] agreed. NOT GENERATED: kinds other
     than values, naked immediates and naked floats; closures; arrays;
     extensions; widths other than 64 bits. *)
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
  (* [DA.add_variable] with a type that is no alias but SHOWS ONE
     CONSTANT (the model's [must_be_singleton] answers it), under the
     other premises of the field before: the accumulator returned has,
     for the variable, a type that reads as the model's alias type of
     that constant. *)
  (* ASSUMED. Read: types/env/meet_env.ml 78 to 100 (an alias between
     the variable and the constant is added, in the place of the
     type). Tested: a test outside this tree ran the compiler's
     [DA.add_variable] on 168 fixed cases (28 types: taggings of naked
     immediates and of a poison, sets of one naked immediate, of one
     naked float with four NaNs, of one naked float32, one element of
     each other kind of naked number; three name modes; two
     environments) and on 5811 generated ones, on a 64-bit target, and
     compared the type found with the model's [this_const c]: no
     failure. NOT TESTED: a type of one element that a meet makes; a
     32-bit target; a type with an environment extension. *)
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
  (* The two kinds of the module of the tagged immediates are those of
     the tagged immediates. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 278 and 280. *)
  kind_is_tagged :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Tagged_immediate;
  int_kind_is_tagged :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_kind
    = K.Standard_int.Tagged_immediate;
  (* The compiler's type of any tagged immediate reads as the model's. *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 255 to 260, 470, 629 and
     1158; types_difftest.expected 137). *)
  type_any_tagged :
    type_reads R T.any_tagged_immediate
      FlambdaTypeGrammar.any_tagged_immediate;
  (* The type of the numbers of a set reads as the model's type of the
     tagged immediates of the integers that its contents read as. *)
  (* ASSUMED. Tested: as the field before (the same file, 469 and 627
     to 628; the expected file, 136). ITS LIMIT: the tests compare
     types in a normal form of their own; whether that form keeps the
     order of a list of numbers was not read, and this field has the
     list in the order of [contents_of]. Read:
     simplify/number_adjuncts.ml 286. *)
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

(* The prover of the tagged immediates is asked of a typing environment
   and a type that read as [tenv] and [ty_m], [ty_m] being a
   well-formed input. What its answer must have. NOTHING IS ASKED OF
   THE ANSWER THAT IT DOES NOT KNOW. WHAT IS ASKED IS MORE THAN
   SOUNDNESS OF THE COMPILER'S PROVER: [possible_tagged_immediate] is
   by the answer of the model's prover, and holds of every integer in
   range where that prover does not know. So the two fields ask that
   the model's prover knows at least what the compiler's prover knows,
   where the compiler's answers a set or Invalid. The evidence is that
   the two were compared on the tested environments. *)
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
  (* Where it answers a set of numbers: every integer that is possible
     in the model for the type is read from a number of the set. *)
  (* ASSUMED. Tested: on environments that Simplify made and on
     generated ones, the answer is compared with the model's prover's,
     a known set by its contents (tests/semantics/types/
     prover_answers.ml 54 to 57 and 151 to 157; rocq/TRUST-LEDGER.md
     3003 to 3006). Read: simplify/number_adjuncts.ml 282. *)
  prover_known :
    prover_answers R
      (fun tenv ty_m answer =>
         forall nums : Num.Set_.t,
           answer = T.Known_result nums ->
           forall i : Z,
             possible_tagged_immediate tenv ty_m i ->
             exists c : Num.t,
               In c (contents_of R nums) /\ value_of R c = i);
  (* NO FIELD SAYS THAT THE NUMBERS OF A SET THAT IT ANSWERS FIT. Of
     every environment and type that is not known to be true: a type
     that holds numbers of another width reads too. A theorem has it as
     a premise about its own run ([answer_fits] of
     SimplifyReadingsSpec.v). *)
  (* Where it answers Invalid: no integer is possible in the model for
     the type. *)
  (* ASSUMED. Tested: as the first; Invalid is compared with Invalid. *)
  prover_invalid :
    prover_answers R
      (fun tenv ty_m answer =>
         answer = T.Invalid ->
         forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.
