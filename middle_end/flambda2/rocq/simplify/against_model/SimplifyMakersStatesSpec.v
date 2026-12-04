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

(* CR mshinwell: three fields ([make_constant_of_number_ok],
   [make_zero_ok] and [make_naked_constant_ok]) each ask two calls in
   the order of the compiler's text. It is a predicate of these proofs,
   and not a transcription of that text as a function (PROVENANCE.md has
   the row). This file has the MIT header of an original file: are more
   credits owed? *)


(* THE MAKERS, THE MAKERS OF RESULTS AND THE PROVERS AT SIMPLIFY'S ROCQ
   TEXT, ASKED FROM THE STATES: the three groups of
   SimplifyMakersMachineSpec.v, which are over a machine and over
   codes, said here of the declared calls and the declared types.

   WHAT IS HERE.
   1. The readings of numbers at the Rocq text ([port_number_readings],
      [port_result_readings]) and what a result made of a term is
      ([result_made_of]).
   2. EACH GROUP IN THE FORM OF THE STATES ([makers_claims],
      [result_makers_claims], [provers_claims]): a Record over a record
      of states [St] and readings [Rs] of each state, whose fields are
      written with [if_returns_ok] and [later_ok] of
      SimplifyStatesSpec.v, at the declared calls. THIS IS THE FORM
      THAT A STATEMENT ABOUT THE ROCQ TEXT TAKES.
   3. EACH INSTANCE OF THE GROUP OVER A MACHINE ([port_makers_claims],
      [port_result_makers_claims], [port_provers_claims]): at the
      machine of the text, the codes of the declared types, the
      readings of each state and the declared calls.
   4. THE THREE EQUIVALENCES, as statements: the instance holds
      exactly where the group in the form of the states holds. Their
      proofs are in SimplifyMakersStatesProofs.v. They say that the
      two ways of writing are one claim at the Rocq text; they say
      nothing of whether the claim is true.

   WHAT A FIELD ASKS. A landed field (the groups [makers], [provers]
   of SimplifyContractsSpec.v and [result_makers] of
   SimplifyIntCompContractsSpec.v) is asked at every state, with one
   reading of identifiers. Here a field is asked from the states with
   [ok] that hold the inputs; the inputs are read BY THE READINGS OF
   THE STATE OF THE CALL, and a value that the call returns BY THE
   READINGS OF THE STATE AFTER. The landed groups stay as they are.

   THE NAMES. The form of the states has the names [makers_claims],
   [result_makers_claims] and [provers_claims]. The instances over a
   machine keep the names [port_makers_claims],
   [port_result_makers_claims] and [port_provers_claims]. Each
   instance and its form of the states are tied by an equivalence
   that is proved ([port_makers_claims_iff],
   [port_result_makers_claims_iff] and [port_provers_claims_iff] of
   SimplifyMakersStatesProofs.v).

   THE READING OF AN ACCUMULATOR HAS NO CALL. In [make_variable_ok]
   and [make_variable_of_one_constant_ok] the accumulator given is
   read as THE TYPING ENVIRONMENT OF ITS TEXT
   ([accumulator_typing_env], SimplifyBindingSpec.v), the text read at
   the state of the call by the reading of expressions of that state
   ([Xs]), and that typing environment read as an environment of the
   model ([env_reads]) at that state. The landed predicate
   [accumulator_reads] (SimplifyReadingsSpec.v), which is two declared
   calls asked at every state and fuel, is not taken. Under the two
   claims of text of a value (SimplifyValueTextsStatesSpec.v) the two
   give each other; this file takes neither claim.

   THE ANSWER OF A PROVER IS READ AT THE STATE AFTER
   ([prover_known_ok]): the set of numbers that a prover answers is a
   value that the call returns. The law that the readings of numbers
   follow the states ([numbers_fixed], SimplifyStateLawsSpec.v) is of
   a value held at the earlier state, and a set that the call makes
   is not held at the state of the call; read there, what the prover
   says of it could not be carried to a later state.

   A CALL AFTER ANOTHER. In [make_constant_of_number_ok],
   [make_zero_ok] and [make_naked_constant_ok] the second call is
   asked by [later_ok], anchored at the state after the first: from
   the states with [ok] that come after that state and hold the inputs
   of the second call.
   - WHAT THE NEST DOES NOT SAY: that the state after a call comes
     after the state of the call. Over an arbitrary record of states
     the bare nest does not give it. At the states of record, the
     keeping of the calls of the list gives it; with [stays] reflexive
     and transitive, every state asked along a nested path then comes
     after the state of the first call. A proof that takes a nest uses
     those facts; this file states none of them.
   - THE NEST ASKS OF EVERY FUTURE of the state that it is anchored
     at, not only of that state or of one run. The guard takes away
     only what the relation [stays] of the states takes away.
   - Each is a claim on what is returned, if the call returns.

   THE EVIDENCE. Each field has the comment of evidence of the landed
   field of which it is the new form (ASSUMED; what was read; what was
   tested). THAT EVIDENCE WAS GATHERED FOR A READING THAT IS NOT OF A
   STATE. A field that reads at the state after MAY FAIL IF the
   readings at a state do not read a constant through the table of
   that state. NOTHING HERE IS PROVED OF THE COMPILER.

   WHAT IS NOT HERE: a theorem of a unit; an Example; the laws of the
   states.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts Or_invalid
  Reg_width_const Simple Simplified_named Simplify_primitive_result
  Target_ocaml_int Target_system.
From SimplifyPortAgainstModel Require Export SimplifyIntCompContractsSpec
  SimplifyBindingSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyMachineReadingsSpec SimplifyMakersMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of numbers, and a result made of a term                  *)
(* ======================================================================== *)

(* The readings of the declared numbers of the tagged immediates. *)
Definition port_number_readings (R : readings)
    : gnumber_readings Num.t Num.Set_.t :=
  {| n_value := value_of R;
     n_fits := fits R;
     n_contents := contents_of R |}.

(* The readings of the declared naked immediates. *)
Definition port_result_readings (Q : result_readings)
    : gresult_readings Imm.t Imm.Set_.t :=
  {| q_value := result_value Q;
     q_contents := result_contents Q |}.

(* What a result made of a term is: it is not Invalid, its accumulator
   is the one given and its term is the term given. *)
Definition result_made_of (r : SPR.t) (term : Named.t) (dacc : DA.t)
    : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    SPR.dacc simplified = dacc
    /\ match SPR.simplified_named simplified with
       | SimplifyPort.decl.Or_invalid.Ok sn =>
         is_the_term term (SimplifyPort.decl.Simplified_named.named sn)
       | SimplifyPort.decl.Or_invalid.Invalid => False
       end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* ======================================================================== *)
(* 2. The makers                                                            *)
(* ======================================================================== *)

(* THE MAKERS, IN THE FORM OF THE STATES. [Xs] is the reading of
   expressions of each state: the two fields on the variable of a
   result read the text of the accumulator by it. THE CLAIMS ARE
   ASSUMED, NOT PROVED. *)
Record makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [Named.create_simple] returns the term of the simple. The landed
     [make_simple]. *)
  (* ASSUMED. Read: terms/flambda.ml 1398. *)
  make_simple_ok :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Simple v);
  (* [Named.create_prim] returns the term of the primitive, with the
     debugging information. The landed [make_prim]. *)
  (* ASSUMED. Read: terms/flambda.ml 1402. *)
  make_prim_ok :
    forall (prim : P.t) (dbg : Debuginfo.t),
      if_returns_ok St (prim, dbg) (Named.create_prim prim dbg)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Prim prim dbg);
  (* [P.compare] returns 0 only on two primitives of which the second
     reads as every term that the first reads as, BY THE READINGS OF
     THE STATE OF THE CALL. The landed [prim_compare]. *)
  (* ASSUMED. Read: terms/flambda_primitive.ml 2698 to 2760 (the
     constructors, then the primitives, then the simples). *)
  prim_compare_ok :
    forall p1 p2 : P.t,
      if_returns_ok St (p1, p2) (P.compare p1 p2)
        (fun s c _ =>
           c = 0%Z ->
           forall d : FlambdaModel.named,
             primitive_reads (Rs s) p1 d -> primitive_reads (Rs s) p2 d);
  (* The term of a number is the term of a simple that reads, AT THE
     STATE AFTER, as the model's constant of the integer that the
     number reads as. The landed [make_term_of_number]. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 288 to 289. The reading
     of the constant: tests/semantics/types/type_converter.ml 172 to
     173, 388 and 451, which Rocq does not have. *)
  make_term_of_number_ok :
    forall i : Num.t,
      if_returns_ok St i
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .term_unboxed i)
        (fun _ named s' =>
           exists v : Simple.t,
             named = SimplifyPort.decl.Flambda.Simple v
             /\ simple_reads (Rs s') v
                  (FlambdaModel.Const
                     (FlambdaModel.Tagged_immediate (value_of (Rs s') i))));
  (* The simple of the constant of a number reads so too, at the state
     after the second call. The landed [make_constant_of_number], which
     is of the two calls one after the other. A CALL AFTER ANOTHER: the
     second is asked from the states that come after the state [s1]
     after the first and hold what the first answered. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 256; the reading of the
     constant, as in the field before. *)
  make_constant_of_number_ok :
    forall i : Num.t,
      if_returns_ok St i (Num.to_const i)
        (fun _ c s1 =>
           later_ok St s1 c (SimplifyPort.decl.Simple.const c)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaModel.Const
                     (FlambdaModel.Tagged_immediate (value_of (Rs s2) i)))));
  (* The simple of the integer 0 at the kind of the tagged immediates
     reads, at the state after, as the model's constant 0. The landed
     [make_zero]. A CALL AFTER ANOTHER, as the field before. *)
  (* ASSUMED. Read: term_basics/simple.ml 52 to 53;
     identifiers/reg_width_const.ml 182 to 184. The reading: as in the
     two fields before. *)
  make_zero_ok :
    forall mw : Target_system.Machine_width.t,
      if_returns_ok St mw
        (K.Standard_int.to_kind K.Standard_int.Tagged_immediate)
        (fun _ kind s1 =>
           later_ok St s1 (mw, kind) (Simple.const_int_of_kind mw kind 0%Z)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaModel.Const (FlambdaModel.Tagged_immediate 0))));
  (* [SPR.create] returns a result that is not Invalid, whose term is
     the term given (a simple or a primitive) and whose accumulator is
     the accumulator given. The landed [make_result]. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 27 to 33;
     simplify/simplified_named.ml 38 to 61. *)
  make_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* [SPR.create_invalid] returns a result whose field is Invalid. The
     landed [make_invalid]. *)
  (* ASSUMED. Read: simplify/simplify_primitive_result.ml 38 to 39. *)
  make_invalid_ok :
    forall dacc : DA.t,
      if_returns_ok St dacc (SPR.create_invalid dacc)
        (fun _ r _ => is_invalid_result r);
  (* [DA.add_variable] with a type that reads as a type of the model
     that is no alias, on an accumulator that reads as an environment
     of the model that is not bottom and that has no type for the
     variable: the accumulator returned has, for the variable, a type
     that reads as that type of the model. The premises are read at
     the state of the call, the type that the accumulator answered has
     for the variable at the state after. The landed [make_variable].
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
  make_variable_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' ty_m);
  (* [DA.add_variable] with a type that is no alias but SHOWS ONE
     CONSTANT (the model's [must_be_singleton] answers it), under the
     other premises of the field before: the accumulator returned has,
     for the variable, a type that reads, at the state after, as the
     model's alias type of that constant. The landed
     [make_variable_of_one_constant]. *)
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
  make_variable_of_one_constant_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.const),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' (FlambdaTypeGrammar.this_const c));
  (* The two kinds of the module of the tagged immediates are those of
     the tagged immediates. The landed [kind_is_tagged] and
     [int_kind_is_tagged]: no call. *)
  (* ASSUMED. Read: simplify/number_adjuncts.ml 278 and 280. *)
  kind_is_tagged_ok :
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Tagged_immediate;
  int_kind_is_tagged_ok :
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_kind
    = K.Standard_int.Tagged_immediate;
  (* The compiler's type of any tagged immediate reads as the model's,
     at every state with [ok]. The landed [type_any_tagged]. *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 255 to 260, 470, 629 and
     1158; types_difftest.expected 137). *)
  type_any_tagged_ok :
    forall s : ocaml_state,
      ok St s ->
      type_reads (Rs s) T.any_tagged_immediate
        FlambdaTypeGrammar.any_tagged_immediate;
  (* The type of the numbers of a set reads, at the state after, as
     the model's type of the tagged immediates of the integers that its
     contents read as. The landed [type_these]. *)
  (* ASSUMED. Tested: as the field before (the same file, 469 and 627
     to 628; the expected file, 136). ITS LIMIT: the tests compare
     types in a normal form of their own; whether that form keeps the
     order of a list of numbers was not read, and this field has the
     list in the order of [contents_of]. Read:
     simplify/number_adjuncts.ml 286. *)
  type_these_ok :
    forall set : Num.Set_.t,
      if_returns_ok St set
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .these_unboxed set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_tagged_immediates
                (map (value_of (Rs s')) (contents_of (Rs s') set))))
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the readings of each state, the
   declared structure and the declared calls. *)
Definition port_makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gmakers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Bound_var.t) (dcode_of Named.t) (dcode_of P.t)
    (dcode_of Debuginfo.t) (dcode_of Num.t) (dcode_of Num.Set_.t)
    (dcode_of SimplifyPort.decl.Reg_width_const.t) (dcode_of K.t)
    (dcode_of Target_system.Machine_width.t)
    (fun s => port_readings (Rs s)) (fun s => port_number_readings (Rs s))
    (fun s => primitive_reads (Rs s))
    (fun s dacc => accumulator_typing_env (Xs s) dacc)
    SimplifyPort.decl.Flambda.Simple SimplifyPort.decl.Flambda.Prim
    result_made_of is_invalid_result K.Standard_int.Tagged_immediate
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    K.Standard_int_or_float.Tagged_immediate
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.standard_int_kind
    K.Standard_int.Tagged_immediate T.any_tagged_immediate
    Named.create_simple Named.create_prim P.compare
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.term_unboxed
    Num.to_const SimplifyPort.decl.Simple.const K.Standard_int.to_kind
    Simple.const_int_of_kind SPR.create SPR.create_invalid DA.add_variable
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.these_unboxed.

(* The instance is the group in the form of the states. *)
Definition port_makers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_makers_claims St Rs Xs <-> makers_claims St Rs Xs.

(* ======================================================================== *)
(* 3. The makers of results                                                 *)
(* ======================================================================== *)

(* THE MAKERS OF RESULTS, IN THE FORM OF THE STATES. [Q] is the reading
   of the numbers of a result; it is of no state. THE CLAIMS ARE
   ASSUMED, NOT PROVED. *)
Record result_makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Q : result_readings) : Prop := {
  (* The type of the naked immediates of a set reads, at the state
     after, as the model's type of the naked immediates of the integers
     that its contents read as. OF EVERY SET: of one number the model's
     type is the alias type of that constant, and of no number the
     bottom type, as the compiler's (FlambdaTypeGrammar.v,
     [these_naked_immediates]). The landed [type_these_naked]. *)
  (* ASSUMED. Tested: the creator is run in the model and in the
     compiler and the two types are compared
     (tests/semantics/types/types_difftest.ml 468 and 626;
     types_difftest.expected 135). ITS LIMIT: the tests compare types
     in a normal form of their own; whether that form keeps the order
     of a list of numbers was not read, and this field has the list in
     the order of [result_contents]. Read:
     types/grammar/more_type_creators.ml 64. Tested also: the test
     outside this tree ran the creator on 63 sets and compared the
     reading of its type with the model's type of the list of the
     elements, IN THE ORDER OF THE SET, by equality: none fails, the
     empty set and the sets of one number among them. That test sees
     the order: with the list in the other order it fails on each of
     the 61 sets of two numbers or more. *)
  type_these_naked_ok :
    forall set : Imm.Set_.t,
      if_returns_ok St set (T.these_naked_immediates set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_naked_immediates
                (map (result_value Q) (result_contents Q set))));
  (* The simple of the constant of a naked immediate reads, at the
     state after, as the model's constant of the naked immediate that
     the number reads as. The landed [make_naked_constant]. A CALL
     AFTER ANOTHER: the second is asked from the states that come
     after the state [s1] after the first and hold what the first
     answered. *)
  (* ASSUMED. Read: identifiers/int_ids.ml 376. The reading of the
     constant: tests/semantics/types/type_converter.ml 387, which Rocq
     does not have. Tested: the test outside this tree ran the two
     functions on its 98 numbers: none fails. *)
  make_naked_constant_ok :
    forall i : Imm.t,
      if_returns_ok St i (SimplifyPort.decl.Reg_width_const.naked_immediate i)
        (fun _ c s1 =>
           later_ok St s1 c (SimplifyPort.decl.Simple.const c)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaModel.Const
                     (FlambdaModel.Naked_immediate (result_value Q i)))))
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE. *)
Definition port_result_makers_claims (St : states)
    (Rs : ocaml_state -> readings) (Q : result_readings) : Prop :=
  gresult_makers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Imm.t) (dcode_of Imm.Set_.t)
    (dcode_of SimplifyPort.decl.Reg_width_const.t)
    (fun s => port_readings (Rs s)) (port_result_readings Q)
    T.these_naked_immediates SimplifyPort.decl.Reg_width_const.naked_immediate
    SimplifyPort.decl.Simple.const.

Definition port_result_makers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (Q : result_readings),
    port_result_makers_claims St Rs Q <-> result_makers_claims St Rs Q.

(* ======================================================================== *)
(* 4. The provers                                                           *)
(* ======================================================================== *)

(* THE PROVERS, IN THE FORM OF THE STATES. The environment and the type
   are read BY THE READINGS OF THE STATE OF THE CALL; the answer is
   numbers, READ BY THE READINGS OF THE STATE AFTER. NOTHING IS ASKED
   OF THE ANSWER
   THAT IT DOES NOT KNOW. WHAT IS ASKED IS MORE THAN SOUNDNESS OF THE
   COMPILER'S PROVER: [possible_tagged_immediate] is by the answer of
   the model's prover, and holds of every integer in range where that
   prover does not know. THE CLAIMS ARE ASSUMED, NOT PROVED. *)
Record provers_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* Where it answers a set of numbers: every integer that is possible
     in the model for the type is read from a number of the set. The
     landed [prover_known]. *)
  (* ASSUMED. Tested: on environments that Simplify made and on
     generated ones, the answer is compared with the model's prover's,
     a known set by its contents (tests/semantics/types/
     prover_answers.ml 54 to 57 and 151 to 157; rocq/TRUST-LEDGER.md
     3003 to 3006). Read: simplify/number_adjuncts.ml 282. *)
  prover_known_ok :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty)
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun s answer s' =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           forall nums : Num.Set_.t,
             answer = T.Known_result nums ->
             forall i : Z,
               possible_tagged_immediate tenv ty_m i ->
               exists c : Num.t,
                 In c (contents_of (Rs s') nums) /\ value_of (Rs s') c = i);
  (* NO FIELD SAYS THAT THE NUMBERS OF A SET THAT IT ANSWERS FIT. *)
  (* Where it answers Invalid: no integer is possible in the model for
     the type. The landed [prover_invalid]. *)
  (* ASSUMED. Tested: as the first; Invalid is compared with Invalid. *)
  prover_invalid_ok :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty)
        (SimplifyPort.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           answer = T.Invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE. *)
Definition port_provers_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gprovers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) (fun s => port_number_readings (Rs s))
    (@T.Known_result Num.Set_.t) (@T.Invalid Num.Set_.t)
    SimplifyPort.decl.Number_adjuncts.For_tagged_immediates.unboxed_prover.

Definition port_provers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_provers_claims St Rs <-> provers_claims St Rs.
