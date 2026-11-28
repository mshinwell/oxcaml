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


(* THE LOAD AND THE STORE OF A FIELD OF A BLOCK: how the two primitives
   of the compiler read as the model's, what a result of Simplify whose
   term is one of them gives the [Let], and one group of claims about
   the compiler ([block_access]) that the theorems of
   SimplifyMutableBlockLoadSpec.v and SimplifyBlockSetSpec.v take
   beside the groups of the interface. No statement is here.

   1. THE READINGS ([block_readings]): a tag, a number of the target
      and the mark of a store, as the model's. They are what Rocq
      cannot define: the three types are declared names without a
      text. NO CLAIM OF THIS FILE NAMES THEM. A theorem takes them as
      it takes the readings of SimplifyReadingsSpec.v; if they are not
      what the compiler's values are, the theorem is about another
      term of the model than the one that is meant, and no claim
      becomes false.
   2. DEFINED from them, by the constructors that Rocq has: the
      reading of an access kind, of a load and of a store, as the
      model's term. ONLY AN ACCESS KIND OF VALUES READS: the model has
      no block of floats and no mixed block. A store marked as an
      initialization reads only if the reading of marks gives it one.
      THESE DEFINITIONS ARE AFTER THE CONVERSION OF THE TESTS OF THE
      TERMS (tests/tools/flsemantics.ml, [convert_or_unknown] and the
      cases of a load and of a store), which was read before they
      were written: a constructor of the compiler goes to the model's
      constructor of the same name, what is known goes to [Some] and
      what is unknown to [None], as there. Where that conversion
      calls the compiler's own conversion of a tag and of a number,
      these take the readings that are given.
   3. THE TERM OF A RESULT. [result_binds] (SimplifyResultBindsSpec.v)
      reads the term of an Ok result (a result with a term) by
      [result_term_reads], which has four ways to read a primitive and
      none for a load or for a store: of a result whose term is one of
      the two, [result_binds] is false. [result_binds_as] is
      [result_binds] WITH THE READING OF THAT TERM GIVEN, and nothing
      else changed; [block_result_term_reads] is the reading of a load
      or a store. [result_binds] is [result_binds_as] at
      [result_term_reads] (SimplifyMutableBlockLoadSpec.v states it).
   4. THE RESULT AS THE TEXT HAS IT ([result_text]): a result of the
      declaration, as the record of the Rocq text of Simplify
      (Simplify_primitive_result.v), field for field.
   5. [block_access]: seven claims about declared functions of the
      compiler. A CLAIM IS ASSUMED, NOT PROVED, as in
      SimplifyContractsSpec.v. Each has one line of what it says and a
      comment that begins ASSUMED, with the lines that were read. A
      file that it names is under middle_end/flambda2/ of the tree of
      this commit. TWO OF THE SEVEN ARE CLAIMS OF TEXT, in the form of
      the group [texts] (SimplifyExprContractsSpec.v): a declared
      function RUNS AS ITS TEXT through the reading [result_text]
      ([runs_as_text]). EACH REFERS TO THE FUNCTION OF THE ROCQ TEXT OF
      SIMPLIFY BY ITS NAME; no line of that text, or of the compiler,
      is written here. What the function does is then PROVED from the
      text.

   WHY THE TWO TEXTS. The claims of the interface about
   [SPR.create_unknown] ([make_unknown],
   SimplifyUnaryContractsSpec.v) read the type of the variable back
   from the accumulator. The theorems for a [Let] do not: they take
   the theorem of the binding ([add_variable_starts],
   SimplifyBindingSpec.v), which is about [DA.add_variable]. The text
   of [SPR.create_unknown] and of [SPR.create_unit] makes the type,
   calls [DA.add_variable], and then makes the result as the text of
   [create] of that file does, which calls the declared
   [Simplified_named.create]: hence the seventh claim. The claims of
   the interface about the declared [SPR.create] ([make_result],
   [flag_of_create]) are not used: the text has the flag.

   WHAT WAS TESTED, on 27 November 2026, outside this tree: six of
   the seven fields; [type_unknown] by a test of the tree. The line
   of evidence of each says on which inputs. Types, simples and kinds
   of the compiler were read as the model's by
   tests/semantics/types/type_converter.ml. FOR THE TWO TEXTS, TWO
   THINGS WERE COMPARED with the compiler's function: the calls of
   its ORIGINAL made in turn, the last being the compiler's own
   [create]; and, by a later test, THE OCAML THAT THE BUILD EXTRACTS
   FROM THE ROCQ TEXT. LIMITS of that evidence: one OCaml state, the
   inputs tried, which the tests built by hand; not every fuel and
   every state. A test is no proof.

   THE LIMITS of every theorem over the contracts are in the head of
   SimplifyContractsSpec.v. This file follows no file of the
   compiler's implementation: the lines that it names as read are
   named, and none is taken. Its definitions of section 2 are after a
   conversion of the tests, as 2 above says. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_primitive_result.
From SimplifyPort.decl Require Bound_var Downwards_acc Downwards_env
  Flambda Flambda2_types Flambda_kind Flambda_primitive Mutability
  Or_invalid Or_unknown Simple Simplified_named Simplify_primitive_result
  Tag Target_ocaml_int.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifyResultBindsSpec
  FlambdaModelBlockLoadRunsSpec FlambdaModelBlockSetRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given                                                         *)
(* ======================================================================== *)

Record block_readings : Type := {
  (* A tag of a block that is scanned, as an integer. MEANT: the tag
     itself (the conversion of the tests of the terms reads it by
     [Tag.Scannable.to_int]: tests/tools/flsemantics.ml 740). *)
  tag_of : SimplifyPort.decl.Tag.Scannable.t -> Z;
  (* A number of the target, as an integer: the size of a block, the
     number of a field. MEANT: the number itself (the same file, 741
     and 750). *)
  int_of : SimplifyPort.decl.Target_ocaml_int.t -> Z;
  (* The mark of a store, as the model's, if it reads. MEANT: an
     assignment is the model's [Assignment], whatever its mode, and an
     initialization does not read (the same file, 2490 to 2509: the
     conversion takes a store marked as an assignment only). *)
  init_of :
    P.Init_or_assign.t -> option FlambdaPrimitiveModel.init_or_assign
}.

(* ======================================================================== *)
(* 2. What is defined: the two primitives                                   *)
(* ======================================================================== *)

(* What is known is the integer that it reads as. *)
Definition known_of {A : Type} (read : A -> Z)
    (known : SimplifyPort.decl.Or_unknown.t A) : option Z :=
  match known with
  | SimplifyPort.decl.Or_unknown.Known a => Some (read a)
  | SimplifyPort.decl.Or_unknown.Unknown => None
  end.

Definition field_kind_of_compiler (k : P.Block_access_field_kind.t)
    : FlambdaPrimitiveModel.block_access_field_kind :=
  match k with
  | P.Block_access_field_kind.Any_value => FlambdaPrimitiveModel.Any_value
  | P.Block_access_field_kind.Immediate => FlambdaPrimitiveModel.Immediate
  end.

Definition mutability_of_compiler (m : SimplifyPort.decl.Mutability.t)
    : FlambdaPrimitiveModel.mutability :=
  match m with
  | SimplifyPort.decl.Mutability.Mutable => FlambdaPrimitiveModel.Mutable
  | SimplifyPort.decl.Mutability.Immutable =>
    FlambdaPrimitiveModel.Immutable
  | SimplifyPort.decl.Mutability.Immutable_unique =>
    FlambdaPrimitiveModel.Immutable_unique
  end.

(* An access kind of the compiler, as the model's: of a block of
   values only. *)
Definition access_kind_of_compiler (B : block_readings)
    (kind : P.Block_access_kind.t)
    : option FlambdaPrimitiveModel.block_access_kind :=
  match kind with
  | P.Block_access_kind.Values tag size field_kind =>
    Some
      (FlambdaPrimitiveModel.Block_access_values (known_of (tag_of B) tag)
         (known_of (int_of B) size) (field_kind_of_compiler field_kind))
  | P.Block_access_kind.Naked_floats _
  | P.Block_access_kind.Mixed _ _ _ _ =>
    None
  end.

(* A load of the compiler on a simple reads as the model's load
   ([block_load], FlambdaModelBlockLoadRunsSpec.v) on what the simple
   reads as. *)
Definition block_load_reads (R : readings) (B : block_readings)
    (prim : P.t) (d : named) : Prop :=
  match prim with
  | P.Unary (P.Block_load kind mut field) arg =>
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (arg_m : simple),
      access_kind_of_compiler B kind = Some kind_m
      /\ simple_reads R arg arg_m
      /\ d
         = block_load kind_m (mutability_of_compiler mut) (int_of B field)
             arg_m
  | _ => False
  end.

(* A store of the compiler on two simples reads as the model's store
   ([block_set], FlambdaModelBlockSetRunsSpec.v) on what they read
   as. *)
Definition block_set_reads (R : readings) (B : block_readings)
    (prim : P.t) (d : named) : Prop :=
  match prim with
  | P.Binary (P.Block_set kind init field) block new =>
    exists (kind_m : FlambdaPrimitiveModel.block_access_kind)
      (init_m : FlambdaPrimitiveModel.init_or_assign)
      (block_m new_m : simple),
      access_kind_of_compiler B kind = Some kind_m
      /\ init_of B init = Some init_m
      /\ simple_reads R block block_m
      /\ simple_reads R new new_m
      /\ d = block_set kind_m init_m (int_of B field) block_m new_m
  | _ => False
  end.

(* ======================================================================== *)
(* 3. What is defined: the term of a result, and what a result gives        *)
(* ======================================================================== *)

(* The term of a result reads as the model's term [d']: a load or a
   store that reads. *)
Definition block_result_term_reads (R : readings) (B : block_readings)
    (term : SimplifyPort.decl.Simplified_named.simplified_named)
    (d' : named) : Prop :=
  match term with
  | SimplifyPort.decl.Simplified_named.Prim prim _ =>
    block_load_reads R B prim d' \/ block_set_reads R B prim d'
  | SimplifyPort.decl.Simplified_named.Simple _
  | SimplifyPort.decl.Simplified_named.Set_of_closures _ _
  | SimplifyPort.decl.Simplified_named.Rec_info _ =>
    False
  end.

(* [result_binds] (SimplifyResultBindsSpec.v), WITH THE READING OF THE
   TERM OF AN OK RESULT GIVEN ([reads]). Nothing else is changed: a
   result that is rewritten is rejected; an Invalid result asks that
   [d] has no value; an Ok result has a term that [reads] as some
   [d'], [d] runs as [d'], and its accumulator reads as some
   environment that follows the [Let]. *)
Definition result_binds_as
    (reads :
       SimplifyPort.decl.Simplified_named.simplified_named -> named -> Prop)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        reads (SimplifyPort.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ accumulator_reads R (SPR.dacc simplified) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* ======================================================================== *)
(* 4. What is defined: a result, as the text has it                         *)
(* ======================================================================== *)

(* A result of the declaration, as the record of the Rocq text of
   Simplify (Simplify_primitive_result.v): field for field. (As
   [simples_result_text] of SimplifyExprContractsSpec.v.) *)
Definition result_text (r : SPR.t)
    : SimplifyPort.Simplify_primitive_result.t :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    SimplifyPort.decl.Simplified_named.Simplified
      {| SimplifyPort.Simplify_primitive_result.simplified_named :=
           SPR.simplified_named simplified;
         SimplifyPort.Simplify_primitive_result.try_reify :=
           SPR.try_reify simplified;
         SimplifyPort.Simplify_primitive_result.dacc := SPR.dacc simplified
      |}
  | SimplifyPort.decl.Simplified_named.Rewritten f =>
    SimplifyPort.decl.Simplified_named.Rewritten f
  end.

(* ======================================================================== *)
(* 5. The claims                                                            *)
(* ======================================================================== *)

Record block_access (R : readings) : Prop := {
  (* [Simple.is_const] answers yes only of a simple that reads as a
     constant. Of the answer no the field says nothing. *)
  (* ASSUMED. Read: term_basics/simple.ml 65 to 66 (yes for a
     constant, no for a name). The reading of a constant:
     tests/semantics/types/type_converter.ml 451, which Rocq does not
     have. Tested: [Simple.is_const] on 73 simples: it answers yes of
     68 constants (four numbers at each kind of number, null, a poison
     of each kind), each of which reads as a constant, and no of two
     variables, a symbol, and a variable and a symbol with a coercion;
     the control (reads as a variable) fails on 68 of 68. *)
  constant_is_constant :
    forall (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (Simple.is_const s)
        (fun b => b = true -> exists c : const, s_m = Const c);
  (* [P.result_kind'] of a load with an access kind of values returns
     the kind of the values. *)
  (* ASSUMED. Read: terms/flambda_primitive.ml 2967 to 2968, 2961, 1522
     to 1525 and 585 to 587 (the element kind for a load of [Values]
     is [K.value]); kinds/flambda_kind.ml 66 ([K.value] is [Value]).
     Tested: 216 loads with an access kind of values (three tags,
     three sizes, the two kinds of field, the three marks, two fields,
     a variable and a constant): each answers the kind of the values;
     the control (an access kind of floats) answers another kind on 3
     of 3. *)
  result_kind_of_load :
    forall (tag : SimplifyPort.decl.Or_unknown.t
                    SimplifyPort.decl.Tag.Scannable.t)
      (size : SimplifyPort.decl.Or_unknown.t
                SimplifyPort.decl.Target_ocaml_int.t)
      (field_kind : P.Block_access_field_kind.t)
      (mut : SimplifyPort.decl.Mutability.t)
      (field : SimplifyPort.decl.Target_ocaml_int.t) (arg : Simple.t),
      if_returns
        (P.result_kind'
           (P.Unary
              (P.Block_load (P.Block_access_kind.Values tag size field_kind)
                 mut field)
              arg))
        (fun k => k = K.Value);
  (* [T.unknown] of a kind returns a type that reads as the model's
     unknown type of the kind ([kind_of_compiler]). *)
  (* ASSUMED. Read: types/flambda2_types.ml 141 (the creators of
     [More_type_creators] are included);
     types/grammar/more_type_creators.ml 21 to 37. Tested: the creator
     is run in the model and in the compiler and the two types are
     compared (tests/semantics/types/types_difftest.ml 460 and 615;
     types_difftest.expected 127). *)
  type_unknown :
    forall k : K.t,
      if_returns (T.unknown k)
        (fun ty =>
           type_reads R ty (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* The number 0 at any width, and [T.this_tagged_immediate] of it: a
     type that reads as the model's [this_tagged_immediate 0]. *)
  (* ASSUMED. Read: numbers/target_ocaml_int.ml 295 to 299;
     types/grammar/type_grammar.ml 4680 to 4681. Tested: the creator,
     as the field before (the same file, 466 and 624; the expected
     file, 133). And the two calls in turn, at each of the three
     machine widths, EACH IN A PROCESS OF ITS OWN: the type reads so;
     the control (the number 1) reads so at none. In one process that
     has made a constant of the 64-bit width, the calls at a 32-bit
     width do not return (a fatal error where numbers of two widths
     are compared): the field claims nothing there. *)
  type_this_tagged_zero :
    forall machine_width : Target_system.Machine_width.t,
      if_returns (SimplifyPort.decl.Target_ocaml_int.zero machine_width)
        (fun i =>
           if_returns (T.this_tagged_immediate i)
             (fun ty =>
                type_reads R ty (FlambdaTypeGrammar.this_tagged_immediate 0)));
  (* [Simplified_named.create] of a term that is a simple or a
     primitive, IF IT RETURNS, returns a record whose term is that
     simple, or that primitive with its debugging information
     ([is_the_term], SimplifyContractsSpec.v). Not that it returns. *)
  (* ASSUMED. Read: simplify/simplified_named.ml 38 to 61 (the term
     by the constructor of the one given; a fatal error on a set of
     closures and on static constants). The claim [make_result] of
     SimplifyContractsSpec.v says the same of [SPR.create], which
     calls this function, and names the same lines.
     Tested, by a test outside this tree, on inputs built by hand:
     on 11 terms (5 a simple, 6 a primitive), at each of three
     machine widths, the function returns, and the term of the
     record is the term given (the same simple; the same primitive
     and the same debugging information); the control (the term of
     the next input) fails on 11 of 11. *)
  named_of_term :
    forall (machine_width : Target_system.Machine_width.t) (term : Named.t),
      if_returns (SimplifyPort.decl.Simplified_named.create machine_width term)
        (fun sn =>
           is_the_term term (SimplifyPort.decl.Simplified_named.named sn));
  (* [SPR.create_unknown] runs as its text. *)
  (* ASSUMED. Text: Simplify_primitive_result.v 91 to 95, with 46 to
     57 ([create]); the original: simplify/simplify_primitive_result.ml
     51 to 54, with 27 to 33.
     MAY FAIL IF the reading of the declared type as the text's record
     is not the compiler's value field for field, or if the text no
     longer follows the original (the Git blob in its head).
     Tested: the compiler's function and the three calls of its
     original made in turn (the unknown type, [DA.add_variable], the
     compiler's [create] with the flag false) on 3300 inputs (4
     accumulators, 15 kinds, 5 variables for each kind, 11 terms): the
     two agree on each (on 1276 of them neither returns: the same
     fatal error); the control (the flag true) differs on 2024 of the
     2024 on which the function returns.
     Tested again, by a later test outside this tree, WITH THE OCAML
     EXTRACTED FROM THE TEXT, on 3300 inputs built by hand (4
     accumulators, 15 kinds, 5 variables for each kind, 11 terms):
     the compiler's function and the extracted one agree on each
     (what is returned, compared as data, or the string of the
     exception caught on both sides; the state after is not
     compared; on 1276 of them neither returns: an exception is
     caught on both sides); two controls (the extracted function
     against the original with the flag true; the extracted
     function on the next term) differ on 2024 of 2024 and on 1840
     of 1840. That test ran at one machine width, of 64 bits. *)
  text_create_unknown :
    forall (dacc : DA.t) (x : Bound_var.t) (kind : K.t) (term : Named.t),
      runs_as_text (SPR.create_unknown dacc x kind term) result_text
        (SimplifyPort.Simplify_primitive_result.create_unknown dacc x kind
           term);
  (* [SPR.create_unit] runs as its text. *)
  (* ASSUMED. Text: Simplify_primitive_result.v 77 to 88, with 46 to
     57 ([create]); the original: simplify/simplify_primitive_result.ml
     41 to 49, with 27 to 33. MAY FAIL IF: as the field before.
     Tested: the compiler's function and the calls of its original
     made in turn on 176 inputs (4 accumulators, 4 variables, 11
     terms): the two agree on each (on 44 of them neither returns);
     the control (the number 1 in the place of 0) differs on 99 of the
     132 on which the function returns. THE 33 ON WHICH THE CONTROL
     DOES NOT DIFFER are those of the one accumulator that has a
     variable of the bottom type: there the test cannot tell the
     function from a wrong one.
     Tested again, by a later test outside this tree, WITH THE OCAML
     EXTRACTED FROM THE TEXT, on 176 inputs built by hand (4
     accumulators, 4 variables, 11 terms): the compiler's function
     and the extracted one agree on each (what is returned,
     compared as data, or the string of the exception caught on
     both sides; the state after is not compared; on 44 of them
     neither returns: an exception is caught on both sides); the
     first control (the extracted function against the original
     with the type of the number 1) differs on 99 of 132, and on
     none in that same accumulator; the second (the extracted
     function on the next term) differs on 120 of 120. That test
     ran at one machine width, of 64 bits. *)
  text_create_unit :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      runs_as_text (SPR.create_unit dacc x term) result_text
        (SimplifyPort.Simplify_primitive_result.create_unit dacc x term)
}.
