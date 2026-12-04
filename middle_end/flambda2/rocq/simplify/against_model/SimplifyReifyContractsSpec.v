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


(* THE CONTRACTS OF REIFICATION: the claims about the compiler that the
   theorem of SimplifyReifyBindsSpec.v takes, beside three shared
   groups. ONE GROUP, [reification], of twelve fields. SEVEN ARE NEW
   (one of them, [alias_type_reads], is a field in the tree said AT EVERY
   KIND). FIVE REPEAT a claim of another unit (four a field of a
   group; one, [simples_equal], a claim that is stated under its own
   name), word for word or, for [simple_of_variable], with the reading
   of a variable changed, so that this unit imports no large group of
   another (each says which).

   TWO FIELDS OF THE GROUP ARE NOT BOTH TRUE OF THE COMPILER, under a
   reading satisfying the coverage and conditions of the two ground
   witness types and chosen environment in the reification entry of
   README.md: [reify_simple_reads] and [reify_simple_only_value]. Each
   is said at every state, and a reading is of a value alone. In
   alternative calls from the same empty table of constants, the
   compiler gives the naked immediate 0 and the tagged immediate 0 the
   same identifier. README.md, the section CLAIMS THAT DO NOT HOLD OF
   THE COMPILER, says in its entry on reification which types, and what
   this does not say.

   A CONTRACT IS ASSUMED, NOT PROVED, as in SimplifyContractsSpec.v:
   each field has one line of what it says and one line of evidence
   that begins ASSUMED. Evidence is no proof. A file without a folder
   before it is under middle_end/flambda2/ of the tree of this commit;
   rocq/ is that of the model. THE LIMITS of every theorem over the
   contracts are in the head of SimplifyContractsSpec.v. NO FIELD SAYS
   THAT A FUNCTION RETURNS.

   WHAT THE NEW FIELDS SAY.
   - [find_reads]: the type that [TE.find] returns for a name that
     the environment read knows reads as the type that the model's
     [Typing_env.find] answers for it, at the kind read.
   - FOUR ABOUT [T.reify], each in the form [reify_answers]: on an
     environment and a type that read (the type well formed), WITH
     ANY TWO FUNCTIONS, and asked as the text of [try_to_reify] asks
     it (the same environment in its two places):
     [reify_simple_reads], an answer [Simple] reads;
     [reify_simple_in_terms], what it reads as may occur in terms
     under the environment and is there of the kind of the type;
     [reify_simple_only_value], every value of the type, in a
     valuation that satisfies the environment strictly, is the value
     of what it reads as ([only_value_of],
     FlambdaModelReifyRunsSpec.v);
     [reify_invalid], where the answer is Invalid the type has no
     value in such a valuation ([no_value_of]).
     THE LAST TWO ARE WHAT THE MODEL PROVES OF ITS OWN TEXT OF
     REIFICATION (rocq/types/provers/FlambdaReifySpec.v,
     [reify_sound_statement], whatever the two functions). So each is
     true of the compiler where the compiler's function answers as the
     model's text does; that is what was compared (below).
     THEY ARE OF STRICT SATISFACTION, which is satisfaction with no
     name exempted. Of a valuation that satisfies the environment only
     in the weaker way that exempts the names that hold poison,
     nothing is said (the head of FlambdaReifySpec.v, discrepancy
     T6-1).
   - [alias_type_reads]: [T.alias_type_of] at a kind, of a simple
     that reads, returns a type that reads as the model's alias type
     of the simple at the kind read. It is the
     [alias_of_tagged] (SimplifyIntArithTaggedBindsSpec.v) AT EVERY
     KIND.
   - [text_de_add_equation_on_variable]: the declared
     [DE.add_equation_on_variable] runs as its text, in the form of
     the group [texts] (SimplifyExprContractsSpec.v). It refers to
     the function of the text by its name.

   WHAT WAS COMPARED FOR THE CLAIMS ABOUT [T.reify] AND [TE.find],
   outside this tree, at calls of [try_to_reify] in Simplify on the
   1021 .fl test units. The following updated run counts are reported
   on 28 November 2026 for the reification measures of checker
   version 21: notes M1 to M5 and their call totals, not
   premise-check rows of the table of reach. The same values are
   reported by the corresponding recorded version 20 run in each
   configuration. With a work limit of 33000 per unit, at default
   flags 6295 calls were seen and 5821 were measured; at -O3, 6597
   were seen and 6123 measured. In each configuration the unmeasured
   calls were in seven units whose checker work reached that bound.
   The measures are not capped at 60 calls per row. The typing
   environment and the type were read into the model by the tests'
   replay and converter.
   - [T.reify] against the model's extracted [Reify.reify], with the
     compiler's two functions carried over to the model's variables:
     where the compiler answers [Simple], the model answers the same
     simple at 2605 calls, and the environment does not convert at
     53; where it answers [Cannot_reify] the model does at 2145 (93
     do not convert); where it answers [Lift] the model does at 868
     (57 do not convert; what is lifted was not compared). No
     difference was reported in the comparisons performed. No Invalid
     answer was reported among these measured calls, so these
     observations provide no Invalid-case witness. The earlier test
     on inputs built by hand was not run again as part of this count
     update. It is said at the field [reify_invalid].
   - The simple answered is known at the normal name mode by the
     environment read: yes at 2605, no at none (53 do not convert).
   - The simple answered is of the kind of the type, as the model's
     [simple_of_kind] reads, in the environment read: yes at 2605 (a
     constant at 1148, a symbol at 406, a variable at 1051), no at
     none (53 do not convert).
   - The model's [find] of the bound variable, at the kind, gives the
     type that [T.reify] was given, converted: the same type at 5618
     calls, another at none (203 do not convert).
   At -O3, no difference was reported in the comparisons performed.
   LIMITS: those test units only (no program in OCaml source, nothing
   of the standard library); one state at each call. Where a required
   conversion fails, that comparison supplies no result. The model's
   two functions were the compiler's answers carried over, not a
   model of them. The lifted contents were not compared. A comparison
   is no proof.

   This file follows no file of the compiler: the lines that it names
   as read are named, and none is taken. Its claim of text names a
   function of the Rocq text of Simplify and writes out no line of
   it. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_var Downwards_acc Downwards_env Flambda
  Flambda2_types Flambda_kind Name Simple Simplified_named Target_system
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec.
From SimplifyAgainstModel Require Export SimplifyBindingSpec
  FlambdaModelReifyRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The form of a claim about [T.reify]                                   *)
(* ======================================================================== *)

(* On a typing environment and a type that read, the type well formed
   (FlambdaProversSpec.well_formed_input), with any two functions:
   what [T.reify] returns has [holds] of the environment and the type
   of the model. The environment is given in the two places in which
   the text of [try_to_reify] gives it. *)
Definition reify_answers (R : readings)
    (holds : Typing_env.t -> flambda_type -> T.reification_result -> Prop)
    : Prop :=
  forall (te : T.Typing_env.t)
    (f g : Simplify.decl.Variable_.t -> M bool) (ty : T.t)
    (tenv : Typing_env.t) (t : flambda_type),
    env_reads R te tenv ->
    type_reads R ty t ->
    well_formed_input tenv t ->
    if_returns (T.reify te f g te ty) (holds tenv t).

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

(* THE READINGS are those of the groups [definitions] and
   [environments] (SimplifyBindingSpec.v,
   SimplifyTypingEnvContractsSpec.v): [name_of], [var_of], [kind_of];
   and the readings of the texts, [X]. *)
Record reification (R : readings) (X : expr_readings)
    (name_of : Simplify.decl.Name.t -> option name)
    (var_of : Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop := {
  (* [TE.find] of a name that the environment read knows, at a kind:
     the type returned reads as the type that the model's
     [Typing_env.find] answers for the name at the kind read. *)
  (* ASSUMED. The model: rocq/types/env/FlambdaTypingEnv.v 582 to 606
     ([find]). NOT READ WHEN THIS WAS WRITTEN: the compiler's function.
     READ SINCE, on 28 November 2026 (types/env/typing_env.ml 408 to
     478): it looks the name up in the environment's own map first;
     for a name that the map lacks it reads the unit of the name, the
     current unit and, through the resolver of the environment, what
     is loaded of that unit. This bounded source inspection does not
     establish the field's universally quantified validity for the
     compiler. Compared: the head of this file (the same type at 5618
     calls, another at none). *)
  find_reads :
    forall (te : T.Typing_env.t) (nm : Simplify.decl.Name.t) (k : K.t)
      (tenv : Typing_env.t) (n : name),
      env_reads R te tenv ->
      name_of nm = Some n ->
      Typing_env.mem None tenv n = true ->
      if_returns (T.Typing_env.find te nm (Some k))
        (fun ty =>
           exists t : flambda_type,
             Typing_env.find tenv n (Some (kind_of k)) = Some t
             /\ type_reads R ty t);
  (* [T.reify]: an answer [Simple] reads. *)
  (* ASSUMED. NONE: that a value of the compiler reads is shown
     nowhere (the head of SimplifyReadingsSpec.v). Compared: the head
     of this file (the simple converted at each of 2605 calls). *)
  (* CR mshinwell: this field and [reify_simple_only_value] cannot hold
     together for a reading that covers the witness in README.md, section
     "Claims that do not hold of the compiler": in alternative calls from
     the same empty table of constants, reification answers one identifier
     for the naked 0 and the tagged 0, and the two fields then require one
     model simple to evaluate to both constants in one valuation that
     strictly satisfies the environment. *)
  reify_simple_reads :
    reify_answers R
      (fun _ _ answer =>
         forall s : Simple.t,
           answer = T.Simple s ->
           exists s_m : simple, simple_reads R s s_m);
  (* [T.reify]: what an answer [Simple] reads as may occur in terms
     under the environment, and is there of the kind of the type. *)
  (* ASSUMED. The model says nothing of it (the head of
     rocq/types/provers/FlambdaReifySpec.v: "that a term may use it is
     not said here"). NOT READ WHEN THIS WAS WRITTEN: the compiler's
     function. READ AFTER: its paths at two types
     with no alias of one number.
     This bounded source inspection does not
     establish the field's universally quantified validity for the
     compiler. Compared, for the two halves: the head of this file
     (known at the normal name mode at 2605 calls, not known at none; of
     the kind at 2605, of another at none). *)
  reify_simple_in_terms :
    reify_answers R
      (fun tenv t answer =>
         forall (s : Simple.t) (s_m : simple),
           answer = T.Simple s ->
           simple_reads R s s_m ->
           Typing_env.mem_simple (Some Name_mode.normal) tenv s_m = true
           /\ simple_of_kind tenv s_m (FlambdaTypeGrammar.kind t));
  (* [T.reify]: where it answers [Simple], every value of the type is
     the value of what the simple reads as, in every valuation that
     satisfies the environment strictly. *)
  (* ASSUMED. The model: rocq/types/provers/FlambdaReifySpec.v,
     [reify_sound_statement] with [reification_holds], OF THE MODEL'S
     TEXT of reification. NOT READ WHEN THIS WAS WRITTEN: the
     compiler's function (types/reify.ml). READ AFTER:
     its paths at two types with no alias of one
     number. This bounded
     source inspection does not establish the field's universally
     quantified validity for the compiler. Compared: the head of this
     file (the model's text answers the same simple at 2605 calls,
     another answer at none). *)
  (* CR mshinwell: this field cannot hold together with
     [reify_simple_reads] for a reading that covers the witness that the CR
     at that field describes. *)
  reify_simple_only_value :
    reify_answers R
      (fun tenv t answer =>
         forall (s : Simple.t) (s_m : simple),
           answer = T.Simple s ->
           simple_reads R s s_m ->
           only_value_of tenv t s_m);
  (* [T.reify]: where it answers Invalid, the type has no value, in
     every valuation that satisfies the environment strictly. *)
  (* ASSUMED. The model: as for [reify_simple_only_value]. NOT READ
     WHEN THIS WAS WRITTEN: the compiler's function. READ SINCE, on 28
     November 2026: its paths at two types with no alias of one
     number, which do not answer Invalid; that reading shows nothing
     of this field. NOT OBSERVED ON A RUN OF SIMPLIFY:
     Invalid was answered at no call of the runs compared. Tested, on
     27 November 2026, outside this tree, ON INPUTS BUILT BY HAND,
     with [T.reify] called by the test, with two functions that
     answer false: in an environment that is not bottom, on 23 types
     made to have no value, it answers Invalid on 19 (the model's
     text answers Invalid on the same 19) and [Cannot_reify] on 4.
     WHAT THE TEST TRIED OF THE 19: on 7, the values that it has of
     the kind of the type (14, 5 or 2 values), in each of the 280
     valuations of its three variables that satisfy the environment
     strictly, with the empty static environment: none has the type.
     On 12 it has no value of the kind, and tried nothing. THE CLAIM
     IS OF EVERY STATIC ENVIRONMENT, VALUATION AND VALUE: the test
     tried those only. The control: on 5 types made to have a value
     (the test's values have 4 of them), it answers Invalid on
     none. *)
  reify_invalid :
    reify_answers R
      (fun tenv t answer => answer = T.Invalid_ -> no_value_of tenv t);
  (* [T.alias_type_of], at a kind, of a simple that reads: the type
     returned reads as the model's alias type of what the simple
     reads as, at the kind read. *)
  (* ASSUMED. It is [alias_of_tagged] of
     SimplifyIntArithTaggedBindsSpec.v AT EVERY KIND; that field is of
     the kind of the tagged immediates, and names what was read and
     tested for it there. AT ANOTHER KIND: NOT READ. Tested, on 27
     November 2026, outside this tree, on inputs built by hand: at
     each of the 15 kinds, on 140 simples in all (variables, a symbol
     and constants, of the kind and of another), the type returned
     reads as the model's alias type at the kind read; none fails;
     the control (the compiler's alias type at another kind) fails on
     every simple. At one machine width, of 64 bits; no simple with
     a coercion that is not the identity was tried. *)
  alias_type_reads :
    forall (k : K.t) (s : Simple.t) (s_m : simple),
      simple_reads R s s_m ->
      if_returns (T.alias_type_of k s)
        (fun ty => type_reads R ty (alias_type_of (kind_of k) s_m));
  (* [DE.add_equation_on_variable] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_env.v 957 to 964; the original:
     simplify/env/downwards_env.ml 446 to 448 (the lines that the text
     names; the original was not opened).
     MAY FAIL IF the reading of the declared type as the text's
     record is not the compiler's value field for field, or if the
     text no longer follows the original (the Git blob in its head);
     a difference that no run observes leaves it true.
     Tested, on 27 November 2026, outside this tree, on inputs built
     by hand: the compiler's function and the OCaml extracted from
     the text on 180 inputs (4 environments, 5 variables, 9 types):
     the two agree on each: on 53 both return, and on 127 both raise
     an exception, which the test catches; it compares the two as
     strings, and they are equal. The control (the text on the next
     type, on the 40 inputs where the compiler's own answer on that
     type is another) differs on 40 of 40. One state at each call;
     the state after a call is not compared. *)
  text_de_add_equation_on_variable :
    forall (denv : Simplify.decl.Downwards_env.t)
      (v : Simplify.decl.Variable_.t)
      (ty : Simplify.decl.Flambda2_types.t),
      runs_as_text
        (Simplify.decl.Downwards_env.add_equation_on_variable denv v ty)
        (de_text X)
        (Simplify.env.Downwards_env.add_equation_on_variable
           (de_text X denv) v ty);
  (* REPEATED: [Simple.var] of a variable is the model's [Var] of what
     the variable reads as. *)
  (* ASSUMED. It is [simple_var] of SimplifyExprInlineContractsSpec.v,
     with the reading of a variable of this group (a function, where
     that one has an option); what was read and tested is said
     there. *)
  simple_of_variable :
    forall v : Simplify.decl.Variable_.t,
      if_returns (Simplify.decl.Simple.var v)
        (fun s => simple_reads R s (Var (var_of v)));
  (* REPEATED: [Simple.equal] of two simples that read is the equality
     of what they read as. *)
  (* ASSUMED. It is the claim [simple_equal_is_equality] of
     SimplifyExprInlineContractsSpec.v, word for word; what was read
     and tested is said there (MAY FAIL IF two simples that differ read
     as one simple of the model). Compared here too in note M4 of
     checker version 21, at default flags with the work limit 33000 per
     unit: at 2653 calls of [try_to_reify], [Simple.equal] of the
     answered simple and the variable agrees with the equality of their
     converted model simples (244 true, 2409 false). No disagreement is
     reported in these comparisons; 5 further cases do not convert. The
     same values are reported by the recorded version 20 run. A CASE IS
     KNOWN, under a coverage (README.md, the section CLAIMS THAT DO NOT HOLD
     OF THE COMPILER, the entry THE EQUALITY OF SIMPLES THAT READ AS
     POISON): at 64 bits, from a valid initialized constant table with fewer
     than 2^30 entries, the compiler's own calls make two poisons of kind
     Value with different strings; on the ordinary returning paths their
     simples have different identifiers, and [Simple.equal] returns false. A
     fixed reading that covers both at that same state as
     [Const (Poison Value)] makes this field assert that false is true. The
     tests named here and there did not establish the field for every pair,
     and are not contradicted. *)
  (* CR mshinwell: this field is false of the compiler for a reading that
     covers the witness in README.md, section "Claims that do not hold of
     the compiler": two poisons of kind Value with different strings get
     different identifiers, so [Simple.equal] answers false, while the
     reading gives both the model simple [Const (Poison Value)]. *)
  simples_equal :
    forall (s t : Simplify.decl.Simple.t) (a b : simple),
      simple_reads R s a ->
      simple_reads R t b ->
      if_returns (Simplify.decl.Simple.equal s t)
        (fun e => e = true <-> a = b);
  (* REPEATED: [Named.create_simple] returns the term of the
     simple. *)
  (* ASSUMED. It is [make_simple] of the group [makers]
     (SimplifyContractsSpec.v), word for word; read there:
     terms/flambda.ml 1398. *)
  simple_created : create_simple_is_simple;
  (* REPEATED: [Simplified_named.create] of a term that is a simple or
     a primitive, IF IT RETURNS, returns a record whose term is that
     one ([is_the_term], SimplifyContractsSpec.v). *)
  (* ASSUMED. It is [named_of_term] of the group [block_access]
     (SimplifyBlockAccessContractsSpec.v), word for word; read there:
     simplify/simplified_named.ml 38 to 61. Tested, on 27 November
     2026, outside this tree, on inputs built by hand: on 11 terms (5
     a simple, 6 a primitive), at each of three machine widths, the
     function returns and the term of the record is the term given;
     the control (the term of the next input) fails on 11 of 11. *)
  term_of_created :
    forall (machine_width : Simplify.decl.Target_system.Machine_width.t)
      (term : Named.t),
      if_returns (Simplify.decl.Simplified_named.create machine_width term)
        (fun sn =>
           is_the_term term (Simplify.decl.Simplified_named.named sn));
  (* REPEATED: [DA.with_denv] runs as its text. *)
  (* ASSUMED. It is [text_da_with_denv] of
     SimplifySwitchContractsSpec.v, word for word. Text:
     env/Downwards_acc.v 240 to 241; the original:
     simplify/env/downwards_acc.ml 124. Tested: said there. *)
  text_da_with_denv :
    forall (dacc : DA.t) (denv : Simplify.decl.Downwards_env.t),
      runs_as_text (Simplify.decl.Downwards_acc.with_denv dacc denv)
        (da_text X)
        (Simplify.env.Downwards_acc.with_denv (da_text X dacc) denv)
}.
