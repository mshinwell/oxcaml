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


(* THE WAY DOWN OF A [Let]: two statements of [simplify_expr] of
   Simplify (Simplify_expr.v) at a term that is a [Let], in the form
   that the statements of the functions on expressions share
   ([down_step], SimplifyExprFormsSpec.v). It is the step of a [Let]
   in the induction on the fuel that gives the way down of every term.
   The first statement is of every defining expression; the second is
   of a binary primitive, and follows from the first.
   THE TWO ARE PROVED (SimplifyLetDownProofs.v). That premises on the
   reading and on the environment after can hold:
   SimplifyLetWitnessSpec.v.

   WHAT IT SAYS. If [simplify_expr] at every fuel below [f] goes down
   rightly at the terms that are covered, then at [f] it goes down
   rightly at the covered terms that are a [Let]. TO GO DOWN RIGHTLY
   IS A CONDITIONAL ([down], SimplifyExprFormsSpec.v): whatever holds
   of what the [down_to_up] given returns, on EVERY accumulator and
   simplified expression of which the three things below hold FOR
   SOME VARIANT of the term, holds of what [simplify_expr] returns.
   (The variant is the form's [alpha_equivalent]: here, the [Let]
   with the variable that the opening shows, and a variant of its
   body.) IT IS NOT SAID THAT [simplify_expr] RETURNS, NOR THAT THE
   [down_to_up] IS CALLED.
   - The new uses of each continuation show the exits of the variant
     WITH EVERY LIST OF OUTER PLACES KEPT ([exits_shown_all],
     FlambdaModelExitsSpec.v). HERE AND BELOW, A LIST OF OUTER
     PLACES IS A LIST THAT THE ENVIRONMENT GIVEN KNOWS
     ([outers_known], that file: each environment of the list is
     well formed, and the environment given knows its variables),
     NOT AN ARBITRARY LIST. And the environment of each keeps
     the environment given ([uses_know]: the model's
     [typing_env_kept], and what may occur in terms under the
     environment given may occur in terms under it).
   - THE ACCUMULATOR KEEPS THE ONE GIVEN, under the relation [kept]
     that the form is given. The statement is of EVERY relation that
     is reflexive and transitive and that the calls of a [Let] on
     the accumulator keep ([kept_by_let_calls], the section 6).
   - The simplified expression has the data of the variant
     ([let_described], below).
   THE STATEMENT IS OF EVERY DEFINING EXPRESSION: what
   [simplify_named] gives at the defining expression is a premise, in
   two parts.
   - OF WHAT IS KEPT ([named_binds_as rd],
     SimplifyNamedBindsAsSpec.v): of an Invalid answer, the defining
     expression has, from no start under the environment given, a
     value of the kind on a run in range ([named_no_value]: nothing
     is said of a run out of range); of a result, the term kept does
     as the defining expression does from a start ([named_as]).
     These are the two weaker forms that the model's rules for a
     [Let] take.
   - OF THE ACCUMULATOR OF A RESULT ([after_named], the section 6):
     it keeps the uses of the one given, and keeps it under [kept];
     and the accumulator that goes to the body reads as ONE
     environment that keeps the environment given
     ([typing_env_kept]), under which what may occur in terms under
     the environment given may occur in terms ([terms_kept]), and
     that follows the [Let] with every list of outer places kept.
   A THEOREM THAT CONCLUDES [named_binds_fully]
   (SimplifyBindsFullySpec.v) GIVES THE TWO PARTS, except the uses
   and what the body asks: the second statement is proved so.

   THE [Let] OF A BINARY PRIMITIVE ([let_binary_down_step_statement],
   the section 8). The same conclusion, at the [Let]s of a binary
   primitive of the model on two simples, at the kind of its results
   ([is_let_binary]), with the reading of the kept term of
   SimplifyResultBindsSpec.v. THE PREMISE ON WHAT [simplify_named]
   RETURNS IS GONE, IN ITS TWO PARTS: the declared [simplify_named]
   runs as its text (one more claim, the group [named_text]), and the
   theorem of SimplifyNamedBinaryBindsFullySpec.v says what the text
   returns: what is kept, and that the accumulator of a result keeps
   the one given and reads as one environment that keeps the
   environment given, with what may occur in terms, and follows the
   [Let]. IN ITS PLACE ARE THE PREMISES OF THAT THEOREM.
   - On what [Let.defining_expr] returns ([binary_named_asks]): it is
     a primitive that reads, on two simples that read and that the
     environment knows at the normal mode; the types of the
     environment are well formed; [pattern_binds]; and the two nests
     [primitive_premises], of the accumulator that goes to
     [simplify_named]. THAT THE VARIABLE SHOWN IS FRESH IS INSIDE
     THEM: the model's side of the premises of the binding asks that
     the environment has not the variable.
   - On [kept], three things more: [DA.add_variable], [DA.map_denv]
     with every function that keeps the typing environment, and
     [DA.merge_debuginfo_rewrite] keep it ([kept_by_add_variable],
     [kept_by_map_denv], [kept_by_merge_debuginfo],
     SimplifyBindsFullySpec.v).
   - THE GROUP [result_names] (SimplifyBindsFullySpec.v, one claim on
     the free names of the term that a result keeps), at a reading
     [U] of the sets of names. IT IS A PREMISE BECAUSE THAT THEOREM
     TAKES IT. What the theorem says with it, of the free names of
     the binding, is not in the conclusion of the way down: the data
     of a [Let] ([let_described]) do not carry the free names.
   THAT [simplify_named] KEEPS THE USES IS NOT ASKED: the theorem is
   taken at the relation that says [kept] and that the record of the
   uses is the same, which the three calls keep by their texts
   (claims of the groups of that theorem).
   WHAT IS STILL ASKED AFTER A RESULT ([body_asks_after]): what the
   body asks of its own run, under EVERY environment that the
   accumulator that goes to it reads as, that keeps the environment
   given, with what may occur in terms, and that follows the [Let]
   with every list of outer places kept. The other groups of claims
   are those of that theorem, with the three of this file.

   WHAT THE TEXT DOES at a [Let] (Simplify_expr.v, [simplify_expr] and
   [simplify_let]; Simplify_let_expr.v, the lines 455 to 461 and 377
   to 453 of the original), and what the proof is to have of each
   step.
   1. [Expr.descr] answers a [Let] (a premise of the reading).
   2. The declared [Simplify_let_expr.simplify_let] is called with
      [simplify_expr] at a fuel that is below (a claim of text).
   3. [Let.pattern_match] OPENS THE [Let]. IT SHOWS A FRESH VARIABLE
      AND NOT THE ONE THAT THE TERM STORES, and the body with that
      variable. So the run is of a variant of the term. What an
      opening shows is the argument [shown]; the premises of the
      reading say what it reads as.
   4. The lifted constants of the accumulator are set aside
      ([DA.get_and_clear_lifted_constants]: a claim of text; the
      typing environment and the uses are kept).
   5. The declared [simplify_named] is called on the pattern and the
      defining expression: THE PREMISE.
   6. An answer that is Invalid: the simplified expression is the
      terminator Invalid, and the [down_to_up] given is called on THE
      ACCUMULATOR GIVEN ([kept] is reflexive). No use is new; the
      model's [let_wrong], whose premise [named_no_value] is, and
      [wrong_exits_shown] give the exits.
   7. An answer with a result: the lifted constants are put back and
      the binding is recorded for the data flow
      ([DA.add_to_lifted_constant_accumulator]: a claim of text of
      this file; [DA.map_flow_acc]: a claim of text of the group
      [texts], SimplifyExprContractsSpec.v; the typing environment
      and the uses are kept). Then [simplify_expr] goes down the
      body, at a fuel below, under the environment that follows the
      [Let]; its [down_to_up] makes the simplified [Let]
      ([SE.simplified_let]) and calls the one given, on an
      accumulator that keeps the one that went to the body ([kept]
      is transitive). The model's [let_exits_shown] gives the exits.

   THE PREMISES, each an argument or a hypothesis of the statement.
   - THE READING ([let_reading], of the arguments [reads] and
     [shown]): NOT CLAIMS OF THIS FILE. The statement of the top
     names the reading and has to discharge them, by claims about the
     compiler's abstraction of names. (1) Of an expression that reads
     as a [Let], [Expr.descr] answers a [Let], and every opening that
     is shown of it reads: the pattern is one bound variable, which
     reads at the normal mode; the body reads; and the [Let] of that
     variable and that body is a variant of the term. (2)
     [Let.pattern_match] runs its function on an opening that is
     shown.
   - THE READING OF THE USES ([uses_of]) reads the record of the uses
     of the accumulator and nothing else of it: two accumulators
     with the same record have the same uses.
   - THE RELATION [kept]: reflexive ([kept_refl]), transitive
     ([kept_trans]), and kept by the calls of a [Let] on the
     accumulator around what [simplify_named] does
     ([kept_by_let_calls]: ONE premise on the three calls, in the
     order of the text).
   - WHAT THE [Let] ASKS OF ITS RUN ([let_asks]), a nest on the
     declared calls, each asked at every fuel and in every state: IT
     IS NOT ONE TRACE OF ONE RUN. For every opening shown: the body
     shown is covered; what [simplify_named] returns is
     [named_binds_as rd] (THAT THE VARIABLE SHOWN IS FRESH IS NOT A
     PREMISE HERE: the proof does not need it; a theorem about
     [simplify_named] asks it where it needs it, as the theorem of
     the binding does of the typing environment); and, after a
     result ([after_named]):
     (a) THE USES OF CONTINUATIONS ARE KEPT by [simplify_named]
         ([uses_kept], under the reading of the uses that the form
         is given);
     (b) [simplify_named] keeps the accumulator under [kept];
     (c) THE ACCUMULATOR THAT GOES TO THE BODY READS AS ONE
         ENVIRONMENT of which four things hold. It keeps the
         environment before as a meet keeps an environment
         ([typing_env_kept], FlambdaMeetKeepsSpec.v: it fits,
         [typing_env_fits]; what fitted the environment before, was
         of a kind in it or was known to it, is so in this one).
         What may occur in terms under the environment before may
         occur in terms under it ([terms_kept],
         SimplifyBindingTermsSpec.v). THE FORM ASKS THESE TWO OF THE
         ENVIRONMENT OF EVERY NEW USE; the uses of a [Let] are those
         of its body, which the hypothesis on the fuels gives from
         the environment of the body. It follows the [Let] with
         every list of outer places kept ([let_starts_all]: the form
         says the exits with every such list kept, and the model's
         rule for the exits of a [Let] asks [let_starts] at the
         property that is kept). And the body has what it asks of
         its own run, under the accumulator that goes to it.
     (b) AND THE FIRST THREE THINGS OF (c) ARE WHAT THE FORM
     [binding_after] OF SimplifyBindsFullySpec.v SAYS of the
     accumulator of a result, where the two calls that follow keep
     the reading. What a test decides of [typing_env_fits] on a test
     call: that the environment is well formed, that its types are
     well formed, and that no name has an obviously bottom type; not
     that its levels agree, nor that it is kinded.
   - [asks] gives [let_asks] at a [Let], and [data] at a [Let] is
     [let_described] of the data of the body: the top defines [asks]
     and [data] so.

   THREE NEW GROUPS OF CLAIMS, 7 FIELDS, OF WHICH 6 ARE NEW CLAIMS.
   EACH IS ASSUMED, NOT PROVED. Each has a comment that begins
   ASSUMED.
   - [let_texts], 3 fields: the declared [simplify_let] and two
     functions of the accumulator run as their texts.
   - [let_results], 3 fields, OF WHICH ONE IS REPEATED: what
     [SE.simplified_invalid] returns and the parts of what
     [SE.simplified_let] returns (new); and what [SE.notify_removed]
     keeps, WHICH IS A FIELD OF THE GROUP [switches] OF
     SimplifySwitchContractsSpec.v. A field that is repeated is the
     same claim, and is counted once.
   - [named_text], 1 field: the declared [simplify_named] runs as its
     text. The second statement alone takes it.
   THE SIX NEW CLAIMS WERE TESTED OUTSIDE THIS TREE, ON STATES BUILT
   BY HAND (test 66): the comment of each field says the inputs tried
   and the control. The repeated field is not of that test: its
   comment has the count of the test of the landed field. NOT A RUN
   OF SIMPLIFY ON A TERM. A test that a function
   runs as its text compares the compiler's function with the OCaml
   extracted from the text, on the inputs tried; the extracted
   function calls the extracted texts of what it calls, so an
   agreement is of all of them together. THE COMPARISON. AN
   AGREEMENT IS ONE OF TWO THINGS: both return the same value, or
   BOTH RAISE THE SAME EXCEPTION. For [simplify_let] and
   [simplify_named] each of the two runs in a process of its own, for
   30 seconds at most, and the same value is: the two values, written
   out with their closures, are the same bytes, or are not the same
   bytes and, read back, are the same word for word. THE SECOND CASE
   DID NOT OCCUR: every pair of values that the two returned in those
   processes was the same bytes. For the two functions
   of the accumulator the two run in one process, and the same value
   is: the same word for word. The same exception is: the two print
   as the same string (every fatal error of the compiler prints as
   one). ONLY WHAT A CALL RETURNS OR RAISES IS COMPARED, not the
   state that it leaves. A call that does not end is no agreement;
   in a process of its own it is counted apart, as no answer, and
   there was none. So the test says nothing of a call that does not
   terminate. THE LIMITS OF THAT TEST: one accumulator,
   at the toplevel of a unit, and those that the compiler's functions
   answer from it; patterns of one variable; no set of closures, no
   static constants and no [Rec_info] as a defining expression; the
   function for the bodies of functions is never called.

   WHAT RUNS OF THE COMPILER SHOW, of the premises that a run decides.
   By a count outside this tree (version 10 of the table of reach,
   row simplify_let), on runs of the compiler's Simplify on the test
   units of its tree, default flags: 19795 [Let]s checked (this count,
   and 14800 and 19770 below, as version 21 of the table of reach
   gives them, with the bound 33000 on the checker's work in a unit);
   the checker reports no failure among its selected checks on 14800.
   Where one failed, the pattern was not one variable (a static
   pattern, or a set of closures: NOT COVERED), or the count could not
   read the environment (a type that the model has not). The
   environment that goes to the body knows every name that the
   environment given knows on all 19770 that reach the body, and the
   uses of each continuation in the accumulator of the result are
   those of the accumulator given on the same 19770. [simplify_named]
   answered [Rewritten] on none of the answers seen. NOT CHECKED BY
   THAT COUNT: that the levels of the environment after agree and that
   its aliases are kinded (two parts of [typing_env_fits]); the two
   parts of [typing_env_kept] on types and kinds; [terms_kept];
   [let_starts_all]; what the term kept does ([named_as],
   [named_no_value]); anything of [kept],
   which is an argument; what the body asks of its own run; the
   claims. A PREMISE THAT IS OF EVERY FUEL AND EVERY STATE, or of
   every start, is not shown by a count of calls: the count shows
   what was observed on them.

   REACH OF [let_binary_down_step]: SAYS NOTHING OF THE COMPILER AS
   STATED: it assumes [make_constant_of_number] and [make_zero] of
   [makers]; [make_naked_constant] of [result_makers];
   [make_bool_constant] of [physical_equality]; [num_minus_one] of
   [numbers], which cannot all hold of the compiler, with no condition
   on the reading (README.md, the section CLAIMS THAT DO NOT HOLD OF THE
   COMPILER).

   REACH OF THE OTHER STATEMENTS, AND ON RUNS FOR ALL: reach not shown.
   By the count above, on runs of Simplify on the tree's test units the
   cited checker reports no failure among its selected checks on 14800
   of the 19795 [Let]s that it checked (of 22501; 14800 and 19795 as
   version 21 of the table of reach gives them, with the bound 33000 on
   the checker's work in a unit); it does not check [named_as],
   [named_no_value], [let_starts_all], [kept], [terms_kept], two parts
   of [typing_env_fits], two parts of [typing_env_kept], nor what the
   body asks of its own run. It counts no claim of the groups. THE COUNT
   IS OF THE FIRST STATEMENT, on every [Let]. Of what the second asks of
   the defining expression ([binary_named_asks]) it checks that the
   pattern is one variable, and nothing else.

   OF [let_down_step]: COUNTEREXAMPLE AT A STORE OR HISTORY NOT ADMITTED
   BY THIS COUNT: Under a faithful reading of the Let, of its variables
   as different, and of the free names of the body answered, [let_descr]
   and [let_opens] cannot hold together for the opening shown. A finite
   history of public calls makes the counter and the stamp of that
   opening, and it needs 2^63 - 1 temporary creations with resets
   between them; such a history is not counted as one that a run can
   perform. The formal statement has no explicit guard requiring an
   admitted public-call history.

   NOT COVERED: an answer [Rewritten] of [simplify_named]
   ([named_binds_as] refuses it); a pattern that is not one variable;
   what the premise on [simplify_named] does not cover. By the second
   statement: every [Let] whose defining expression is not one of the
   binary primitives that read, or whose kind is not the kind of the
   results of the primitive; what the theorem of
   SimplifyNamedBinaryBindsFullySpec.v does not cover.
   NOT SAID: that [simplify_expr] returns; anything of the way up
   (the [Let] rebuilt or dropped), which is another statement.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
Require SimplifyPort.Simplify_named SimplifyPort.env.Downwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_var Closure_info
  Continuation Debuginfo Downwards_acc Flambda Flambda_primitive Flow
  Lifted_constant_state Name_mode Named_rewrite_id Or_invalid
  Removed_operations Simple Simplified_expr Simplified_named
  Simplify_common Simplify_let_expr Simplify_named Simplify_named_result
  Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaAlphaSpec FlambdaPrimitiveModel
  FlambdaPrimitiveSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvInvariantSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyBindsFullySpec
  SimplifyExprFormsSpec.
Import ListNotations.

(* Short names: the file of the text, and the declared module of the
   simplified expressions. *)
Module SL := SimplifyPort.Simplify_let_expr.
Module SE := SimplifyPort.decl.Simplified_expr.

(* ======================================================================== *)
(* 1. Three declared functions run as their texts                           *)
(* ======================================================================== *)

Record let_texts (X : expr_readings) : Prop := {
  (* [Simplify_let_expr.simplify_let] runs as its text, with every
     function for the expressions and for the bodies of functions. *)
  (* ASSUMED. Text: Simplify_let_expr.v 595 to 605, with 488 to 593;
     the original: simplify/simplify_let_expr.ml 455 to 461, with 377
     to 453. MAY FAIL IF the text no longer follows the original (the Git
     blob in its head).
     Tested outside this tree (test 66): 156 inputs (26 [Let]s, 3
     functions for the expressions, 2 [down_to_up]s), none against
     it: both return the same bytes on 78, and both raise the same
     exception on 78 (the [down_to_up] that raises). A control (the
     text is given another [Let]) is seen on 26 of 26. *)
  text_simplify_let :
    forall
      (simplify_expr :
         SimplifyPort.decl.Simplify_common.expr_simplifier
           SimplifyPort.decl.Flambda.Expr.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body)
      (dacc : DA.t) (le : SimplifyPort.decl.Flambda.Let.t)
      (down_to_up : SimplifyPort.decl.Simplify_common.down_to_up SE.t),
      runs_as_text
        (SimplifyPort.decl.Simplify_let_expr.simplify_let simplify_expr
           simplify_function_body dacc le down_to_up)
        (fun answer => answer)
        (SL.simplify_let simplify_expr simplify_function_body dacc le
           down_to_up);
  (* [DA.get_and_clear_lifted_constants] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 416 to 420; the original:
     simplify/env/downwards_acc.ml (get_and_clear_lifted_constants).
     MAY FAIL IF the reading of the declared type as the text's record is
     not the compiler's value field for field.
     Tested outside this tree (test 66): 27 accumulators, 2 of them
     with lifted constants, none against it; the control is seen on
     2 of 2. *)
  text_da_get_and_clear_lifted_constants :
    forall dacc : DA.t,
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants dacc)
        (fun cleared => (da_text X (fst cleared), snd cleared))
        (SimplifyPort.env.Downwards_acc.get_and_clear_lifted_constants
           (da_text X dacc));
  (* [DA.add_to_lifted_constant_accumulator] runs as its text. *)
  (* ASSUMED. Text: env/Downwards_acc.v 365 to 377. MAY FAIL IF: as the
     field before this one.
     Tested outside this tree (test 66): 42 inputs (7 accumulators, 3
     states of constants, the first argument absent and given), none
     against it; the control is seen on 28 of 28. *)
  text_da_add_to_lifted_constant_accumulator :
    forall (also_add_to_env : option unit) (dacc : DA.t)
      (constants : SimplifyPort.decl.Lifted_constant_state.t),
      runs_as_text
        (SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator
           also_add_to_env dacc constants)
        (da_text X)
        (SimplifyPort.env.Downwards_acc.add_to_lifted_constant_accumulator
           also_add_to_env (da_text X dacc) constants)
}.

(* ======================================================================== *)
(* 2. The simplified expressions that the way down makes                    *)
(* ======================================================================== *)

Record let_results (X : expr_readings) : Prop := {
  (* [SE.simplified_invalid] is a terminator alone, [Simplified_invalid]
     of its argument. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 152 to 157 and 184 to
     185.
     Tested outside this tree (test 66): 4 reasons, none against it;
     the control fails on 4 of 4. *)
  se_simplified_invalid :
    forall inv : SimplifyPort.decl.Flambda.Invalid.t,
      if_returns (SE.simplified_invalid inv) (is_simplified_invalid X);
  (* [SE.simplified_let] puts one [Let] around the simplified body: the
     record of the [Let] has what it is given, and THE TERMINATOR, THE
     COUNT OF REMOVED OPERATIONS AND THE MARK OF A COLD TERM ARE THOSE
     OF THE BODY. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 130 to 144.
     Tested outside this tree (test 66): 3264 inputs (34 simplified
     bodies, 4 of them cold; 4 lists of bindings; 3 counts; 2 states
     of constants; the two booleans; 2 closure infos), none against
     it; a control (another body) fails on 3264 of 3264. *)
  simplified_let_parts :
    forall
      (bindings :
         list SimplifyPort.decl.Simplified_named.binding_to_place)
      (removed : SimplifyPort.decl.Removed_operations.t)
      (lifted : SimplifyPort.decl.Lifted_constant_state.t)
      (at_unit_toplevel : bool)
      (closure_info : SimplifyPort.decl.Closure_info.t)
      (rewrite_id : SimplifyPort.decl.Named_rewrite_id.t) (se_body : SE.t),
      if_returns
        (SE.simplified_let bindings removed lifted at_unit_toplevel
           closure_info rewrite_id se_body)
        (fun se =>
           let '(lets, terminator, removed_body, is_cold) :=
             se_parts X se_body
           in
           se_parts X se
           = (SE.Simplified_let
                {| SE.bindings_to_place := bindings;
                   SE.removed_operations := removed;
                   SE.lifted_constants_from_defining_expr := lifted;
                   SE.at_unit_toplevel := at_unit_toplevel;
                   SE.closure_info := closure_info;
                   SE.rewrite_id := rewrite_id |}
                lets,
              terminator, removed_body, is_cold));
  (* [SE.notify_removed] changes the count of removed operations only.
     THE FIELD OF THAT NAME OF THE GROUP [switches]
     (SimplifySwitchContractsSpec.v), REPEATED HERE so that this
     statement does not take that group for one field. *)
  (* ASSUMED. Read: simplify/simplified_expr.ml 123 to 126.
     Tested outside this tree: 42 inputs, none against it. *)
  se_notify_removed :
    forall (r : SimplifyPort.decl.Removed_operations.t) (se : SE.t),
      if_returns (SE.notify_removed r se)
        (fun se' =>
           let '(lets, terminator, _, is_cold) := se_parts X se in
           exists removed : SimplifyPort.decl.Removed_operations.t,
             se_parts X se' = (lets, terminator, removed, is_cold))
}.

(* ======================================================================== *)
(* 4. The data of a [Let]                                                   *)
(* ======================================================================== *)

(* WHAT A SIMPLIFIED EXPRESSION SAYS OF THE TERM [Let x kind d b], under
   [tenv]; [inner] is the data of the body. Either it is the terminator
   Invalid, and [d] has, from no start under [tenv], a value of the
   kind on a run in range ([named_no_value]). Or its first part is
   one [Let] of one binding,
   which keeps the variable [x] with a term that [rd] reads as some
   [d'] that does as [d] does ([named_as]); the rest is the simplified
   body: an expression with the rest of the parts, which has the data
   of the body under some environment that follows the [Let]. *)
Definition let_described (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop) (inner : inner_data)
    (tenv : Typing_env.t) (x : variable) (kind : flambda_kind) (d : named)
    (b : expr) (se : SE.t) : Prop :=
  (is_simplified_invalid X se /\ named_no_value good tenv kind d)
  \/ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (xb : Bound_var.t)
       (sn : SimplifyPort.decl.Simplified_named.t)
       (original : option Named.t) (d' : named) (tenv' : Typing_env.t),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ SE.bindings_to_place sde
          = [SimplifyPort.decl.Simplified_named.Keep_binding
               (SimplifyPort.decl.Bound_pattern.Singleton xb) sn original]
       /\ bound_variable_reads var_of xb x
       /\ rd (SimplifyPort.decl.Simplified_named.named sn) d'
       /\ named_as good tenv kind d d'
       /\ let_starts good good tenv x kind d tenv'
       /\ inner tenv' se_body.

(* ======================================================================== *)
(* 5. The reading of a [Let], and what an opening shows                     *)
(* ======================================================================== *)

(* An opening reads: the pattern is one bound variable, which reads as
   some [x'] at the normal mode; the body reads as some [b']; and the
   [Let] of [x'] and [b'] is a variant of the term. *)
Definition opening_reads
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (x : variable) (kind : flambda_kind) (d : named) (b : expr)
    (pattern : SimplifyPort.decl.Bound_pattern.t)
    (body : SimplifyPort.decl.Flambda.Expr.t) : Prop :=
  exists (xb : Bound_var.t) (x' : variable) (b' : expr),
    pattern = SimplifyPort.decl.Bound_pattern.Singleton xb
    /\ bound_variable_reads var_of xb x'
    /\ reads body b'
    /\ FlambdaAlphaSpec.alpha_equivalent (Let x kind d b) (Let x' kind d b').

(* THE PREMISES ON THE READING. [reads] is the reading of an
   expression as a term; [shown] says which patterns and bodies an
   opening of a [Let] of the compiler may show. THEY ARE NOT CLAIMS OF
   THIS FILE: the statement of the top names [reads] and [shown], and
   discharges the two by claims about the compiler. *)
Record let_reading
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : SimplifyPort.decl.Flambda.Let.t ->
             SimplifyPort.decl.Bound_pattern.t ->
             SimplifyPort.decl.Flambda.Expr.t -> Prop)
    : Prop := {
  (* Of an expression that reads as a [Let], [Expr.descr] answers a
     [Let], and every opening that is shown of it reads. *)
  let_descr :
    forall (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
      (kind : flambda_kind) (d : named) (b : expr),
      reads term (Let x kind d b) ->
      if_returns (SimplifyPort.decl.Flambda.Expr.descr term)
        (fun descr =>
           exists le : SimplifyPort.decl.Flambda.Let.t,
             descr = SimplifyPort.decl.Flambda.Let le
             /\ forall (pattern : SimplifyPort.decl.Bound_pattern.t)
                  (body : SimplifyPort.decl.Flambda.Expr.t),
                  shown le pattern body ->
                  opening_reads var_of reads x kind d b pattern body);
  (* [Let.pattern_match] runs its function on an opening that is
     shown: what the function gives of every such opening, the call
     gives. *)
  let_opens :
    forall (A : Type) (le : SimplifyPort.decl.Flambda.Let.t)
      (f : SimplifyPort.decl.Bound_pattern.t ->
           SimplifyPort.decl.Flambda.Expr.t -> M A)
      (Q : A -> Prop),
      (forall (pattern : SimplifyPort.decl.Bound_pattern.t)
         (body : SimplifyPort.decl.Flambda.Expr.t),
         shown le pattern body -> if_returns (f pattern body) Q) ->
      if_returns (SimplifyPort.decl.Flambda.Let.pattern_match le f) Q
}.

(* ======================================================================== *)
(* 6. What the [Let] asks of its run                                        *)
(* ======================================================================== *)

(* THE USES OF CONTINUATIONS ARE KEPT from one accumulator to
   another, under the reading of the uses [uses_of] (an argument of
   the form). *)
Definition uses_kept
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (dacc dacc' : DA.t) : Prop :=
  forall (k : SimplifyPort.decl.Continuation.t)
    (uses : list (Typing_env.t * list simple)),
    uses_of dacc k uses -> uses_of dacc' k uses.

(* THE CALLS OF A [Let] ON THE ACCUMULATOR KEEP [kept], AROUND WHAT
   [simplify_named] DOES, in the order of the text. The lifted
   constants are set aside ([DA.get_and_clear_lifted_constants]).
   Then, of EVERY accumulator [dacc1] that keeps the one that this
   call returned (in the text: the accumulator of the result of
   [simplify_named]), the constants set aside are put back
   ([DA.add_to_lifted_constant_accumulator]) and the record of the
   data flow is mapped ([DA.map_flow_acc], with every function). What
   the last call returns keeps the accumulator that the [Let] was
   given. IT IS ONE PREMISE ON THE THREE CALLS, AND NOT ONE PREMISE A
   CALL: the first call clears the lifted constants, so a relation
   that says something of them may be kept by the three together and
   not by the first alone. *)
Definition kept_by_let_calls (kept : DA.t -> DA.t -> Prop) : Prop :=
  forall dacc : DA.t,
    if_returns
      (SimplifyPort.decl.Downwards_acc.get_and_clear_lifted_constants dacc)
      (fun cleared =>
         forall dacc1 : DA.t,
           kept (fst cleared) dacc1 ->
           if_returns
             (SimplifyPort.decl.Downwards_acc
              .add_to_lifted_constant_accumulator None dacc1 (snd cleared))
             (fun dacc2 =>
                forall
                  f : SimplifyPort.decl.Flow.Acc.t ->
                      M SimplifyPort.decl.Flow.Acc.t,
                  if_returns
                    (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc2 f)
                    (fun dacc3 => kept dacc dacc3))).

(* AFTER A RESULT OF [simplify_named], on the calls that the text
   makes. [SNR.dacc] returns an accumulator that keeps the uses of
   the one that [simplify_named] was given, and keeps it under
   [kept]. The lifted constants are put back; the record of the data
   flow is mapped, WHATEVER THE FUNCTION THAT IT IS MAPPED WITH IS
   (the text maps it with one that records the binding). THE
   ACCUMULATOR THAT GOES TO THE BODY READS AS ONE ENVIRONMENT of
   which four things hold: it keeps the environment before
   ([typing_env_kept]); what may occur in terms under the environment
   before may occur in terms under it ([terms_kept]); it follows the
   [Let] with every list of outer places kept ([let_starts_all]); and
   [asks_body] holds of the accumulator under it (what the body asks
   of its own run). [cleared] is what
   [DA.get_and_clear_lifted_constants] returned. IT IS ASKED OF SOME
   ENVIRONMENT, NOT OF EVERY ONE THAT THE ACCUMULATOR READS AS: a
   theorem about [simplify_named] gives one (the form [binding_after]
   of SimplifyBindsFullySpec.v), and nothing says that an accumulator
   reads as one environment only. *)
Definition after_named (R : readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (asks_body : DA.t -> Typing_env.t -> Prop)
    (cleared : DA.t * SimplifyPort.decl.Lifted_constant_state.t)
    (tenv : Typing_env.t) (x' : variable) (kind : flambda_kind) (d : named)
    (named_result : SNR.t) : Prop :=
  if_returns (SNR.dacc named_result)
    (fun dacc1 =>
       uses_kept uses_of (fst cleared) dacc1
       /\ kept (fst cleared) dacc1
       /\ if_returns
            (SimplifyPort.decl.Downwards_acc
             .add_to_lifted_constant_accumulator None dacc1 (snd cleared))
            (fun dacc2 =>
               forall
                 f : SimplifyPort.decl.Flow.Acc.t ->
                     M SimplifyPort.decl.Flow.Acc.t,
                 if_returns
                   (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc2 f)
                   (fun dacc3 =>
                      exists tenv' : Typing_env.t,
                        accumulator_reads R dacc3 tenv'
                        /\ typing_env_kept tenv tenv'
                        /\ terms_kept tenv tenv'
                        /\ let_starts_all good good tenv x' kind d tenv'
                        /\ asks_body dacc3 tenv'))).

(* WHAT THE [Let] ASKS OF ITS RUN, for the term [Let x kind d b]: for
   whatever [Expr.descr] answers, and every opening that is shown and
   reads (the variable [x'], the body [b']): the body is covered; and,
   for whatever accumulator
   [DA.get_and_clear_lifted_constants] returns, whatever defining
   expression [Let.defining_expr] returns and every function for the
   bodies of functions, what the declared [simplify_named] returns is
   [named_binds_as rd] and, if it is a result, has [after_named] with
   what the body asks. *)
Definition let_asks (R : readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : SimplifyPort.decl.Flambda.Let.t ->
             SimplifyPort.decl.Bound_pattern.t ->
             SimplifyPort.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (SimplifyPort.decl.Continuation.t -> handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (dacc : DA.t) (tenv : Typing_env.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
    (kind : flambda_kind) (d : named) (b : expr) : Prop :=
  if_returns (SimplifyPort.decl.Flambda.Expr.descr term)
    (fun descr =>
       forall (le : SimplifyPort.decl.Flambda.Let.t)
         (pattern : SimplifyPort.decl.Bound_pattern.t)
         (body : SimplifyPort.decl.Flambda.Expr.t) (xb : Bound_var.t)
         (x' : variable) (b' : expr),
         descr = SimplifyPort.decl.Flambda.Let le ->
         shown le pattern body ->
         pattern = SimplifyPort.decl.Bound_pattern.Singleton xb ->
         bound_variable_reads var_of xb x' ->
         reads body b' ->
         FlambdaAlphaSpec.alpha_equivalent (Let x kind d b)
           (Let x' kind d b') ->
         covered b'
         /\ if_returns
              (SimplifyPort.decl.Downwards_acc
               .get_and_clear_lifted_constants dacc)
              (fun cleared =>
                 if_returns (SimplifyPort.decl.Flambda.Let.defining_expr le)
                   (fun named =>
                      forall
                        simplify_function_body :
                          SimplifyPort.decl.Simplify_common
                          .simplify_function_body,
                        if_returns
                          (SimplifyPort.decl.Simplify_named.simplify_named
                             (fst cleared) pattern named
                             simplify_function_body)
                          (fun answer =>
                             named_binds_as rd good tenv kind d pattern
                               named answer
                             /\ match answer with
                                | SimplifyPort.decl.Simplified_named
                                  .Simplified
                                    (SimplifyPort.decl.Or_invalid.Ok
                                       named_result, _) =>
                                  after_named R good uses_of kept
                                    (fun dacc3 tenv' =>
                                       asks dacc3 tenv' metadata_of body b')
                                    cleared tenv x' kind d named_result
                                | _ => True
                                end)))).

(* ======================================================================== *)
(* 7. The statement                                                         *)
(* ======================================================================== *)

(* [rd] is the reading of the term that a binding keeps; [uses_of] is
   the reading of the uses of a continuation, WHICH READS THE
   ENVIRONMENT OF THE USES OF THE ACCUMULATOR AND NOTHING ELSE OF IT
   (the first hypothesis after the groups); [kept] is the relation
   between the accumulator given and the one that the [down_to_up] is
   called on, with the three hypotheses on it; [reads] and [shown]
   are the reading of an expression and what an opening may show;
   [asks] and [data] are those of the top: at a [Let], [asks] gives
   [let_asks], and [let_described] of the data of the body gives
   [data]. *)
Definition let_down_step_statement : Prop :=
  forall (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (rd : SimplifyPort.decl.Simplified_named.simplified_named -> named ->
          Prop)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
               list (Typing_env.t * list simple) -> Prop)
    (kept : DA.t -> DA.t -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : SimplifyPort.decl.Flambda.Let.t ->
             SimplifyPort.decl.Bound_pattern.t ->
             SimplifyPort.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (SimplifyPort.decl.Continuation.t -> handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (data : expr -> inner_data),
    texts X -> let_texts X -> let_results X ->
    let_reading var_of reads shown ->
    (forall dacc dacc' : DA.t,
       cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
    kept_refl kept -> kept_trans kept -> kept_by_let_calls kept ->
    (forall (dacc : DA.t) (tenv : Typing_env.t)
       (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
       (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
       (kind : flambda_kind) (d : named) (b : expr),
       asks dacc tenv metadata_of term (Let x kind d b) ->
       let_asks R var_of rd good covered uses_of kept reads shown asks dacc
         tenv metadata_of term x kind d b) ->
    (forall (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
       (d : named) (b : expr) (se : SE.t),
       let_described R X var_of rd good (data b) tenv x kind d b se ->
       data (Let x kind d b) tenv se) ->
    down_step R X good covered is_let uses_of kept reads asks data.

(* ======================================================================== *)
(* 8. The [Let] of a binary primitive                                       *)
(* ======================================================================== *)

Record named_text : Prop := {
  (* The declared [simplify_named] runs as its text, at every defining
     expression and with every function for the bodies of functions. *)
  (* ASSUMED. Text: Simplify_named.v 399 to 425, with 104 to 397; the
     original: simplify/simplify_named.ml 317 to 333, with 69 to 250.
     MAY FAIL IF the text no longer follows the original (the Git blob in
     its head).
     Tested outside this tree (test 66): 24 defining expressions, none
     against it (both return the same bytes on each); a control (the
     text is given another defining expression) is seen on 24 of
     24. *)
  text_simplify_named :
    forall (dacc : DA.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
      (named : Named.t)
      (simplify_function_body :
         SimplifyPort.decl.Simplify_common.simplify_function_body),
      runs_as_text
        (SimplifyPort.decl.Simplify_named.simplify_named dacc pattern named
           simplify_function_body)
        (fun answer => answer)
        (SN.simplify_named dacc pattern named simplify_function_body)
}.

(* The terms that are a [Let] of a binary primitive of the model on two
   simples, at the kind of the results of the primitive. *)
Definition is_let_binary (e_m : expr) : Prop :=
  exists (x : variable) (prim_m : FlambdaPrimitiveModel.binary_primitive)
    (o1_m o2_m : simple) (b : expr),
    e_m
    = Let x (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
        (binary_term prim_m o1_m o2_m) b.

(* WHAT [Let.defining_expr] RETURNS, as the theorem of
   SimplifyNamedBinaryBindsFullySpec.v asks it: it is a primitive [prim]
   that reads as [prim_m], on two simples that read as [o1_m] and
   [o2_m] and that the environment knows at the normal mode; the types
   of the environment are well formed; the pattern binds the variable
   [xb]; and the two nests of that theorem hold of [dacc], the
   accumulator that goes to [simplify_named]. *)
Definition binary_named_asks (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (tenv : Typing_env.t) (pattern : SimplifyPort.decl.Bound_pattern.t)
    (xb : Bound_var.t) (x' : variable)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1_m o2_m : simple)
    (named : Named.t) : Prop :=
  exists (prim : P.binary_primitive) (o1 o2 : Simple.t) (dbg : Debuginfo.t),
    named = SimplifyPort.decl.Flambda.Prim (P.Binary prim o1 o2) dbg
    /\ binary_primitive_reads prim = Some prim_m
    /\ simple_reads R o1 o1_m
    /\ simple_reads R o2 o2_m
    /\ Typing_env.mem_simple (Some Name_mode.normal) tenv o1_m = true
    /\ Typing_env.mem_simple (Some Name_mode.normal) tenv o2_m = true
    /\ types_well_formed tenv
    /\ pattern_binds pattern xb
    /\ primitive_premises R X var_of good good dacc prim o1 o2 dbg xb tenv
         x' o1_m o2_m.

(* AFTER A RESULT, WHAT THE BODY ASKS, on the calls that the text
   makes: [SNR.dacc] returns an accumulator; the lifted constants are
   put back; the record of the data flow is mapped, whatever the
   function that it is mapped with is. Of the accumulator that goes
   to the body, UNDER EVERY ENVIRONMENT THAT IT READS AS, that keeps
   the environment before ([typing_env_kept]), with what may occur in
   terms ([terms_kept]), and that follows the [Let] with every list
   of outer places kept:
   [asks_body] holds (what the body asks of its own run). [cleared]
   is what [DA.get_and_clear_lifted_constants] returned. THE THEOREM
   OF SimplifyNamedBinaryBindsFullySpec.v GIVES ONE SUCH ENVIRONMENT;
   it does not name it, so the body is asked under every one. *)
Definition body_asks_after (R : readings)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (asks_body : DA.t -> Typing_env.t -> Prop)
    (cleared : DA.t * SimplifyPort.decl.Lifted_constant_state.t)
    (tenv : Typing_env.t) (x' : variable) (kind : flambda_kind) (d : named)
    (named_result : SNR.t) : Prop :=
  if_returns (SNR.dacc named_result)
    (fun dacc1 =>
       if_returns
         (SimplifyPort.decl.Downwards_acc.add_to_lifted_constant_accumulator
            None dacc1 (snd cleared))
         (fun dacc2 =>
            forall
              f : SimplifyPort.decl.Flow.Acc.t ->
                  M SimplifyPort.decl.Flow.Acc.t,
              if_returns
                (SimplifyPort.decl.Downwards_acc.map_flow_acc dacc2 f)
                (fun dacc3 =>
                   forall tenv' : Typing_env.t,
                     accumulator_reads R dacc3 tenv' ->
                     typing_env_kept tenv tenv' ->
                     terms_kept tenv tenv' ->
                     let_starts_all good good tenv x' kind d tenv' ->
                     asks_body dacc3 tenv'))).

(* WHAT THE [Let] OF A BINARY PRIMITIVE ASKS OF ITS RUN: [let_asks]
   with [binary_named_asks] of what [Let.defining_expr] returns in the
   place of what [simplify_named] returns, and with [body_asks_after]
   in the place of [after_named]. *)
Definition let_binary_asks (R : readings) (X : expr_readings)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop)
    (covered : expr -> Prop)
    (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (shown : SimplifyPort.decl.Flambda.Let.t ->
             SimplifyPort.decl.Bound_pattern.t ->
             SimplifyPort.decl.Flambda.Expr.t -> Prop)
    (asks : DA.t -> Typing_env.t ->
            (SimplifyPort.decl.Continuation.t -> handler_metadata) ->
            SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
    (dacc : DA.t) (tenv : Typing_env.t)
    (metadata_of : SimplifyPort.decl.Continuation.t -> handler_metadata)
    (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
    (prim_m : FlambdaPrimitiveModel.binary_primitive) (o1_m o2_m : simple)
    (b : expr) : Prop :=
  let kind := FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m in
  let d := binary_term prim_m o1_m o2_m in
  if_returns (SimplifyPort.decl.Flambda.Expr.descr term)
    (fun descr =>
       forall (le : SimplifyPort.decl.Flambda.Let.t)
         (pattern : SimplifyPort.decl.Bound_pattern.t)
         (body : SimplifyPort.decl.Flambda.Expr.t) (xb : Bound_var.t)
         (x' : variable) (b' : expr),
         descr = SimplifyPort.decl.Flambda.Let le ->
         shown le pattern body ->
         pattern = SimplifyPort.decl.Bound_pattern.Singleton xb ->
         bound_variable_reads var_of xb x' ->
         reads body b' ->
         FlambdaAlphaSpec.alpha_equivalent (Let x kind d b)
           (Let x' kind d b') ->
         covered b'
         /\ if_returns
              (SimplifyPort.decl.Downwards_acc
               .get_and_clear_lifted_constants dacc)
              (fun cleared =>
                 if_returns (SimplifyPort.decl.Flambda.Let.defining_expr le)
                   (fun named =>
                      binary_named_asks R X var_of good (fst cleared) tenv
                        pattern xb x' prim_m o1_m o2_m named
                      /\ forall
                           simplify_function_body :
                             SimplifyPort.decl.Simplify_common
                             .simplify_function_body,
                           if_returns
                             (SimplifyPort.decl.Simplify_named
                              .simplify_named (fst cleared) pattern named
                                simplify_function_body)
                             (fun answer =>
                                match answer with
                                | SimplifyPort.decl.Simplified_named
                                  .Simplified
                                    (SimplifyPort.decl.Or_invalid.Ok
                                       named_result, _) =>
                                  body_asks_after R good
                                    (fun dacc3 tenv' =>
                                       asks dacc3 tenv' metadata_of body b')
                                    cleared tenv x' kind d named_result
                                | _ => True
                                end)))).

(* The groups of claims are those of the theorem of
   SimplifyNamedBinaryBindsFullySpec.v (the last of them is
   [result_names], at the reading [U]), with [let_texts],
   [let_results] and [named_text]. The reading of the kept term is
   that of SimplifyResultBindsSpec.v ([result_term_reads R]). [kept]
   has the three hypotheses of the first statement and the three that
   the theorem takes. *)
Definition let_binary_down_step_statement : Prop :=
  forall (R : readings) (Q : result_readings) (X : expr_readings)
    (U : up_readings)
    (name_of : SimplifyPort.decl.Name.t -> option name)
    (var_of : SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    numbers R -> sets R -> lists -> makers R -> provers R ->
    comparisons R -> results Q -> result_makers R Q ->
    accumulator R -> physical_equality R -> unary_makers R ->
    texts X -> binding_texts X -> definitions R name_of var_of kind_of ->
    environments R name_of subkind_of -> result_flags -> alias_types R ->
    simples R -> primitive_texts X -> primitive_checks kind_of ->
    SimplifyPort.contracts.Port_monad.mk_ref_holds ->
    SimplifyPort.contracts.Port_monad.set_holds ->
    SimplifyPort.contracts.List.iter_is_its_text ->
    writes_no_reference -> library -> named_texts X -> named_results ->
    result_names R U -> let_texts X -> let_results X -> named_text ->
    forall (good : Typing_env.t -> static_env -> env -> Prop)
      (covered : expr -> Prop)
      (uses_of : DA.t -> SimplifyPort.decl.Continuation.t ->
                 list (Typing_env.t * list simple) -> Prop)
      (kept : DA.t -> DA.t -> Prop)
      (reads : SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
      (shown : SimplifyPort.decl.Flambda.Let.t ->
               SimplifyPort.decl.Bound_pattern.t ->
               SimplifyPort.decl.Flambda.Expr.t -> Prop)
      (asks : DA.t -> Typing_env.t ->
              (SimplifyPort.decl.Continuation.t -> handler_metadata) ->
              SimplifyPort.decl.Flambda.Expr.t -> expr -> Prop)
      (data : expr -> inner_data),
      let_reading var_of reads shown ->
      (forall dacc dacc' : DA.t,
         cue_of X dacc = cue_of X dacc' -> uses_kept uses_of dacc dacc') ->
      kept_refl kept -> kept_trans kept -> kept_by_let_calls kept ->
      kept_by_add_variable kept -> kept_by_map_denv X kept ->
      kept_by_merge_debuginfo kept ->
      (forall (dacc : DA.t) (tenv : Typing_env.t)
         (metadata_of :
            SimplifyPort.decl.Continuation.t -> handler_metadata)
         (term : SimplifyPort.decl.Flambda.Expr.t) (x : variable)
         (prim_m : FlambdaPrimitiveModel.binary_primitive)
         (o1_m o2_m : simple) (b : expr),
         asks dacc tenv metadata_of term
           (Let x
              (FlambdaPrimitiveLawsSpec.result_kind_of_binary_primitive prim_m)
              (binary_term prim_m o1_m o2_m) b) ->
         let_binary_asks R X var_of good covered reads shown asks dacc tenv
           metadata_of term x prim_m o1_m o2_m b) ->
      (forall (tenv : Typing_env.t) (x : variable) (kind : flambda_kind)
         (d : named) (b : expr) (se : SE.t),
         let_described R X var_of (result_term_reads R) good (data b) tenv x
           kind d b se ->
         data (Let x kind d b) tenv se) ->
      down_step R X good covered is_let_binary uses_of kept reads asks data.
