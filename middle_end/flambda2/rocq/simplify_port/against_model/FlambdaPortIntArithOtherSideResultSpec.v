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
   immediates, where one argument has ONE known number, the other is not
   known, and the call of the port's table on that number, if it
   returns, returns [The_other_side]: a result that is the term of the
   other argument. And that answer TOGETHER WITH the model's refinement
   of FlambdaPortIntArithOtherSideSpec.v, on one run.

   This file is to be reviewed: the reading of a result as the term that
   is a simple, the four new claims, and the seven statements. The
   proofs are in FlambdaPortIntArithOtherSideResultProofs.v. Read
   README.md of this folder and FlambdaPortIntArithOtherSideSpec.v
   first: this file uses its two definitions of the model's conclusions
   and the premises of its statements as they are, and exports it. This
   file follows no file of the compiler.

   WHAT THE FILE BEFORE THIS ONE LEFT OPEN. The two statements of
   FlambdaPortIntArithOtherSideSpec.v are about the port's table and the
   model's refinement, and they say nothing of what [simplify] returns.
   This file says what it returns, in a narrower case (one known
   number) and under four new claims. Its statements 1 to 5 are about
   the port alone: nothing of the model and no reading is in them.

   THE PORT'S SIDE: THE PATH. [Binary_arith_like.simplify] of
   Simplify_binary_primitive.v at the tagged immediates. Where the
   prover of one argument answers known numbers and the prover of the
   other does not know, [simplify] gives the declared fold of the set of
   known numbers a function that asks the table about the number that
   it is given, and puts a possible result into a set
   ([simplify_only_one_side_known]). For the answer [The_other_side]
   the possible result is [Simple other_side], the other argument.
   Then [simplify_check_possible_results] looks at the set. On the set
   of the one element [Simple s] the port's text of it does this:
   - the set is not empty, and its one element is [Simple s] (the
     port's own functions on its own list: Rocq computes them);
   - a call of the declared [Named.create_simple s], of which the value
     is not used on this path;
   - the declared [List.filter_map] over the set, with the function
     that keeps the elements that are numbers ([Exactly]): on this set
     it should return the empty list;
   - the declared [List.length] of the set and of that list: they
     should be 1 and 0. They are compared. IF THEY WERE EQUAL the port
     would take another way: a set of numbers made by a declared
     function, and a term that may be a constant. So the path turns on
     what the two declared list functions return;
   - the type of the result variable, by the declared [T.alias_type_of]
     and [DA.add_variable]: nothing is needed of them;
   - the term: the declared [Named.create_simple s], and the declared
     [SPR.create] of what it returns.
   THE PORT'S SET OF POSSIBLE RESULTS IS A LIST (the head of the ported
   file says why). The set of the one element [Simple s] is written
   here as the list of that one element.

   A RESULT THAT IS THE TERM OF A SIMPLE ([is_simple_result s r]) IS
   DEFINED, not chosen by the reader: decl/ has the type of the results
   as an inductive type and two records. [r] is the term of [s] if it is
   [Simplified] of a record whose [simplified_named] is [Ok] of a record
   whose [named] is [Simple s], BY EQUALITY in the compiler's type
   [Simple.t]. An Invalid result is not such a term, and a [Rewritten]
   one is not. The definition says nothing of the two other fields of
   the first record ([try_reify], the [dacc] that comes back) nor of
   the two other fields of the second (the cost, the free names).

   THE FOUR NEW CLAIMS, each a named proposition and a premise, and none
   a theorem. WHAT EVIDENCE EACH HAS, AND ITS BOUND.
   - [create_simple_is_simple]: the declared [Named.create_simple s],
     if it returns, returns the named [Simple s]. A claim about the
     compiler. EVIDENCE: READ. The compiler's
     middle_end/flambda2/terms/flambda.ml, in its module [Named], has
     the function as one line that applies the constructor [Simple]
     to its argument (line 1398 of that file, as this tree has it). A
     reading of that line; no tool compares.
   - [create_of_simple_is_simple]: the declared [SPR.create] of the
     named [Simple s], if it returns, returns a result that is the term
     of [s]. A claim about the compiler; nothing is said of [SPR.create]
     on another named. EVIDENCE: TWO CONDITIONAL FACTS ABOUT TWO
     COMPONENTS, statements 4 and 5 of this file, which the Proofs file
     proves. 4 is about the port's text of [create] and HAS A PREMISE
     OF ITS OWN, on the DECLARED [Simplified_named.create]: the port's
     text keeps what that function makes. 5 is about ANOTHER CARRIER,
     the port's text of [Simplified_named.create]: of the named
     [Simple s] it makes a record whose [named] is [Simple s]. THE TWO
     DO NOT MAKE THE CLAIM, AND IT IS NOT PROVED OF A COMPOSED TEXT. 5
     does not discharge the premise of 4: the port's text of [create]
     is over a record of its own and calls the DECLARED
     [Simplified_named.create], and the port's text of that function is
     over a type and a record of its own. And nothing says that a
     declared function is its ported text.
   - [filter_map_of_none]: the declared [List.filter_map], with a
     function that IS [ret None] on every element of the list, returns
     the empty list if it returns. A claim about the standard library
     of OCaml; nothing is said of it with another function. A
     RESTRICTED FORM THAT IS ENOUGH HERE: its premise on the function
     is an equality with [ret None], which asks more of the function
     than that each call, if it returns, returns [None].
   - [length_is_length]: the declared [List.length], if it returns,
     returns the length of the list. A claim about the standard library
     of OCaml.
     EVIDENCE OF THESE TWO: READ, WITH A BOUND. What was read is the
     text of the two functions in THIS TREE's stdlib/list.ml (its
     lines 25 to 29, the length; 283 to 288, the filter). BUT
     decl/List.v declares the names from the compiled interface of the
     standard library of THE OCAML THAT BUILT THE COMPILER, and not from
     this tree's stdlib/ (the head of that file, and the last section
     of PROVENANCE.md of the port). So the evidence is a reading of this
     tree's text of the two functions. The text of the library that a
     given build links was not read.

   WHAT IS STATED.
   1. THE KERNEL ([check_of_one_simple_statement]). Under the four
      claims: the port's [simplify_check_possible_results] at the tagged
      immediates, on the set of the one element [Simple s], if it
      returns, returns a result that is the term of [s]. For every [s],
      every value of the variables of [simplify] that it takes, and ANY
      function in the place of [result_invalid]: the path does not call
      it.
   2. [gives_other_side_right_known_statement]. Under the four claims
      and the rule of the fold for the list of ONE number [c]: where the
      prover of the left argument does not know, the prover of the
      right answers the set [nums], and the call of [op_lhs_unknown] on
      [c], if it returns, returns [The_other_side] (THE CASE, six
      premises): if [simplify] returns, its result is the term of
      [arg1].
   3. [gives_other_side_left_known_statement]. The mirror: the left
      argument has the one known number, the table is [op_rhs_unknown],
      and the result is the term of [arg2].
   4. [ported_create_keeps_statement]. The port's text of
      [Simplify_primitive_result.create], for every property [R] of a
      record. IT HAS A PREMISE OF ITS OWN: for every machine width,
      what the DECLARED [Simplified_named.create] returns of the named,
      if it returns, has [R]. Then the port's text, if it returns,
      returns [Simplified] of a record whose [simplified_named] is [Ok]
      of a record that has [R]. So it is not a theorem about a maker
      with no condition: it says that the port's text keeps what the
      declared maker makes. None of the four new claims is a premise
      of it.
   5. [ported_named_of_simple_statement]. The port's text of
      [Simplified_named.create]: of the named [Simple s], if it
      returns, it returns a record whose [named] is [Simple s]. No
      premise, and none of the four new claims. IT IS ABOUT ANOTHER
      CARRIER than the premise of 4: the ported
      [Simplified_named.create] and the record of its own file, where
      the premise of 4 is about the declared function and the declared
      record. It does not discharge that premise.
   6. BOTH TOGETHER ([both_other_side_right_known_statement]). Under
      the premises of 2 AND those of the first statement of
      FlambdaPortIntArithOtherSideSpec.v at the list of the one number
      [c], and for a reading of a simple that the reader gives
      ([simple_reads], below): if [simplify] returns [r], then [r] is
      the term of [arg1], AND the model's [Let] of the operation on
      [arg1_m] and [arg2_m] refines the [Let] of [Simple arg1_m] under
      [tenv], where [arg1_m] reads [arg1] and [arg2_m] reads [arg2].
   7. [both_other_side_left_known_statement]. The mirror, with the term
      of [arg2] and the [Let] of [Simple arg2_m].

   IN 2, 3, 6 AND 7 THE RESULT OF THE RUN IS LOOKED AT. That is the
   difference from the file before this one, where a run that returns
   is there only for the calls before the fold and the fold. Here the
   statement says what the run returns.

   ONE KNOWN NUMBER, AND WHY. The rule of the fold is given for the list
   of the one number [c]. WHAT THE PORT'S [add] COMPUTES: on the EMPTY
   set, [add] of [Simple other_side] is the set of that one element,
   and it calls nothing: no comparison. On a set that has [Simple
   other_side] already, [add] of it would compare the element with
   itself by the DECLARED [Simple.compare]; if that did not return 0
   the set would have two elements. Of a set of two elements the
   port's text of the check gives [original_term] to the declared
   [SPR.create], and no contract here says what that maker returns of
   an arbitrary term. So a statement for two known numbers that both
   have the answer [The_other_side] would need more: a claim that the
   comparison of a simple with itself returns 0 would be enough, and
   it is not stated. In the port's table each line with
   [The_other_side] is for one number (the list is in the head of the
   file before this one; it is a reading of the port's text).
   WHAT THE RULE GIVES FOR ONE NUMBER: of a fold that returns, the
   accumulator has the invariant for a list that is [c] in some order,
   and that is the list of [c] itself. It does not say that the set
   [nums] has one number, that the step was called once, nor which
   calls of the table the fold made. THE INVARIANT OF THE PROOF is for
   ANY list seen, as the rule asks, and not only for the lists that a
   fold of [c] sees: nothing seen, the accumulator is the empty set;
   one number seen, it is the set of the one element [Simple
   other_side]; two or more seen, nothing is said. A step keeps it.
   From nothing seen: the number is [c]; if its call of the table
   returns, the answer is [The_other_side] (THE CASE), and [add] on
   the empty set computes that set. From one or more seen: there is
   nothing to show, so no claim about the comparison is needed.

   BOTH TOGETHER: WHAT 6 AND 7 SAY, AND WHAT THEY DO NOT.
   [simple_reads n s s_m] is a THIRD RELATION OF THE READING, between a
   [Simple.t] of the compiler and a simple of the model, at the same
   numbering as [env_reads] and [type_reads]. It is a variable: nothing
   is assumed of it, and the reading that is meant is not in Rocq.
   - WHAT A READING OF A SIMPLE WOULD BE. A simple of the model is a
     variable, a symbol or a constant, and it has no coercion ([simple]
     of terms/FlambdaModel.v of the model). The reading that is meant
     is the function [simple_to_model] of the converter of the model's
     tests (middle_end/flambda2/tests/semantics/types/type_converter.ml,
     with the numbering of names of model_names.ml, in OCaml). What
     its text shows to a reader: a variable or a symbol goes to its
     number under the numbering of names; a constant goes to the
     model's constant, constructor for constructor, and the string of
     a poison constant is dropped; a [Simple.t] with a coercion that is
     not the identity is refused, so UNDER THAT CONVERTER it has no
     reading. The converter is OCaml of the model's tests: trusted, and
     not verified. It is named here as what is meant. NOTHING HERE TIES
     [simple_reads] TO IT. No statement says that the relation is that
     function. The relation of the statements is any relation: no
     premise keeps it from relating a [Simple.t] that has a coercion.
   - THE SAME NUMBERING AS THE ENVIRONMENT. By the model's definitions
     ([argument_type] of deprecated/simplify/FlambdaSimplifyPrimitivesSpec.v,
     with [mem_simple] and [mem] of types/env/FlambdaTypingEnv.v), a simple
     has [argument_type] under [tenv] only if the model's [mem_simple]
     at the normal name mode is true of it. Of a constant it always is;
     of a variable only if [tenv] binds it with a name mode of at least
     the normal one; of a symbol only if it is among the defined
     symbols of [tenv]. THE NAME MODE THERE IS THE SCOPED ONE
     ([scoped_name_mode] of types/env/FlambdaBindingTime.v of the
     model): a variable that [tenv] bound at
     [Binding_time.earliest_var] or later, and before its minimal
     binding time, is out of scope and counts at the mode for types,
     whatever mode it was bound with. An earlier binding time keeps
     its mode. The model's condition [binding_times_in_range]
     (types/env/FlambdaTypingEnvInvariantSpec.v) excludes one for
     every variable of the environment; it is not a premise here. The
     test [mem_simple] is a part of the premise [argument_type]: a
     reading does not give it. So a reading of a simple means
     something only under the same numbering of names as the reading
     of the environment and of the types. The one [n] of the three
     relations records that this is meant, and proves no coherence.
   - WHAT IT IS THERE FOR. The first statement of the file before this
     one is for ANY two simples of the model that have the two model
     types. 6 is for EVERY two simples that the relation relates to the
     two arguments of [simplify]. It is a relation and not a function:
     it may give an argument no simple, or more than one. So 6 has, in
     one sentence, the term that the port returns ([arg1]) and the
     model's target (the [Let] of a simple that reads [arg1]). Each
     instance of 6 has ONE [arg1_m], in the source and in the target of
     the refinement.
   - THE PROOF DOES NOT USE THE TWO PREMISES [simple_reads]. 6 follows
     from 2 and from the first statement of the file before this one on
     one run. Without the two premises the statement would be stronger.
     They say which simples of the model it is about, and no more.
   - IT IS NOT A THEOREM THAT THE COMPILER'S REWRITING IS RIGHT. Nothing
     ties [simple_reads] to [type_reads] or to the model's
     [argument_type]: that a simple that reads [arg1] has the model
     type that reads [arg1_ty] is a premise ([argument_type]), and not
     a consequence of the reading. The [Let] is of the model: nothing
     says that it is a reading of the term that the compiler had, nor
     of the one that it builds from the result. With a relation that
     relates nothing, 6 says nothing.
   - EVERY LIMIT OF THE MODEL'S HALF IS A LIMIT OF 6 AND 7.
     FIRST: NOTHING OF A STATE THAT SATISFIES THE ENVIRONMENT ONLY WITH
     POISON EXEMPT. The model's conclusion is about the states of the
     model's machine that satisfy [tenv] STRICTLY (the model's decision
     D26). Strict is not free of poison: a name may hold poison where
     its type has it. WHERE IT IS: the head of
     FlambdaPortIntArithOtherSideSpec.v has a summary of this limit and
     a pointer; the model's own words are in the head of
     FlambdaPortIntArithInvalidTermSpec.v.
     THEN: what is asked of the types of the environment
     ([types_well_formed tenv], the model's decision D32). WHERE IT IS:
     the head of FlambdaPortIntArithOtherSideSpec.v, at WHAT STAYS,
     with a pointer to FlambdaPortIntArithInvalidTermSpec.v at
     [well_formed_input].
     AND: the 64-bit target, and the four things that are kept apart.
     WHERE THEY ARE: the head of FlambdaPortIntArithOtherSideSpec.v, at
     WHAT IS NOT SAID.

   WHAT IS ASSUMED, each a premise and none a theorem.
   - THE READER CHOOSES: in 2 and 3, the machine width, [nums], [c]; in
     6 and 7 also the numbering, the three relations and [n], [value],
     [compatible], and the model's [tenv], two types and two simples.
   - CLAIMS THAT ARE NOT PROVED. NEW HERE: the four above (in 1, 2, 3,
     6, 7; 4 and 5 have none of the four, and 4 has the premise of its
     own that is said above). Of the files before: the rule of the
     fold, for the list of
     [c] (in 2, 3, 6, 7); in 6 and 7 also the four contracts of the
     table and the clause [known_result_covers] of the prover's
     contract, for the list of [c].
   - THE PREMISES THAT SELECT THE CASE: six, as in the file before this
     one, the sixth for the one number [c]. Each says what one call
     returns IF IT RETURNS, for every state and every fuel, and holds
     of a call that never returns. No theorem here says which inputs of
     [simplify] are in the case.
   - IN 6 AND 7, A CONDITION ON WHAT THE READER GIVES ([c] is
     compatible; the inputs are related at [n]) AND THE PREMISES OF THE
     MODEL ([argument_type] twice, [types_well_formed tenv]), as in the
     file before this one.
   NOT ASSUMED IN 1, 2 AND 3: the four contracts of the table. The
   premise of the case says what the table returns; what that answer
   means for the numbers is not needed to say what [simplify] returns.

   WHAT IS NOT SAID.
   - NOT THAT [simplify] RETURNS, and not which runs take the case.
   - NOT THE CONVERSE: 2 and 3 do not say that a result that is the
     term of a simple comes from this case. It does not: [simplify]
     also returns such a term where every known number gives one and
     the same number (the head of the file before this one).
   - NOTHING OF THE TYPE THAT THE RESULT VARIABLE GETS, of the [dacc]
     that comes back, of [try_reify], of the cost or of the free names.
   - NOT MORE THAN ONE KNOWN NUMBER, not the other answers of the table,
     and not the case with [Invalid] among the answers.
   - NOT THAT A DECLARED FUNCTION IS ITS PORTED TEXT (4 and 5), and not
     that the library that a build links is this tree's text.
   - FOUR THINGS, KEPT APART (of 6 and 7), as in the file before this
     one: the conditional theorem, yes; that related inputs exist, not
     shown; that the premises hold together with calls that return, not
     shown; that the relations are the converter and the replay of the
     model's tests, not shown.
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
Require SimplifyPort.Simplify_binary_primitive
  SimplifyPort.Simplify_primitive_result SimplifyPort.Simplified_named.
From SimplifyPort.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive List
  Number_adjuncts Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_system.
From SimplifyPortAgainstModel Require Export
  FlambdaPortIntArithOtherSideSpec.
Import ListNotations.

Local Open Scope Z_scope.

(* THE NAMES. [Tagged_arith] is the port's module of the tagged
   immediates and [Possible_result] its possible results; [SPR], [DA],
   [DE], [K], [T], [Named] are modules of decl/; [P], [Tagged], [Num]
   are of FlambdaPortIntArithTableSpec.v: the short names of the files
   before. Two files of the port and two of decl/ have the names
   [Simplified_named] and [Simplify_primitive_result]: each is written
   here with its library, [SimplifyPort] for the ported text and
   [SimplifyPort.decl] for the declared entries. *)

(* ======================================================================== *)
(* A result that is the term of a simple                                    *)
(* ======================================================================== *)

(* A result of the simplification of a primitive is the term of the
   simple [s] if it is [Simplified] of a record whose [simplified_named]
   is [Ok] of a record whose [named] is [Simple s], BY EQUALITY in
   [Simple.t]. A definition on the constructors of decl/: an Invalid
   result and a [Rewritten] one are not such a term. *)
Definition is_simple_result (s : Simple.t) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      SimplifyPort.decl.Simplified_named.named sn
      = SimplifyPort.decl.Simplified_named.Simple s
    | SimplifyPort.decl.Or_invalid.Invalid => False
    end
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  end.

(* ======================================================================== *)
(* The four new claims                                                      *)
(* ======================================================================== *)

(* A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED: the declared
   [Named.create_simple], if it returns, returns the named [Simple] of
   its argument. *)
Definition create_simple_is_simple : Prop :=
  forall s : Simple.t,
    if_returns (Named.create_simple s)
      (fun named => named = SimplifyPort.decl.Flambda.Simple s).

(* A CLAIM ABOUT THE COMPILER THAT IS NOT PROVED: the declared
   [SPR.create] of the named [Simple s], if it returns, returns a result
   that is the term of [s]. Nothing is said of it on another named. *)
Definition create_of_simple_is_simple : Prop :=
  forall (s : Simple.t) (try_reify : bool) (dacc : DA.t),
    if_returns
      (SPR.create (SimplifyPort.decl.Flambda.Simple s) try_reify dacc)
      (is_simple_result s).

(* A CLAIM ABOUT THE STANDARD LIBRARY OF OCAML THAT IS NOT PROVED: the
   declared [List.filter_map], with a function that is [ret None] on
   every element of the list, returns the empty list if it returns.
   Nothing is said of it with another function. *)
Definition filter_map_of_none : Prop :=
  forall (A B : Type) (f : A -> M (option B)) (l : list A),
    (forall a : A, In a l -> f a = ret None) ->
    if_returns (SimplifyPort.decl.List.filter_map f l) (fun r => r = []).

(* A CLAIM ABOUT THE STANDARD LIBRARY OF OCAML THAT IS NOT PROVED: the
   declared [List.length], if it returns, returns the length of the
   list. *)
Definition length_is_length : Prop :=
  forall (A : Type) (l : list A),
    if_returns (SimplifyPort.decl.List.length l)
      (fun n => n = Z.of_nat (Datatypes.length l)).

(* ======================================================================== *)
(* 1. The kernel: the set of the one element [Simple s]                     *)
(* ======================================================================== *)

(* The port's [simplify_check_possible_results] at the tagged
   immediates, on the set of the one element [Simple s] (the port's set
   is a list). Under the four claims: if it returns, its result is the
   term of [s]. The eight parameters before the set are the variables
   of [simplify] that the port's definition takes; [result_invalid] is
   ANY function. *)
Definition check_of_one_simple_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (op : P.binary_int_arith_op) (dacc : DA.t)
    (original_term : Named.t) (dbg : Debuginfo.t)
    (result_var : Bound_var.t) (denv : DE.t) (kind : K.t)
    (result_invalid : unit -> M SPR.t) (s : Simple.t),
    if_returns
      (Tagged_arith.simplify_check_possible_results op dacc original_term
         dbg result_var denv kind result_invalid
         [Possible_result.Simple s])
      (is_simple_result s).

(* ======================================================================== *)
(* 2 and 3. What [simplify] returns in the case                             *)
(* ======================================================================== *)

(* [simplify] of the port's [Binary_int_arith_tagged_immediate], where
   the right argument has the ONE known number [c], the left is not
   known, and the call of [op_lhs_unknown] on [c], if it returns,
   returns [The_other_side]. If [simplify] returns, its result is the
   term of [arg1]. Nothing of the model and no reading is here. The rule
   of the fold is for the list of the one number. *)
Definition gives_other_side_right_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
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
      if_returns (Tagged.op_lhs_unknown machine_width op c)
        (fun a =>
           a = SimplifyPort.Simplify_binary_primitive.The_other_side) ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (is_simple_result arg1).

(* The mirror: the left argument has the one known number [c], the right
   is not known, and the call of [op_rhs_unknown] on [c], if it returns,
   returns [The_other_side]. The result is the term of [arg2]. *)
Definition gives_other_side_left_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (machine_width : Target_system.Machine_width.t)
    (nums : Num.Set_.t) (c : Num.t),
    fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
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
      if_returns (Tagged.op_rhs_unknown machine_width op c)
        (fun a =>
           a = SimplifyPort.Simplify_binary_primitive.The_other_side) ->
      if_returns
        (SimplifyPort.Simplify_binary_primitive
           .Binary_int_arith_tagged_immediate.simplify op dacc
           original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
        (is_simple_result arg2).

(* ======================================================================== *)
(* 4 and 5. What the ported texts of the two makers have                    *)
(* ======================================================================== *)

(* The port's text of [Simplify_primitive_result.create] (over the record
   of that file). For every property [R] of a record: if the declared
   [Simplified_named.create] of the named, where it returns, returns a
   record that has [R], then the port's text, where it returns, returns
   [Simplified] of a record whose [simplified_named] is [Ok] of a record
   that has [R]. *)
Definition ported_create_keeps_statement : Prop :=
  forall (R : SimplifyPort.decl.Simplified_named.t -> Prop)
    (named : Named.t) (try_reify : bool) (dacc : DA.t),
    (forall machine_width : Target_system.Machine_width.t,
       if_returns
         (SimplifyPort.decl.Simplified_named.create machine_width named) R) ->
    if_returns
      (SimplifyPort.Simplify_primitive_result.create named try_reify dacc)
      (fun r =>
         match r with
         | SimplifyPort.decl.Simplified_named.Simplified simplified =>
           match
             SimplifyPort.Simplify_primitive_result.simplified_named
               simplified
           with
           | SimplifyPort.decl.Or_invalid.Ok sn => R sn
           | SimplifyPort.decl.Or_invalid.Invalid => False
           end
         | SimplifyPort.decl.Simplified_named.Rewritten _ => False
         end).

(* The port's text of [Simplified_named.create] (Simplified_named.v, over
   the inductive type and the record of that file): of the named
   [Simple s], if it returns, it returns a record whose [named] is
   [Simple s]. No premise. *)
Definition ported_named_of_simple_statement : Prop :=
  forall (machine_width : Target_system.Machine_width.t) (s : Simple.t),
    if_returns
      (SimplifyPort.Simplified_named.create machine_width
         (SimplifyPort.decl.Flambda.Simple s))
      (fun sn =>
         SimplifyPort.Simplified_named.named sn
         = SimplifyPort.Simplified_named.Simple s).

(* ======================================================================== *)
(* 6 and 7. Both together: the port's answer and the model's refinement     *)
(* ======================================================================== *)

(* The premises of 2 and those of [term_other_side_right_known_statement]
   at the list of the one number [c], with a third relation of the
   reading, [simple_reads], between a [Simple.t] of the compiler and a
   simple of the model. If [simplify] returns [r]: [r] is the term of
   [arg1], AND the model's [Let] of the operation on [arg1_m] and
   [arg2_m] refines the [Let] of [Simple arg1_m] under [tenv], where
   [arg1_m] reads [arg1] and [arg2_m] reads [arg2]. The proof does not
   use the two premises [simple_reads]. *)
Definition both_other_side_right_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* THE PROVER, for the same [value] and [nums], and the list of
         [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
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
        if_returns (Tagged.op_lhs_unknown machine_width op c)
          (fun a =>
             a = SimplifyPort.Simplify_binary_primitive.The_other_side) ->
        (* THE READING, at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type)
          (arg1_m arg2_m : FlambdaModel.simple),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          simple_reads n arg1 arg1_m ->
          simple_reads n arg2 arg2_m ->
          (* THE MODEL'S PREMISES. *)
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
          if_returns
            (SimplifyPort.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun r =>
               is_simple_result arg1 r
               /\ model_let_is_its_first_argument tenv op arg1_m arg2_m).

(* The mirror: the left argument has the one known number [c]. The
   result is the term of [arg2], and the model's [Let] refines the [Let]
   of [Simple arg2_m]. *)
Definition both_other_side_left_known_statement : Prop :=
  create_simple_is_simple ->
  create_of_simple_is_simple ->
  filter_map_of_none ->
  length_is_length ->
  forall (numbering : Type)
    (env_reads :
       numbering -> T.Typing_env.t -> FlambdaTypingEnv.Typing_env.t -> Prop)
    (type_reads :
       numbering -> T.t -> FlambdaTypeGrammar.flambda_type -> Prop)
    (simple_reads : numbering -> Simple.t -> FlambdaModel.simple -> Prop)
    (n : numbering)
    (machine_width : Target_system.Machine_width.t)
    (value : Num.t -> Z) (compatible : Num.t -> Prop),
    zero_is_0 machine_width value compatible ->
    one_is_1 machine_width value compatible ->
    minus_one_is_m1 machine_width value compatible ->
    equal_is_equality value compatible ->
    forall (nums : Num.Set_.t) (c : Num.t),
      fold_visits Num.t Num.Set_.t (@Num.Set_.fold) nums [c] ->
      compatible c ->
      (* THE PROVER, for the same [value] and [nums], and the list of
         [c]. *)
      known_result_covers numbering env_reads type_reads n value nums
        [c] ->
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
        if_returns (Tagged.op_rhs_unknown machine_width op c)
          (fun a =>
             a = SimplifyPort.Simplify_binary_primitive.The_other_side) ->
        (* THE READING, at [n]. *)
        forall (tenv : FlambdaTypingEnv.Typing_env.t)
          (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type)
          (arg1_m arg2_m : FlambdaModel.simple),
          env_reads n te tenv ->
          type_reads n arg1_ty ty1_m ->
          type_reads n arg2_ty ty2_m ->
          simple_reads n arg1 arg1_m ->
          simple_reads n arg2 arg2_m ->
          (* THE MODEL'S PREMISES. *)
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m ->
          FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m ->
          FlambdaTypingEnvInvariantSpec.types_well_formed tenv ->
          if_returns
            (SimplifyPort.Simplify_binary_primitive
               .Binary_int_arith_tagged_immediate.simplify op dacc
               original_term dbg arg1 arg1_ty arg2 arg2_ty result_var)
            (fun r =>
               is_simple_result arg2 r
               /\ model_let_is_its_second_argument tenv op arg1_m arg2_m).
