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

(* ON THE STATES OVER CODES. THE WALK OF ONE CALLER OF
   [try_to_reify], JOINED TO THE STATEMENT OF [try_to_reify]: WHAT
   FOLLOWS AT THE CALL THAT THE ARM OF A PRIMITIVE OF [simplify_named]
   MAKES, WHERE A CALLER GIVES THE REST OF THE START CONDITION. Two
   statements, proved (SimplifyNamedReifyBindsProofs.v).

   WHAT THE ARM GIVES AT THE CALL. The walk of the arm
   (SimplifyNamedReachSpec.v: [primitive_arm_reaches_reify]) starts
   at a state of record that holds the accumulator, the pattern, the
   primitive and the debugging information, and takes no claim, no
   law and no reading. Of a run of the arm that returns, where the
   declared test of the name mode did not return false and the
   result of [simplify_primitive] asks for reification, it gives the
   call of the DECLARED [try_to_reify]: a state of record [s1] that
   comes after the start of the arm and HOLDS THE ACCUMULATOR, THE
   BOUND VARIABLE AND THE KIND of the call, and the run of that call
   that returned. These are the two premises of
   [try_to_reify_binds_states] (SimplifyReifyBindsStatesSpec.v) that
   are of the states alone: the start has [ok], and it holds the
   inputs.

   THE WALK STOPS THERE: WHAT THE ARM DOES NOT GIVE. The accumulator
   of the call ([dacc1]) is the one that the DECLARED
   [simplify_primitive] answered. The walk knows of that function
   only that its call is in the list of record: what it answers is
   held. So, from its own premises, the arm gives NONE OF THE
   REMAINING CONDITIONS, of the readings and of the nest, that the
   statement of [try_to_reify] asks of its start (it does give that
   the state of the call has [ok] and holds the inputs):
   (1) that the typing environment of the text of [dacc1] reads, at
       the state of the call, as an environment of the model;
   (2) that this environment fits and has the model's variable in
       scope ([typing_env_fits], [in_scope_in_terms]);
   (3) that the variable of the bound variable reads as the model's
       variable from the states after the call's state;
   (4) the nest of premises on the calls of the text
       ([reify_binds_calls]), with the reading of the type found at
       its level of the find and "the equation keeps" at its last
       level;
   and it does not give
   (5) that the declared [try_to_reify] runs as its text: the
       statement of [try_to_reify] is of the text
       (lifting/Reification.v), and the arm calls the declared
       function.
   "DECLARED": [simplify_primitive] has a Rocq text among the files of
   Simplify's Rocq text (Simplify_primitive.v 153), but the arm does
   not call that text: it calls an OPAQUE DECLARATION, a name that
   Rocq is given with its type and no body, which extraction is
   meant to replace by the compiler's own function
   (decl/Simplify_primitive.v 27 to 28). Rocq knows nothing of what
   it does: no implementation of it is checked here. That the
   declaration and the text run alike is a claim of text of another
   unit ([text_simplify_primitive], SimplifyNamedBinaryBindsSpec.v);
   it is not taken here, and it would not by itself say what the
   text answers.

   ONE DEFINITION HAS (1) TO (4): [primitive_answer_gives_start]. IT
   IS A SUFFICIENT CONDITION THAT A STATEMENT ABOUT
   [simplify_primitive] COULD SUPPLY FOR THIS JOIN, of the
   accumulator [dacc1] that it answers at a state [s9]: a statement
   that concluded it would close this step. THE PROOF USES THIS
   INTERFACE; NOTHING SHOWS THAT IT IS NECESSARY, OR THE WEAKEST
   ONE, or the only one that a caller could give. For an
   environment [tenv1] and a variable [x_m] of the model, and the
   flag of the call, it says:
   - FITS AND IN SCOPE: [typing_env_fits tenv1] and
     [in_scope_in_terms tenv1 x_m];
   and, at EVERY state [s1] with [ok] that comes after [s9] and
   holds [dacc1], the bound variable and a kind that the DECLARED
   [P.result_kind'] answered of the primitive, THE START CONDITION
   OF THE UNIT ([reify_binds_start]), whose parts are:
   - THE READING OF THE TYPING ENVIRONMENT OF THE TEXT OF THE
     ACCUMULATOR: it reads at [s1] as [tenv1];
   - THE BOUND VARIABLE'S READING: from the states after [s1], the
     variable that [Bound_var.var] answers reads as [x_m];
   - THE NEST, from the states after [s1]; in it, THE READING OF THE
     TYPE FOUND (at the level of the find, [found_type_reads]: where
     the typing environment of that call reads as [tenv1] at the
     state of the call, its name reads there as the name of [x_m],
     and [tenv1] knows that name, the model's [find] gives the name
     a type in [tenv1] at the kind read, and the type that the
     compiler's [find] returned reads as it at the state after) and
     "THE EQUATION KEEPS" (at the last level, where [T.reify] answers
     another simple); and that nothing is lifted.
   THE PROOF USES THE DEFINITION AT ONE STATE, the state of the call
   of [try_to_reify]. It is asked of every such state because a
   statement about [simplify_primitive] has no name for that state: the
   arm makes other calls between the return of [simplify_primitive]
   and the call of [try_to_reify], and the walk says of the state of
   the call only what is in the definition's premises (it has [ok],
   it comes after [s9], it holds the three, and it is the state at
   which the declared [P.result_kind'] answered the kind; the run that
   answered it may have any fuel and any state of origin). THE KIND of
   the call is what the declared [P.result_kind'] answered of the
   primitive: the definition says nothing of it but that, so whoever
   gives the definition owes what ties that kind to the kind read at
   the find.
   THE STATEMENTS OF THIS FILE TAKE THAT DEFINITION AS A CONDITION FOR
   A CALLER TO GIVE, and (5) as a claim of text ([reification_text],
   SimplifyNamedPrimitiveBindsFullySpec.v, its one field
   [text_try_to_reify]). NOTHING HERE SHOWS THAT A CALL OF THE
   COMPILER HAS THE CONDITION, and no statement about
   [simplify_primitive] that concludes it is here: it is unproved
   of every actual caller in Simplify's text.

   WHAT IS CONCLUDED ([reify_call_binds]), with the readings of the
   state at which THE CALL OF [try_to_reify] RETURNED, not of the
   state or the answer of the arm: at the call that the arm
   makes, the state of the call is of the record, comes after the
   state where [simplify_primitive] returned, holds the accumulator,
   the bound variable and the kind; the declared [try_to_reify]
   returned a pair [out] at a state [s2]; AND, FOR EVERY ENVIRONMENT
   AND VARIABLE OF THE MODEL for which
   [primitive_answer_gives_start] holds of the answer of
   [simplify_primitive], the pair has [reified_binds]
   (SimplifyReifyBindsSpec.v) with the readings of [s2]. The first
   statement ([reify_called_binds]) is of the call ([reify_called]);
   the second ([primitive_arm_reify_binds]) is of the arm, from its
   start: its conclusion is that of [primitive_arm_reaches_reify]
   with [reify_call_binds] in the place of [reify_called]. IT IS OF
   [simplify_named0]; no joined statement is made of
   [simplify_named], which catches a fatal error.

   WHAT IS ASSUMED. The groups of [try_to_reify_binds_states], each
   in its form there ([reify_groups], below: the laws of the states,
   the two laws of the texts held, the law of the reading of a
   variable, the four claims of text, the nine claims of declared
   calls: 31 named fields), and ONE MORE CLAIM OF TEXT,
   [text_try_to_reify]: the declared [try_to_reify] and its text end
   alike with every fuel and from every state, with no guard. So 32
   named fields (18 laws, 9 claims of declared calls, 5 claims of
   text), and beside them the condition that the caller gives. THE
   COUNT IS BOOKKEEPING OF THESE STATEMENTS, not a count of every
   obligation. NOTHING OF IT IS PROVED OF THE COMPILER. The line of
   evidence of each is at its field, in its file; that of
   [text_try_to_reify] is in SimplifyNamedPrimitiveBindsFullySpec.v
   (a comparison at calls of the compiler's tests, reported there
   with its limits; this file adopts none of its counts).

   THE READING OF THE TYPE FOUND, IN THAT DEFINITION. The find of the
   nest is the compiler's [find] of the name of the bound variable,
   at the kind of the call, in the typing environment that
   [DE.typing_env] answers of what [DA.denv] answers of the
   accumulator that [simplify_primitive] answered. The level asks
   it of every return of that call from a state with [ok], after
   the state where the level before ended, that holds its
   arguments, with every fuel. So, for that part, a statement about
   [simplify_primitive] that supplied the definition would give, of
   the accumulator that it answers and of the kind that the
   declared [P.result_kind'] answers of the primitive: that in the
   model's environment [tenv1], where it knows the bound variable, the
   model's [find] gives the variable a type at that kind read; and
   that each such return of the compiler's [find], where its typing
   environment and its name read as [tenv1] and the name of the
   variable, gives a type that reads as that type at the state after.
   NEITHER "THE BOUND VARIABLE IS OF THE CURRENT UNIT" NOR "ITS NAME
   IS IN THE ENVIRONMENT'S OWN MAP" IS GIVEN BY THE ARM, and neither
   is a condition of these statements: each would be one sufficient
   way to keep that call of the compiler's [find] off its branch that
   does not check the kind (the head of
   SimplifyReifyBindsStatesSpec.v). The arm has a test that the typing
   environment knows the name, where the flag [check_invariants] is on
   (Simplify_named.v 197 to 210); the walk passes it as declared
   calls, with no reading, and the compiler's function of that test
   answers true for every variable of another unit that the
   environment's own map lacks (read: types/env/typing_env.ml 525 to
   550). That every arm of [simplify_primitive] adds the result
   variable to the environment was not read.

   REACH: NOT CLASSIFIED in the count of the section "Claims that do
   not hold of the compiler" of README.md. That section says: "A
   statement of these files that was added after that reading is not
   classified here."

   NOT SAID: that the arm returns; that the result of
   [simplify_primitive] asks for reification; anything where the run
   raises or is out of fuel; anything of what the arm does after the
   call. REACH IS NOT SHOWN: that the start of the arm is a state of
   record that holds its four values is not proved; the callers
   above the arm are not walked.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify and of its declarations, and writes
   out the body of none of them. Two of its definitions say again
   the two calls at the end of the arm ([P.result_kind'] and
   [try_to_reify], Simplify_named.v 231 and 232), and its last
   statement says again what SimplifyNamedReachSpec.v concludes of
   the arm, in the order of that text. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
Require SimplifyPort.lifting.Reification.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda_kind Flambda_primitive Or_invalid
  Reification Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyNamedPrimitiveBindsFullySpec SimplifyNamedReachSpec
  SimplifyReifyBindsStatesSpec.

(* THE GROUPS THAT THE STATEMENT OF [try_to_reify] TAKES, each in its
   form there, at the states of record: the laws of the states, the
   two laws of the texts held, the law of the reading of a variable,
   the four claims of text (two shared, two of that unit) and the
   nine claims of declared calls (six, two and one). ASSUMED, each. *)
Definition reify_groups (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : SimplifyPort.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view SimplifyPort.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> variable -> Prop) : Prop :=
  state_laws (record_states starts) Rs tc cr tn nr
    SimplifyPort.decl.Flambda2_types.alias_type_of
  /\ reify_text_held (record_states starts) Xs
  /\ reading_follows (record_states starts) Vs
  /\ (forall s : ocaml_state, value_text_claims (Xs s))
  /\ (forall s : ocaml_state, reify_text_claims (Xs s))
  /\ reification_ok (record_states starts) Rs Vs kind_of tc cr
  /\ name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of
  /\ equation_claims (record_states starts) Rs tnm nmr.

(* A SUFFICIENT CONDITION THAT A STATEMENT ABOUT [simplify_primitive]
   COULD SUPPLY FOR THIS JOIN (not shown necessary, nor the weakest),
   of the accumulator [dacc1] that it answers at the state [s9], for
   the bound variable [x] and the primitive [prim]: for the model's
   environment [tenv1] and variable [x_m] and the flag [allow] of the
   call, the environment fits and has the variable in scope; and at
   every state [s1] with [ok] that comes after [s9] and holds
   [dacc1], [x] and a kind that the declared [P.result_kind']
   answered of the primitive at a state before, THE START CONDITION OF
   [try_to_reify_binds_states] holds ([reify_binds_start]: the typing
   environment of the text of [dacc1] reads at [s1] as [tenv1]; the
   variable of [x] reads as [x_m] after [s1]; the nest, with the
   reading of the type found and "the equation keeps"). NOTHING HERE
   GIVES IT: it is a condition of the statements below. *)
Definition primitive_answer_gives_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : SimplifyPort.decl.Flambda_kind.t -> flambda_kind)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dacc1 : SimplifyPort.decl.Downwards_acc.t) (allow : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) : Prop :=
  in_scope_in_terms tenv1 x_m
  /\ typing_env_fits tenv1
  /\ forall (s1 : ocaml_state) (kind_c : SimplifyPort.decl.Flambda_kind.t),
       ok St s1 ->
       stays St s9 s1 ->
       held St s1 (dacc1, x, kind_c) ->
       (exists (n : nat) (s0 : ocaml_state),
          Port_monad.run
            (SimplifyPort.decl.Flambda_primitive.result_kind' prim) n s0
          = Returned kind_c s1) ->
       reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc1 x kind_c allow
         tenv1 x_m s1.

(* WHAT THE CALL OF THE DECLARED [try_to_reify] GIVES, with the fuel
   [n], after the state [s9] where [simplify_primitive] returned: the
   state [s1] of the call is of the record, holds the accumulator
   [dacc1], the bound variable [x] and the kind, and comes after
   [s9]; the call returned [out] at [s2]; and FOR EVERY ENVIRONMENT
   [tenv1] AND VARIABLE [x_m] OF THE MODEL FOR WHICH
   [primitive_answer_gives_start] HOLDS OF [dacc1] AT [s9], with the
   flag of the call, the pair returned has [reified_binds] with the
   readings of [s2]. *)
Definition reify_call_binds (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : SimplifyPort.decl.Flambda_kind.t -> flambda_kind)
    (s9 : ocaml_state) (n : nat)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (dacc1 : SimplifyPort.decl.Downwards_acc.t) : Prop :=
  exists (s1 : ocaml_state) (kind_c : SimplifyPort.decl.Flambda_kind.t)
    (allow : bool)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * SimplifyPort.decl.Downwards_acc.t)
    (s2 : ocaml_state),
    ok St s1
    /\ held St s1 (dacc1, x, kind_c)
    /\ stays St s9 s1
    /\ Port_monad.run
         (SimplifyPort.decl.Reification.try_to_reify dacc1 dbg1 term x
            kind_c allow) n s1
       = Returned out s2
    /\ forall (tenv1 : Typing_env.t) (x_m : variable),
         primitive_answer_gives_start St Rs Xs tnm nmr Vs kind_of prim x
           dacc1 allow tenv1 x_m s9 ->
         reified_binds (Rs s2) (Xs s2) x_m tenv1 term dacc1 out.

(* AT THE CALL: under the groups and the claim that the declared
   [try_to_reify] runs as its text, the call that [reify_called] says
   was made gives [reify_call_binds]. *)
Definition reify_called_binds_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : SimplifyPort.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view SimplifyPort.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> variable -> Prop),
    reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr ->
    reification_text ->
    forall (s9 : ocaml_state) (n : nat)
      (prim : SimplifyPort.decl.Flambda_primitive.t)
      (x : SimplifyPort.decl.Bound_var.t)
      (dbg1 : SimplifyPort.decl.Debuginfo.t)
      (term : SimplifyPort.decl.Simplified_named.t)
      (dacc1 : SimplifyPort.decl.Downwards_acc.t),
      reify_called (record_states starts) s9 n prim x dbg1 term dacc1 ->
      reify_call_binds (record_states starts) Rs Xs tnm nmr Vs kind_of s9 n
        prim x dbg1 term dacc1.

(* THE ARM, FROM ITS START: [simplify_named0] at a primitive, from a
   state of record that holds the accumulator, the pattern, the
   primitive and the debugging information. A run that returns
   passes what [primitive_arm_reaches_reify] says, with
   [reify_call_binds] at the call of [try_to_reify]. *)
Definition primitive_arm_reify_binds_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : SimplifyPort.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view SimplifyPort.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view SimplifyPort.decl.Simple.t N)
    (nr : N -> variable -> Prop),
    reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr ->
    reification_text ->
    forall (dacc : SimplifyPort.decl.Downwards_acc.t)
      (pattern : SimplifyPort.decl.Bound_pattern.t)
      (prim : SimplifyPort.decl.Flambda_primitive.t)
      (dbg : SimplifyPort.decl.Debuginfo.t)
      (sfb : SimplifyPort.decl.Simplify_common.simplify_function_body)
      (n : nat) (s s' : ocaml_state)
      (answer :
         SimplifyPort.decl.Simplified_named.or_rewritten
           (SimplifyPort.decl.Or_invalid.t
              SimplifyPort.decl.Simplify_named_result.t)),
      ok (record_states starts) s ->
      held (record_states starts) s (dacc, pattern, prim, dbg) ->
      Port_monad.run
        (SimplifyPort.Simplify_named.simplify_named0 dacc pattern
           (SimplifyPort.decl.Flambda.Prim prim dbg) sfb) n s
      = Returned answer s' ->
      mode_not_normal (record_states starts) s n pattern
      \/ exists (x : SimplifyPort.decl.Bound_var.t)
           (dbg1 : SimplifyPort.decl.Debuginfo.t)
           (r : SimplifyPort.decl.Simplify_primitive_result.t)
           (s9 : ocaml_state),
           pattern_variable n pattern x
           /\ primitive_called (record_states starts) s n prim x dbg1 r s9
           /\ forall (term : SimplifyPort.decl.Simplified_named.t)
                (dacc1 : SimplifyPort.decl.Downwards_acc.t),
                asks_reify r term dacc1 ->
                reify_call_binds (record_states starts) Rs Xs tnm nmr Vs
                  kind_of s9 n prim x dbg1 term dacc1.
