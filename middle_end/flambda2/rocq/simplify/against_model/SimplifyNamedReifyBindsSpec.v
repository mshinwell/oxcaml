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

(* The two theorems here, proved in SimplifyNamedReifyBindsProofs.v, are
   about the call of [try_to_reify] that the arm of [simplify_named0]
   (Simplify_named.v) makes for a primitive. README.md explains the terms
   reading, contract, model and Rocq text of Simplify. The theorems are
   stated over the states of record ([record_states],
   SimplifyTextCallsSpec.v): the states reachable from the supplied starts
   by calls in [list_of_record]. [ok] is a property of a state, [held] of
   a state and a value, and [stays St s s'] says that [s'] is [s] or comes
   after it. The readings [Rs], [Xs] and [Vs] depend on the state.

   - [reify_called_binds]: if [reify_called] holds, there is a return of
     the declared [try_to_reify] whose pair satisfies [reified_binds]
     (SimplifyReifyBindsSpec.v) for every model environment and variable
     for which [primitive_answer_gives_start] holds.
   - [primitive_arm_reify_binds]: a run of the arm that returns gives what
     [primitive_arm_reaches_reify] gives, with [reify_call_binds] in place
     of [reify_called].

   Both theorems assume [reify_groups], the groups that
   [try_to_reify_binds_states] (SimplifyReifyBindsStatesSpec.v) assumes,
   and [reification_text]: the declared [try_to_reify] runs as its text,
   lifting/Reification.v. To obtain [reified_binds] for a particular
   environment and variable, the caller can supply
   [primitive_answer_gives_start]. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named.
Require Simplify.lifting.Reification.
From Simplify.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda_kind Flambda_primitive Or_invalid
  Reification Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Export
  SimplifyNamedPrimitiveBindsFullySpec SimplifyNamedReachSpec
  SimplifyReifyBindsStatesSpec.

(* The groups that [try_to_reify_binds_states] assumes, each in its form
   there: laws of the states and the readings, claims about declared
   calls, and four claims comparing declared calls with their texts,
   which apply at every state. *)
Definition reify_groups (starts : run_start -> Prop)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : Simplify.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view Simplify.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> variable -> Prop) : Prop :=
  state_laws (record_states starts) Rs tc cr tn nr
    Simplify.decl.Flambda2_types.alias_type_of
  /\ reify_text_held (record_states starts) Xs
  /\ reading_follows (record_states starts) Vs
  /\ (forall s : ocaml_state, value_text_claims (Xs s))
  /\ (forall s : ocaml_state, reify_text_claims (Xs s))
  /\ reification_ok (record_states starts) Rs Vs kind_of tc cr
  /\ name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of
  /\ equation_claims (record_states starts) Rs tnm nmr.

(* This is a condition on the accumulator [dacc1] that [simplify_primitive]
   returns at [s9]. [in_scope_in_terms tenv1 x_m] and
   [typing_env_fits tenv1] hold, and [reify_binds_start] holds at every
   state [s1] after [s9] with [ok] that holds [dacc1], [x] and a kind that
   the declared [P.result_kind'] returns for [prim], ending at [s1]. It is
   asked at every such state because a statement about
   [simplify_primitive] cannot name the state of the call. *)

(* CR-someday mshinwell: No statement about [simplify_primitive] concludes
   [primitive_answer_gives_start], which needs [found_type_reads] at each
   eligible return of [find] (SimplifyReifyBindsStatesSpec.v). The arm's
   test that the typing environment knows the name, made where invariants
   are checked, does not keep [find] off its branch that does not check
   the kind: that test answers true for a variable of another unit that
   the environment's own map lacks (types/env/typing_env.ml, lines 525 to
   550). *)
Definition primitive_answer_gives_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {ND : Type} (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : Simplify.decl.Flambda_kind.t -> flambda_kind)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dacc1 : Simplify.decl.Downwards_acc.t) (allow : bool)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) : Prop :=
  in_scope_in_terms tenv1 x_m
  /\ typing_env_fits tenv1
  /\ forall (s1 : ocaml_state) (kind_c : Simplify.decl.Flambda_kind.t),
       ok St s1 ->
       stays St s9 s1 ->
       held St s1 (dacc1, x, kind_c) ->
       (exists (n : nat) (s0 : ocaml_state),
          Port_monad.run
            (Simplify.decl.Flambda_primitive.result_kind' prim) n s0
          = Returned kind_c s1) ->
       reify_binds_start St Rs Xs tnm nmr Vs kind_of dacc1 x kind_c allow
         tenv1 x_m s1.

(* This is what the call of the declared [try_to_reify] gives, at the fuel
   [n], after the state [s9] at which [simplify_primitive] returns. The
   state [s1] of the call has [ok], holds [dacc1], [x] and the kind, and
   comes after [s9]. The call returns [out] at [s2], and [out] has
   [reified_binds] with the readings of [s2] for every [tenv1] and [x_m]
   for which [primitive_answer_gives_start] holds of [dacc1] at [s9]. *)
Definition reify_call_binds (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : Simplify.decl.Flambda_kind.t -> flambda_kind)
    (s9 : ocaml_state) (n : nat)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (dacc1 : Simplify.decl.Downwards_acc.t) : Prop :=
  exists (s1 : ocaml_state) (kind_c : Simplify.decl.Flambda_kind.t)
    (allow : bool)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * Simplify.decl.Downwards_acc.t)
    (s2 : ocaml_state),
    ok St s1
    /\ held St s1 (dacc1, x, kind_c)
    /\ stays St s9 s1
    /\ Port_monad.run
         (Simplify.decl.Reification.try_to_reify dacc1 dbg1 term x
            kind_c allow) n s1
       = Returned out s2
    /\ forall (tenv1 : Typing_env.t) (x_m : variable),
         primitive_answer_gives_start St Rs Xs tnm nmr Vs kind_of prim x
           dacc1 allow tenv1 x_m s9 ->
         reified_binds (Rs s2) (Xs s2) x_m tenv1 term dacc1 out.

(* Under [reify_groups] and [reification_text], wherever [reify_called]
   holds of a call, [reify_call_binds] holds of it. *)
Definition reify_called_binds_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : Simplify.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view Simplify.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> variable -> Prop),
    reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr ->
    reification_text ->
    forall (s9 : ocaml_state) (n : nat)
      (prim : Simplify.decl.Flambda_primitive.t)
      (x : Simplify.decl.Bound_var.t)
      (dbg1 : Simplify.decl.Debuginfo.t)
      (term : Simplify.decl.Simplified_named.t)
      (dacc1 : Simplify.decl.Downwards_acc.t),
      reify_called (record_states starts) s9 n prim x dbg1 term dacc1 ->
      reify_call_binds (record_states starts) Rs Xs tnm nmr Vs kind_of s9 n
        prim x dbg1 term dacc1.

(* This is about [simplify_named0] on a primitive, from a state of record
   with [ok] that holds the accumulator, the pattern, the primitive and the
   debugging information. In a run that returns, either the declared test
   of the name mode returns false ([mode_not_normal]), or the run gets [x]
   from [Bound_pattern.must_be_singleton] applied to the pattern and a
   result [r] from the declared [simplify_primitive] at [s9]; then, if [r]
   asks for reification ([asks_reify]), [reify_call_binds] holds of the
   call of [try_to_reify]. *)
Definition primitive_arm_reify_binds_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : Simplify.decl.Flambda_kind.t -> flambda_kind)
    (tc : table_view Simplify.decl.Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simplify.decl.Simple.t N)
    (nr : N -> variable -> Prop),
    reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr ->
    reification_text ->
    forall (dacc : Simplify.decl.Downwards_acc.t)
      (pattern : Simplify.decl.Bound_pattern.t)
      (prim : Simplify.decl.Flambda_primitive.t)
      (dbg : Simplify.decl.Debuginfo.t)
      (sfb : Simplify.decl.Simplify_common.simplify_function_body)
      (n : nat) (s s' : ocaml_state)
      (answer :
         Simplify.decl.Simplified_named.or_rewritten
           (Simplify.decl.Or_invalid.t
              Simplify.decl.Simplify_named_result.t)),
      (* CR-someday mshinwell: Nothing proves that the arm starts at a state of
         record that holds its four inputs; the callers of the arm are not
         walked (SimplifyNamedReachSpec.v). *)
      ok (record_states starts) s ->
      held (record_states starts) s (dacc, pattern, prim, dbg) ->
      Port_monad.run
        (Simplify.Simplify_named.simplify_named0 dacc pattern
           (Simplify.decl.Flambda.Prim prim dbg) sfb) n s
      = Returned answer s' ->
      mode_not_normal (record_states starts) s n pattern
      \/ exists (x : Simplify.decl.Bound_var.t)
           (dbg1 : Simplify.decl.Debuginfo.t)
           (r : Simplify.decl.Simplify_primitive_result.t)
           (s9 : ocaml_state),
           pattern_variable n pattern x
           /\ primitive_called (record_states starts) s n prim x dbg1 r s9
           /\ forall (term : Simplify.decl.Simplified_named.t)
                (dacc1 : Simplify.decl.Downwards_acc.t),
                asks_reify r term dacc1 ->
                reify_call_binds (record_states starts) Rs Xs tnm nmr Vs
                  kind_of s9 n prim x dbg1 term dacc1.
