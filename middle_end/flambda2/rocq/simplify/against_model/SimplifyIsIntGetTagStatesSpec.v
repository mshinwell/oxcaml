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

(* CR mshinwell: the field [ir_this_bool] asks two calls, the number of
   a boolean and then the type of one naked immediate, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). [Is_int] AND [Get_tag]: THE RIGHT
   DECISION OF BOTH, AND [Get_tag] FOR EVERY ANSWER OF THE PROVER
   ([simplify_is_int] and [simplify_get_tag] of Simplify's Rocq text,
   Simplify_unary_primitive.v 352 and 379;
   [simplify_relational_primitive], 334): THE THREE STATEMENTS AT THE
   STATES OF RECORD THAT STATE AGAIN THE LANDED
   [simplify_is_int_correct], [simplify_get_tag_correct]
   (SimplifyUnaryPrimitivesProofs.v 254 and 313) AND
   [simplify_get_tag_cases] (SimplifyUnaryBindsProofs.v 1230): rows
   169, 170 and 130 (THE NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT
   SIMPLIFY WHICH THIS TREE HAS NOT; a number with no name beside it
   names nothing in this tree). They are proved in
   SimplifyIsIntGetTagStatesProofs.v, and the six bridges of section 5
   in the first part of that file. EACH OF THE THREE IS NARROWED AGAINST
   THE LANDED ROW BY ONE PREMISE ON THE MODEL'S TYPE OF THE ARGUMENT
   ([constant_alias_is_tagged]).

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 111 [simplify_is_int_binds], 129 [simplify_is_int_cases]
   (SimplifyUnaryBindsProofs.v); 148 [reinterp_tagged_int64_correct],
   165 [reinterp_tagged_int64_unknown] (SimplifyUnaryKindsProofs.v); 167
   [simplify_tag_immediate_correct], 168 [simplify_box_number_correct]
   (SimplifyUnaryPrimitivesProofs.v).

   THE TWO FUNCTIONS.
   - [is_int_simplify]. WITH [variant_only]: the relational primitive
     ([DA.map_denv] of the accumulator with a function that defines
     the variable and records the relation [TE.add_is_int_relation];
     then [SPR.create] of the term with the flag true). WITHOUT:
     [DA.typing_env] of the accumulator; [T.prove_is_int] of it and
     the type of the argument; BY THE ANSWER. It proves a boolean:
     [DA.denv], [DE.machine_width], [Target_ocaml_int.bool_] of the
     width and the boolean, [T.this_naked_immediate] of the number,
     [DA.add_variable] of the variable with that type, [SPR.create]
     with the flag false. It does not know: [SPR.create_unknown] at
     [K.naked_immediate].
   - [get_tag_simplify]: [DA.typing_env]; [T.prove_is_int]. It proves
     an immediate: [SPR.create_invalid]. Otherwise: the relational
     primitive with [TE.add_get_tag_relation].

   THE NARROWING. The landed proofs take a claim on the prover that is
   certified not to hold ([prove_is_int_proved]: it fails at a state
   whose table of constants gives the identifier of the null constant
   the description of a tagged immediate). THE CLAIM TAKEN HERE
   ([prove_is_int_narrow]) HAS A GUARD ON THE MODEL'S TYPE
   ([prover_guard]), in two parts: the type is the type that the
   environment has for an argument; where the type is the alias of a
   constant, the constant is a tagged immediate. The first part is
   paid by the landed premise on the type of the argument
   ([argument_type]; row 130: [argument_typed]). THE SECOND IS A NEW
   PREMISE OF EACH ROW: the calls whose argument is known equal to a
   constant that is no tagged immediate (null, a poison, a naked
   number) are outside the statements. NOTHING IS PROVED OF THEM.

   THE THREE STATEMENTS. Each is of a return of the function from a
   state of record with [ok] that holds the accumulator, the term,
   THE ARGUMENT, its type and the variable. THE STATE HOLDS THE
   ARGUMENT because the kit's entry of the site of [DA.map_denv] is
   on the accumulator, the variable and the scrutinee; rows 167 and
   168, whose functions pass the argument to no call, do not ask it.
   [d] is the landed model's term. UNDER the laws and the claims of
   the row, where the term is a primitive, the model's argument has
   the type [ty_m] in [tenv] (the landed [argument_type]; row 130:
   [argument_typed]), [ty_m] is a well-formed input of the model's
   prover (the landed premise) and has the narrowing premise:
   - ROW 169, from a state with [typed_split_start] (that of rows 167
     and 168): IF THE FUNCTION RETURNS, the landed [result_correct] at the
     readings of the state after, OR [variant_only] is true and the
     term is kept ([kept_type_not_read]: NOT COVERED, as landed).
   - ROW 170, from a state with [prover_start]: the landed
     [result_correct], OR the term is kept.
   - ROW 130, from a state with [prover_start]: [result_binds_states]
     and the landed [does_not_reify], OR the term is kept. As the
     landed row it has no premise of the binding: in the text, where
     the first part holds the result is Invalid.

   WHAT IS ASSUMED OF THE COMPILER'S CALLS. EACH IS ASSUMED. NOTHING OF
   THEM IS PROVED OF THE COMPILER. What was read and tested of each
   is said in a record that this tree has not; where a claim below names
   the field whose text it is, it is said at that field.
   [get_tag_claims], three, and [invalid_maker]
   (SimplifyUnaryArithPremisesStatesSpec.v):
   - [gt_typing_env] ([typing_env_reads_text]): [DA.typing_env], IF IT
     RETURNS, returns an environment that reads, at the state after,
     as the typing environment of the text of the accumulator reads
     at the state of the call. The text of a claim, [ss_typing_env], of
     the statement of row 57; this tree has no definition of that name.
   - [gt_prove_true]: THE NARROWED CLAIM ON THE PROVER, AT true ONLY.
   - [gt_make_result]: [SPR.create], IF IT RETURNS, returns a result
     made of the term and of the accumulator given
     ([result_made_of]). The text of [make_result_ok].
   - [invalid_maker]: [SPR.create_invalid], IF IT RETURNS, returns an
     Invalid result.
   [is_int_correct_claims], six:
   - [ir_typing_env], [ir_make_result]: as above.
   - [ir_prove]: the narrowed claim on the prover, AT THE TWO
     BOOLEANS.
   - [ir_this_bool]: [Target_ocaml_int.bool_], and THEN
     [T.this_naked_immediate] ASKED FROM THE STATES AFTER IT: the type
     made reads as the model's alias type of 1 or of 0 ([bool_type]).
     The text of [this_bool_ok] of [unary_makers_ok]
     (SimplifyUnaryGroupsStatesSpec.v): A NEST IN THE PLACE OF THE
     LANDED COMPOSITE CLAIM.
   - [ir_add_alias]: [DA.add_variable] with a type that reads as that
     alias type: the variable has, at the state after, a type that
     reads so ([add_variable_reads]). The text of [alias_variable_ok]
     AT THE TWO TYPES ONLY, with the accumulator read through its
     text.
   - [ir_unknown]: [SPR.create_unknown] AT [K.naked_immediate]: a
     result made of the term and of an accumulator that has for the
     variable a type that reads as the model's unknown type of the
     naked immediates. Narrower than [unknown_ok]
     (SimplifyUnaryGroupsStatesSpec.v), which
     gives it WITH the law of the reading of the constant
     [K.naked_immediate] ([naked_immediate_reads_ok]).

   THE LAWS, EACH ASSUMED. Row 169: the three of rows 148, 165, 167
   and 168 ([reinterp_correct_laws]). Rows 170 and 130: ONE
   ([type_reading_follows]: the reading of a type held follows the
   states; the third of the three), which carries the reading of the
   type of the argument across [DA.typing_env].

   LIMITS THAT GO WITH THE STATEMENTS.
   - THE NARROWING, above.
   - THE RELATIONAL CASES ARE NOT COVERED, as landed: of them the
     statements say that the term is kept, and NOTHING OF THE TYPE
     THAT THE VARIABLE GETS NOR OF THE ACCUMULATOR. No claim is taken
     on [DA.map_denv]: that it keeps the states is derived from the
     kit's list of record.
   - Each asks of the term only that it is a primitive: NO READING TIES
     THE ACTUAL TERM OR ARGUMENT TO [d], as in rows 148, 165, 167 and
     168. (The landed rows read the term; their proofs use of that
     reading only that the term is a primitive.)
   - Nothing says that the function returns, nor anything of an
     exception or of a run out of fuel.
   - Row 170 does not take the landed premises that the environment
     is not bottom and that the variable has no type: the landed
     proof does not use them.

   NOT IN THIS FILE: rows 111 and 129 ([Is_int] for the [Let]:
   SimplifyIsIntBindsStatesSpec.v). NOT IN THIS FOLDER: the
   forms over a machine and their equivalences; an Example.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Alloc_mode Debuginfo Target_ocaml_int
  Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPrimitivesSpec.
From SimplifyPortAgainstModel Require Export SimplifyBoxTagCorrectStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The functions, the guard                                              *)
(* ======================================================================== *)

(* The two functions of the text. *)
Definition is_int_simplify (variant_only : bool) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    : M SPR.t :=
  SimplifyPort.Simplify_unary_primitive.simplify_is_int variant_only dacc
    term arg arg_ty x.

Definition get_tag_simplify (dacc : DA.t) (term : Named.t) (arg : Simple.t)
    (arg_ty : T.t) (x : Bound_var.t) : M SPR.t :=
  SimplifyPort.Simplify_unary_primitive.simplify_get_tag dacc term arg arg_ty
    x.

(* THE NARROWING PREMISE OF THE THREE ROWS, on the model's type of the
   argument: where the type is the alias of a constant, the constant
   is a tagged immediate. It shuts out the types that are the alias
   of null, of a naked number or of a poison. *)
Definition constant_alias_is_tagged (ty_m : flambda_type) : Prop :=
  forall c : FlambdaModel.const,
    FlambdaTypeGrammar.get_alias_opt ty_m = Some (FlambdaModel.Const c) ->
    exists i : Z, c = FlambdaModel.Tagged_immediate i.

(* THE GUARD OF THE CLAIM ON THE PROVER, of the model's environment and
   type: the type is the type that the environment has for an
   argument ([argument_typed]: the alias type of a canonical
   element), and the narrowing premise. *)
Definition prover_guard (tenv : Typing_env.t) (ty_m : flambda_type) : Prop :=
  (exists a : simple,
     FlambdaModelPrimitiveRunsSpec.argument_typed tenv a ty_m)
  /\ constant_alias_is_tagged ty_m.

(* ======================================================================== *)
(* 2. The claims and the law                                                *)
(* ======================================================================== *)

(* THE CLAIM ON THE PROVER, NARROWED, at the boolean [b]: where
   [T.prove_is_int] returns the answer that it proves [b], of an
   environment and a type that read, at the state of the call, as a
   well-formed input of the model THAT HAS THE GUARD, the model's
   prover proves [b]. *)
Definition prove_is_int_narrow (St : states) (Rs : ocaml_state -> readings)
    (b : bool) : Prop :=
  forall (te : T.Typing_env.t) (ty : T.t) (tenv : Typing_env.t)
    (ty_m : flambda_type),
    if_returns_ok St (te, ty) (T.prove_is_int te ty)
      (fun s answer _ =>
         env_reads (Rs s) te tenv ->
         type_reads (Rs s) ty ty_m ->
         FlambdaProversSpec.well_formed_input tenv ty_m ->
         prover_guard tenv ty_m ->
         answer = T.Proved b ->
         FlambdaProvers.Provers.prove_is_int tenv ty_m
         = Some (FlambdaProvers.Proof_of_property.Proved b)).

(* THE CLAIM ON [DA.typing_env]: it answers an environment that reads,
   at the state after, as the typing environment of the text of the
   accumulator reads at the state of the call. *)
Definition typing_env_reads_text (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  forall (dacc : DA.t) (tenv : Typing_env.t),
    if_returns_ok St dacc (DA.typing_env dacc)
      (fun s te s' =>
         env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
         env_reads (Rs s') te tenv).

(* The model's alias type of the number of a boolean, and the model's
   unknown type of the naked immediates. *)
Definition bool_type (b : bool) : flambda_type :=
  FlambdaTypeGrammar.this_naked_immediate (if b then 1 else 0)%Z.

Definition naked_immediate_unknown : flambda_type :=
  FlambdaTypeGrammar.unknown
    (FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate).

(* THE CLAIMS OF ROWS 170 AND 130 ([Get_tag]). The fourth claim of
   those rows, on [SPR.create_invalid], is [invalid_maker]
   (SimplifyUnaryArithPremisesStatesSpec.v). *)
Record get_tag_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  gt_typing_env : typing_env_reads_text St Rs Xs;
  gt_prove_true : prove_is_int_narrow St Rs true;
  gt_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* THE CLAIMS OF ROW 169 ([Is_int], the right decision). *)
Record is_int_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  ir_typing_env : typing_env_reads_text St Rs Xs;
  ir_prove : forall b : bool, prove_is_int_narrow St Rs b;
  ir_this_bool :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' => type_reads (Rs s'') ty (bool_type b)));
  ir_add_alias :
    forall b : bool,
      add_variable_reads St Rs Xs (bool_type b) (bool_type b);
  ir_unknown :
    forall (dacc : DA.t) (tenv : Typing_env.t) (x : Bound_var.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun s r s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty naked_immediate_unknown);
  ir_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc)
}.

(* THE ONE LAW OF ROWS 170 AND 130: the reading of a type held follows
   the states. The text of the third law of [reinterp_correct_laws]. *)
Definition type_reading_follows (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  forall (s s' : ocaml_state) (t : T.t),
    stays St s s' -> held St s t -> type_of (Rs s') t = type_of (Rs s) t.

(* ======================================================================== *)
(* 3. The start of rows 170 and 130                                         *)
(* ======================================================================== *)

(* THE START OF THE TWO ROWS OF [Get_tag], of the state [s] of the call:
   the typing environment of the text of the accumulator reads AT [s]
   as [tenv], and the type of the argument reads AT [s] as [ty_m]. *)
Definition prover_start (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (arg_ty : T.t)
    (tenv : Typing_env.t) (ty_m : flambda_type) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  /\ type_reads (Rs s) arg_ty ty_m.

(* ======================================================================== *)
(* 4. The three statements                                                  *)
(* ======================================================================== *)

(* Row 169: [simplify_is_int_correct], WHERE THE TYPE OF THE ARGUMENT IS NOT
   THE ALIAS OF A CONSTANT OTHER THAN A TAGGED IMMEDIATE. *)
Definition simplify_is_int_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    reinterp_correct_laws (record_states starts) Rs ->
    is_int_correct_claims (record_states starts) Rs Xs ->
    forall (variant_only : bool) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple) (ty_m : flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary
             (FlambdaPrimitiveModel.Is_int variant_only))
          [arg_m]
      in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (typed_split_start (record_states starts) Rs Xs dacc arg_ty x tenv
           ty_m)
        (dacc, term, arg, arg_ty, x)
        (is_int_simplify variant_only dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r
           \/ (variant_only = true
               /\ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)).

(* Row 170: [simplify_get_tag_correct], under the same narrowing. *)
Definition simplify_get_tag_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_reading_follows (record_states starts) Rs ->
    get_tag_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    forall (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (arg_m : simple)
      (ty_m : flambda_type),
      let d :=
        FlambdaModel.Prim
          (FlambdaPrimitiveModel.Unary FlambdaPrimitiveModel.Get_tag)
          [arg_m]
      in
      term_is_prim term ->
      FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (prover_start Rs Xs dacc arg_ty tenv ty_m)
        (dacc, term, arg, arg_ty, x)
        (get_tag_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r
           \/ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r).

(* Row 130: [simplify_get_tag_cases], under the same narrowing. *)
Definition simplify_get_tag_cases_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    type_reading_follows (record_states starts) Rs ->
    get_tag_claims (record_states starts) Rs Xs ->
    invalid_maker (record_states starts) ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Get_tag in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      if_returns_okp (record_states starts)
        (prover_start Rs Xs dacc arg_ty tenv ty_m)
        (dacc, term, arg, arg_ty, x)
        (get_tag_simplify dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           (result_binds_states good good' (Rs s') (Xs s') x_m
              (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
            /\ SimplifyResultBindsSpec.does_not_reify r)
           \/ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r).

(* ======================================================================== *)
(* 5. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* THE CLAIM ON THE PROVER (the text of [prove_is_int_ok] of
   [unary_provers_ok] (SimplifyUnaryGroupsStatesSpec.v), written out)
   GIVES THE NARROWED ONE, at every boolean. One way. IT IS NO PROOF OF
   EITHER CLAIM OF THE COMPILER. *)
Definition prove_is_int_ok_gives_narrow_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (forall (te : T.Typing_env.t) (ty : T.t) (tenv : Typing_env.t)
       (ty_m : flambda_type) (b : bool),
       if_returns_ok St (te, ty) (T.prove_is_int te ty)
         (fun s answer _ =>
            env_reads (Rs s) te tenv ->
            type_reads (Rs s) ty ty_m ->
            FlambdaProversSpec.well_formed_input tenv ty_m ->
            answer = T.Proved b ->
            FlambdaProvers.Provers.prove_is_int tenv ty_m
            = Some (FlambdaProvers.Proof_of_property.Proved b))) ->
    forall b : bool, prove_is_int_narrow St Rs b.

(* WHICH PREMISE OF A ROW PAYS WHICH PART OF THE GUARD: the landed
   [argument_type] (rows 169 and 170) or [argument_typed] (row 130)
   pays the first part; the narrowing premise is the second. *)
Definition row_premises_give_guard_statement : Prop :=
  (forall (tenv : Typing_env.t) (arg_m : simple) (ty_m : flambda_type),
     FlambdaSimplifyPrimitivesSpec.argument_type tenv arg_m ty_m ->
     constant_alias_is_tagged ty_m -> prover_guard tenv ty_m)
  /\ (forall (tenv : Typing_env.t) (arg_m : simple) (ty_m : flambda_type),
        FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
        constant_alias_is_tagged ty_m -> prover_guard tenv ty_m).

(* WHAT THE NARROWING PREMISE SAYS OF AN ALIAS TYPE OF A CONSTANT: it
   holds of the alias type of a tagged immediate, and of no alias
   type of the naked immediate, by computation. *)
Definition constant_alias_examples_statement : Prop :=
  (forall i : Z,
     constant_alias_is_tagged
       (FlambdaTypeGrammar.this_const (FlambdaModel.Tagged_immediate i)))
  /\ (forall i : Z,
        ~ constant_alias_is_tagged
            (FlambdaTypeGrammar.this_naked_immediate i)).

(* The three laws of row 169 give the one law of rows 170 and 130;
   so do the two laws of the binding. *)
Definition laws_give_type_reading_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    (reinterp_correct_laws St Rs -> type_reading_follows St Rs)
    /\ (type_env_follow St Rs -> type_reading_follows St Rs).

(* The groups, and the claim on [DA.typing_env], give the
   claims of rows 170 and 130. One way. *)
Definition groups_give_get_tag_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_provers_ok St Rs -> makers_claims St Rs Xs ->
    typing_env_reads_text St Rs Xs -> get_tag_claims St Rs Xs.

(* The groups, the claim on [DA.typing_env] and the two claims
   of text of a value (which tie the landed reading of an accumulator
   to the reading of its text) give the claims of row 169. One
   way. *)
Definition groups_give_is_int_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    unary_provers_ok St Rs -> unary_makers_ok St Rs ->
    makers_claims St Rs Xs -> typing_env_reads_text St Rs Xs ->
    is_int_correct_claims St Rs Xs.
