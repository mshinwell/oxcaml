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

(* THE OPAQUE IDENTITY
   ([simplify_opaque_identity] of Simplify, Simplify_unary_primitive.v
   1193 to 1196), IN THE FORM OF THE STATES: ITS TWO LANDED STATEMENTS
   STATED AGAIN, the one of the [Let] and the one of the right
   decision; the same over a machine; and the bridges. NOTHING IS
   PROVED IN THIS FILE. The two statements, the corollary of section
   3 and the two statements over a machine are proved in
   SimplifyOpaqueIdentityStatesProofs.v; the bridges of section 6,
   of which none says what the function returns, in
   the first part of that file.

   WHICH LANDED STATEMENTS (the numbers are those of a list of
   statements about Simplify which this tree has not; a number with no
   name beside it names nothing in this tree):
   - row 91, [opaque_identity_binds_statement]
     (SimplifyUnaryBindsSpec.v 223; proved at SimplifyUnaryBindsProofs.v
     443 to 452) -> [opaque_identity_binds_states_statement];
   - row 131, [opaque_identity_correct_statement]
     (SimplifyUnaryKindsSpec.v 238; proved at SimplifyUnaryKindsProofs.v
     210 to 218) -> [opaque_identity_correct_states_statement].
   Each conclusion has every part of the landed one, at the landed
   kind and with the landed defining expression
   ([unary_term (Opaque_identity (kind_of_compiler kind)) arg_m]),
   read at the state after; for the [Let], the landed [result_binds]
   with the accumulator read through its text
   ([result_binds_states], as rows 92 to 99), and
   [does_not_reify].

   For 92 to 99 no landed statement is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE FUNCTION. Its text is one call: the declared
   [SPR.create_unknown] of the accumulator, the variable of the
   result, the kind given and the term given. It does not look at
   the argument nor at the type of the argument.

   NO LANDED GROUP IS TAKEN WHOLE. The landed row 91 takes nine groups
   ([unary_binds_groups], SimplifyUnaryBindsSpec.v 212) and the landed
   row 131 two ([makers], [unary_makers]). The head of each landed
   file says of its statement: SAYS NOTHING OF THE COMPILER UNDER ANY
   READING SATISFYING THE STATED COVERAGE AND CONDITIONS, since it
   assumes a field that fails as its entry says (README.md, CLAIMS
   THAT DO NOT HOLD OF THE COMPILER): [add_variable_no_singleton_answer]
   of [unary_makers], and for row 91 also [equation_terms] of
   [environments]. NEITHER FIELD IS TAKEN HERE. No claim taken here
   says that [DA.add_variable] does not return. In the place of the
   fields of [environments], the statement of the [Let] takes the
   one claim of the equation ([equation_claims],
   SimplifyEquationClaimsPortSpec.v), of which its file
   says that three landed fields, [equation_terms] among them, give
   it and that it does not give them.

   THE STATEMENT OF THE [Let] (row 91) TAKES, as rows 92 to 99 less what
   is of a prover:
   - the premises of the theorem of the binding over codes
     ([add_variable_starts_states_statement],
     SimplifyBindingStatesSpec.v): the two laws that
     follow ([type_env_follow]), the two that a text held is held
     ([reading_held]), the four claims of text ([value_text_claims],
     [binding_text_claims]), [name_kind_claims], [definition_joined],
     [equation_claims];
   - THREE CLAIMS ON THE CALLS ([opaque_binds_claims], here; ASSUMED),
     EACH OF A RETURN ONLY: the type that [T.unknown] returns; that
     every guarded normal-return endpoint property of the composite
     of [T.unknown] and [DA.add_variable] holds of the accumulator
     that [SPR.create_unknown] returns; and that the flag of a
     Simplified result of [SPR.create_unknown] is false (of a
     Rewritten result that claim says nothing). Each is
     the text of a field of [need_meet_binds_claims]
     (SimplifyUnaryArithBindsFullStatesSpec.v), which gives the three
     ([need_meet_binds_claims_give_opaque_binds_claims]); so do the
     two larger groups ([unary_groups_give_opaque_binds_claims]). The
     landed fields that they stand for: [type_unknown] and
     [create_unknown_adds] of [unary_binders]
     (SimplifyUnaryBindsContractsSpec.v 78 and 105) and
     [flag_of_create_unknown] of [result_flags]
     (SimplifyResultBindsSpec.v 234). NO BRIDGE FROM THE LANDED GROUPS
     IS PROVED. THE COMPOSITE CLAIM TRANSFERS EVERY GUARDED
     NORMAL-RETURN ENDPOINT PROPERTY OF THE COMPOSITE TO THE CREATOR'S
     RETURNED ACCUMULATOR; IT DOES NOT ASSERT SAME-FUEL EXECUTION
     EQUALITY OR AN OBSERVED COMPOSITE TRACE. The landed field, whose
     property is of the accumulator alone and of no state, does not
     give it;
   - FIVE PREMISES OF THE MODEL'S VALUES ALONE
     ([opaque_model_premises], SimplifyOpaqueIdentityMachineSpec.v):
     the landed [binds_premises] without the reading of the bound
     variable and without [binding_keeps]. ROWS 92
     TO 99 ASK NINE ([binding_model_premises]). THE FOUR OTHERS (that
     the type fits; that its free variables are in scope; that [d]
     runs typed at it; [type_tags_hold]) ARE NOT ASKED: at the unknown
     type they are facts of the model, proved in this unit
     ([opaque_model_premises_give_nine]) from the landed lemmas
     [unknown_fits], [free_variables_unknown] and [unknown_tags_hold]
     (SimplifyUnaryBindsProofs.v 83, 78 and 100) and
     [unknown_kind_correct] (SimplifyUnaryKindsProofs.v 104), as the
     landed statement has them;
   - THE START ([opaque_binds_start]), of the state of the call: at
     every later state with [ok] that holds the accumulator, the
     typing environment of its text reads as [tenv]; at every later
     state with [ok] that holds the term, the term reads as [d]
     ([term_reads_as]: the landed [result_term_reads] of every
     simplified term that is the term); the bound variable reads as
     [x_m] from the states after ([bound_variable_reads_after]). It is
     the start of rows 92 to 99 ([need_meet_binds_start]) LESS THE
     NEST OF THE PROVER.
   WHAT THE LANDED ROW 91 ASKS THAT IS NOT ASKED: that the argument
   reads ([simple_reads] of [kinds_inputs_read]; the landed proof does
   not use it); [binding_keeps] (the claims of the binding are in its
   place). WHAT IS ASKED THAT THE LANDED DOES NOT ASK: the form of the
   states (laws, a record of states, what a state holds); the readings
   at the later states.

   THE STATEMENT OF THE RIGHT DECISION (row 131) TAKES:
   - ONE CLAIM ([opaque_correct_claims], here; ASSUMED): from a state
     where the typing environment of the text of the accumulator
     reads as an environment that is not bottom and the accumulator
     has no type for the variable, [SPR.create_unknown], IF IT
     RETURNS, returns a result of the term given whose accumulator
     has for the variable, at the state after, a type that reads as
     the unknown type of the kind. It is the text of the second field
     of [unary_arith_claims] (SimplifyUnaryArithPremisesStatesSpec.v),
     which gives it ([unary_arith_claims_give_opaque_correct_claims]);
     so does the larger group, under the two claims of text of a
     value ([unary_makers_give_opaque_correct_claims]). The landed field
     that it stands for is [make_unknown] of [unary_makers]
     (SimplifyUnaryContractsSpec.v 319), AND THAT FIELD GIVES IT, at
     one reading taken at every state, under the two claims of text
     of a value ([landed_give_opaque_correct_claims]);
   - that the term is a primitive ([named_is_prim], no state). The
     landed has it from [kinds_term_reads]
     ([kinds_term_reads_gives_named_is_prim]);
   - THE START ([opaque_correct_start]), AT THE STATE OF THE CALL ONLY:
     the typing environment of the text of the accumulator reads as
     [tenv]; [tenv] is not bottom; the accumulator has no type for the
     variable. The landed [kinds_premises] gives the start and the
     premise on the term, at one reading, under the two claims of
     text of a value ([kinds_premises_give_correct_start]).
   NO LAW OF THE STATES IS TAKEN: the text is the one call. WHAT THE
   LANDED ROW 131 ASKS THAT IS NOT ASKED: that the argument reads, and
   that the term reads as [d] (only that it is a primitive: the
   landed proof uses no more). SO [d] IS TIED TO THE TERM BY NO
   PREMISE: [arg_m] is any simple of the model, and the conclusion
   is of the model's opaque identity, of the kind that the kind
   given reads as, on that simple. THE STATEMENT NEEDS ONLY THE SHAPE
   OF THE TERM (a primitive): NO READING TIES THE ACTUAL TERM OR THE
   ACTUAL ARGUMENT TO THE MODEL'S EXPRESSION CHOSEN. THAT BROADENS THE
   DOMAIN OF THE INPUTS; it loses no part of the landed conclusion,
   and it is no proof that the term given and the model's expression
   correspond.

   WHAT EACH STATEMENT CONCLUDES, on a return of the text.
   - Row 91: [result_binds_states] at the readings of the state after
     AND [does_not_reify]. The stated [result_binds_states] is [False]
     of a [Rewritten] result and asks [never_runs] of an Invalid one;
     of an [Ok] one: its term reads as some [d'], [d] runs as [d'],
     the typing environment of the text of its accumulator reads as
     some [tenv'], and the [Let] of [x_m], of the kind, of [d], in
     [tenv], starts in [tenv'] ([let_starts]). THE COROLLARY OF
     SECTION 3 ([opaque_identity_binds_landed_statement]) concludes the
     landed [result_binds] itself at the readings of the state after
     (by [result_binds_states_gives_landed], proved in this unit).
   - Row 131: the landed [result_correct] at the readings of the state
     after: the result reads as a decision that is right of [d].

   THE STATEMENTS OVER A MACHINE (section 5) have each ONE PREMISE,
   the instance at the machine of the text of the one conjunction of
   SimplifyOpaqueIdentityMachineSpec.v; EACH IS ITS STATEMENT IN THE
   FORM OF THE STATES ([opaque_identity_binds_machine_iff],
   [opaque_identity_correct_machine_iff], proved in this unit).

   NOT HERE: a joint Example; a companion (that the state after is
   of the record and holds the result); the dispatcher of the unary
   primitives.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Debuginfo.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2 Require FlambdaPrimitiveModel.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export
  SimplifyUnaryArithBindsFullStatesSpec SimplifyOpaqueIdentityMachineSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  SimplifyUnaryContractsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* THE THREE CLAIMS OF THE STATEMENT OF THE [Let]. EACH IS ASSUMED, NOT
   PROVED. Each is the text of the field of that place of
   [need_meet_binds_claims] (SimplifyUnaryArithBindsFullStatesSpec.v:
   [nb_type_unknown], [nb_create_unknown_adds], [nb_flag]), which are
   [type_unknown_ok] and [create_unknown_adds_ok] of [unary_binders_ok]
   (SimplifyUnaryGroupsStatesSpec.v) and [flag_of_create_unknown_ok] of
   [result_flags_claims] (SimplifyDefinitionsStatesSpec.v), with what
   was read and tested of each there. *)
Record opaque_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [T.unknown] of a kind, IF IT RETURNS: a type that reads, at the
     state after, as the model's unknown type of that kind. *)
  ob_type_unknown :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* THE CLAIM TRANSFERS EVERY GUARDED NORMAL-RETURN ENDPOINT PROPERTY OF
     THE COMPOSITE ([port_unknown_then_add]: [T.unknown] of the kind,
     then [DA.add_variable] of the variable with that type) TO THE
     ACCUMULATOR THAT [SPR.create_unknown] RETURNS: IF IT RETURNS, the
     result is of the term given and of an accumulator of which what
     is claimed of the composite holds, between the state of the call
     and the state after. IT DOES NOT ASSERT SAME-FUEL EXECUTION
     EQUALITY OR AN OBSERVED COMPOSITE TRACE, nor that either
     returns. *)
  ob_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, k, term) (port_unknown_then_add dacc x k) Q ->
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  (* [SPR.create_unknown]: where the result returned is [Simplified],
     its flag is false. Of a [Rewritten] result it says nothing
     ([result_flag_is]). *)
  ob_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r _ => result_flag_is r false)
}.

(* THE ONE CLAIM OF THE STATEMENT OF THE RIGHT DECISION. ASSUMED, NOT
   PROVED. It is the text of [uac_unknown] of [unary_arith_claims]
   (SimplifyUnaryArithPremisesStatesSpec.v), which is [unknown_ok] of
   [unary_makers_ok] (SimplifyUnaryGroupsStatesSpec.v) with the
   accumulator read through its text. The kind holds no identifier:
   the state is asked to hold the accumulator, the variable and the
   term. *)
Record opaque_correct_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  or_unknown :
    forall (dacc : DA.t) (tenv : Typing_env.t) (x : Bound_var.t) (k : K.t)
      (term : Named.t),
      if_returns_ok St (dacc, x, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           exists (dacc' : DA.t) (ty : T.t),
             port_result_is r term dacc'
             /\ type_of_variable (Rs s') dacc' x = Some ty
             /\ type_reads (Rs s') ty
                  (FlambdaTypeGrammar.unknown (kind_of_compiler k)))
}.

(* ======================================================================== *)
(* 2. The term, and the two starts                                          *)
(* ======================================================================== *)

(* THE TERM IS A PRIMITIVE (no state). *)
Definition named_is_prim (term : Named.t) : Prop :=
  exists (prim : P.t) (dbg : SimplifyPort.decl.Debuginfo.t),
    term = SimplifyPort.decl.Flambda.Prim prim dbg.

(* THE START OF THE STATEMENT OF THE [Let], of the state [s] of the
   call: the start of rows 92 to 99 ([need_meet_binds_start]) LESS THE
   NEST OF THE PROVER. *)
Definition opaque_binds_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m.

(* THE START OF THE STATEMENT OF THE RIGHT DECISION, AT THE STATE [s] OF
   THE CALL ONLY: the landed [kinds_premises] without the readings of
   the argument and of the term, with the accumulator read through
   its text. *)
Definition opaque_correct_start (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (s : ocaml_state) : Prop :=
  env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv
  /\ Typing_env.is_bottom tenv = false
  /\ type_of_variable (Rs s) dacc x = None.

(* ======================================================================== *)
(* 3. The statement of the [Let] (row 91)                                   *)
(* ======================================================================== *)

(* [term] is the term that Simplify is given; [x] is the variable of
   the result; [tenv] is the environment of the [Let], [x_m] its
   variable, [d] its defining expression: the model's opaque identity,
   of the kind that the kind given reads as, on [arg_m]. The argument
   and its type are those that the function does not look at. The
   state from which the function runs holds the accumulator, the
   kind, the term and the variable. Proved:
   [opaque_identity_binds_states],
   SimplifyOpaqueIdentityStatesProofs.v. *)
Definition opaque_identity_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    opaque_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)
      in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      opaque_model_premises good good' tenv x_m
        (SimplifyUnaryBindsSpec.unary_kind u) d ->
      if_returns_okp (record_states starts)
        (opaque_binds_start (record_states starts) Rs Xs Vs dacc term x tenv
           x_m d)
        (dacc, kind, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* THE STATEMENT WITH THE LANDED [result_binds]: the same premises; the
   accumulator of the result is read by the landed reading
   ([accumulator_reads]), at the state after. A COROLLARY OF THE
   STATEMENT ABOVE (by [result_binds_states_gives_landed_statement],
   section 6). Proved: [opaque_identity_binds_landed]. *)
Definition opaque_identity_binds_landed_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    type_env_follow (record_states starts) Rs ->
    reading_held (record_states starts) (fun s => da_text (Xs s)) ->
    reading_held (record_states starts) (fun s => de_text (Xs s)) ->
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    (forall s : ocaml_state, binding_text_claims (Xs s)) ->
    name_kind_claims (record_states starts) Rs tnm nmr Vs kind_of ->
    definition_joined (record_states starts) Rs Vs kind_of definition_holds ->
    equation_claims (record_states starts) Rs tnm nmr ->
    opaque_binds_claims (record_states starts) Rs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg_m : simple),
      let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)
      in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      opaque_model_premises good good' tenv x_m
        (SimplifyUnaryBindsSpec.unary_kind u) d ->
      if_returns_okp (record_states starts)
        (opaque_binds_start (record_states starts) Rs Xs Vs dacc term x tenv
           x_m d)
        (dacc, kind, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyResultBindsSpec.result_binds good good' (Rs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* ======================================================================== *)
(* 4. The statement of the right decision (row 131)                         *)
(* ======================================================================== *)

(* The state from which the function runs holds the accumulator, the
   term and the variable. Proved: [opaque_identity_correct_states],
   SimplifyOpaqueIdentityStatesProofs.v. *)
Definition opaque_identity_correct_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    opaque_correct_claims (record_states starts) Rs Xs ->
    forall (dacc : DA.t) (kind : K.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
      (arg_m : simple),
      let d :=
        SimplifyUnaryKindsSpec.unary_term
          (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind))
          arg_m
      in
      named_is_prim term ->
      if_returns_okp (record_states starts)
        (opaque_correct_start Rs Xs dacc x tenv)
        (dacc, term, x)
        (U.simplify_opaque_identity dacc kind term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r).

(* ======================================================================== *)
(* 5. The statements over a machine                                         *)
(* ======================================================================== *)

(* THE THREE CLAIMS over a machine, at the machine of the text. *)
Definition port_opaque_binds_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gopaque_binds_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Named.t) SPR.t (fun s => port_readings (Rs s))
    kind_of_compiler port_result_is result_flag_is T.unknown
    port_unknown_then_add SPR.create_unknown.

(* THE ONE CLAIM over a machine, at the machine of the text. *)
Definition port_opaque_correct_claims (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    : Prop :=
  gopaque_correct_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t) (dcode_of Named.t) SPR.t
    (fun s => port_readings (Rs s)) (fun st => da_text (Xs st))
    SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) kind_of_compiler
    port_result_is SPR.create_unknown.

(* THE WHOLE PREMISE OF THE STATEMENT OF THE [Let] AT THE MACHINE OF THE
   TEXT: the instance of [gopaque_identity_binds_premise] at the codes
   of the declared types and of the two records of the text, the
   readings of each state, the texts of an accumulator and of an
   environment read at each state, the declared normal mode, the
   declared calls, the two functions of the text that add a variable,
   and the unit's readings and calls. *)
Definition port_opaque_identity_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop) (dacc : DA.t)
    (kind : K.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gopaque_identity_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (dcode_of Named.t) Dn
    SimplifyPort.decl.Name_mode.t SPR.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of SimplifyPort.decl.Name_mode.normal
    (fun st => da_text (Xs st)) (fun st => de_text (Xs st))
    SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable SimplifyPort.decl.Name.var
    T.kind SimplifyPort.decl.Bound_var.var
    SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation kind_of_compiler port_result_is result_flag_is
    (fun st t dm => term_reads_as (Rs st) t dm) T.unknown
    port_unknown_then_add SPR.create_unknown good good' dacc kind term x tenv
    x_m d s.

(* THE WHOLE PREMISE OF THE STATEMENT OF THE RIGHT DECISION AT THE
   MACHINE OF THE TEXT: the instance of
   [gopaque_identity_correct_premise]. *)
Definition port_opaque_identity_correct_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (dacc : DA.t) (term : Named.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (s : ocaml_state) : Prop :=
  gopaque_identity_correct_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t) (dcode_of Named.t) SPR.t
    (fun st => port_readings (Rs st)) (fun st => da_text (Xs st))
    SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) kind_of_compiler
    port_result_is named_is_prim SPR.create_unknown dacc term x tenv s.

(* THE STATEMENT OF THE [Let] WITH THAT CONJUNCTION AS ITS ONE PREMISE:
   no premise of it is in a form over [M]. Proved:
   [opaque_identity_binds_machine]. *)
Definition opaque_identity_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (x_m : variable) (dacc : DA.t) (kind : K.t) (term : Named.t)
    (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg_m : simple) (n : nat) (s : ocaml_state),
    let u := FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind) in
    let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
    port_opaque_identity_binds_premise (record_states starts) Rs Xs tnm nmr
      Vs kind_of good good' dacc kind term x tenv x_m d s ->
    wp (U.simplify_opaque_identity dacc kind term arg arg_ty x)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.

(* THE STATEMENT OF THE RIGHT DECISION WITH ITS CONJUNCTION AS ITS ONE
   PREMISE. Proved: [opaque_identity_correct_machine]. *)
Definition opaque_identity_correct_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (dacc : DA.t) (kind : K.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (arg_m : simple) (n : nat) (s : ocaml_state),
    let d :=
      SimplifyUnaryKindsSpec.unary_term
        (FlambdaPrimitiveModel.Opaque_identity (kind_of_compiler kind)) arg_m
    in
    port_opaque_identity_correct_premise (record_states starts) Rs Xs dacc term
      x tenv s ->
    wp (U.simplify_opaque_identity dacc kind term arg arg_ty x)
      (fun r s' =>
         SimplifyUnaryPrimitivesSpec.result_correct (Rs s') term x tenv d r)
      any_exn n s.

(* ======================================================================== *)
(* 6. The bridges                                                           *)
(* ======================================================================== *)

(* THE INSTANCES OVER A MACHINE ARE THE GROUPS IN THE FORM OF THE
   STATES. *)
Definition port_opaque_binds_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_opaque_binds_claims St Rs <-> opaque_binds_claims St Rs.

Definition port_opaque_correct_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_opaque_correct_claims St Rs Xs <-> opaque_correct_claims St Rs Xs.

(* THE GROUPS OF THE UNARY ARITHMETIC GIVE THE CLAIMS (one way). *)
Definition need_meet_binds_claims_give_opaque_binds_claims_statement
    : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    need_meet_binds_claims St Rs -> opaque_binds_claims St Rs.

Definition unary_groups_give_opaque_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    unary_binders_ok St Rs -> result_flags_claims St ->
    opaque_binds_claims St Rs.

Definition unary_arith_claims_give_opaque_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_arith_claims St Rs Xs -> opaque_correct_claims St Rs Xs.

Definition unary_makers_give_opaque_correct_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    (forall s : ocaml_state, value_text_claims (Xs s)) ->
    unary_makers_ok St Rs -> opaque_correct_claims St Rs Xs.

(* THE LANDED FIELD [make_unknown] GIVES THE ONE CLAIM OF THE RIGHT
   DECISION, at one reading taken at every state and at every record
   of states, under the two claims of text of a value. The landed
   group is taken here to name its field; the proof uses no other
   field of it. *)
Definition landed_give_opaque_correct_claims_statement : Prop :=
  forall (R : readings) (X : expr_readings),
    SimplifyUnaryContractsSpec.unary_makers R -> value_text_claims X ->
    forall St : states, opaque_correct_claims St (fun _ => R) (fun _ => X).

(* THE KIND OF THE MODEL'S OPAQUE IDENTITY IS ITS KIND. *)
Definition opaque_identity_kind_statement : Prop :=
  forall k : flambda_kind,
    SimplifyUnaryBindsSpec.unary_kind
      (FlambdaPrimitiveModel.Opaque_identity k)
    = k.

(* THE FIVE OF THE MODEL GIVE THE NINE OF THE THEOREM OF THE BINDING, at
   the unknown type of the kind, of the model's opaque identity on any
   simple; and the nine give the five, of any defining expression. *)
Definition opaque_model_premises_give_nine_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (k : flambda_kind)
    (arg_m : simple),
    let d :=
      SimplifyUnaryKindsSpec.unary_term
        (FlambdaPrimitiveModel.Opaque_identity k) arg_m
    in
    opaque_model_premises good good' tenv x_m k d ->
    binding_model_premises good good' tenv x_m (FlambdaTypeGrammar.unknown k)
      d.

Definition nine_give_opaque_model_premises_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (k : flambda_kind) (d : named),
    binding_model_premises good good' tenv x_m (FlambdaTypeGrammar.unknown k)
      d ->
    opaque_model_premises good good' tenv x_m k d.

(* THE LANDED READING OF THE TERM GIVES THE READING OF THE START, AND
   THAT THE TERM IS A PRIMITIVE, at one reading. *)
Definition kinds_term_reads_gives_term_reads_as_statement : Prop :=
  forall (R : readings) (term : Named.t) (d : named),
    kinds_term_reads R term d -> term_reads_as R term d.

Definition kinds_term_reads_gives_named_is_prim_statement : Prop :=
  forall (R : readings) (term : Named.t) (d : named),
    kinds_term_reads R term d -> named_is_prim term.

(* THE LANDED PREMISE OF THE INPUTS OF ROW 91 GIVES THE TWO READINGS OF
   THE START OF THE [Let], at one reading, under the two claims of
   text of a value, WHERE THERE IS A STATE (the landed reading of an
   accumulator is asked of the runs from every state, and says
   nothing where there is none: [accumulator_gives_text_env_statement],
   SimplifyValueTextsStatesSpec.v). NOT GIVEN: the third part of the
   start (the bound variable from the states after), which is of
   calls. *)
Definition kinds_inputs_read_give_binds_start_readings_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (tenv : Typing_env.t) (d : named) (arg_m : simple)
    (s : ocaml_state),
    value_text_claims X ->
    kinds_inputs_read R dacc term arg tenv d arg_m ->
    env_reads R (accumulator_typing_env X dacc) tenv
    /\ term_reads_as R term d.

(* THE LANDED PREMISES OF ROW 131 GIVE ITS START AND ITS PREMISE ON THE
   TERM, at one reading taken at every state, under the two claims of
   text of a value. *)
Definition kinds_premises_give_correct_start_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (arg : Simple.t) (x : Bound_var.t) (tenv : Typing_env.t) (d : named)
    (arg_m : simple) (s : ocaml_state),
    value_text_claims X ->
    SimplifyUnaryKindsSpec.kinds_premises R dacc term arg x tenv d arg_m ->
    opaque_correct_start (fun _ => R) (fun _ => X) dacc x tenv s
    /\ named_is_prim term.

(* [result_binds_states] GIVES THE LANDED [result_binds], at one reading,
   under the two claims of text of a value. *)
Definition result_binds_states_gives_landed_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (R : readings) (X : expr_readings) (x_m : variable)
    (kind : flambda_kind) (tenv : Typing_env.t) (d : named) (r : SPR.t),
    value_text_claims X ->
    result_binds_states good good' R X x_m kind tenv d r ->
    SimplifyResultBindsSpec.result_binds good good' R x_m kind tenv d r.

(* EACH STATEMENT OVER A MACHINE IS ITS STATEMENT IN THE FORM OF THE
   STATES. *)
Definition opaque_identity_binds_machine_iff_statement : Prop :=
  opaque_identity_binds_machine_statement
  <-> opaque_identity_binds_states_statement.

Definition opaque_identity_correct_machine_iff_statement : Prop :=
  opaque_identity_correct_machine_statement
  <-> opaque_identity_correct_states_statement.
