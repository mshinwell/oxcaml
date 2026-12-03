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

(* CR mshinwell: the field [ib_this_bool] asks two calls, the number of
   a boolean and then the type of one naked immediate, in the order of
   the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* A DRAFT, ON THE KIT OF CODES, WITH THE THEOREM OF THE BINDING
   (SimplifyBindingStatesSpec.v). [Is_int] FOR THE [Let]
   ([simplify_is_int] of Simplify's Rocq text,
   Simplify_unary_primitive.v 352): THE TWO STATEMENTS AT THE STATES OF
   RECORD THAT STATE AGAIN THE LANDED [simplify_is_int_binds] AND
   [simplify_is_int_cases] (SimplifyUnaryBindsProofs.v 835 and 1204):
   rows 111 and 129 (THE NUMBERS ARE THOSE OF A LIST OF STATEMENTS ABOUT
   SIMPLIFY WHICH THIS TREE HAS NOT; a number with no name beside it
   names nothing in this tree). They are proved in
   SimplifyIsIntBindsStatesProofs.v, and the four bridges of section 3
   in the first part of that file. EACH OF THE TWO IS NARROWED AGAINST
   THE LANDED ROW BY ONE PREMISE ON THE MODEL'S TYPE OF THE ARGUMENT
   ([constant_alias_is_tagged]), as rows 169, 170 and 130 (the right
   decision of [Is_int] and of [Get_tag];
   SimplifyIsIntGetTagStatesSpec.v has [is_int_simplify], the narrowed
   claim on the prover and its guard).

   THE LANDED STATEMENTS of the numbers of this file that this file does
   not name: 91 [opaque_identity_binds_statement]
   (SimplifyUnaryBindsSpec.v); 108 [reinterp_tagged_int64_binds], 109
   [simplify_tag_immediate_binds], 110 [simplify_box_number_binds], 128
   [reinterp_tagged_int64_cases], 130 [simplify_get_tag_cases]
   (SimplifyUnaryBindsProofs.v); 169 [simplify_is_int_correct], 170
   [simplify_get_tag_correct] (SimplifyUnaryPrimitivesProofs.v). For 92
   to 99 no landed statement is given here;
   SimplifyOpaqueIdentityStatesProofs.v names beside them the theorem
   [unary_arith_binds_states]
   (SimplifyUnaryArithBindsFullStatesProofs.v).

   THE FUNCTION ([is_int_simplify]). WITH [variant_only]: the
   relational primitive ([DA.map_denv], then [SPR.create] with the
   flag true). WITHOUT: [DA.typing_env] of the accumulator;
   [T.prove_is_int] of it and the type of the argument; BY THE ANSWER.
   It proves a boolean: [DA.denv], [DE.machine_width],
   [Target_ocaml_int.bool_], [T.this_naked_immediate] of the number,
   [DA.add_variable] of the variable with that type, [SPR.create] with
   the flag false. It does not know: [SPR.create_unknown] at
   [K.naked_immediate].

   THE TWO STATEMENTS. [d] is the landed model's term ([unary_term])
   and the kind is the landed one ([unary_kind]: the kind of the
   naked immediates, [is_int_binds_kinds_statement]). UNDER the eight
   premises of the theorem of the binding and the
   eight claims of [is_int_binds_claims]; where the model's argument
   is typed [ty_m] in [tenv] (the landed [argument_typed]), [ty_m] is
   a well-formed input of the model's prover (the landed premise) and
   has the narrowing premise, and the five conditions of no state on
   the model's values hold ([binds_premises_states]); FROM A STATE WITH
   [typed_binds_start] (the start of rows 109 and 110,
   SimplifyBoxTagBindsStatesSpec.v):
   - ROW 111 ([variant_only] false), from a state of record with [ok]
     that holds the accumulator, the term, the type of the argument
     and the variable: IF THE FUNCTION RETURNS a result at a state,
     [result_binds_states] at the readings of that state AND the
     landed [does_not_reify].
   - ROW 129 (any [variant_only]), where the term is a primitive, from
     a state that holds THE ARGUMENT too (the kit's entry of the site
     of [DA.map_denv] is on it): that, OR [variant_only] is true and
     the term is kept ([kept_type_not_read]: NOT COVERED, as landed).

   WHAT IS ASSUMED OF THE COMPILER'S CALLS. EACH IS ASSUMED. NOTHING OF
   THEM IS PROVED OF THE COMPILER. What was read and tested of each
   is said at the field whose text it is (named below at each claim).
   [is_int_binds_claims], eight:
   - [ib_typing_env], [ib_prove] (the narrowed claim on the prover,
     at the two booleans), [ib_this_bool] (a nest), [ib_make_result]:
     the texts of four of the six claims of row 169.
   - [ib_flag]: [SPR.create], IF IT RETURNS a result that is not
     rewritten, returns one whose flag is the flag given
     ([result_flag_is]). The text of [flag_of_create_ok].
   - [ib_type_unknown]: [T.unknown] AT [K.naked_immediate], IF IT
     RETURNS, returns a type that reads, at the state after, as the
     model's unknown type of the naked immediates. Narrower than
     [type_unknown_ok] (SimplifyUnaryGroupsStatesSpec.v), which gives it
     WITH the law of the reading of the constant [K.naked_immediate].
   - [ib_create_unknown_adds]: [SPR.create_unknown] AT
     [K.naked_immediate]: every guarded property of a normal return
     of the composite ([T.unknown] of the kind, then
     [DA.add_variable]) holds of the accumulator of the result that
     [SPR.create_unknown] returns, IF IT RETURNS, between the state of
     the call and the state after. IT DOES NOT ASSERT THAT THE TWO RUN
     ALIKE, nor that either returns. The text of
     [create_unknown_adds_ok] at that one kind.
   - [ib_unknown_flag]: the flag of that result is false. The text of
     [flag_of_create_unknown_ok] at that one kind.
   NO CLAIM ON [DA.add_variable] IS IN THE RECORD (row 169 has one).
   Here that call goes by the theorem of the binding
   ([add_variable_starts_carried]), UNDER ITS EIGHT PREMISES, EACH
   ASSUMED, as rows 108 to 110 and 128.
   THE THEOREM IS USED HERE AT TWO KINDS OF TYPE:
   - IN THE ARM WHERE THE PROVER PROVES A BOOLEAN: THE ALIAS TYPE OF THE
     NAKED 1 OR 0, which shows one constant AND IS AN ALIAS: a kind of
     type that an addendum to a note on the theorem, which this tree has
     not, is about. The addendum says that by their texts the
     claims of the theorem are meant there, and that evidence there
     is not known.
   - IN THE ARM WHERE IT DOES NOT KNOW: the unknown type of the naked
     immediates, inside the composite, as rows 91, 108 and 128 use
     the theorem at an unknown type.

   LIMITS THAT GO WITH THE STATEMENTS.
   - THE NARROWING: the calls whose argument's model type is the alias
     of a constant that is no tagged immediate are outside the
     statements. NOTHING IS PROVED OF THEM.
   - [result_binds_states] is the landed [result_binds] with the
     accumulator read through its text, as in rows 91 to 99, 108 to
     110 and 128. NO COROLLARY WITH THE LANDED [result_binds] ITSELF IS
     STATED HERE.
   - No reading or holding of the argument is required in row 111;
     row 129 asks that the state holds it, and no reading of it. The
     premises relate the type of the argument to [ty_m] and type the
     MODEL'S argument; they do not say that the argument reads as
     the model's. The start asks that the term reads as [d] at every
     later state with [ok] that holds it.
   - THE RELATIONAL CASE OF ROW 129 IS NOT COVERED, as landed: of it the
     statement says that the term is kept, and NOTHING OF THE TYPE
     THAT THE VARIABLE GETS NOR OF THE ACCUMULATOR.
   - NOTHING IS CONCLUDED OF THE ENVIRONMENT BEING KEPT, so no premise
     on the run that an equation keeps the environment is taken.
   - Nothing says that the function returns, nor anything of an
     exception or of a run out of fuel.

   NOT IN THIS FOLDER: the forms over a machine and their
   equivalences; an Example.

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
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec.
From SimplifyPortAgainstModel Require Export SimplifyIsIntGetTagStatesSpec
  SimplifyBoxTagBindsStatesSpec.
From SimplifyPortAgainstModel Require SimplifyUnaryBindsSpec
  SimplifyUnaryKindsSpec SimplifyUnaryPrimitivesSpec SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims                                                            *)
(* ======================================================================== *)

(* THE EIGHT CLAIMS OF ROWS 111 AND 129 THAT ARE NOT OF THE BINDING. The
   first four are four of the six claims of row 169
   ([is_int_correct_claims]); the fifth is the claim on the flag of
   [SPR.create]; the last three are of [SPR.create_unknown] AT
   [K.naked_immediate]. *)
Record is_int_binds_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  ib_typing_env : typing_env_reads_text St Rs Xs;
  ib_prove : forall b : bool, prove_is_int_narrow St Rs b;
  ib_this_bool :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
        (fun _ i s1 =>
           later_ok St s1 i (T.this_naked_immediate i)
             (fun _ ty s'' => type_reads (Rs s'') ty (bool_type b)));
  ib_make_result :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  ib_flag :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  ib_type_unknown :
    if_returns_ok St K.naked_immediate (T.unknown K.naked_immediate)
      (fun _ ty s' => type_reads (Rs s') ty naked_immediate_unknown);
  ib_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (port_unknown_then_add dacc x K.naked_immediate) Q ->
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  ib_unknown_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (term : Named.t),
      if_returns_ok St (dacc, x, K.naked_immediate, term)
        (SPR.create_unknown dacc x K.naked_immediate term)
        (fun _ r _ => result_flag_is r false)
}.

(* ======================================================================== *)
(* 2. The two statements                                                    *)
(* ======================================================================== *)

(* Row 111: [simplify_is_int_binds], WHERE THE TYPE OF THE ARGUMENT IS NOT
   THE ALIAS OF A CONSTANT OTHER THAN A TAGGED IMMEDIATE. *)
Definition simplify_is_int_binds_states_statement : Prop :=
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
    is_int_binds_claims (record_states starts) Rs Xs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
      (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int false in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg_ty, x)
        (is_int_simplify false dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* Row 129: [simplify_is_int_cases], under the same narrowing. *)
Definition simplify_is_int_cases_states_statement : Prop :=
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
    is_int_binds_claims (record_states starts) Rs Xs ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (variant_only : bool) (dacc : DA.t) (term : Named.t) (arg : Simple.t)
      (arg_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t) (x_m : variable)
      (arg_m : simple) (ty_m : flambda_type),
      let u := FlambdaPrimitiveModel.Is_int variant_only in
      let d := SimplifyUnaryKindsSpec.unary_term u arg_m in
      term_is_prim term ->
      FlambdaModelPrimitiveRunsSpec.argument_typed tenv arg_m ty_m ->
      FlambdaProversSpec.well_formed_input tenv ty_m ->
      constant_alias_is_tagged ty_m ->
      binds_premises_states good good' tenv x_m d
        (SimplifyUnaryBindsSpec.unary_kind u) ->
      if_returns_okp (record_states starts)
        (typed_binds_start (record_states starts) Rs Xs Vs dacc term arg_ty x
           tenv x_m d ty_m)
        (dacc, term, arg, arg_ty, x)
        (is_int_simplify variant_only dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           (result_binds_states good good' (Rs s') (Xs s') x_m
              (SimplifyUnaryBindsSpec.unary_kind u) tenv d r
            /\ SimplifyResultBindsSpec.does_not_reify r)
           \/ (variant_only = true
               /\ SimplifyUnaryPrimitivesSpec.kept_type_not_read term r)).

(* ======================================================================== *)
(* 3. Bridges (statements)                                                  *)
(* ======================================================================== *)

(* The kind of the [Let], of the two alias types and of the unknown
   type: the kind of the naked immediates. *)
Definition is_int_binds_kinds_statement : Prop :=
  (forall variant_only : bool,
     SimplifyUnaryBindsSpec.unary_kind
       (FlambdaPrimitiveModel.Is_int variant_only)
     = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
  /\ (forall b : bool,
        FlambdaTypeGrammar.kind (bool_type b)
        = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate)
  /\ FlambdaTypeGrammar.kind naked_immediate_unknown
     = FlambdaKindModel.Naked_number FlambdaKindModel.Kind_naked_immediate.

(* THE TYPES AT WHICH THE PROOFS USE THE THEOREM OF THE BINDING ARE THE
   LANDED [is_int_types]: the alias type of 1 or of 0, and the unknown
   type of the naked immediates. *)
Definition is_int_binds_types_statement : Prop :=
  (forall b : bool, SimplifyUnaryBindsSpec.is_int_types (bool_type b))
  /\ SimplifyUnaryBindsSpec.is_int_types naked_immediate_unknown.

(* The groups, and the claim on [DA.typing_env], give the eight
   claims. One way. *)
Definition groups_give_is_int_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    unary_provers_ok St Rs -> unary_makers_ok St Rs ->
    makers_claims St Rs Xs -> need_meet_binds_claims St Rs ->
    result_flags_claims St -> typing_env_reads_text St Rs Xs ->
    is_int_binds_claims St Rs Xs.

(* THE CLAIMS OF ROW 169 GIVE FOUR OF THE EIGHT: the claims on
   [DA.typing_env], on the prover, on [Target_ocaml_int.bool_] with
   [T.this_naked_immediate], and on [SPR.create] (the result made).
   The other four are given as premises. One way. *)
Definition correct_claims_give_is_int_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    is_int_correct_claims St Rs Xs ->
    need_meet_binds_claims St Rs -> unary_makers_ok St Rs ->
    result_flags_claims St -> is_int_binds_claims St Rs Xs.
