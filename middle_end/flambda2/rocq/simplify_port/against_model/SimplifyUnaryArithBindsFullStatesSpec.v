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

(* THE FULL BINDING OF THE Need_meet UNIT: the shared function
   [Unary_int_arith.simplify] of the unary primitives
   (Simplify_unary_primitive.v 465 to 506) in its branch of [Need_meet], IN
   THE FORM OF THE STATES, concluding OF THE RESULT what the [Let] that
   binds the variable gets ([result_binds_states]). Here: the statement, its
   premise over a machine as one definition ([gneed_meet_binds_premise],
   SimplifyUnaryArithBindsFullMachineSpec.v) at the machine of the text, the
   statement over a machine, and the statement that the two are one; and THE
   SEVEN DECLARED-MODULE-KIND INSTANCES of the modules of the integers
   (section 5). The proofs are in SimplifyUnaryArithBindsFullStatesProofs.v;
   the joint Example is SimplifyUnaryArithBindsFullJointExample.v.

   WHICH LANDED STATEMENTS THIS IS ABOUT (SimplifyUnaryBindsSpec.v; the
   Definitions start at 249, 286, 319, 352, 385, 418, 451 and 484):
   [unary_int_arith_binds_statement] and its seven instances
   [int_arith_tagged_binds_statement],
   [int_arith_naked_imm_binds_statement], [int_arith_int8_binds_statement],
   [int_arith_int16_binds_statement], [int_arith_int32_binds_statement],
   [int_arith_int64_binds_statement], [int_arith_nativeint_binds_statement].
   HERE: the statement of the function, and SEVEN DECLARED-MODULE-KIND
   INSTANCES (section 5), whose conclusion has every part of the landed one
   ([result_binds], with the accumulator read through its text, AND
   [does_not_reify]) AT THE DECLARED KIND [kind_of_int_or_float
   NAI.For_*.standard_int_or_float_kind]: the text declares each module's
   kind as a parameter, so this is not by definition the landed FIXED model
   kind. THE LANDED STATEMENTS AT THEIR FIXED KINDS are stated again by the
   eight bridges of SimplifyUnaryArithBindsFixedKindsStatesSpec.v, each with
   the landed premise that identifies the kind. WHAT DIFFERS FROM THE
   LANDED: the premises (the form of the states, the groups narrowed to what
   the proof uses; no landed group whole; the landed [kinds_inputs_read] is
   not taken: [d] is any defining expression whose premises hold, not only
   [unary_term u arg_m]; AND PREMISES THAT THE LANDED DOES NOT TAKE:
   [prover_keeps], and of the nine of the model's values [type_fits], the
   free variables of the type in scope, [runs_typed] and [type_tags_hold],
   which the landed [binds_premises] has not); the nest asked from the
   states after the call (the landed asks [DA.typing_env] and the prover
   from every state); and the accumulator read through its text.

   IN PLAIN WORDS, AGAINST THE UNIT BEFORE
   (SimplifyUnaryArithBindsStatesSpec.v, whose statement concluded only that
   the result is of the term and that its accumulator has a type for the
   variable that reads as the unknown type).
   - WHAT A CALLER MUST NOW GIVE THAT THE UNIT BEFORE DID NOT: THE NINE OF
     THE MODEL'S VALUES of the theorem of the binding, AT THE UNKNOWN TYPE
     OF THE KIND OF THE MODULE ([binding_model_premises]: the environment is
     well formed and fits, [x_m] is not in it, the type fits and its free
     variables are in scope, [d] runs typed at it, [good_valid],
     [type_tags_hold], [good_kept_by_binding]); THAT THE TERM READS AS [d]
     at the later states that hold it; that the bound variable reads as
     [x_m] from the states after the call; the laws, the claims of text and
     the three groups of claims of the theorem of the binding; and the claim
     of [T.unknown]. The claim of [SPR.create_unknown] is now the composite
     form of [unary_binders_ok] ([create_unknown_adds_ok]: the composite of
     [T.unknown] and [DA.add_variable]), in the place of the claim of the
     unit before that read the type of the variable in the accumulator
     ([uac_unknown] of [unary_arith_claims],
     SimplifyUnaryArithPremisesStatesSpec.v). And the claim that the flag of
     the result of [SPR.create_unknown] is false
     ([flag_of_create_unknown_ok] of [result_flags_claims],
     SimplifyDefinitionsStatesSpec.v), for [does_not_reify].
   - WHAT IS NO LONGER TAKEN: that [tenv] is not bottom, and that the
     accumulator has no type for the variable at the state of the call
     (and with it the law that the type of a variable follows the
     states). The theorem of the binding asks instead that [x_m] is
     not in [tenv].
   - THE TWO PREMISES "AT EVERY LATER STATE WITH [ok] THAT HOLDS ...",
     of the accumulator and of the term, ARE EACH ANCHORED AFTER THE
     STATE OF THE CALL: they are asked of the states with [ok] that
     come after it ([stays] from it) and hold the value, NOT AT EVERY
     STATE. So are the reading of the bound variable and the nest.

   WHAT THE STATEMENT CONCLUDES. On a return of the text,
   [result_binds_states] and [does_not_reify]. The displayed proof reaches
   Simplified/Ok; the stated result_binds_states predicate itself permits
   Invalid when never_runs holds. In the case [Ok]: there are a term [d'] of
   the model and an environment [tenv'] such that the term of the result
   reads as [d'], [d] runs as [d'] in [tenv], the typing environment OF THE
   TEXT of the accumulator of the result reads as [tenv'] at the state
   after, and the [Let] of [x_m], of the kind of the module, of [d], in
   [tenv], starts in [tenv'] ([let_starts]). It is the landed [result_binds]
   (SimplifyResultBindsSpec.v) WITH ONE CHANGE: the accumulator is read
   through its text ([env_reads] of [accumulator_typing_env]) and not by the
   landed [accumulator_reads], as in the theorem of the binding
   (SimplifyBindingStatesSpec.v). AND THE RESULT DOES NOT ASK FOR
   REIFICATION ([does_not_reify] of SimplifyResultBindsSpec.v: it is false
   of a [Rewritten] result; it is true of an Invalid one without
   constraining its flag; of an [Ok] one it asks that the flag is false), as
   the landed statement concludes. The proof reaches [Ok], with the flag
   false. A [Rewritten] result makes the conclusion [False]; an Invalid one
   makes it [never_runs].

   THE PREMISES. Those of the theorem of the binding
   ([add_variable_starts_states_statement], SimplifyBindingStatesSpec.v) as
   they are: the two laws that follow, the two that a text held is held,
   the four claims of text, [name_kind_claims], [definition_joined],
   [equation_claims], and the nine of the model's values, at the type that
   the variable gets: THE MODEL'S UNKNOWN TYPE OF THE KIND OF THE MODULE.
   Beside: THE FOUR CLAIMS OF THE UNIT ([need_meet_binds_claims]:
   [to_kind], [T.unknown], [SPR.create_unknown] and its flag; each a field
   of a group, [kind_contracts_ok], [unary_binders_ok] or
   [result_flags_claims], which gives it:
   [unary_groups_give_need_meet_binds_claims]); that the prover keeps the
   states ([prover_keeps]); and THE START CONDITION
   ([need_meet_binds_start]), of the state of the call: at every later
   state with [ok] that holds the accumulator, the typing environment of
   its text reads as [tenv]; at every later state with [ok] that holds the
   term, the term reads as [d] ([term_reads_as]); the bound variable reads
   as [x_m] from the states after ([bound_variable_reads_after]); and the
   nest that answers [Need_meet] ([need_meet_answered_calls]).
   NOT TAKEN, of the start of the unit before ([unary_arith_start]): that
   [tenv] is not bottom, and that the accumulator has no type for the
   variable; the theorem of the binding asks instead that [x_m] is not in
   [tenv] (in [binding_model_premises]).

   THE STATEMENT OVER A MACHINE ([unary_arith_binds_machine_statement])
   has ONE PREMISE, the instance at the machine of the text
   ([port_need_meet_binds_premise]) of [gneed_meet_binds_premise]; THE
   TWO STATEMENTS ARE ONE ([unary_arith_binds_machine_iff]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_unary_primitive.
From SimplifyPort.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple Or_invalid
  Simplified_named Simplify_primitive_result Name Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPortAgainstModel Require Export SimplifyBindingStatesSpec
  SimplifyUnaryArithBindsStatesSpec SimplifyUnaryArithBindsFullMachineSpec.
From SimplifyPortAgainstModel Require SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the statement concludes                                         *)
(* ======================================================================== *)

(* THE TERM READS AS [d]: every simplified term that is the term reads
   as [d] (the landed [result_term_reads]). *)
Definition term_reads_as (R : readings) (term : Named.t) (d : named)
    : Prop :=
  forall t : SimplifyPort.decl.Simplified_named.simplified_named,
    is_the_term term t -> SimplifyResultBindsSpec.result_term_reads R t d.

(* WHAT A RESULT GIVES THE [Let]: the landed [result_binds] with the
   accumulator read through its text. *)
Definition result_binds_states
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (X : expr_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid =>
      FlambdaModelPrimitiveRunsSpec.never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        SimplifyResultBindsSpec.result_term_reads R
          (SimplifyPort.decl.Simplified_named.named sn) d'
        /\ FlambdaModelPrimitiveRunsSpec.runs_as tenv d d'
        /\ env_reads R (accumulator_typing_env X (SPR.dacc simplified)) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* ======================================================================== *)
(* 2. The four claims of the unit, and the start condition                  *)
(* ======================================================================== *)

(* THE FOUR CLAIMS OF THE UNIT: [to_kind_ok] of [kind_contracts_ok],
   [type_unknown_ok] and [create_unknown_adds_ok] of [unary_binders_ok]
   (SimplifyUnaryGroupsStatesSpec.v), [flag_of_create_unknown_ok] of
   [result_flags_claims] (SimplifyDefinitionsStatesSpec.v), copied;
   ASSUMED there, with what was read and tested. *)
Record need_meet_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  nb_to_kind :
    forall k : K.Standard_int_or_float.t,
      if_returns_ok St k (K.Standard_int_or_float.to_kind k)
        (fun _ kind _ => kind_of_compiler kind = kind_of_int_or_float k);
  nb_type_unknown :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  nb_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, k, term) (port_unknown_then_add dacc x k) Q ->
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  nb_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r _ => result_flag_is r false)
}.

(* The three groups give the four. *)
Definition unary_groups_give_need_meet_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    kind_contracts_ok St Rs -> unary_binders_ok St Rs ->
    result_flags_claims St -> need_meet_binds_claims St Rs.

(* THE START CONDITION, of the state [s] of the call of the text. *)
Definition need_meet_binds_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    {A : Type} (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut A))
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (s : ocaml_state)
    : Prop :=
  (forall s' : ocaml_state,
     ok St s' -> stays St s s' -> held St s' dacc ->
     env_reads (Rs s') (accumulator_typing_env (Xs s') dacc) tenv)
  /\ (forall s' : ocaml_state,
        ok St s' -> stays St s s' -> held St s' term ->
        term_reads_as (Rs s') term d)
  /\ bound_variable_reads_after St Vs s x x_m
  /\ need_meet_answered_calls St prover dacc arg_ty s.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

Definition unary_arith_binds_states_statement : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    forall (cn cs : dcode) (is_empty : dEl cs -> M bool)
      (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
      (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
      (kind : K.Standard_int_or_float.t)
      (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
      (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
      (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (d : named),
      prover_keeps (record_states starts) cs prover ->
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (kind_of_int_or_float kind)) d ->
      if_returns_okp (record_states starts)
        (need_meet_binds_start (record_states starts) Rs Xs Vs prover dacc
           term arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x, kind)
        (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
           kind prover these op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (kind_of_int_or_float kind) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* ======================================================================== *)
(* 4. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE FOUR CLAIMS over a machine, at the machine of the text. *)
Definition port_need_meet_binds_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gneed_meet_binds_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Named.t) (dcode_of K.Standard_int_or_float.t) SPR.t
    (fun s => port_readings (Rs s)) kind_of_compiler kind_of_int_or_float
    port_result_is result_flag_is K.Standard_int_or_float.to_kind T.unknown
    port_unknown_then_add SPR.create_unknown.

Definition port_need_meet_binds_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_need_meet_binds_claims St Rs <-> need_meet_binds_claims St Rs.

(* THE WHOLE PREMISE AT THE MACHINE OF THE TEXT: the instance of
   [gneed_meet_binds_premise] at the codes of the declared types and of
   the two records of the text, the readings of each state, the
   declared normal mode, the declared calls, the two functions of the
   text, and the unit's calls and prover. *)
Definition port_need_meet_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (kind : K.Standard_int_or_float.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gneed_meet_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t) (dcode_of Named.t)
    (dcode_of K.Standard_int_or_float.t)
    (c_opaque1 o_Flambda2_types__meet_shortcut cs) Dn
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
    T.Typing_env.add_equation kind_of_compiler kind_of_int_or_float
    port_result_is result_flag_is (fun st t dm => term_reads_as (Rs st) t dm)
    K.Standard_int_or_float.to_kind T.unknown port_unknown_then_add
    SPR.create_unknown DA.typing_env prover T.Need_meet good good' dacc
    term arg_ty x kind tenv x_m d s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE. *)
Definition unary_arith_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (cn cs : dcode)
    (is_empty : dEl cs -> M bool)
    (map : (dEl cn -> M (dEl cn)) -> dEl cs -> M (dEl cs))
    (swap_byte_endianness not_ : dEl cn -> M (dEl cn))
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (these : dEl cs -> M T.t) (op : P.unary_int_arith_op) (dacc : DA.t)
    (term : Named.t) (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (n : nat)
    (s : ocaml_state),
    port_need_meet_binds_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of cs prover good good' dacc term arg_ty x kind tenv x_m d s ->
    wp
      (U.Unary_int_arith.simplify is_empty map swap_byte_endianness not_
         kind prover these op dacc term arg arg_ty x)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (kind_of_int_or_float kind) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.

(* The two statements are one. *)
Definition unary_arith_binds_machine_iff_statement : Prop :=
  unary_arith_binds_machine_statement <-> unary_arith_binds_states_statement.

(* ======================================================================== *)
(* 5. The seven declared-module-kind instances                             *)
(* ======================================================================== *)

(* THE STATEMENT OF ONE MODULE, of its kind, its prover and the instance
   [simplify] of its module: the statement of section 3 at those
   arguments, WITH NO SEPARATE [prover_keeps] PREMISE (each instance's
   prover is a call of the list of record; its answer is still
   constrained by the nest) and the held inputs [(dacc, term, arg_ty,
   x)], without the kind (the kind of a module is a declared constant;
   the proofs show it held at every state with [ok]). *)
Definition need_meet_binds_instance_states (cs : dcode)
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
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
    need_meet_binds_claims (record_states starts) Rs ->
    forall (op : P.unary_int_arith_op) (dacc : DA.t) (term : Named.t)
      (arg : Simple.t) (arg_ty : T.t) (x : Bound_var.t)
      (good good' : Typing_env.t -> static_env -> env -> Prop)
      (tenv : Typing_env.t) (x_m : variable) (d : named),
      binding_model_premises good good' tenv x_m
        (FlambdaTypeGrammar.unknown (kind_of_int_or_float kind)) d ->
      if_returns_okp (record_states starts)
        (need_meet_binds_start (record_states starts) Rs Xs Vs prover dacc
           term arg_ty x tenv x_m d)
        (dacc, term, arg_ty, x)
        (simplify op dacc term arg arg_ty x)
        (fun _ (r : SPR.t) s' =>
           result_binds_states good good' (Rs s') (Xs s') x_m
             (kind_of_int_or_float kind) tenv d r
           /\ SimplifyResultBindsSpec.does_not_reify r).

(* THE SAME OVER A MACHINE: the one premise at the module's arguments; it
   also asks [gprover_keeps] and the kind held (see [instance_iff]). *)
Definition need_meet_binds_instance_machine (cs : dcode)
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (op : P.unary_int_arith_op)
    (dacc : DA.t) (term : Named.t) (arg : Simple.t) (arg_ty : T.t)
    (x : Bound_var.t) (good good' : Typing_env.t -> static_env -> env -> Prop)
    (tenv : Typing_env.t) (x_m : variable) (d : named) (n : nat)
    (s : ocaml_state),
    port_need_meet_binds_premise (record_states starts) Rs Xs tnm nmr Vs
      kind_of cs prover good good' dacc term arg_ty x kind tenv x_m d s ->
    wp (simplify op dacc term arg arg_ty x)
      (fun r s' =>
         result_binds_states good good' (Rs s') (Xs s') x_m
           (kind_of_int_or_float kind) tenv d r
         /\ SimplifyResultBindsSpec.does_not_reify r)
      any_exn n s.

Module NAI := SimplifyPort.decl.Number_adjuncts.

(* THE SEVEN, in the order of the landed SimplifyUnaryBindsSpec.v (286
   to 484), AT THE DECLARED KIND OF EACH MODULE. Each:
   the statement in the form of the states, over a machine, and that the
   two are one. *)
Definition int_arith_tagged_binds_states_statement : Prop :=
  need_meet_binds_instance_states
    (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
    NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.
Definition int_arith_tagged_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine
    (dcode_of NAI.For_tagged_immediates.Num.Set_.t)
    NAI.For_tagged_immediates.standard_int_or_float_kind
    NAI.For_tagged_immediates.unboxed_prover
    U.Unary_int_arith_tagged_immediate.simplify.
Definition int_arith_tagged_binds_iff_statement : Prop :=
  int_arith_tagged_binds_machine_statement
  <-> int_arith_tagged_binds_states_statement.

Definition int_arith_naked_imm_binds_states_statement : Prop :=
  need_meet_binds_instance_states
    (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind
    NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.
Definition int_arith_naked_imm_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine
    (dcode_of NAI.For_naked_immediates.Num.Set_.t)
    NAI.For_naked_immediates.standard_int_or_float_kind
    NAI.For_naked_immediates.unboxed_prover
    U.Unary_int_arith_naked_immediate.simplify.
Definition int_arith_naked_imm_binds_iff_statement : Prop :=
  int_arith_naked_imm_binds_machine_statement
  <-> int_arith_naked_imm_binds_states_statement.

Definition int_arith_int8_binds_states_statement : Prop :=
  need_meet_binds_instance_states (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.
Definition int_arith_int8_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine (dcode_of NAI.For_int8s.Num.Set_.t)
    NAI.For_int8s.standard_int_or_float_kind NAI.For_int8s.unboxed_prover
    U.Unary_int_arith_naked_int8.simplify.
Definition int_arith_int8_binds_iff_statement : Prop :=
  int_arith_int8_binds_machine_statement
  <-> int_arith_int8_binds_states_statement.

Definition int_arith_int16_binds_states_statement : Prop :=
  need_meet_binds_instance_states (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.
Definition int_arith_int16_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine (dcode_of NAI.For_int16s.Num.Set_.t)
    NAI.For_int16s.standard_int_or_float_kind NAI.For_int16s.unboxed_prover
    U.Unary_int_arith_naked_int16.simplify.
Definition int_arith_int16_binds_iff_statement : Prop :=
  int_arith_int16_binds_machine_statement
  <-> int_arith_int16_binds_states_statement.

Definition int_arith_int32_binds_states_statement : Prop :=
  need_meet_binds_instance_states (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.
Definition int_arith_int32_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine (dcode_of NAI.For_int32s.Num.Set_.t)
    NAI.For_int32s.standard_int_or_float_kind NAI.For_int32s.unboxed_prover
    U.Unary_int_arith_naked_int32.simplify.
Definition int_arith_int32_binds_iff_statement : Prop :=
  int_arith_int32_binds_machine_statement
  <-> int_arith_int32_binds_states_statement.

Definition int_arith_int64_binds_states_statement : Prop :=
  need_meet_binds_instance_states (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.
Definition int_arith_int64_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine (dcode_of NAI.For_int64s.Num.Set_.t)
    NAI.For_int64s.standard_int_or_float_kind NAI.For_int64s.unboxed_prover
    U.Unary_int_arith_naked_int64.simplify.
Definition int_arith_int64_binds_iff_statement : Prop :=
  int_arith_int64_binds_machine_statement
  <-> int_arith_int64_binds_states_statement.

Definition int_arith_nativeint_binds_states_statement : Prop :=
  need_meet_binds_instance_states (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind
    NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.
Definition int_arith_nativeint_binds_machine_statement : Prop :=
  need_meet_binds_instance_machine (dcode_of NAI.For_nativeints.Num.Set_.t)
    NAI.For_nativeints.standard_int_or_float_kind
    NAI.For_nativeints.unboxed_prover
    U.Unary_int_arith_naked_nativeint.simplify.
Definition int_arith_nativeint_binds_iff_statement : Prop :=
  int_arith_nativeint_binds_machine_statement
  <-> int_arith_nativeint_binds_states_statement.
