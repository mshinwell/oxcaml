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

(* CR mshinwell: [type_this_bool_states] asks the two calls of the
   branch Proved of [simplify_phys_equal] in the order of the compiler's
   text. It is a predicate of these proofs, and not a transcription of
   that text as a function (PROVENANCE.md has the row). This file has
   the MIT header of an original file: are more credits owed? *)


(* The theorems here are about [simplify_phys_equal]
   (Simplify_binary_primitive.v), which simplifies the physical equality
   [op] of two arguments, gives the result variable its type by
   [DA.add_variable] and then makes the result by [SPR.create]. The proofs
   are in SimplifyPhysBoundStatesProofs.v. README.md explains the terms
   reading, contract, model, Rocq text of Simplify, states of record, form
   of the states, [result_binds] and [does_not_reify].

   The main theorem, [phys_equal_bound_statement], is a form of
   [simplify_phys_equal_binds_statement] (SimplifyPhysEqualBindsSpec.v) at
   the states of record. If the function starts from a state with [ok] that
   holds the accumulator, the term, the two argument types and the result
   variable, and returns a result [r] at a state [s'], [result_binds_text]
   and [does_not_reify] hold of [r] at [s']. The corollary
   [phys_equal_binds_scoped_statement] concludes [result_binds].

   The fields of [phys_bound_claims] are unproved claims on the calls of the
   function. The theorem assumes them and the laws of the states
   ([phys_bound_premise]), [phys_bound_start] at the state of the call,
   [argument_typed] of each argument, that [tenv] and the argument types are
   well formed ([well_formed_input]) and the types not both the alias type of
   the poison constant of one kind, and [binds_premises_states].

   [phys_bound_machine_statement], equivalent to the theorem, has instead
   the one premise [port_phys_bound_premise], at the machine of the text. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
From Simplify.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
  SimplifyResultBindsSpec SimplifyUnaryContractsSpec
  SimplifyPhysEqualStatesSpec SimplifyPhysEqualMachineSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyPhysBoundMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the result gives the [Let]                                       *)
(* ======================================================================== *)

(* The cases of [result_binds] (SimplifyResultBindsSpec.v) at the state
   [s']. For a result with a term, [x_m] is in scope in terms under [tenv'],
   a reading of [accumulator_typing_env] at [s'] and at every later state. *)
Definition result_binds_text
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid => never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        result_term_reads (Rs s')
          (Simplify.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ env_reads (Rs s')
             (accumulator_typing_env (Xs s') (SPR.dacc simplified)) tenv'
        /\ in_scope_in_terms tenv' x_m
        /\ (forall s1 : ocaml_state,
              stays St s' s1 ->
              env_reads (Rs s1)
                (accumulator_typing_env (Xs s1) (SPR.dacc simplified)) tenv')
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* [result_binds_text] gives [result_binds], under [value_text_claims] at
   [Xs s']. *)
Definition result_binds_text_gives_landed_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (x_m : variable)
    (kind : flambda_kind) (tenv : Typing_env.t) (d : named) (r : SPR.t)
    (s' : ocaml_state),
    value_text_claims (Xs s') ->
    result_binds_text good good' St Rs Xs x_m kind tenv d r s' ->
    result_binds good good' (Rs s') x_m kind tenv d r.

(* ======================================================================== *)
(* 2. The contracts on the calls                                            *)
(* ======================================================================== *)

(* [type_this_bool] of [unary_makers] in the form of the states: if
   [Target_ocaml_int.bool_] returns a number and [T.this_naked_immediate]
   then returns a type of it, the type has the reading of 1 or 0 after. *)
Definition type_this_bool_states (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
    if_returns_ok St (mw, b) (Simplify.decl.Target_ocaml_int.bool_ mw b)
      (fun _ i s' =>
         later_ok St s' i (T.this_naked_immediate i)
           (fun _ ty s'' =>
              type_reads (Rs s'') ty
                (this_naked_immediate (if b then 1%Z else 0%Z)))).

(* [unary_makers] at one reading gives [type_this_bool_states] with that
   reading at every state, for every record of states. *)
Definition type_this_bool_gives_statement : Prop :=
  forall R : readings,
    unary_makers R ->
    forall St : states, type_this_bool_states St (fun _ => R).

(* Contracts on the calls of [simplify_phys_equal], in the form of the
   states: six fields of [phys_equal_state_claims]
   (SimplifyPhysEqualStatesSpec.v), one of [result_flags_claims]
   (SimplifyDefinitionsStatesSpec.v), and [type_this_bool_states]. *)
Record phys_bound_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [DA.typing_env]: the field [typing_env_ok]. *)
  bound_typing_env_ok :
    forall (dacc : DA.t) (tenv : Typing_env.t),
      if_returns_ok St dacc (DA.typing_env dacc)
        (fun s te s' =>
           accumulator_reads (Rs s) dacc tenv -> env_reads (Rs s') te tenv);
  (* [T.prove_physical_equality]: the field [prover_ok]. *)
  bound_prover_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (ty1_m ty2_m : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.prove_physical_equality te ty1 ty2)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty1 ty1_m ->
           type_reads (Rs s) ty2 ty2_m ->
           FlambdaProversSpec.well_formed_input tenv ty1_m ->
           FlambdaProversSpec.well_formed_input tenv ty2_m ->
           ~ two_poisons_of_one_kind ty1_m ty2_m ->
           forall b : bool,
             answer = T.Proved b ->
             FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
             = Some (FlambdaProvers.Proof_of_property.Proved b));
  (* [Simple.untagged_const_bool]: the field [make_bool_constant_ok]. *)
  bound_bool_constant_ok :
    forall (mw : Simplify.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (Simple.untagged_const_bool mw b)
        (fun _ v s' =>
           simple_reads (Rs s') v (FlambdaSimplifyPassSpec.naked_bool_const b));
  (* [Target_ocaml_int.all_bools], then [T.these_naked_immediates] from a
     later state: the field [all_bools_ok]. *)
  bound_all_bools_ok :
    forall mw : Simplify.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (Simplify.decl.Target_ocaml_int.all_bools mw)
        (fun _ bools s' =>
           later_ok St s' bools (T.these_naked_immediates bools)
             (fun _ ty s'' => type_reads (Rs s'') ty any_naked_bool));
  (* [Named.create_simple]: the field [make_simple_ok]. *)
  bound_term_of_simple_ok :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple v);
  (* [SPR.create]: the result is neither rewritten nor Invalid, and keeps
     the accumulator given and, for a simple or a primitive, the term given
     ([port_result_is]). The field [make_result_ok]. *)
  bound_result_of_term_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => port_result_is r term dacc);
  (* [SPR.create]: a [Simplified] result has the flag given. The field
     [flag_of_create_ok] of [result_flags_claims]. *)
  bound_flag_of_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* The type of a boolean: [type_this_bool_states]. *)
  bound_type_this_bool_ok : type_this_bool_states St Rs
}.

(* [gphys_bound_claims] (SimplifyPhysBoundMachineSpec.v) at the machine of
   the text, the codes of the declared types and the declared calls. *)
Definition port_phys_bound_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gphys_bound_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.Set_.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t) SPR.t
    (fun st => port_readings (Rs st)) (@T.Proved bool)
    Simplify.decl.Flambda.Simple port_result_is result_flag_is
    DA.typing_env T.prove_physical_equality Simple.untagged_const_bool
    Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    Simplify.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create.

(* [port_phys_bound_claims] is equivalent to [phys_bound_claims]. *)
Definition port_phys_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_phys_bound_claims St Rs <-> phys_bound_claims St Rs.

(* [phys_equal_state_claims], [result_flags_claims] and
   [type_this_bool_states] give [phys_bound_claims]. *)
Definition groups_give_phys_bound_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    phys_equal_state_claims St Rs DA.typing_env T.prove_physical_equality
      Simple.untagged_const_bool
      Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
      Named.create_simple SPR.create DA.add_variable ->
    result_flags_claims St ->
    type_this_bool_states St Rs ->
    phys_bound_claims St Rs.

(* ======================================================================== *)
(* 3. The premise, and the start                                            *)
(* ======================================================================== *)

(* [phys_equal_inputs_read] (SimplifyPhysEqualContractsSpec.v), with [tenv]
   a reading of the typing environment [accumulator_typing_env] in place of
   [accumulator_reads]. *)
Definition phys_equal_inputs_read_text (R : readings) (X : expr_readings)
    (dacc : DA.t) (term : Named.t) (op : P.equality_comparison)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
    (arg2_m : simple) (ty2_m : flambda_type) : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ simple_reads R arg1 arg1_m
  /\ type_reads R arg1_ty ty1_m
  /\ simple_reads R arg2 arg2_m
  /\ type_reads R arg2_ty ty2_m
  /\ (exists a1 a2 : Simple.t,
        port_prim_args op term a1 a2
        /\ simple_reads R a1 arg1_m
        /\ simple_reads R a2 arg2_m).

(* [phys_equal_inputs_read_text] gives [phys_equal_inputs_read], under
   [value_text_claims]. *)
Definition phys_equal_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (op : P.equality_comparison) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type),
    value_text_claims X ->
    phys_equal_inputs_read_text R X dacc term op arg1 arg1_ty arg2 arg2_ty
      tenv arg1_m ty1_m arg2_m ty2_m ->
    phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
      arg1_m ty1_m arg2_m ty2_m.

(* The contracts and laws that the theorem assumes, over a record of states
   and readings [Rs] at each state. [Vs] gives the model's variable of a
   variable at a state, and [kind_of] the model's kind of a kind. *)
Definition phys_bound_premise (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  readings_follow St Rs
  /\ reading_held St (fun s => da_text (Xs s))
  /\ reading_held St (fun s => de_text (Xs s))
  /\ (forall s : ocaml_state, value_text_claims (Xs s))
  /\ (forall s : ocaml_state, binding_text_claims (Xs s))
  /\ phys_bound_claims St Rs
  /\ name_kind_claims St Rs tnm nmr Vs kind_of
  /\ definition_joined St Rs Vs kind_of definition_holds
  /\ equation_claims St Rs tnm nmr.

(* What the theorem assumes at the state of the call: the inputs have
   readings there, and from later states the result variable has the
   reading [x_m] at the normal name mode ([bound_variable_reads_after]). *)
Definition phys_bound_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  phys_equal_inputs_read_text (Rs s) (Xs s) dacc term op arg1 arg1_ty arg2
    arg2_ty tenv arg1_m ty1_m arg2_m ty2_m
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* [term] is the term given to Simplify and [x] the result variable. The
   [Let] is in [tenv] and binds [x_m] to the model's physical equality [op]
   of the arguments, at the kind of naked immediates. *)
Definition phys_equal_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      (* CR-someday mshinwell: This premise leaves out two arguments whose
         types are both the alias type of the poison constant of one kind.
         The comment on [two_poisons_of_one_kind]
         (SimplifyPhysEqualContractsSpec.v) says how the compiler and the
         model differ there. *)
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_bound_start (record_states starts) Rs Xs Vs op dacc term arg1
           arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_text good good' (record_states starts) Rs Xs x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r s'
           /\ does_not_reify r).

(* The corollary of [phys_equal_bound_statement], with the same premises:
   it concludes [result_binds] at the state after the call. *)
Definition phys_equal_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_bound_start (record_states starts) Rs Xs Vs op dacc term arg1
           arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds good good' (Rs s') x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 5. The statement over a machine                                          *)
(* ======================================================================== *)

(* The whole premise of the theorem: [gphys_bound_premise]
   (SimplifyPhysBoundMachineSpec.v) at the machine of the text, the declared
   types and calls, and the model's physical equality of the arguments. *)
Definition port_phys_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  gphys_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.Set_.t)
    (dcode_of Simplify.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t)
    Dn SPR.t Simplify.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    Simplify.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) (@T.Proved bool)
    Simplify.decl.Flambda.Simple port_result_is result_flag_is
    (port_prim_args op) Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable DA.typing_env
    T.prove_physical_equality Simple.untagged_const_bool
    Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    Simplify.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create Simplify.decl.Name.var T.kind
    Simplify.decl.Bound_var.var Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term arg1 arg1_ty arg2 arg2_ty
    x tenv arg1_m ty1_m arg2_m ty2_m x_m (phys_equal op arg1_m arg2_m) s.

(* The theorem with [port_phys_bound_premise] as its one premise; no part
   of that premise is in a form over [M]. *)
Definition phys_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type) (x_m : variable) (n : nat) (s : ocaml_state),
    port_phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of
      good good' op dacc term arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m
      arg2_m ty2_m x_m s ->
    wp
      (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_text good good' (record_states starts) Rs Xs x_m
           (Naked_number Kind_naked_immediate) tenv
           (phys_equal op arg1_m arg2_m) r s'
         /\ does_not_reify r)
      any_exn n s.

(* [phys_bound_machine_statement] and the theorem are equivalent. *)
Definition phys_bound_machine_statement_iff_statement : Prop :=
  phys_bound_machine_statement <-> phys_equal_bound_statement.
