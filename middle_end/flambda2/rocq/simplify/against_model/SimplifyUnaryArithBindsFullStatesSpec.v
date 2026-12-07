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

(* The theorems stated here are about [U.Unary_int_arith.simplify]
   (Simplify_unary_primitive.v lines 465 to 506), shared by the unary
   integer arithmetic primitives, in its branch where the prover answers
   [Need_meet]. README.md explains the terms reading, contract, the form of
   the states, over a machine and nest of premises on calls. The proofs are
   in SimplifyUnaryArithBindsFullStatesProofs.v.

   [unary_arith_binds_states_statement], in the form of the states, says: if
   the function returns a result [r], [result_binds_states] and
   [does_not_reify] hold of [r]. It assumes the laws and contracts of the
   theorem about binding a variable, [add_variable_starts_states_statement]
   (SimplifyBindingStatesSpec.v), and its premises on the model's values,
   [binding_model_premises], at the model's unknown type of the module's
   kind. It also assumes the contracts [need_meet_binds_claims], that the
   prover keeps the states ([prover_keeps]), and [need_meet_binds_start] at
   the state of the call.

   The file also states the same theorem with one premise, the instance of
   [gneed_meet_binds_premise] at the machine of the text, and that the two
   statements are equivalent. Section 5 states the theorem at each of the
   seven modules of integers, at the kind that the Rocq text declares for
   the module. These are forms of [unary_int_arith_binds_statement] and its
   seven instances (SimplifyUnaryBindsSpec.v) with other premises;
   SimplifyUnaryArithBindsFixedKindsStatesSpec.v gives them at the fixed
   kinds. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_unary_primitive.
From Simplify.decl Require Bound_var Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Simple Or_invalid
  Simplified_named Simplify_primitive_result Name Name_mode Variable_.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyAgainstModel Require Export SimplifyBindingStatesSpec
  SimplifyUnaryArithBindsStatesSpec SimplifyUnaryArithBindsFullMachineSpec.
From SimplifyAgainstModel Require SimplifyResultBindsSpec
  FlambdaModelPrimitiveRunsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the statement concludes                                         *)
(* ======================================================================== *)

(* Every simplified term that is [term] ([is_the_term]) has the reading
   [d] ([result_term_reads]). *)
Definition term_reads_as (R : readings) (term : Named.t) (d : named)
    : Prop :=
  forall t : Simplify.decl.Simplified_named.simplified_named,
    is_the_term term t -> SimplifyResultBindsSpec.result_term_reads R t d.

(* What a result gives the [Let] of [x_m]: [result_binds], except that the
   reading [tenv'] is of the typing environment of the text of the result's
   accumulator ([accumulator_typing_env]). *)
Definition result_binds_states
    (good good' : Typing_env.t -> static_env -> env -> Prop) (R : readings)
    (X : expr_readings) (x_m : variable) (kind : flambda_kind)
    (tenv : Typing_env.t) (d : named) (r : SPR.t) : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Rewritten _ => False
  | Simplify.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | Simplify.decl.Or_invalid.Invalid =>
      FlambdaModelPrimitiveRunsSpec.never_runs tenv d
    | Simplify.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        SimplifyResultBindsSpec.result_term_reads R
          (Simplify.decl.Simplified_named.named sn) d'
        /\ FlambdaModelPrimitiveRunsSpec.runs_as tenv d d'
        /\ env_reads R (accumulator_typing_env X (SPR.dacc simplified)) tenv'
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* ======================================================================== *)
(* 2. The four claims of the unit, and the start condition                  *)
(* ======================================================================== *)

(* Four contracts, copies of [to_kind_ok] of [kind_contracts_ok],
   [type_unknown_ok] and [create_unknown_adds_ok] of [unary_binders_ok]
   (SimplifyUnaryGroupsStatesSpec.v), and [flag_of_create_unknown_ok] of
   [result_flags_claims] (SimplifyDefinitionsStatesSpec.v). *)
Record need_meet_binds_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [K.Standard_int_or_float.to_kind k] answers a kind that
     [kind_of_compiler] maps to [kind_of_int_or_float k]. *)
  nb_to_kind :
    forall k : K.Standard_int_or_float.t,
      if_returns_ok St k (K.Standard_int_or_float.to_kind k)
        (fun _ kind _ => kind_of_compiler kind = kind_of_int_or_float k);
  (* [T.unknown k] answers a type whose reading, at the state after, is the
     model's unknown type of the kind of [k]. *)
  nb_type_unknown :
    forall k : K.t,
      if_returns_ok St k (T.unknown k)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.unknown (kind_of_compiler k)));
  (* Consider returns from states with [ok] that hold [dacc], [x], [k] and
     [term]. If every return of [port_unknown_then_add] satisfies [Q],
     every return of [SPR.create_unknown] is a [Simplified] result whose
     term is [term] ([port_result_is]), and [Q] holds of the state before,
     the result's accumulator and the state after. *)
  nb_create_unknown_adds :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t)
      (Q : ocaml_state -> DA.t -> ocaml_state -> Prop),
      if_returns_ok St (dacc, x, k, term) (port_unknown_then_add dacc x k) Q ->
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun s r s' =>
           exists dacc' : DA.t, port_result_is r term dacc' /\ Q s dacc' s');
  (* If [SPR.create_unknown] returns a [Simplified] result, its flag
     [try_reify] is false ([result_flag_is]). *)
  nb_flag :
    forall (dacc : DA.t) (x : Bound_var.t) (k : K.t) (term : Named.t),
      if_returns_ok St (dacc, x, k, term) (SPR.create_unknown dacc x k term)
        (fun _ r _ => result_flag_is r false)
}.

(* The three groups of contracts give [need_meet_binds_claims]. *)
Definition unary_groups_give_need_meet_binds_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    kind_contracts_ok St Rs -> unary_binders_ok St Rs ->
    result_flags_claims St -> need_meet_binds_claims St Rs.

(* The premise on the state [s] of the call. At every state with [ok] that
   comes after [s] and holds [dacc], [tenv] is a reading of the typing
   environment of the text of [dacc]; at every such state that holds [term],
   [term] has the reading [d]. [x] has the reading [x_m] at the normal name
   mode ([bound_variable_reads_after]), and in the nest of calls that starts
   with [DA.typing_env], every answer of the prover is [Need_meet]. *)
Definition need_meet_binds_start (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
  (* CR-someday mshinwell: This conjunct leaves out the runs in which the
     prover answers something other than [Need_meet]. *)
  /\ need_meet_answered_calls St prover dacc arg_ty s.

(* ======================================================================== *)
(* 3. The statement                                                         *)
(* ======================================================================== *)

(* The theorem of the file. [term] is the term given to Simplify, [x] the
   result variable, and [d] the defining expression of the model's [Let]. *)
Definition unary_arith_binds_states_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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
(* 4. The statement with one premise                                        *)
(* ======================================================================== *)

(* [need_meet_binds_claims] over a machine ([gneed_meet_binds_claims]), at
   the machine of the text. *)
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

(* The whole premise of the theorem at the machine of the text:
   [gneed_meet_binds_premise] (SimplifyUnaryArithBindsFullMachineSpec.v) at
   the codes of the declared types, the readings of each state, the declared
   calls and the prover. *)
Definition port_need_meet_binds_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) (cs : dcode)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (dacc : DA.t) (term : Named.t) (arg_ty : T.t) (x : Bound_var.t)
    (kind : K.Standard_int_or_float.t) (tenv : Typing_env.t)
    (x_m : variable) (d : named) (s : ocaml_state) : Prop :=
  gneed_meet_binds_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t)
    (dcode_of Simplify.decl.Bound_name.t)
    (dcode_of Simplify.decl.Downwards_env.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t) (dcode_of Named.t)
    (dcode_of K.Standard_int_or_float.t)
    (c_opaque1 o_Flambda2_types__meet_shortcut cs) Dn
    Simplify.decl.Name_mode.t SPR.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of Simplify.decl.Name_mode.normal
    (fun st => da_text (Xs st)) (fun st => de_text (Xs st))
    Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv)
    Simplify.decl.Downwards_acc.denv
    Simplify.decl.Downwards_env.typing_env
    Simplify.decl.Downwards_acc.add_variable
    Simplify.env.Downwards_acc.add_variable
    Simplify.decl.Downwards_env.add_variable
    Simplify.env.Downwards_env.add_variable Simplify.decl.Name.var
    T.kind Simplify.decl.Bound_var.var
    Simplify.decl.Bound_var.name_mode
    Simplify.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation kind_of_compiler kind_of_int_or_float
    port_result_is result_flag_is (fun st t dm => term_reads_as (Rs st) t dm)
    K.Standard_int_or_float.to_kind T.unknown port_unknown_then_add
    SPR.create_unknown DA.typing_env prover T.Need_meet good good' dacc
    term arg_ty x kind tenv x_m d s.

(* The theorem with [port_need_meet_binds_premise] as its one premise. *)
Definition unary_arith_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* The two statements are equivalent. *)
Definition unary_arith_binds_machine_iff_statement : Prop :=
  unary_arith_binds_machine_statement <-> unary_arith_binds_states_statement.

(* ======================================================================== *)
(* 5. The seven declared-module-kind instances                             *)
(* ======================================================================== *)

(* The theorem at one module: its kind, its prover and its function
   [simplify]. It does not take [prover_keeps], since the prover of each
   module is a call of the list of record, and the held inputs leave out the
   kind, which is a declared constant. *)
Definition need_meet_binds_instance_states (cs : dcode)
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

(* The theorem at one module with [port_need_meet_binds_premise] at the
   module's arguments as its one premise, which also asks [gprover_keeps]
   and that the kind is held. *)
Definition need_meet_binds_instance_machine (cs : dcode)
    (kind : K.Standard_int_or_float.t)
    (prover : T.Typing_env.t -> T.t -> M (T.meet_shortcut (dEl cs)))
    (simplify :
       P.unary_int_arith_op -> DA.t -> Named.t -> Simple.t -> T.t ->
       Bound_var.t -> M SPR.t) : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view Simplify.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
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

Module NAI := Simplify.decl.Number_adjuncts.

(* The seven modules, in the order of SimplifyUnaryBindsSpec.v, each at the
   kind that the Rocq text declares for it: the theorem in the form of the
   states, its form with one premise, and their equivalence. *)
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
