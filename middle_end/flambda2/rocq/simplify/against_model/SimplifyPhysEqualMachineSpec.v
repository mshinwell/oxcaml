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

(* CR mshinwell: one field of the group [gphys_equal_claims] asks the
   two calls of the branch Unknown of [simplify_phys_equal] in the order
   of the compiler's text. It is a predicate of these proofs, and not a
   transcription of that text as a function (PROVENANCE.md has the row).
   This file has the MIT header of an original file: are more credits
   owed? *)

(* This file states, over a machine, the premise of the theorem of
   SimplifyPhysEqualStatesSpec.v about [simplify_phys_equal]
   (Simplify_binary_primitive.v), and states that theorem again with this
   premise. README.md explains the terms reading, over a machine, codes,
   [ok], held, states of record and state laws.

   Over a machine, it defines the group of seven unproved claims on the
   calls of the function ([gphys_equal_claims]), the condition at the state
   of the call ([gphys_equal_start]) and the whole premise of the theorem
   ([gphys_equal_premise]). [port_phys_equal_claims],
   [port_phys_equal_start] and [port_phys_equal_premise] take them at the
   machine of the text, and three statements say that each is equivalent to
   its form in SimplifyPhysEqualStatesSpec.v. The theorem
   [phys_equal_correct_machine] takes the whole premise at the states of
   record; [machine_statement_iff] says that it is equivalent to the
   theorem of that file. The proofs are in SimplifyPhysEqualMachineProofs.v.
   This file follows no file of the compiler. *)

From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProvers FlambdaProversSpec FlambdaSimplifyPrimitivesSpec
  FlambdaSimplifyPassSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_binary_primitive.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Simple Simplified_named Or_invalid Simplify_primitive_result
  Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyPhysEqualStatesSpec
  SimplifyMachineSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec.

Section Machine.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).
  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).

  Variables dacc_c te_c ty_c smp_c bvar_c mw_c bools_c proof_c named_c
    res_c : code.

  #[local] Abbreviation Dacc := (El dacc_c).
  #[local] Abbreviation Te := (El te_c).
  #[local] Abbreviation Ty := (El ty_c).
  #[local] Abbreviation Smp := (El smp_c).
  #[local] Abbreviation BVar := (El bvar_c).
  #[local] Abbreviation MW := (El mw_c).
  #[local] Abbreviation Bools := (El bools_c).
  #[local] Abbreviation Proof := (El proof_c).
  #[local] Abbreviation Named := (El named_c).
  #[local] Abbreviation Res := (El res_c).

  (* The seven claims. Each is asked from the states with [ok] that hold the
     inputs of its call. In [g_all_bools_ok], [these_naked_immediates] is
     asked only after the end of the call of [all_bools] ([glater_ok]). *)
  Record gphys_equal_claims (St : gstates)
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (proved : bool -> Proof) (named_simple : Smp -> Named)
      (result_is : Res -> Named -> Dacc -> Prop)
      (typing_env : Dacc -> m_comp MC Te)
      (prove : Te -> Ty -> Ty -> m_comp MC Proof)
      (untagged_const_bool : MW -> bool -> m_comp MC Smp)
      (all_bools : MW -> m_comp MC Bools)
      (these_naked_immediates : Bools -> m_comp MC Ty)
      (create_simple : Smp -> m_comp MC Named)
      (spr_create : Named -> bool -> Dacc -> m_comp MC Res)
      (add_variable : Dacc -> BVar -> Ty -> m_comp MC Dacc) : Prop := {
    g_typing_env_ok :
      forall (dacc : Dacc) (tenv : FlambdaTypingEnv.Typing_env.t),
        gif_returns_ok St dacc (typing_env dacc)
          (fun s te s' =>
             r_accumulator (Rs s) dacc tenv -> r_env (Rs s') te tenv);
    g_prover_ok :
      forall (te : Te) (ty1 ty2 : Ty) (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty1_m ty2_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St (te, ty1, ty2) (prove te ty1 ty2)
          (fun s answer _ =>
             r_env (Rs s) te tenv ->
             r_type (Rs s) ty1 = Some ty1_m ->
             r_type (Rs s) ty2 = Some ty2_m ->
             FlambdaProversSpec.well_formed_input tenv ty1_m ->
             FlambdaProversSpec.well_formed_input tenv ty2_m ->
             ~ two_poisons_of_one_kind ty1_m ty2_m ->
             forall b : bool,
               answer = proved b ->
               FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
               = Some (FlambdaProvers.Proof_of_property.Proved b));
    g_make_bool_constant_ok :
      forall (mw : MW) (b : bool),
        gif_returns_ok St (mw, b) (untagged_const_bool mw b)
          (fun _ v s' =>
             r_simple (Rs s') v
             = Some (FlambdaSimplifyPassSpec.naked_bool_const b));
    g_all_bools_ok :
      forall mw : MW,
        gif_returns_ok St mw (all_bools mw)
          (fun _ bools s' =>
             glater_ok St s' bools (these_naked_immediates bools)
               (fun _ ty s'' =>
                  r_type (Rs s'') ty
                  = Some FlambdaTypeGrammar.any_naked_bool));
    g_make_simple_ok :
      forall v : Smp,
        gif_returns_ok St v (create_simple v)
          (fun _ named _ => named = named_simple v);
    g_make_result_ok :
      forall (term : Named) (try_reify : bool) (dacc : Dacc),
        gif_returns_ok St (term, try_reify, dacc)
          (spr_create term try_reify dacc)
          (fun _ r _ => result_is r term dacc);
    g_make_variable_ok :
      forall (dacc : Dacc) (x : BVar) (ty : Ty)
        (tenv : FlambdaTypingEnv.Typing_env.t)
        (ty_m : FlambdaTypeGrammar.flambda_type),
        gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
          (fun s dacc' s' =>
             r_accumulator (Rs s) dacc tenv ->
             FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
             r_type_of_variable (Rs s) dacc x = None ->
             r_type (Rs s) ty = Some ty_m ->
             FlambdaTypeGrammar.get_alias_opt ty_m = None ->
             FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
             exists ty' : Ty,
               r_type_of_variable (Rs s') dacc' x = Some ty'
               /\ r_type (Rs s') ty' = Some ty_m)
  }.

  (* At the state [s] of the call, the readings relate [dacc] to [tenv] and
     give each argument and its type their readings in the model.
     [prim_args] holds of [term] and two simples with the readings [arg1_m]
     and [arg2_m], and [x] has no type in [dacc]. *)
  Definition gphys_equal_start
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (prim_args : Named -> Smp -> Smp -> Prop) (dacc : Dacc)
      (term : Named) (arg1 : Smp) (arg1_ty : Ty) (arg2 : Smp) (arg2_ty : Ty)
      (x : BVar) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type) (s : m_state MC) : Prop :=
    r_accumulator (Rs s) dacc tenv
    /\ r_simple (Rs s) arg1 = Some arg1_m
    /\ r_type (Rs s) arg1_ty = Some ty1_m
    /\ r_simple (Rs s) arg2 = Some arg2_m
    /\ r_type (Rs s) arg2_ty = Some ty2_m
    /\ (exists a1 a2 : Smp,
          prim_args term a1 a2
          /\ r_simple (Rs s) a1 = Some arg1_m
          /\ r_simple (Rs s) a2 = Some arg2_m)
    /\ r_type_of_variable (Rs s) dacc x = None.

  Variables num_c nset_c pset_c k_c : code.

  (* The premise of the theorem at the state [s0] of the call: the state
     laws, the seven claims, the premises on the model's types and [tenv],
     and the start condition. [s0] has [ok] and holds [dacc], [term],
     [arg1_ty], [arg2_ty] and [x]. *)
  Definition gphys_equal_premise (St : gstates) {CD VD : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (Ns : m_state MC -> gnum_readings (El num_c) (El nset_c) (El pset_c))
      (tc : gtable_view MC Smp CD) (cr : CD -> FlambdaIdentifiers.const -> Prop)
      (tn : gtable_view MC Smp VD)
      (nr : VD -> FlambdaIdentifiers.variable -> Prop)
      (alias_of : El k_c -> Smp -> m_comp MC Ty)
      (elements : El nset_c -> m_comp MC (list (El num_c)))
      (pair_elements :
         El pset_c -> m_comp MC (list (El num_c * El num_c)))
      (proved : bool -> Proof) (named_simple : Smp -> Named)
      (result_is : Res -> Named -> Dacc -> Prop)
      (prim_args : Named -> Smp -> Smp -> Prop)
      (typing_env : Dacc -> m_comp MC Te)
      (prove : Te -> Ty -> Ty -> m_comp MC Proof)
      (untagged_const_bool : MW -> bool -> m_comp MC Smp)
      (all_bools : MW -> m_comp MC Bools)
      (these_naked_immediates : Bools -> m_comp MC Ty)
      (create_simple : Smp -> m_comp MC Named)
      (spr_create : Named -> bool -> Dacc -> m_comp MC Res)
      (add_variable : Dacc -> BVar -> Ty -> m_comp MC Dacc)
      (dacc : Dacc) (term : Named) (arg1 : Smp) (arg1_ty : Ty) (arg2 : Smp)
      (arg2_ty : Ty) (x : BVar) (tenv : FlambdaTypingEnv.Typing_env.t)
      (arg1_m : FlambdaIdentifiers.simple)
      (ty1_m : FlambdaTypeGrammar.flambda_type)
      (arg2_m : FlambdaIdentifiers.simple)
      (ty2_m : FlambdaTypeGrammar.flambda_type) (s0 : m_state MC) : Prop :=
    gstate_laws O El_o O1 El_o1 MC dacc_c te_c ty_c smp_c bvar_c num_c
      nset_c pset_c k_c St Rs Ns tc cr tn nr alias_of elements pair_elements
    /\ gphys_equal_claims St Rs proved named_simple result_is typing_env prove
         untagged_const_bool all_bools these_naked_immediates create_simple
         spr_create add_variable
    /\ FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m
    /\ FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m
    /\ FlambdaProversSpec.well_formed_input tenv ty1_m
    /\ FlambdaProversSpec.well_formed_input tenv ty2_m
    (* CR-someday mshinwell: the next two conjuncts leave out two arguments
       whose types are both the alias type of the poison constant of one
       kind, and a typing environment [tenv] that is bottom. The comment on
       [two_poisons_of_one_kind] (SimplifyPhysEqualContractsSpec.v) says how
       the compiler and the model differ in the first case. *)
    /\ ~ two_poisons_of_one_kind ty1_m ty2_m
    /\ FlambdaTypingEnv.Typing_env.is_bottom tenv = false
    /\ gok St s0 /\ gheld St s0 (dacc, term, arg1_ty, arg2_ty, x)
    /\ gphys_equal_start Rs prim_args dacc term arg1 arg1_ty arg2 arg2_ty x
         tenv arg1_m ty1_m arg2_m ty2_m s0.

End Machine.

(* [result_is] at the Rocq text of Simplify: [r] is a simplified result,
   not Invalid, with the accumulator [dacc]. If [term] is a simple or a
   primitive, the simplified term is the same ([is_the_term]). *)
Definition port_result_is (r : SPR.t) (term : Named.t) (dacc : DA.t)
    : Prop :=
  match r with
  | Simplify.decl.Simplified_named.Simplified simplified =>
    SPR.dacc simplified = dacc
    /\ match SPR.simplified_named simplified with
       | Simplify.decl.Or_invalid.Ok sn =>
         is_the_term term (Simplify.decl.Simplified_named.named sn)
       | Simplify.decl.Or_invalid.Invalid => False
       end
  | Simplify.decl.Simplified_named.Rewritten _ => False
  end.

(* [prim_args] at the Rocq text of Simplify: [term] is the physical
   equality [op] of [a1] and [a2], with any debugging information. *)
Definition port_prim_args (op : P.equality_comparison) (term : Named.t)
    (a1 a2 : Simple.t) : Prop :=
  exists dbg : Debuginfo.t,
    term = Simplify.decl.Flambda.Prim (P.Binary (P.Phys_equal op) a1 a2)
             dbg.

(* Here the three definitions over a machine are taken at the machine of
   the text, at the codes of the declared types and with the declared
   calls. *)
Definition port_phys_equal_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gphys_equal_claims opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.Set_.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of SPR.t)
    St (fun s => port_readings (Rs s)) (@T.Proved bool)
    Simplify.decl.Flambda.Simple port_result_is DA.typing_env
    T.prove_physical_equality Simple.untagged_const_bool
    Simplify.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    Named.create_simple SPR.create DA.add_variable.

Definition port_phys_equal_start (Rs : ocaml_state -> readings)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaIdentifiers.simple) (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple) (ty2_m : FlambdaTypeGrammar.flambda_type)
    (s : ocaml_state) : Prop :=
  gphys_equal_start opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of Named.t)
    (fun s => port_readings (Rs s)) (port_prim_args op) dacc term arg1
    arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m s.

Definition port_phys_equal_premise (St : states)
    (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    {N : Type} (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaIdentifiers.simple) (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple) (ty2_m : FlambdaTypeGrammar.flambda_type)
    (s0 : ocaml_state) : Prop :=
  gphys_equal_premise opaque0 El_o0 opaque1 El_o1 port_machine
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Target_ocaml_int.Set_.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of SPR.t) (dcode_of Num.t) (dcode_of Num.Set_.t)
    (dcode_of Num.Pair.Set_.t)
    (dcode_of Simplify.decl.Flambda_kind.t)
    St (fun s => port_readings (Rs s)) (fun s => port_num_readings (Rs s))
    tc cr tn nr T.alias_type_of Num.Set_.elements Num.Pair.Set_.elements
    (@T.Proved bool) Simplify.decl.Flambda.Simple port_result_is
    (port_prim_args op) DA.typing_env T.prove_physical_equality
    Simple.untagged_const_bool Simplify.decl.Target_ocaml_int.all_bools
    T.these_naked_immediates Named.create_simple SPR.create DA.add_variable
    dacc term arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m s0.

(* Each of the three is equivalent to its form in
   SimplifyPhysEqualStatesSpec.v. *)
Definition port_phys_equal_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_phys_equal_claims St Rs
    <-> phys_equal_state_claims St Rs DA.typing_env T.prove_physical_equality
          Simple.untagged_const_bool
          Simplify.decl.Target_ocaml_int.all_bools
          T.these_naked_immediates Named.create_simple SPR.create
          DA.add_variable.

Definition port_phys_equal_start_iff_statement : Prop :=
  forall (Rs : ocaml_state -> readings) (op : P.equality_comparison)
    (dacc : DA.t) (term : Named.t) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
    (tenv : FlambdaTypingEnv.Typing_env.t) (arg1_m : FlambdaIdentifiers.simple)
    (ty1_m : FlambdaTypeGrammar.flambda_type) (arg2_m : FlambdaIdentifiers.simple)
    (ty2_m : FlambdaTypeGrammar.flambda_type) (s : ocaml_state),
    port_phys_equal_start Rs op dacc term arg1 arg1_ty arg2 arg2_ty x tenv
      arg1_m ty1_m arg2_m ty2_m s
    <-> phys_equal_start Rs dacc term op arg1 arg1_ty arg2 arg2_ty x tenv
          arg1_m ty1_m arg2_m ty2_m s.

Definition port_phys_equal_premise_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaIdentifiers.simple) (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple) (ty2_m : FlambdaTypeGrammar.flambda_type)
    (s0 : ocaml_state),
    port_phys_equal_premise St Rs tc cr tn nr op dacc term arg1 arg1_ty arg2
      arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m s0
    <-> (state_laws St Rs tc cr tn nr T.alias_type_of
         /\ phys_equal_state_claims St Rs DA.typing_env
              T.prove_physical_equality Simple.untagged_const_bool
              Simplify.decl.Target_ocaml_int.all_bools
              T.these_naked_immediates Named.create_simple SPR.create
              DA.add_variable
         /\ FlambdaSimplifyPrimitivesSpec.argument_type tenv arg1_m ty1_m
         /\ FlambdaSimplifyPrimitivesSpec.argument_type tenv arg2_m ty2_m
         /\ FlambdaProversSpec.well_formed_input tenv ty1_m
         /\ FlambdaProversSpec.well_formed_input tenv ty2_m
         /\ ~ two_poisons_of_one_kind ty1_m ty2_m
         /\ FlambdaTypingEnv.Typing_env.is_bottom tenv = false
         /\ ok St s0 /\ held St s0 (dacc, term, arg1_ty, arg2_ty, x)
         /\ phys_equal_start Rs dacc term op arg1 arg1_ty arg2 arg2_ty x
              tenv arg1_m ty1_m arg2_m ty2_m s0).

(* If [port_phys_equal_premise] holds at the states of record and [s0], and
   [simplify_phys_equal] returns [r] in a state [s'], then [r] has a
   decision [a] at [s'] ([result_reads]) that is correct for the model's
   term [phys_equal op arg1_m arg2_m] under [tenv] ([decision_correct]). *)
Definition phys_equal_correct_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (tc : table_view Simple.t Simplify.decl.Int_ids.Const.Descr.t)
    (cr : Simplify.decl.Int_ids.Const.Descr.t -> FlambdaIdentifiers.const ->
          Prop)
    (N : Type) (tn : table_view Simple.t N)
    (nr : N -> FlambdaIdentifiers.variable -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : FlambdaTypingEnv.Typing_env.t)
    (arg1_m : FlambdaIdentifiers.simple) (ty1_m : FlambdaTypeGrammar.flambda_type)
    (arg2_m : FlambdaIdentifiers.simple) (ty2_m : FlambdaTypeGrammar.flambda_type)
    (n : nat) (s0 : ocaml_state),
    port_phys_equal_premise (record_states starts) Rs tc cr tn nr op dacc term
      arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m s0 ->
    wp (Simplify.Simplify_binary_primitive.simplify_phys_equal op dacc term
          dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         exists a : decision,
           result_reads (Rs s') term x r a
           /\ decision_correct tenv (phys_equal op arg1_m arg2_m) a)
      any_exn n s0.

(* The statement above is equivalent to
   [phys_equal_correct_states_statement] of SimplifyPhysEqualStatesSpec.v. *)
Definition machine_statement_iff_statement : Prop :=
  phys_equal_correct_machine_statement <-> phys_equal_correct_states_statement.
