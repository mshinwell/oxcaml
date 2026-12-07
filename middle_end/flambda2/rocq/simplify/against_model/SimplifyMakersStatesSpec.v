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

(* CR mshinwell: three fields ([make_constant_of_number_ok],
   [make_zero_ok] and [make_naked_constant_ok]) each ask two calls in
   the order of the compiler's text. It is a predicate of these proofs,
   and not a transcription of that text as a function (PROVENANCE.md has
   the row). This file has the MIT header of an original file: are more
   credits owed? *)


(* The groups of contracts [makers], [provers] (SimplifyContractsSpec.v)
   and [result_makers] (SimplifyIntCompContractsSpec.v), stated in the form
   of the states at the declared calls of the Rocq text of Simplify.
   README.md explains the terms reading, contract, Rocq text of Simplify,
   form of the states, anchored, codes and over a machine.

   [port_number_readings] and [port_result_readings] give the readings of
   numbers, and [result_made_of] says what a result made of a term is. The
   records [makers_claims], [result_makers_claims] and [provers_claims] hold
   the three groups in the form of the states. Their fields are unproved
   claims; each states the field of its group that has its name without
   the suffix _ok. A claim on a call is asked from the states with [ok]
   that hold its inputs, and constrains what the call returns if it
   returns. In
   [make_constant_of_number_ok], [make_zero_ok] and
   [make_naked_constant_ok], the second call is asked by [later_ok],
   anchored at the state after the first.

   [port_makers_claims], [port_result_makers_claims] and
   [port_provers_claims] take the groups over a machine of
   SimplifyMakersMachineSpec.v at the machine of the text, the codes of the
   declared types and the declared calls. Three statements, proved in
   SimplifyMakersStatesProofs.v, say that each holds exactly when the
   record of the same group holds. This file follows no file of the
   compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From Simplify Require Import Port_monad Kit_laws.
From Simplify.decl Require Bound_var Debuginfo Downwards_acc Flambda
  Flambda2_types Flambda_kind Flambda_primitive Number_adjuncts Or_invalid
  Reg_width_const Simple Simplified_named Simplify_primitive_result
  Target_ocaml_int Target_system.
From SimplifyAgainstModel Require Export SimplifyIntCompContractsSpec
  SimplifyBindingSpec SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyMachineReadingsSpec SimplifyMakersMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings of numbers, and a result made of a term                  *)
(* ======================================================================== *)

(* The readings of the declared numbers of the tagged immediates. *)
Definition port_number_readings (R : readings)
    : gnumber_readings Num.t Num.Set_.t :=
  {| n_value := value_of R;
     n_fits := fits R;
     n_contents := contents_of R |}.

(* The readings of the declared naked immediates. *)
Definition port_result_readings (Q : result_readings)
    : gresult_readings Imm.t Imm.Set_.t :=
  {| q_value := result_value Q;
     q_contents := result_contents Q |}.

(* The result is neither Rewritten nor Invalid and has the given
   accumulator. If the given term is a simple or a primitive, the result
   contains that term ([is_the_term]). *)
Definition result_made_of (r : SPR.t) (term : Named.t) (dacc : DA.t)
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

(* ======================================================================== *)
(* 2. The makers                                                            *)
(* ======================================================================== *)

(* The makers in the form of the states. [Xs] gives a reading of
   expressions at each state. The two fields on [DA.add_variable] take the
   typing environment of the accumulator from its text by [Xs] at the state
   of the call ([accumulator_typing_env], SimplifyBindingSpec.v). *)
Record makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop := {
  (* [Named.create_simple] returns the term of the simple. See
     terms/flambda.ml, line 1398. *)
  make_simple_ok :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = Simplify.decl.Flambda.Simple v);
  (* [Named.create_prim] returns the term of the primitive, with the
     debugging information. See terms/flambda.ml, line 1402. *)
  make_prim_ok :
    forall (prim : P.t) (dbg : Debuginfo.t),
      if_returns_ok St (prim, dbg) (Named.create_prim prim dbg)
        (fun _ named _ => named = Simplify.decl.Flambda.Prim prim dbg);
  (* [P.compare] returns 0 only if, by the readings of the state of the
     call, every reading of the first primitive is a reading of the second.
     See terms/flambda_primitive.ml, lines 2698 to 2760. *)
  prim_compare_ok :
    forall p1 p2 : P.t,
      if_returns_ok St (p1, p2) (P.compare p1 p2)
        (fun s c _ =>
           c = 0%Z ->
           forall d : FlambdaTermLanguage.named,
             primitive_reads (Rs s) p1 d -> primitive_reads (Rs s) p2 d);
  (* The term of a number is that of a simple whose reading at the state
     after is the model's tagged constant of the number's value. See
     simplify/number_adjuncts.ml, lines 288 to 289. For the intended
     reading of constants, see tests/semantics/types/type_converter.ml,
     lines 172 to 173, 388 and 451. *)
  make_term_of_number_ok :
    forall i : Num.t,
      if_returns_ok St i
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .term_unboxed i)
        (fun _ named s' =>
           exists v : Simple.t,
             named = Simplify.decl.Flambda.Simple v
             /\ simple_reads (Rs s') v
                  (FlambdaIdentifiers.Const
                     (FlambdaIdentifiers.Tagged_immediate (value_of (Rs s') i))));
  (* [Num.to_const] and then [Simple.const] on its answer give a simple
     whose reading at the state after the second call is the model's tagged
     constant of the number's value. See simplify/number_adjuncts.ml, line
     256. *)
  make_constant_of_number_ok :
    forall i : Num.t,
      if_returns_ok St i (Num.to_const i)
        (fun _ c s1 =>
           later_ok St s1 c (Simplify.decl.Simple.const c)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaIdentifiers.Const
                     (FlambdaIdentifiers.Tagged_immediate (value_of (Rs s2) i)))));
  (* The simple of the integer 0 at the kind of tagged immediates has, at
     the state after, the model's tagged constant 0 as a reading. See
     term_basics/simple.ml, lines 52 to 53, and
     identifiers/reg_width_const.ml, lines 182 to 184. *)
  make_zero_ok :
    forall mw : Target_system.Machine_width.t,
      if_returns_ok St mw
        (K.Standard_int.to_kind K.Standard_int.Tagged_immediate)
        (fun _ kind s1 =>
           later_ok St s1 (mw, kind) (Simple.const_int_of_kind mw kind 0%Z)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0))));
  (* [SPR.create] returns a result made of the term and the accumulator
     given. See simplify/simplify_primitive_result.ml, lines 27 to 33, and
     simplify/simplified_named.ml, lines 38 to 61. *)
  make_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_made_of r term dacc);
  (* [SPR.create_invalid] returns an Invalid result. See
     simplify/simplify_primitive_result.ml, lines 38 to 39. *)
  make_invalid_ok :
    forall dacc : DA.t,
      if_returns_ok St dacc (SPR.create_invalid dacc)
        (fun _ r _ => is_invalid_result r);
  (* Suppose that, at the state of the call, the typing environment of
     [dacc] has a reading [tenv] that is not bottom, [type_of_variable]
     gives [x] no type in [dacc], and [ty] has a reading [ty_m] that is no
     alias and for which [must_be_singleton] returns [Some None]. Then the
     accumulator that [DA.add_variable] returns gives [x], at the state
     after, a type with the reading [ty_m]. In a bottom environment the
     compiler gives every name the bottom type (types/env/typing_env.ml,
     line 472). It stops on a variable that is already bound where it
     checks its invariants (same file, lines 656 to 659). It records an
     alias in place of a type of one constant (types/env/meet_env.ml, lines
     78 to 100). See also simplify/env/downwards_acc.ml, line 163;
     simplify/env/downwards_env.ml, lines 422 to 429;
     types/env/meet_env.ml, lines 279 to 305; and
     types/grammar/type_grammar.ml, from line 5110. *)
  make_variable_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' ty_m);
  (* Under the premises of [make_variable_ok], but where
     [must_be_singleton] gives the constant [c], the accumulator returned
     gives [x], at the state after, a type with the reading [this_const c],
     the model's alias type of [c]. See types/env/meet_env.ml, lines 78 to
     100. *)
  make_variable_of_one_constant_ok :
    forall (dacc : DA.t) (x : Bound_var.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaIdentifiers.const),
      if_returns_ok St (dacc, x, ty) (DA.add_variable dacc x ty)
        (fun s dacc' s' =>
           env_reads (Rs s) (accumulator_typing_env (Xs s) dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           type_of_variable (Rs s) dacc x = None ->
           type_reads (Rs s) ty ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
           exists ty' : T.t,
             type_of_variable (Rs s') dacc' x = Some ty'
             /\ type_reads (Rs s') ty' (FlambdaTypeGrammar.this_const c));
  (* The two kinds of the module of tagged immediates are those of tagged
     immediates; no call is made. See simplify/number_adjuncts.ml, lines 278
     and 280. *)
  kind_is_tagged_ok :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    = K.Standard_int_or_float.Tagged_immediate;
  int_kind_is_tagged_ok :
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_kind
    = K.Standard_int.Tagged_immediate;
  (* At every state with [ok], the compiler's type of any tagged immediate
     has the model's as a reading. *)
  type_any_tagged_ok :
    forall s : ocaml_state,
      ok St s ->
      type_reads (Rs s) T.any_tagged_immediate
        FlambdaTypeGrammar.any_tagged_immediate;
  (* The type of the numbers of a set has, at the state after, as a reading
     the model's type of the tagged immediates of the values of the set's
     contents, in the order of [contents_of]. See
     simplify/number_adjuncts.ml, line 286. *)
  type_these_ok :
    forall set : Num.Set_.t,
      if_returns_ok St set
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .these_unboxed set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_tagged_immediates
                (map (value_of (Rs s')) (contents_of (Rs s') set))))
}.

(* The group [gmakers_claims] over a machine, at the machine of the text,
   the codes of the declared types, the readings of each state, the
   declared structure and the declared calls. *)
Definition port_makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) : Prop :=
  gmakers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.t) (dcode_of Simple.t)
    (dcode_of Bound_var.t) (dcode_of Named.t) (dcode_of P.t)
    (dcode_of Debuginfo.t) (dcode_of Num.t) (dcode_of Num.Set_.t)
    (dcode_of Simplify.decl.Reg_width_const.t) (dcode_of K.t)
    (dcode_of Target_system.Machine_width.t)
    (fun s => port_readings (Rs s)) (fun s => port_number_readings (Rs s))
    (fun s => primitive_reads (Rs s))
    (fun s dacc => accumulator_typing_env (Xs s) dacc)
    Simplify.decl.Flambda.Simple Simplify.decl.Flambda.Prim
    result_made_of is_invalid_result K.Standard_int.Tagged_immediate
    Simplify.decl.Number_adjuncts.For_tagged_immediates
      .standard_int_or_float_kind
    K.Standard_int_or_float.Tagged_immediate
    Simplify.decl.Number_adjuncts.For_tagged_immediates.standard_int_kind
    K.Standard_int.Tagged_immediate T.any_tagged_immediate
    Named.create_simple Named.create_prim P.compare
    Simplify.decl.Number_adjuncts.For_tagged_immediates.term_unboxed
    Num.to_const Simplify.decl.Simple.const K.Standard_int.to_kind
    Simple.const_int_of_kind SPR.create SPR.create_invalid DA.add_variable
    Simplify.decl.Number_adjuncts.For_tagged_immediates.these_unboxed.

(* The instance holds exactly when [makers_claims] holds. *)
Definition port_makers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings),
    port_makers_claims St Rs Xs <-> makers_claims St Rs Xs.

(* ======================================================================== *)
(* 3. The makers of results                                                 *)
(* ======================================================================== *)

(* The makers of results in the form of the states. [Q] is the reading of
   the numbers of a result, the same at every state. *)
Record result_makers_claims (St : states) (Rs : ocaml_state -> readings)
    (Q : result_readings) : Prop := {
  (* [T.these_naked_immediates] returns a type that has, at the state
     after, as a reading the model's type of the naked immediates of the
     values of the set's contents, in the order of [result_contents]. For
     one number that type is the alias type of the constant, and for none
     the bottom type, as in the compiler ([these_naked_immediates],
     FlambdaTypeGrammar.v). See types/grammar/more_type_creators.ml, line
     64. *)
  type_these_naked_ok :
    forall set : Imm.Set_.t,
      if_returns_ok St set (T.these_naked_immediates set)
        (fun _ ty s' =>
           type_reads (Rs s') ty
             (FlambdaTypeGrammar.these_naked_immediates
                (map (result_value Q) (result_contents Q set))));
  (* The constant of a naked immediate, and then [Simple.const] on it,
     give a simple whose reading at the state after the second call is the
     model's naked constant of the number's value. See identifiers/int_ids.ml,
     line 376. For the intended reading of constants, see
     tests/semantics/types/type_converter.ml, line 387. *)
  make_naked_constant_ok :
    forall i : Imm.t,
      if_returns_ok St i (Simplify.decl.Reg_width_const.naked_immediate i)
        (fun _ c s1 =>
           later_ok St s1 c (Simplify.decl.Simple.const c)
             (fun _ v s2 =>
                simple_reads (Rs s2) v
                  (FlambdaIdentifiers.Const
                     (FlambdaIdentifiers.Naked_immediate (result_value Q i)))))
}.

(* The group [gresult_makers_claims] over a machine. *)
Definition port_result_makers_claims (St : states)
    (Rs : ocaml_state -> readings) (Q : result_readings) : Prop :=
  gresult_makers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of Imm.t) (dcode_of Imm.Set_.t)
    (dcode_of Simplify.decl.Reg_width_const.t)
    (fun s => port_readings (Rs s)) (port_result_readings Q)
    T.these_naked_immediates Simplify.decl.Reg_width_const.naked_immediate
    Simplify.decl.Simple.const.

Definition port_result_makers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings) (Q : result_readings),
    port_result_makers_claims St Rs Q <-> result_makers_claims St Rs Q.

(* ======================================================================== *)
(* 4. The provers                                                           *)
(* ======================================================================== *)

(* The provers in the form of the states. The environment and the type
   take their readings at the state of the call. The set that the prover
   answers takes its readings at the state after.
   The fields ask more than soundness of the compiler's prover:
   [possible_tagged_immediate] follows the answer of the model's prover,
   and holds of every integer in range where that prover does not know. *)
Record provers_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* For well formed inputs, if the prover answers a set of numbers, every
     integer that [possible_tagged_immediate] allows is the value of a number
     of the set. See simplify/number_adjuncts.ml, line 282. *)
  prover_known_ok :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty)
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun s answer s' =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           forall nums : Num.Set_.t,
             answer = T.Known_result nums ->
             forall i : Z,
               possible_tagged_immediate tenv ty_m i ->
               exists c : Num.t,
                 In c (contents_of (Rs s') nums) /\ value_of (Rs s') c = i);
  (* For well formed inputs, if the prover answers Invalid,
     [possible_tagged_immediate] allows no integer. *)
  prover_invalid_ok :
    forall (te : T.Typing_env.t) (ty : T.t)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      if_returns_ok St (te, ty)
        (Simplify.decl.Number_adjuncts.For_tagged_immediates
           .unboxed_prover te ty)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           answer = T.Invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.

(* The group [gprovers_claims] over a machine. *)
Definition port_provers_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gprovers_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) (fun s => port_number_readings (Rs s))
    (@T.Known_result Num.Set_.t) (@T.Invalid Num.Set_.t)
    Simplify.decl.Number_adjuncts.For_tagged_immediates.unboxed_prover.

Definition port_provers_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_provers_claims St Rs <-> provers_claims St Rs.
