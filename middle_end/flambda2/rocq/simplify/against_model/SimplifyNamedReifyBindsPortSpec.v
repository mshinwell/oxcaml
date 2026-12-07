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

(* This file states, at the machine of the text, the premise of the joined
   statement, which joins the walk of the primitive arm of
   [simplify_named0] to the theorem about [try_to_reify]. It has three
   statements about that premise, proved in
   SimplifyNamedReifyBindsPortProofs.v.
   README.md explains the terms contract, claim of text, the machine of the
   text, states of record and the form of the states.

   [port_join_premise] is the instance at this machine of [gjoin_premise]
   (SimplifyNamedReifyBindsMachineSpec.v).
   - [port_join_premise_iff]: at the states of record, [port_join_premise]
     holds exactly when four conditions hold: the groups of contracts
     [reify_groups], the claim of text [reification_text], the call
     [reify_called_at], and the caller's condition
     [primitive_answer_gives_start], a condition chosen to suffice for this
     join.
   - [reify_called_binds_machine]: under these four conditions, the pair
     that the declared [try_to_reify] returns has [reified_binds]
     (SimplifyReifyBindsSpec.v) with the readings of the state after the
     call. The proof goes through [gjoin_gives_unit_premise].
   - [reify_called_is_at]: [reify_called] (SimplifyNamedReachSpec.v) holds
     exactly when [reify_called_at] holds of some witnesses.
   The file follows no file of the compiler. *)

From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_named.
Require Simplify.lifting.Reification.
Require Simplify.env.Downwards_acc Simplify.env.Downwards_env.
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
From SimplifyAgainstModel Require Export SimplifyNamedReifyBindsSpec
  SimplifyNamedReifyBindsMachineSpec.

(* This is the body of [reify_called], with its witnesses as parameters:
   the calls of Simplify_named.v lines 231 and 232, at the end of the
   primitive arm of [simplify_named0], in their order. *)
Definition reify_called_at (St : states) (s9 : ocaml_state) (n : nat)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (dacc1 : Simplify.decl.Downwards_acc.t) (s0 s1 s2 : ocaml_state)
    (kind_c : Simplify.decl.Flambda_kind.t) (allow : bool)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * Simplify.decl.Downwards_acc.t) : Prop :=
  ok St s1
  /\ held St s1 (dacc1, dbg1, term, x, kind_c, allow)
  /\ stays St s9 s1
  /\ Port_monad.run
       (Simplify.decl.Flambda_primitive.result_kind' prim) n s0
     = Returned kind_c s1
  /\ Port_monad.run
       (Simplify.decl.Reification.try_to_reify dacc1 dbg1 term x kind_c
          allow) n s1
     = Returned out s2.

(* [reify_called] holds exactly when [reify_called_at] holds of some
   witnesses. *)
Definition reify_called_is_at_statement : Prop :=
  forall (St : states) (s9 : ocaml_state) (n : nat)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t)
    (dacc1 : Simplify.decl.Downwards_acc.t),
    reify_called St s9 n prim x dbg1 term dacc1
    <-> exists (s0 s1 s2 : ocaml_state)
          (kind_c : Simplify.decl.Flambda_kind.t) (allow : bool)
          (out :
             Simplify.decl.Or_invalid.t
               Simplify.decl.Simplified_named.t
             * Simplify.decl.Downwards_acc.t),
          reify_called_at St s9 n prim x dbg1 term dacc1 s0 s1 s2 kind_c
            allow out.

(* The calls in [port_reify_binds_premise] follow lifting/Reification.v
   lines 281 to 333. This instance also supplies the two declared calls of
   the primitive arm and the text of [try_to_reify]. *)
Definition port_join_premise (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * DA.t) : Prop :=
  gjoin_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Simplify.decl.Bound_var.t)
    (dcode_of Simplify.decl.Name.t)
    (dcode_of Simplify.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of Simplify.decl.Target_system.Machine_width.t)
    (dcode_of Simplify.decl.Simplified_named.t)
    (dcode_of Simplify.decl.Name_mode.t) (dcode_of Num.t)
    (dcode_of Num.Set_.t) (dcode_of Num.Pair.Set_.t)
    (dcode_of Simplify.env.Downwards_acc.t)
    (dcode_of Simplify.env.Downwards_env.t)
    (dcode_of Simplify.decl.Debuginfo.t) const_descr N ND
    Simplify.decl.Flambda_primitive.t
    (Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
     * DA.t)%type
    (fun st => port_readings (Rs st)) (fun st => port_num_readings (Rs st))
    tc cr tn nr tnm nmr Vs kind_of (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) Simplify.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) answer_case T.Simple
    T.Invalid_ Simplify.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (Simplify.decl.Simplified_named.named sn))
    Simplify.decl.Bound_var.name_mode Simplify.decl.Bound_var.var
    DA.denv Simplify.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    Simplify.decl.Name_mode.is_normal Simplify.decl.Simple.var
    Simplify.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Named.create_simple
    Simplify.decl.Simplified_named.create Num.Set_.elements
    Num.Pair.Set_.elements
    Simplify.decl.Downwards_env.add_equation_on_variable
    Simplify.env.Downwards_env.add_equation_on_variable
    Simplify.decl.Downwards_acc.with_denv
    Simplify.env.Downwards_acc.with_denv
    Simplify.decl.Flambda_primitive.result_kind'
    Simplify.decl.Reification.try_to_reify
    Simplify.lifting.Reification.try_to_reify prim x dbg1 term dacc1
    tenv1 x_m s9 n s0 s1 s2 kind_c allow out.

(* At the states of record, [port_join_premise] holds exactly when the
   groups, the claim of text, the call and the caller's condition hold. *)
Definition port_join_premise_iff_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * DA.t),
    port_join_premise (record_states starts) Rs Xs tnm nmr Vs kind_of tc cr
      tn nr prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out
    <-> reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr
        /\ reification_text
        /\ reify_called_at (record_states starts) s9 n prim x dbg1 term
             dacc1 s0 s1 s2 kind_c allow out
        /\ primitive_answer_gives_start (record_states starts) Rs Xs tnm nmr
             Vs kind_of prim x dacc1 allow tenv1 x_m s9.

(* This is the joined statement, with [port_join_premise] as its only
   premise; none of its premises is stated in terms of [M]. *)
Definition reify_called_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view Simplify.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> Simplify.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : Simplify.decl.Flambda_primitive.t)
    (x : Simplify.decl.Bound_var.t)
    (dbg1 : Simplify.decl.Debuginfo.t)
    (term : Simplify.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       Simplify.decl.Or_invalid.t Simplify.decl.Simplified_named.t
       * DA.t),
    port_join_premise (record_states starts) Rs Xs tnm nmr Vs kind_of tc cr
      tn nr prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out ->
    reified_binds (Rs s2) (Xs s2) x_m tenv1 term dacc1 out.
