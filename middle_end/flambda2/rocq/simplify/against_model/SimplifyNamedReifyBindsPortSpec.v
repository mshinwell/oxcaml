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

(* THE WHOLE PREMISE OF THE JOINED STATEMENT AT
   THE MACHINE OF SIMPLIFY'S ROCQ TEXT, AS THE INSTANCE OF THE ONE
   DEFINITION OVER A MACHINE ([gjoin_premise],
   SimplifyNamedReifyBindsMachineSpec.v), and two statements about
   it, proved (SimplifyNamedReifyBindsPortProofs.v):
   - [port_join_premise_iff]: THE INSTANCE IS ONE WITH THE PREMISE IN
     THE FORM OF THE STATES. At the states of record, the instance
     holds exactly when the groups, the text claim and the call
     hold, with the call's witnesses named, together with the
     caller's condition. The first three give the hypotheses of
     [reify_called_binds] (SimplifyNamedReifyBindsSpec.v); the last
     guards its binds conclusion. The four factors are
     [reify_groups], [reification_text], [reify_called_at] and
     [primitive_answer_gives_start].
   - [reify_called_binds_machine]: THE JOINED STATEMENT WITH THAT ONE
     CONJUNCTION AS ITS ONE PREMISE: the pair that the declared
     [try_to_reify] returned has [reified_binds]
     (SimplifyReifyBindsSpec.v) with the readings of the state after
     the call. ITS PROOF GOES THROUGH THE STATEMENT OVER EVERY MACHINE
     ([gjoin_gives_unit_premise]): at the machine of the text that
     statement gives the whole premise of the unit
     ([greify_binds_premise], here [port_reify_binds_premise]) at the
     state of the call and the run of the text; the theorem of the
     unit, in its form with one premise
     ([try_to_reify_binds_machine_statement]), does the rest.
   [reify_called_at] is [reify_called] (SimplifyNamedReachSpec.v)
   with its states, its kind, its flag and its answer as parameters
   ([reify_called_is_at]).

   REACH: NOT CLASSIFIED in the count of the section "Claims that do
   not hold of the compiler" of README.md. That section says: "A
   statement of these files that was added after that reading is not
   classified here."

   THE CALLER'S CONDITION IS A CONDITION THAT SUFFICES, CHOSEN FOR THIS
   JOIN. It is not shown necessary, and it is not shown to be the
   least one. NOTHING HERE SHOWS THAT A CALL OF THE COMPILER HAS IT;
   every field of the groups and the claim of text are assumed.

   This file follows no file of the compiler. [reify_called_at]
   says the two calls at the end of the arm of a primitive of
   [simplify_named0] (Simplify_named.v 231 and 232) in their order;
   [port_join_premise] gives the declared functions and the
   functions of the text by name, in the order of
   [port_reify_binds_premise] (SimplifyReifyBindsStatesSpec.v),
   which is the order of the calls of [try_to_reify]
   (lifting/Reification.v 281 to 333), and takes [reify_with_tests]
   by name. It writes out the body of no function of the text. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_named.
Require SimplifyPort.lifting.Reification.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_pattern Bound_var Debuginfo
  Downwards_acc Flambda Flambda_kind Flambda_primitive Or_invalid
  Reification Simplified_named Simplify_common Simplify_named_result
  Simplify_primitive_result Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec FlambdaProversSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Export SimplifyNamedReifyBindsSpec
  SimplifyNamedReifyBindsMachineSpec.

(* THE CALL, with its states and what it returned named: the body of
   [reify_called], its witnesses as parameters. *)
Definition reify_called_at (St : states) (s9 : ocaml_state) (n : nat)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (dacc1 : SimplifyPort.decl.Downwards_acc.t) (s0 s1 s2 : ocaml_state)
    (kind_c : SimplifyPort.decl.Flambda_kind.t) (allow : bool)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * SimplifyPort.decl.Downwards_acc.t) : Prop :=
  ok St s1
  /\ held St s1 (dacc1, dbg1, term, x, kind_c, allow)
  /\ stays St s9 s1
  /\ Port_monad.run
       (SimplifyPort.decl.Flambda_primitive.result_kind' prim) n s0
     = Returned kind_c s1
  /\ Port_monad.run
       (SimplifyPort.decl.Reification.try_to_reify dacc1 dbg1 term x kind_c
          allow) n s1
     = Returned out s2.

(* [reify_called] is [reify_called_at] of some witnesses. *)
Definition reify_called_is_at_statement : Prop :=
  forall (St : states) (s9 : ocaml_state) (n : nat)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t)
    (dacc1 : SimplifyPort.decl.Downwards_acc.t),
    reify_called St s9 n prim x dbg1 term dacc1
    <-> exists (s0 s1 s2 : ocaml_state)
          (kind_c : SimplifyPort.decl.Flambda_kind.t) (allow : bool)
          (out :
             SimplifyPort.decl.Or_invalid.t
               SimplifyPort.decl.Simplified_named.t
             * SimplifyPort.decl.Downwards_acc.t),
          reify_called_at St s9 n prim x dbg1 term dacc1 s0 s1 s2 kind_c
            allow out.

(* THE WHOLE PREMISE OF THE JOINED STATEMENT AT THE MACHINE OF THE
   TEXT: the instance of [gjoin_premise] at the codes of the declared
   types and of the two records of the text, the readings of each
   state, the declared calls and the functions of the text. The
   codes, the readings, the views, the texts and the calls of the
   unit are those of [port_reify_binds_premise]
   (SimplifyReifyBindsStatesSpec.v), in its order; the code of the
   debugging information, the type of a primitive, the type of what
   [try_to_reify] returns, the declared [P.result_kind'], the
   declared [try_to_reify] and its text are added. *)
Definition port_join_premise (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) {ND : Type}
    (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    {N : Type} (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t) : Prop :=
  gjoin_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of SimplifyPort.decl.Bound_var.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t) (dcode_of K.t) (dcode_of DE.t)
    (dcode_of T.reification_result) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Simplified_named.t)
    (dcode_of SimplifyPort.decl.Name_mode.t) (dcode_of Num.t)
    (dcode_of Num.Set_.t) (dcode_of Num.Pair.Set_.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    (dcode_of SimplifyPort.decl.Debuginfo.t) const_descr N ND
    SimplifyPort.decl.Flambda_primitive.t
    (SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
     * DA.t)%type
    (fun st => port_readings (Rs st)) (fun st => port_num_readings (Rs st))
    tc cr tn nr tnm nmr Vs kind_of (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) answer_case T.Simple
    T.Invalid_ SimplifyPort.decl.Flambda.Simple
    (fun term sn =>
       is_the_term term (SimplifyPort.decl.Simplified_named.named sn))
    SimplifyPort.decl.Bound_var.name_mode SimplifyPort.decl.Bound_var.var
    DA.denv SimplifyPort.decl.Name.var DE.typing_env
    (fun te nm k => T.Typing_env.find te nm k) reify_with_tests
    SimplifyPort.decl.Name_mode.is_normal SimplifyPort.decl.Simple.var
    SimplifyPort.decl.Simple.equal T.kind T.alias_type_of
    T.Typing_env.add_equation Named.create_simple
    SimplifyPort.decl.Simplified_named.create Num.Set_.elements
    Num.Pair.Set_.elements
    SimplifyPort.decl.Downwards_env.add_equation_on_variable
    SimplifyPort.env.Downwards_env.add_equation_on_variable
    SimplifyPort.decl.Downwards_acc.with_denv
    SimplifyPort.env.Downwards_acc.with_denv
    SimplifyPort.decl.Flambda_primitive.result_kind'
    SimplifyPort.decl.Reification.try_to_reify
    SimplifyPort.lifting.Reification.try_to_reify prim x dbg1 term dacc1
    tenv1 x_m s9 n s0 s1 s2 kind_c allow out.

(* THE INSTANCE IS ONE WITH THE PREMISE IN THE FORM OF THE STATES, at
   the states of record. *)
Definition port_join_premise_iff_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t),
    port_join_premise (record_states starts) Rs Xs tnm nmr Vs kind_of tc cr
      tn nr prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out
    <-> reify_groups starts Rs Xs tnm nmr Vs kind_of tc cr tn nr
        /\ reification_text
        /\ reify_called_at (record_states starts) s9 n prim x dbg1 term
             dacc1 s0 s1 s2 kind_c allow out
        /\ primitive_answer_gives_start (record_states starts) Rs Xs tnm nmr
             Vs kind_of prim x dacc1 allow tenv1 x_m s9.

(* THE JOINED STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no
   premise of it is in a form over [M]. *)
Definition reify_called_binds_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (ND : Type) (tnm : table_view SimplifyPort.decl.Name.t ND)
    (nmr : ND -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (tc : table_view Simple.t const_descr)
    (cr : const_descr -> const -> Prop)
    (N : Type) (tn : table_view Simple.t N) (nr : N -> variable -> Prop)
    (prim : SimplifyPort.decl.Flambda_primitive.t)
    (x : SimplifyPort.decl.Bound_var.t)
    (dbg1 : SimplifyPort.decl.Debuginfo.t)
    (term : SimplifyPort.decl.Simplified_named.t) (dacc1 : DA.t)
    (tenv1 : Typing_env.t) (x_m : variable) (s9 : ocaml_state) (n : nat)
    (s0 s1 s2 : ocaml_state) (kind_c : K.t) (allow : bool)
    (out :
       SimplifyPort.decl.Or_invalid.t SimplifyPort.decl.Simplified_named.t
       * DA.t),
    port_join_premise (record_states starts) Rs Xs tnm nmr Vs kind_of tc cr
      tn nr prim x dbg1 term dacc1 tenv1 x_m s9 n s0 s1 s2 kind_c allow out ->
    reified_binds (Rs s2) (Xs s2) x_m tenv1 term dacc1 out.
