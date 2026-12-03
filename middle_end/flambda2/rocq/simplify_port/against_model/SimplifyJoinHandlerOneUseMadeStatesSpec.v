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


(* THE ENVIRONMENT OF A HANDLER FOR
   ONE INLINABLE USE, MADE OF THAT USE ([compute_handler_env],
   Join_points.v 463 to 614, in the case of the lines 547 to 611: the
   continuation is not recursive and has one use, which is
   inlinable) AT THE MACHINE OF SIMPLIFY'S ROCQ TEXT: A SECOND
   STATEMENT OF THE CASE. It states again, in the form of the codes,
   the landed [handler_env_made_of_one_use_statement]
   (SimplifyJoinHandlerOneUseMadeSpec.v), as
   [handler_one_use_statement]
   (SimplifyJoinHandlerOneUseStatesSpec.v) states again the landed
   [compute_handler_env_one_use_statement]: THE CONCLUSION IS THE
   LANDED ONE, read at the state after; THE PREMISE IS THE CODED
   PREMISE OF THE FIRST STATEMENT, and no theorem here derives it
   from the landed premises. NOTHING IS PROVED HERE. The proof:
   SimplifyJoinHandlerOneUseMadeStatesProofs.v.

   ITS PREMISES ARE THOSE OF THE FIRST STATEMENT, BY THEIR NAMES AND IN
   THE SAME ORDER. The call, the case and the states of record are
   those of [handler_one_use_statement]. So are its two premises:
   - THE ONE PREMISE ON THE COMPILER'S SIDE, at the state of the call
     ([port_handler_one_use_premise], of that file: the packaged
     premise of the environment of a use with the definition, the
     eight claims, the law that the environment of the text of a
     use held follows the states, what the state of the call holds,
     and the three conditions on the caller);
   - THE SEPARATE HYPOTHESIS OF THE MODEL ALONE, WHICH IS NO PART OF
     THAT PREMISE AND IS OF NO MACHINE: the property [good] of the
     conclusion gives [use_good].
   THIS FILE DEFINES THE STATEMENT AND NOTHING ELSE. So there is NO NEW
   STATEMENT OVER A MACHINE AND NO NEW "THE INSTANCE IS THE FORM OF
   THE STATES": the premise over a machine
   ([ghandler_one_use_premise],
   SimplifyJoinHandlerOneUseMachineSpec.v), its instance and the
   three proofs that an instance is the form of the states
   (the first part of SimplifyJoinHandlerOneUseStatesProofs.v) are
   those of the first
   statement, and the conclusion names no code.

   WHAT IT CONCLUDES THAT THE FIRST DOES NOT. Both say, IF THE FUNCTION
   RETURNS, that the result is the case of one inlinable use, that it
   has the extra parameters and arguments that were given, and that
   the typing environment of the text of its environment for the
   handler reads, AT THE STATE AFTER, as an environment of the
   model, [target]. THE FIRST SAYS THAT [target] HAS [one_use_made]
   (SimplifyJoinHandlerOneUseSpec.v), whose last part is, for every
   handler whose kinds and subkinds are [kinds], that the
   application starts the handler under it ([application_starts],
   FlambdaModelExitsSpec.v). THIS ONE SAYS THAT [target] HAS
   [use_made] (SimplifyJoinUseEnvSpec.v), whose last part is, for
   every such handler, that [target] IS SHOWN OF THE USE
   ([use_shown], FlambdaModelJoinExitsSpec.v). The three first parts
   of the two are the same: [target] keeps the environment of the
   use; the names that it knows are those of the use and the
   parameters, and no other; so are the simples that may occur in
   terms. WHAT [use_shown] SAYS THAT [application_starts] DOES NOT
   EXPLICITLY RETAIN is in the head of the landed statement
   (SimplifyJoinHandlerOneUseMadeSpec.v): an agreement with the
   valuation of the use ON EVERY VARIABLE THAT THE ENVIRONMENT OF THE
   USE KNOWS, and on the parameters; [application_starts] gives a
   valuation that agrees with the variables of the run on those
   that may occur in terms.
   THE FIRST STATEMENT FOLLOWS FROM THIS ONE, AND ROCQ CHECKS IT
   ([handler_one_use_of_made], in the file of the proof): [use_made]
   gives [one_use_made] where the parameters are distinct (the
   landed lemma [application_shown],
   SimplifyJoinHandlerOneUseProofs.v), and the premise says that
   they are. NO CONVERSE IS PROVED, and none is refuted.

   REACH IS NOT GAINED BY GOING UP, as for the first statement (its
   head): the premise has parts that are recorded as false of the
   compiler in the landed form.

   NOT SAID: that the function returns; anything of an exception;
   anything of the other fields of the environment answered;
   anything of [cut_after], which this case does not read; at which
   kind [target] has each parameter.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Join_points SimplifyPort.env.Downwards_env
  SimplifyPort.env.One_continuation_use.
From SimplifyPort.decl Require Alloc_mode Apply_cont_rewrite_id Bound_name
  Bound_parameter Bound_parameters Bound_var
  Continuation_extra_params_and_args Continuation_use_kind Downwards_env
  Flambda2_types Flambda_debug_uid Flambda_kind Inlining_history
  Inlining_state Int_ids Lifted_constant_state List Name Name_mode
  One_continuation_use Or_bottom Replay_history Scope Simple Target_system
  Variable_.
From SimplifyPortAgainstModel Require Import SimplifyJoinHandlerOneUseSpec.
From SimplifyPortAgainstModel Require Export
  SimplifyJoinHandlerOneUseStatesSpec.
Import ListNotations.

(* ======================================================================== *)
(* The statement                                                            *)
(* ======================================================================== *)

(* THE SECOND STATEMENT OF THE FUNCTION IN THE CASE OF ONE INLINABLE USE, AT
   THE STATES OF RECORD: [handler_one_use_statement]
   (SimplifyJoinHandlerOneUseStatesSpec.v), word for word, WITH
   [use_made] IN THE PLACE OF [one_use_made] IN ITS LAST LINE BUT ONE.
   Its one premise on the compiler's side and the separate
   hypothesis of the model alone (good gives use_good) are those of
   that statement. Proved: [handler_one_use_made],
   SimplifyJoinHandlerOneUseMadeStatesProofs.v. *)
Definition handler_one_use_made_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (X : expr_readings) (Xs : ocaml_state -> expr_readings)
    (J : join_readings) (Dv Dn : Type)
    (tv : table_view SimplifyPort.decl.Variable_.t Dv)
    (vr : Dv -> variable -> Prop)
    (tnm : table_view SimplifyPort.decl.Name.t Dn) (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (good : Typing_env.t -> static_env -> env -> Prop),
    (forall (tenv : Typing_env.t) (statics : static_env) (valuation : env),
       good tenv statics valuation -> use_good tenv statics valuation) ->
    forall (replay : option (SimplifyPort.decl.Replay_history.t * bool))
      (cut_after : option SimplifyPort.decl.Scope.t) (use : Ud.t)
      (env_at_fork : DEd.t) (lifted : LCS.t) (params' : BPsd.t)
      (extra : EPA.t) (tenv_use : Typing_env.t) (args : list simple)
      (params : list variable)
      (kinds : list (flambda_kind * param_subkind)) (n : nat)
      (s : ocaml_state),
      port_handler_one_use_premise (record_states starts) Rs X Xs J tv vr
        tnm nmr Vs replay params' use env_at_fork lifted extra tenv_use args
        params kinds s ->
      wp
        (SimplifyPort.Join_points.compute_handler_env replay cut_after [use]
           false env_at_fork lifted params' extra)
        (fun result s' =>
           SimplifyPort.Join_points.is_single_inlinable_use result = true
           /\ SimplifyPort.Join_points.extra_params_and_args result = extra
           /\ exists target : Typing_env.t,
                env_reads (Rs s')
                  (port_de_te Xs s'
                     (SimplifyPort.Join_points.handler_env result))
                  target
                /\ use_made good tenv_use params kinds args target)
        any_exn n s.
