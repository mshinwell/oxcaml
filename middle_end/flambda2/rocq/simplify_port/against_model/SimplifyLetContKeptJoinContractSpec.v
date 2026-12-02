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

(* THE EXITS OF A BODY GIVE THE HANDLER THE TARGET OF A JOIN THAT HAS
   THE CONTRACT OF A JOIN AND NO ANALYSIS: two statements of the model
   and of the definitions that the statements of
   [compute_handler_env] conclude with ([params_defined],
   [use_made]). No function of Simplify is named. The proofs are in
   SimplifyLetContKeptJoinContractProofs.v.

   WHICH JOIN. The contract ([join_result_admits_uses],
   FlambdaModelJoinContractSpec.v) is ONE NAMED PREMISE here; nothing
   here gives it. It is PROVED FOR THE N-WAY JOIN (the theorem
   [types_join_contract_sound], whose statement is in
   SimplifyTypesJoinContractSpec.v, under its premises); THE BINARY
   JOIN, WHICH IS THE DEFAULT, IS NOT
   MODELLED. The statements here do not change with the join that
   is modelled: the contract names no analysis, and the binary join
   answers none.

   WHY. [join_of_uses_admits_statement] and
   [join_of_uses_reversed_admits_statement]
   (SimplifyLetContKeptJoinSpec.v) take as premises
   [join_guarantees_on], which is the contract and an addendum on the
   analysis of the n-way join, and [target_good], which names that
   analysis. Here they are stated again over the contract alone.

   WHAT IS STATED: [join_contract_of_uses_admits_statement] and
   [join_contract_of_uses_reversed_admits_statement]. Each is the
   statement of SimplifyLetContKeptJoinSpec.v named in its comment,
   word for word, with exactly these changes: no analysis is named;
   [join_result_admits_uses] is in the place of [join_guarantees_on];
   [target_good_of_contract]
   (FlambdaModelJoinContractExitsSpec.v) is in the place of
   [target_good]. The proofs are by the model's
   [contract_exits_admit] and [within_target_good_of_contract].

   WHAT CHANGES IN WHAT IS ASKED. LESS OF THE JOIN: the contract, and
   not the addendum on an analysis. MORE OF [good]:
   [target_good_of_contract] supposes less of the valuation of the
   target than [target_good] does (not the definitions of an
   analysis), so it is to be shown of more valuations. The model
   shows it of the property that every valuation has and carries it
   through [within]; of another [good] it is A PREMISE. The two
   statements of SimplifyLetContKeptJoinSpec.v stay as they are;
   neither pair is proved from the other.

   WHAT IS KNOWN OF THE NAMED PREMISE, by the theorem
   [types_join_contract_sound], whose statement is in
   SimplifyTypesJoinContractSpec.v, and by the head of that file.
   That statement concludes
   [join_contract_shown], which the same file defines: of
   the call of the n-way join, inputs with the uses in the reverse
   order and the contract on the runs with values, which is the form
   of the premises of [join_contract_of_uses_reversed_admits_statement].
   Its five premises stay assumed: the two contracts of the meet of
   expanded types at which the call answers as the model's
   ([meet_expanded_head_keeps], [meet_expanded_head_sound]); the
   call answers as the model's join on inputs that have what the
   model's theorem asks, and the answer passes the test
   [kept_defined_at_uses_b] ([join_agrees_with_model_on_inputs]); a
   use knows no symbol that the fork does not
   ([uses_symbols_known_at_fork]); a use knows exactly the variables
   that the fork knows ([uses_know_the_fork]). By a count on the
   standard library compiled with
   the n-way join on, the last holds at 18248 of 34691 calls with
   one use and at 51 of 3763 calls with two uses or more. NOTHING
   HERE APPLIES THAT STATEMENT.

   THE MEET IS ASSUMED. The statements here name no meet.
   [types_join_contract_sound], which gives the named premise under its
   premises, takes the meet of expanded types that the join calls as
   given, with its two contracts ([meet_expanded_head_keeps],
   [meet_expanded_head_sound]). The model's own text of the compiler's
   meet (the compiler's choices, join depth 5, fuel 20 of each kind) has
   not the second ([model_meet_not_sound_in_range_statement],
   FlambdaJoinMeetCarriedSpec.v 373 to 375), so at that meet that
   premise of [types_join_contract_sound] is false and that theorem says
   nothing of its calls; that does not refute it. It is not shown that a
   compiler term can give the meet the counterexample's inputs and
   valuation.

   This file names no function of the Rocq text of Simplify and
   follows no file of the compiler.

   WHICH JOIN AND WHICH MEET are meant in this file: README.md of this
   folder, at those words. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec
  FlambdaJoinEnv FlambdaJoinSpec FlambdaJoinInTermsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelJoinOnRunsSpec
  FlambdaModelExitsSpec FlambdaModelJoinExitsSpec FlambdaModelJoinContractSpec
  FlambdaModelJoinContractExitsSpec.
From SimplifyPortAgainstModel Require Import SimplifyJoinDefineSpec
  SimplifyJoinUseEnvSpec SimplifyJoinHandlerNoJoinSpec SimplifyExprFormsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The exits of a body and a join that has the contract                     *)
(* ======================================================================== *)

(* THE EXITS OF A BODY BY A CONTINUATION GIVE ITS HANDLER THE TARGET
   OF A JOIN OF THE ENVIRONMENTS MADE OF ITS USES ([exits_admit]),
   WITH EVERY LIST OF OUTER PLACES KEPT, FOR A JOIN THAT HAS THE
   CONTRACT ALONE. It is
   [join_of_uses_admits_statement] of SimplifyLetContKeptJoinSpec.v,
   word for word, but: no analysis is named; [target] has the
   contract of a join on the runs with values
   ([join_result_admits_uses], FlambdaModelJoinContractSpec.v) in the
   place of [join_guarantees_on]; and what that contract gives of the
   valuation of the target gives [good] of it
   ([target_good_of_contract], FlambdaModelJoinContractExitsSpec.v)
   in the place of [target_good]. *)
Definition join_contract_of_uses_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple))
    (inputs : join_inputs A) (target : Typing_env.t)
    (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata applications ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use =>
         use_made good (fst application) params kinds (snd application)
           (snd use))
      applications (uses inputs) ->
    join_result_admits_uses
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target ->
    target_good_of_contract good use_good good params applications inputs
      target ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.

(* THE SAME, WITH THE USES OF THE INPUTS IN THE REVERSE ORDER OF THE
   APPLICATIONS, each with an identifier: the form in which the
   statement of a join at a join point gives its inputs
   ([join_contract_shown] of SimplifyTypesJoinContractSpec.v, a file
   that this one does not load). It is
   [join_of_uses_reversed_admits_statement] of
   SimplifyLetContKeptJoinSpec.v with the same two changes. *)
Definition join_contract_of_uses_reversed_admits_statement : Prop :=
  forall (good : Typing_env.t -> static_env -> env -> Prop) (A : Type)
    (avoid : list variable) (tenv : Typing_env.t) (k : continuation)
    (params : list variable) (kinds : list (flambda_kind * param_subkind))
    (metadata : handler_metadata) (body : expr)
    (applications : list (Typing_env.t * list simple)) (ids : list A)
    (use_ms : list Typing_env.t) (inputs : join_inputs A)
    (target : Typing_env.t) (outers : list (Typing_env.t * env)),
    typing_env_well_formed tenv = true ->
    NoDup params ->
    Forall (fun x => Typing_env.mem None tenv (Name_var x) = false) params ->
    hm_params_kinds metadata = map fst kinds ->
    hm_params_subkinds metadata = map snd kinds ->
    exits_shown_all good tenv body k metadata (rev applications) ->
    uses_know tenv applications ->
    params_defined tenv params (map fst kinds) (source inputs) ->
    typing_env_well_formed (source inputs) = true ->
    Forall2
      (fun application use_m =>
         use_made good (fst application) params kinds (snd application)
           use_m)
      applications use_ms ->
    length ids = length use_ms ->
    uses inputs = rev (combine ids use_ms) ->
    join_result_admits_uses
      (fun (_ : Index.t) (use : Typing_env.t) => run_with_values use)
      typing_env_invariant avoid inputs target ->
    target_good_of_contract good use_good good params (rev applications)
      inputs target ->
    outers_known tenv outers ->
    exits_admit (within_all good outers) (within_all good outers) tenv body k
      params metadata target.
