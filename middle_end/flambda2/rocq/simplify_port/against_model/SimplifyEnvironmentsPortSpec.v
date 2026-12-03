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


(* A DRAFT, ON THE KIT OF CODES. THE CLAIMS OF A MEET ([T.meet]) AND
   OF THE UNKNOWN TYPE OF A SUBKIND ([T.unknown_with_subkind]) AT THE
   MACHINE OF SIMPLIFY'S ROCQ TEXT: each group in the form of the
   states ([meet_claims], [meet_kept_claims], [subkind_claims]), its
   instance of the form over a machine at the declared call
   ([port_meet_claims], [port_meet_kept_claims],
   [port_subkind_claims]: the groups of
   SimplifyEnvironmentsMachineSpec.v at [port_machine], the codes of
   the declared types and the readings of each state), and that the
   two are one ([port_meet_claims_iff_statement],
   [port_meet_kept_claims_iff_statement],
   [port_subkind_claims_iff_statement]; proved in
   SimplifyEnvironmentsPortProofs.v). The claim of the adding of an
   equation is in SimplifyEquationClaimsPortSpec.v, which this file
   gives on.

   WHICH UNIT TAKES WHICH. The unit of the equations on the
   parameters of a continuation takes [meet_claims] (two fields: the
   two that its proofs use) and [subkind_claims]. [meet_kept_claims]
   is the two claims of a meet that those proofs do not use, kept as
   a group apart. THE STATEMENT OF THE FOLD OF THE MEETS
   ([fold_meets_states_statement], SimplifyFoldMeetsStatesSpec.v)
   TAKES THE THREE GROUPS; the head of that file says which of their
   fields its proof takes.

   THE CLAIMS ARE ASSUMED, NOT PROVED. Each is asked only from a state
   of the record of states given that holds the inputs of the call
   ([if_returns_ok]); THE INPUTS ARE READ AT THE STATE OF THE CALL
   AND THE ANSWER AT THE STATE AFTER. [meet_witness_ok],
   [meet_kept_witness_ok] and [subkind_type_witness_ok] are IN THE
   FORM OF ONE WITNESS: a reading of the answer exists that has the
   properties; they do not say them of every reading. THE WITNESS OF
   [meet_kept_witness_ok] NEED NOT BE THAT OF [meet_witness_ok].
   [meet_witness_ok] SAYS NOTHING OF WHAT MAY OCCUR IN TERMS. The
   head of SimplifyEnvironmentsMachineSpec.v says why that part,
   which the field had, is a premise on a call
   ([meet_terms_calls], SimplifyTermsCallsPortSpec.v) and no field,
   and that the premises of what a meet and an equation keep are
   of every reading and are not given by a witness.

   NOT IN THIS FILE: what the landed group [environments] gives; an
   Example (the Example of the unit of the equations,
   SimplifyJoinEquationsJointExample.v, shows the forms over a
   machine of the first and of the third group at a toy, and not
   that of [meet_kept_claims]).

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require Alloc_mode Flambda2_types Flambda_kind
  Or_bottom Target_system.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyReadingsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyCodesDecl SimplifyStatesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEquationClaimsPortSpec SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims of a meet                                                  *)
(* ======================================================================== *)

(* THE CLAIMS ARE ASSUMED, NOT PROVED. [meet_asked] is the premise of
   the landed claims of a meet (SimplifyTypingEnvContractsSpec.v), at
   the readings of the state of the call. *)
Record meet_claims (St : states) (Rs : ocaml_state -> readings) : Prop := {
  (* Where the meet answers a type and an environment, ONE reading of
     the two at the state after has TWO THINGS.
     THE MEET LOSES NO VALUE: a valuation of which the claims speak
     ([meet_valued]) and a value that has both types under it give a
     valuation that agrees with the first on what the environment
     given knew, satisfies the environment read strictly and gives
     the value the type read.
     AND THE TAGS OF THE ANSWER: in that valuation no name under a
     [Get_tag] relation of the environment read or of the type read
     holds an immediate ([tags_of_blocks], [type_tags_of_blocks]:
     the last clause).
     NOTHING OF WHAT MAY OCCUR IN TERMS: that is [meet_terms_calls]
     of SimplifyTermsCallsPortSpec.v, a premise on a call. *)
  (* ASSUMED. The evidence of [meet_answer_reads] and [meet_ok] of
     [environments], with their limits: [meet_ok] records NONE for
     its last clause, of the tags in the answer.
     [meet_answer_reads] says that a reading of the answer EXISTS;
     [meet_ok] is of every reading that is given. This field asks
     one reading that has the two things.
     A CASE IS KNOWN OF [model_meet_expanded_head]: the model's own
     text of the compiler's meet (the compiler's choices, join depth
     5, fuel 20 of each kind) has not [meet_expanded_head_sound]
     ([model_meet_not_sound_in_range_statement],
     rocq/types/join/FlambdaJoinMeetCarriedSpec.v 373 to 375). The
     two model input triples satisfy [meet_inputs_well_formed]
     ([carried_inputs_statement]); this discharges that input guard,
     not the state/readings or call-result premises of
     [meet_witness_ok]. The valuation of each has [meet_valued]
     ([carried_valued_statement],
     FlambdaModelMeetCarriedValuedSpec.v): that guard, and no more.
     NOT SHOWN HERE: that the model's whole [model_meet] returns the
     offending result on these converted input types; that state
     readings identify a compiler call and its inputs and valuation
     with this instance; that that compiler call agrees with the
     model's text. *)
  meet_witness_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer s' =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (ty : T.t) (te' : T.Typing_env.t),
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             exists (tenv' : Typing_env.t) (t : flambda_type),
               env_reads (Rs s') te' tenv'
               /\ type_reads (Rs s') ty t
               /\ forall (statics : static_env) (valuation : env)
                    (v : value),
                    meet_valued statics valuation tenv t1 t2 ->
                    type_satisfied statics valuation v t1 ->
                    type_satisfied statics valuation v t2 ->
                    exists valuation' : env,
                      extended_from tenv valuation valuation'
                      /\ typing_env_satisfied_strictly statics valuation'
                           tenv'
                      /\ type_satisfied statics valuation' v t
                      /\ tags_of_blocks valuation' tenv'
                      /\ type_tags_of_blocks valuation' t);
  (* Where the meet answers [Bottom]: no value has both types under a
     valuation of which the claims speak. It reads the inputs only. *)
  (* ASSUMED. The evidence of [meet_bottom] of [environments]. *)
  meet_bottom_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer _ =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           answer = SimplifyPort.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2))
}.

(* THE TWO CLAIMS OF A MEET THAT THE UNIT OF THE EQUATIONS DOES NOT
   TAKE; [fold_meets_states_statement] of
   SimplifyFoldMeetsStatesSpec.v takes the group. ASSUMED, NOT
   PROVED. *)
Record meet_kept_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* The meet of an alias of a simple that may occur in terms, as its
     first type: THE TYPE ANSWERED IS THE FIRST TYPE GIVEN. An
     equality of the compiler's values. *)
  (* ASSUMED. Read: the lines named at the field [g_meet_alias_left]
     of SimplifyEnvironmentsMachineSpec.v; they show less than the
     field.
     Tested: by a count at ONE meet of the compiler's text, the meet
     of the fold of [add_continuation_use]
     (middle_end/flambda2/simplify/env/continuation_uses_env.ml 83),
     by a test outside this tree, on 2 December 2026. THE QUESTION
     OF THE COUNT, of the meets of some runs: is the type answered
     the type given? A COUNT IS NOT THE FIELD. The test compares
     values of the compiler at that meet while it compiles, and
     reads the guards by ONE reading; no program is run.
     EIGHT SETS OF PROGRAMS: four that ask for the n-way join and
     four that do not. At the end of each process the compiler
     answered N_way for the join algorithm in the first four and
     Binary in the others; there, by the compiler's text, the meet
     is that of types/meet_and_join.ml, and the model has neither it
     nor the binary join. EACH ROW HAS THE FOUR N-WAY SETS FIRST AND,
     AFTER "||", THE FOUR DEFAULT SETS; each four in this order: the
     tests of this tree with no level given, and at -O3; the
     standard library with no level given, and at -O3.
     Meets at which the test asked the field (every guard as the test
     tests it holds, its test of [typing_env_fits] among them):
       6244 | 6698 | 1067 | 1086 || 6244 | 6698 | 1070 | 1089
     AT EACH OF THEM THE TYPE ANSWERED IS THE VERY VALUE GIVEN: at
     none of them is it another value.
     NOT SHOWN BY THAT COUNT: the field, which is of every state and
     of every reading under its guards; the count is of the meets of
     those runs, with one reading for the guards. Its test of
     [typing_env_fits] is made of tests that are not shown to decide
     its five parts whole. Outside a sample, a meet whose type
     answered is the very value given was not read: whether the
     guards hold there is not known. A meet whose environment or
     type does not read (mostly a type of arrays, which the model
     has not) is not asked. Which meet ran at a call is not
     recorded. *)
  meet_alias_left_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer _ =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (s_m : simple) (ty : T.t) (te' : T.Typing_env.t),
             get_alias_opt t1 = Some s_m ->
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
             = true ->
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1);
  (* Where the meet answers a type and an environment, and no type of
     the environment and neither type met has an extension and one of
     the two is the type of one constant: ONE reading of the two at
     the state after exists of which the environment read keeps the
     one given, and the type read fits it and is of the kind of the
     types met. *)
  (* ASSUMED. The evidence of [meet_answer_reads] and [meet_kept] of
     [environments], with their limits; [meet_answer_reads] says that
     a reading exists, [meet_kept] is of every reading that is given,
     and this field asks one. THE WITNESS EXISTS WHETHER OR NOT THE
     CONDITIONS HOLD: they guard what it keeps only. *)
  meet_kept_witness_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.meet te ty1 ty2)
        (fun s answer s' =>
           meet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (ty : T.t) (te' : T.Typing_env.t),
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             exists (tenv' : Typing_env.t) (t : flambda_type),
               env_reads (Rs s') te' tenv'
               /\ type_reads (Rs s') ty t
               /\ (no_extensions tenv ->
                   equation_names_with_kinds t1 = [] ->
                   equation_names_with_kinds t2 = [] ->
                   one_constant t1 \/ one_constant t2 ->
                   typing_env_kept tenv tenv' /\ type_fits tenv' t
                   /\ kind t = kind t1))
}.

(* THE INSTANCES OF THE FORMS OVER A MACHINE, at the declared call. *)
Definition port_meet_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop :=
  gmeet_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet.

Definition port_meet_kept_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gmeet_kept_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of T.Typing_env.t) (dcode_of T.t)
    (fun s => port_readings (Rs s)) T.meet.

(* EACH INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_meet_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_meet_claims St Rs <-> meet_claims St Rs.

Definition port_meet_kept_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_meet_kept_claims St Rs <-> meet_kept_claims St Rs.

(* ======================================================================== *)
(* 2. The claims of the unknown type of a subkind                           *)
(* ======================================================================== *)

(* THE CLAIM IS ASSUMED, NOT PROVED. [subkind_of] is the reading of the
   landed group [environments], with what its head says of it: it is
   MEANT to read none for a subkind that the model has not. That is
   a convention of the reading, and no condition that the claim
   asks; a reading that does otherwise does not by that alone make
   the claim fail (a failure needs a call that returns from a state
   that holds its inputs, of a kind with a subkind that the reading
   reads). It is of no state. The claim is of the 64-bit width
   only. *)
Record subkind_claims (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop := {
  (* THE UNKNOWN TYPE OF A SUBKIND IS TRUE OF THE VALUES OF THE
     SUBKIND: ONE reading of the type answered exists, at the state
     after, that is of the kind, is no alias, names nothing, is well
     formed, and that every value of the kind that is of the subkind
     in the model's sense has. *)
  (* ASSUMED. The evidence of [subkind_type_reads] and
     [subkind_type_ok] of [environments]. *)
  subkind_type_witness_ok :
    forall (alloc_mode : option SimplifyPort.decl.Alloc_mode.For_types.t)
      (ks : K.With_subkind.t) (k : flambda_kind) (sk : param_subkind),
      subkind_of ks = Some (k, sk) ->
      if_returns_ok St
        (alloc_mode,
         SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four, ks)
        (T.unknown_with_subkind alloc_mode
           SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four ks)
        (fun _ ty s' =>
           exists t : flambda_type,
             type_reads (Rs s') ty t
             /\ kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
}.

(* THE INSTANCE OF THE FORM OVER A MACHINE, at the declared call. *)
Definition port_subkind_claims (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind))
    : Prop :=
  gsubkind_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of SimplifyPort.decl.Alloc_mode.For_types.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of K.With_subkind.t) (fun s => port_readings (Rs s)) subkind_of
    SimplifyPort.decl.Target_system.Machine_width.mk_Sixty_four
    T.unknown_with_subkind.

(* THE INSTANCE IS THE GROUP IN THE FORM OF THE STATES. *)
Definition port_subkind_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings)
    (subkind_of :
       K.With_subkind.t -> option (flambda_kind * param_subkind)),
    port_subkind_claims St Rs subkind_of <-> subkind_claims St Rs subkind_of.
