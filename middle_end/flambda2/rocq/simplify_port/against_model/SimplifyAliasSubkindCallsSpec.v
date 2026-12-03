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


(* TWO MORE CLAIMS, EACH ASKED AT ONE CALL OF A RUN: the form over a
   machine. THE MEET OF AN ALIAS ANSWERS THE TYPE GIVEN; THE UNKNOWN
   TYPE OF A SUBKIND IS TRUE OF THE VALUES OF THE SUBKIND.

   WHAT IT ANSWERS. The field [g_meet_alias_left] of the group
   [gmeet_kept_claims] and the field [g_subkind_type_ok] of the group
   [gsubkind_claims] (SimplifyEnvironmentsMachineSpec.v) are EACH OF
   EACH CALL, at each state with [ok] that holds the inputs. A
   statement that takes a group for the calls of ONE fold of the text
   takes it of each other call too: where a field is false of one
   call, the group is false and such a statement says nothing.

   WHAT IS HERE. The sentence of each of the two fields AS A PREMISE
   ON ONE CALL, in the form of a call after another ([glater_ok]), as
   [gmeet_witness_calls] (SimplifyMeetClaimsCallsSpec.v) is for the
   field [g_meet_ok].
   - [gmeet_alias_left_guarded], [gmeet_alias_left_calls]: of
     [g_meet_alias_left].
   - [gsubkind_type_witness_guarded], [gsubkind_type_witness_calls]:
     of [g_subkind_type_ok].
   - [gmeet_kept_claims_give_alias_left_calls_statement],
     [gsubkind_claims_give_calls_statement]: each group gives its
     premise, of each call and at each [s0].
   - THE CONVERSES, WHERE THE RELATION OF THE STATES IS REFLEXIVE
     ([gstays St s s] at each [s]).
     [gmeet_alias_left_calls_give_field_statement]: the premise, of
     each call and at each [s0], gives THE SENTENCE OF THE FIELD
     [g_meet_alias_left]. It does not give the group
     [gmeet_kept_claims]: the group has a second field, [g_meet_kept],
     of which nothing is said here.
     [gsubkind_calls_give_claims_statement]: the premise, of each
     call and at each [s0], gives the group [gsubkind_claims], which
     has that one field.
     So, there, each body is the sentence of its field: no more, no
     less.
   The four statements are proved in
   SimplifyAliasSubkindCallsProofs.v. The forms at the machine of
   Simplify's Rocq text are in SimplifyAliasSubkindCallsPortSpec.v.

   WHAT THE PREMISES SAY OF A RUN, IN THE WORDS OF THEIR DEFINITIONS.
   [gmeet_alias_left_calls] is of THIS call of the meet, on the
   environment [te] and the types [ty1] and [ty2]. At each fuel and
   at each state [s] with [ok] that holds the three and that the
   state [s0] stays to ([gstays St s0 s]): WHERE THE RUN OF THE CALL
   FROM [s] RETURNS an answer, for each reading AT [s] of the three as
   an environment and two types of the model that are inputs of which
   the claims of a meet speak ([gmeet_asked]): where the type that
   [ty1] reads as is an alias of a simple that the environment read
   has at the normal name mode, and the answer is a type and an
   environment, THE TYPE ANSWERED IS [ty1]: an equality of the values
   of the machine.
   [gsubkind_type_witness_calls] is of THIS call of the function that
   makes the unknown type of a subkind, at the width [mw64], on the
   kind with a subkind [ks]. At each fuel and at each state [s] with
   [ok] that holds the inputs and that [s0] stays to: WHERE THE RUN OF
   THE CALL FROM [s] RETURNS a type at a state [s'], where the reading
   [subkind_of] reads [ks] as a kind and a subkind of the model, THERE
   IS ONE reading of the type AT [s'] that is of the kind, is no
   alias, names nothing, is well formed, and that each value of the
   kind that is of the subkind in the model's sense has.
   NOTHING IS ASKED where the run raises or is out of fuel.
   [gmeet_alias_left_calls] asks nothing where the answer is
   [Bottom], where a reading asked is not there, nor where the type
   that [ty1] reads as is no alias of such a simple.
   [gsubkind_type_witness_calls] ASKS NOTHING WHERE [subkind_of] DOES
   NOT READ [ks]. (The kind and the subkind are taken at the return;
   the field takes them before the run. [subkind_of] is a reading of
   no state, and a run has one end: the two ask the same.)
   [s0] IS A STATE THAT THE USER OF THE PREMISE GIVES: in a nest of
   calls it is the state at which the call before returned. [gstays]
   is the relation of the record of states [St]; the premises do not
   say that [s] is another state than [s0].

   WHAT MAY NOT HOLD OF A CALL OF THE COMPILER, as far as it is known:
   the comment at the field [g_meet_alias_left]
   (SimplifyEnvironmentsMachineSpec.v) names what was read of the
   compiler and says that it shows less than the field. The comment
   at the field [g_subkind_type_ok] says that the field is assumed
   and names its evidence, that of [subkind_type_reads] and
   [subkind_type_ok] of [environments]; it says nothing of what was
   read. Each premise is the sentence of its field at one call, with
   the guards of that field, and is taken as given. No sentence of
   this file says what the model shows.

   TESTED: NOT YET, of the premises as they are stated here. OF THE
   MEET OF AN ALIAS there is a count on runs at ONE meet of the
   compiler's text, the meet of the fold of the arguments of a use:
   the head of SimplifyFoldMeetsStatesSpec.v tells it and what it
   does not show, at the words WHAT A COUNT ON RUNS FOUND AT THE
   MEET OF THE FOLD. A COUNT IS NOT THE PREMISE.

   THE LIMITS.
   1. A PREMISE IS NOT A FACT. Nothing here shows a premise of a call
      of the compiler.
   2. THE PREMISES ARE OF EACH STATE WITH [ok] THAT [s0] STAYS TO AND
      THAT HOLDS THE INPUTS, AND NOT OF THE STATES OF A RUN ONLY.
   3. WHAT IS GAINED IS ONLY THIS: a premise on a call is false where
      it is false OF THAT CALL, at such a state. It does not ask the
      other calls.
   4. THE CONVERSES ARE STATED ONLY WHERE [gstays] IS REFLEXIVE. Where
      a state does not stay to itself, it is not stated that a
      premise, of each call and at each [s0], gives its field.
   5. [gsubkind_type_witness_calls] IS OF THE ONE WIDTH [mw64], as the
      field is.
   6. NOTHING HERE CHANGES A STATEMENT THAT TAKES A GROUP.
   7. THIS FILE STATES HELPERS, NOT A CASE OF THE INDUCTION OVER A
      TERM. The helper statements that take a definition of this
      file: those of this file, those of
      SimplifyAliasSubkindCallsPortSpec.v and those of
      SimplifyFoldMeetsAtCallsSpec.v.

   WHERE THE TEXT IS FROM. The body of [gmeet_alias_left_guarded]
   repeats the body of the field [g_meet_alias_left] of
   [gmeet_kept_claims]; the body of [gsubkind_type_witness_guarded]
   repeats the body of the field [g_subkind_type_ok] of
   [gsubkind_claims], with [gsubkind_type_answers] written out
   (SimplifyEnvironmentsMachineSpec.v). The form of the definitions
   and of the statements follows [gmeet_witness_guarded],
   [gmeet_witness_calls], [gmeet_claims_give_calls_statement] and
   [gmeet_calls_give_claims_statement]
   (SimplifyMeetClaimsCallsSpec.v).
   No function of the compiler is transcribed in this file. *)

From Stdlib Require Import ZArith Bool List.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypeWellFormedSpec FlambdaBindingTime
  FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaTypingEnvKindedSpec
  FlambdaMeetSpec FlambdaMeetKeepsSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Or_bottom.
From SimplifyPortAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyTypingEnvContractsSpec SimplifyMachineSpec SimplifyCodesSpec
  SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The meet of an alias, at one call                                     *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE MEET, from [s]: on what is asked of a meet at
   [s], what the field [g_meet_alias_left] says. *)
Definition gmeet_alias_left_guarded {O : Type} {El_o : O -> Type} {O1 : Type}
    {El_o1 : O1 -> Type -> Type} {MC : machine} (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s : m_state MC)
    (answer :
       SimplifyPort.decl.Or_bottom.t
         (El El_o El_o1 ty_c * El El_o El_o1 te_c))
    (s' : m_state MC) : Prop :=
  forall (tenv : Typing_env.t) (t1 t2 : flambda_type),
    gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
    forall (s_m : simple) (ty : El El_o El_o1 ty_c)
      (te' : El El_o El_o1 te_c),
      get_alias_opt t1 = Some s_m ->
      Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv
        s_m
      = true ->
      answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
      ty = ty1.

(* THE PREMISE "THIS MEET OF AN ALIAS ANSWERS THE TYPE GIVEN": asked
   from the states that [s0] stays to. A PREMISE ON THE CALLS OF A
   STATEMENT, AND NO CLAIM OF A GROUP. *)
Definition gmeet_alias_left_calls (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    {Dacc Smp BVar : Type}
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c)))
    (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (te, ty1, ty2) (meet te ty1 ty2)
    (gmeet_alias_left_guarded te_c ty_c Rs te ty1 ty2).

(* ======================================================================== *)
(* 2. The unknown type of a subkind, at one call                            *)
(* ======================================================================== *)

(* OF ONE RETURN OF THE CALL, at [s']: where [subkind_of] reads the
   kind with a subkind, what the field [g_subkind_type_ok] says. *)
Definition gsubkind_type_witness_guarded {O : Type} {El_o : O -> Type}
    {O1 : Type} {El_o1 : O1 -> Type -> Type} {MC : machine}
    (ks_c : code O O1) {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (ks : El El_o El_o1 ks_c) (s : m_state MC) (ty : Ty) (s' : m_state MC)
    : Prop :=
  forall (k : flambda_kind) (sk : param_subkind),
    subkind_of ks = Some (k, sk) ->
    exists t : flambda_type,
      r_type (Rs s') ty = Some t
      /\ FlambdaTypeGrammar.kind t = k
      /\ get_alias_opt t = None
      /\ names_nothing t
      /\ type_well_formed t = true
      /\ forall (statics : static_env) (valuation : env) (v : value),
           kind_of_value v = k ->
           value_at statics sk v = true ->
           type_satisfied statics valuation v t.

(* THE PREMISE "THE UNKNOWN TYPE THAT THIS CALL ANSWERS IS TRUE OF THE
   VALUES OF THE SUBKIND": asked from the states that [s0] stays to.
   A PREMISE ON THE CALLS OF A STATEMENT, AND NO CLAIM OF A GROUP. *)
Definition gsubkind_type_witness_calls (O : Type) (El_o : O -> Type)
    (O1 : Type) (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty)
    (alloc_mode : option (El El_o El_o1 am_c)) (ks : El El_o El_o1 ks_c)
    (s0 : m_state MC) : Prop :=
  glater_ok St s0 (alloc_mode, mw64, ks)
    (unknown_with_subkind alloc_mode mw64 ks)
    (gsubkind_type_witness_guarded ks_c Rs subkind_of ks).

(* ======================================================================== *)
(* 3. What is proved of the premises                                        *)
(* ======================================================================== *)

(* THE GROUP [gmeet_kept_claims] GIVES THE PREMISE OF THE ALIAS, of
   each call and at each [s0]. *)
Definition gmeet_kept_claims_give_alias_left_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    gmeet_kept_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (s0 : m_state MC),
      gmeet_alias_left_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
        ty2 s0.

(* THE CONVERSE, WHERE THE RELATION OF THE STATES IS REFLEXIVE: the
   premise, of each call and at each [s0], gives the sentence of the
   field [g_meet_alias_left]. *)
Definition gmeet_alias_left_calls_give_field_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c ty_c : code O O1)
    (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (meet :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> El El_o El_o1 ty_c ->
       m_comp MC
         (SimplifyPort.decl.Or_bottom.t
            (El El_o El_o1 ty_c * El El_o El_o1 te_c))),
    (forall s : m_state MC, gstays St s s) ->
    (forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
       (s0 : m_state MC),
       gmeet_alias_left_calls O El_o O1 El_o1 MC St te_c ty_c Rs meet te ty1
         ty2 s0) ->
    forall (te : El El_o El_o1 te_c) (ty1 ty2 : El El_o El_o1 ty_c)
      (tenv : Typing_env.t) (t1 t2 : flambda_type),
      gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
        (fun s answer _ =>
           gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           forall (s_m : simple) (ty : El El_o El_o1 ty_c)
             (te' : El El_o El_o1 te_c),
             get_alias_opt t1 = Some s_m ->
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
             = true ->
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             ty = ty1).

(* THE GROUP [gsubkind_claims] GIVES THE PREMISE OF THE SUBKIND, of
   each call and at each [s0]. *)
Definition gsubkind_claims_give_calls_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty),
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind ->
    forall (alloc_mode : option (El El_o El_o1 am_c))
      (ks : El El_o El_o1 ks_c) (s0 : m_state MC),
      gsubkind_type_witness_calls O El_o O1 El_o1 MC St am_c mw_c ks_c Rs
        subkind_of mw64 unknown_with_subkind alloc_mode ks s0.

(* THE CONVERSE, WHERE THE RELATION OF THE STATES IS REFLEXIVE: the
   premise, of each call and at each [s0], gives the group. *)
Definition gsubkind_calls_give_claims_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (am_c mw_c ks_c : code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       El El_o El_o1 ks_c -> option (flambda_kind * param_subkind))
    (mw64 : El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (El El_o El_o1 am_c) -> El El_o El_o1 mw_c ->
       El El_o El_o1 ks_c -> m_comp MC Ty),
    (forall s : m_state MC, gstays St s s) ->
    (forall (alloc_mode : option (El El_o El_o1 am_c))
       (ks : El El_o El_o1 ks_c) (s0 : m_state MC),
       gsubkind_type_witness_calls O El_o O1 El_o1 MC St am_c mw_c ks_c Rs
         subkind_of mw64 unknown_with_subkind alloc_mode ks s0) ->
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind.
