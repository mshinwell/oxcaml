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


(* A DRAFT, ON THE KIT OF CODES. THE CLAIMS OF THE TYPING ENVIRONMENT
   OVER A MACHINE AND OVER CODES: three groups (of a meet, of the
   adding of an equation, of the unknown type of a subkind) that a
   form of this file before the codes had, WHICH THIS TREE HAS NOT,
   stated again on the kit of codes (SimplifyMachineSpec.v,
   SimplifyCodesSpec.v), with the readings of
   SimplifyMachineReadingsSpec.v.
   - THE CLAIM OF THE ADDING OF AN EQUATION IS NOT IN THIS FILE: it is
     the one form [gequation_claims] of SimplifyEquationClaimsSpec.v,
     which this file gives on to whoever takes this one.
   - [gmeet_claims], of a meet: TWO FIELDS, the two that the proofs
     of the unit of the equations use. [g_meet_ok] is IN THE FORM OF
     ONE WITNESS: where the meet answers a type and an environment,
     ONE reading of the two at the state after exists of which the
     meet loses no value AND UNDER WHICH THE TAGS HOLD: in the
     valuation that the field gives back, no name under a [Get_tag]
     relation of the environment read or of the type read holds an
     immediate ([tags_of_blocks], [type_tags_of_blocks]: the last
     clause of the field; the landed [meet_ok] records no evidence
     for that clause). IT SAYS NOTHING OF WHAT MAY OCCUR IN
     TERMS: that part, which the field had, is a premise on a call
     ([gmeet_terms_calls], SimplifyTermsCallsSpec.v) and no field of
     a group. [g_meet_bottom] reads the inputs only and has the
     text that it had.
   - [gmeet_kept_claims]: THE TWO CLAIMS OF A MEET THAT THE UNIT OF
     THE EQUATIONS DOES NOT USE, A GROUP APART. ITS FORM OF THE
     STATES ([meet_kept_claims], SimplifyEnvironmentsPortSpec.v) is
     taken by [fold_meets_states_statement] of
     SimplifyFoldMeetsStatesSpec.v.
     [g_meet_alias_left] (the text that it had) and
     [g_meet_kept], in the form of one witness: one reading of the
     answer exists that keeps what a meet with the type of one
     constant keeps (the reading exists whether or not the
     conditions of the field hold: they guard what it keeps, and
     not that it exists). THE WITNESS OF [g_meet_kept] NEED NOT BE THE
     WITNESS OF [g_meet_ok]: a unit that needs the two of one reading
     must take a claim that says so.
   - [gmeet_every_claims]: THE FORM BEFORE, six fields, letter for
     letter but for the codes: one field says that readings of the
     answer exist, and three speak of EVERY reading of the answer at
     the state after. IT IS NOT THE GROUP. No statement is meant to
     take it. It is here as the premise of
     [gmeet_every_gives_one_statement] and of
     [gmeet_every_gives_kept_statement]: the form before GIVES the
     group and the group apart (the reading that exists is the
     witness; proved in SimplifyEnvironmentsMachineProofs.v). No
     converse is stated: a reading that the readings allow beside
     the witness may fail a field of the form before and leave the
     groups standing.
   - [gsubkind_claims], of the unknown type of a subkind: ONE FIELD,
     [g_subkind_type_ok], IN THE FORM OF ONE WITNESS: a reading of
     the type answered exists, at the state after, that is true of
     the values of the subkind. [gsubkind_every_claims] is THE FORM
     BEFORE (two fields: a reading exists; every reading is true of
     the values of the subkind), NOT THE GROUP, here as the premise
     of [gsubkind_every_gives_one_statement] (proved in the same
     file of proofs). No converse is stated. (The reading of a type
     is a function to an option, so a type has at most one reading
     at a state: for this group the two forms say the same. That is
     not so of an environment, whose reading is a relation.)
   - WHAT THE ONE WITNESS OF A GROUP DOES NOT GIVE: the premises of
     what a meet and an equation keep, and of no new name
     (SimplifyJoinEquationsMachineSpec.v), and of the simples at the
     normal name mode (SimplifyTermsCallsSpec.v), are of EVERY
     reading before and of EVERY reading after. They are premises
     of the statements, not claims of these groups, and no field
     here gives them.

   THE CODES. What is held is asked of a value of a type that has a
   code: [gif_returns_ok St x m Q] finds the code of the type of [x]
   from its text. So EVERY TYPE OF AN INPUT OF A CALL OF A GROUP IS
   [El] OF A CODE THAT THE GROUP TAKES (a typing environment and a
   type, for a meet; an allocation mode, the machine width and a kind
   with a subkind, for the unknown type of a subkind), or an option
   or a pair of those. A type that no claim asks to be held stays an
   ordinary type that the group takes. No group takes a function as
   an input, and no field quantifies over an instance of the class of
   the codes.

   THE RULE OF EVERY CLAIM, as before the codes. Every field is a
   claim about a call, asked only from a state with [gok] that holds
   the inputs of the call. THE INPUTS ARE READ AT THE STATE OF THE
   CALL AND THE ANSWER AT THE STATE AFTER. A CLAIM IS ASSUMED,
   NOT PROVED; the evidence of each is
   that of the field of [environments]
   (SimplifyTypingEnvContractsSpec.v) of the name given, with its
   limits, and is not repeated here. NO CLAIM SAYS THAT A CALL KEEPS
   THE STATES.

   WHAT [g_meet_ok] DOES NOT SAY: that EVERY reading of the answer
   has the property; that the witness is the same for two calls or
   for two readings of the inputs; that the meet returns; anything
   of what may occur in terms.
   WHAT MAY OCCUR IN TERMS, AND THE NAME MODES. The field had a
   second property of the witness: the environment read after has
   the simples at the normal name mode of the environment read
   before, and no other. IT HAS IT NO MORE. Where a meet replaces
   the equation of a variable whose unit is not the current unit,
   the compiler gives that variable the name mode of types
   (types/env/typing_env.ml 794 to 807). A test observed it: at a
   state that the test made by setting another current unit, a meet
   answered a type and an environment, and a variable that was a
   member at the normal mode before was not one after, under the
   reading of the test (README.md, the section "Claims that do not
   hold of the compiler", the entry AN EQUATION OR A MEET AFTER THE
   CURRENT UNIT CHANGES). The property is now [gmeet_terms_calls]
   of SimplifyTermsCallsSpec.v: A PREMISE ON ONE CALL OF A MEET, of
   each reading before and of each reading after, asked from the
   states that stay from an anchor. A statement that needs it takes
   it of the calls of its own nest
   (SimplifyJoinEquationsMachineSpec.v). NOTHING IN THIS FILE SHOWS
   IT OF A CALL OF THE COMPILER. [ge_meet_terms] of the form before
   says it of every reading at every state with [gok]; the form
   before is not the group.

   NOT IN THIS FILE: the instances at Simplify's Rocq text
   (SimplifyEnvironmentsPortSpec.v); what the group [environments]
   gives; an Example (the groups [gmeet_claims] and
   [gsubkind_claims] hold at the toy of the Example of the unit of
   the equations, SimplifyJoinEquationsJointExample.v;
   [gmeet_kept_claims] is shown at no machine).

   This file follows no file of the compiler. *)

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
  SimplifyTypingEnvContractsSpec.
From SimplifyPortAgainstModel Require Export SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The claims of a meet                                                  *)
(* ======================================================================== *)

(* THE PREMISES OF EVERY CLAIM ABOUT A MEET, at the readings of one
   state: the environment and the two types read, and they are inputs
   of which the model's contract of a meet speaks. *)
Definition gmeet_asked {Dacc Te Ty Smp BVar : Type}
    (R : greadings Dacc Te Ty Smp BVar) (te : Te) (ty1 ty2 : Ty)
    (tenv : Typing_env.t) (t1 t2 : flambda_type) : Prop :=
  r_env R te tenv
  /\ r_type R ty1 = Some t1
  /\ r_type R ty2 = Some t2
  /\ meet_inputs_well_formed tenv t1 t2.

Section Environment_claims.

  Variable O : Type.
  Variable El_o : O -> Type.
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.
  Variable MC : machine.

  #[local] Abbreviation code := (SimplifyCodesSpec.code O O1).
  #[local] Abbreviation El := (SimplifyCodesSpec.El El_o El_o1).
  #[local] Abbreviation gstates :=
    (@SimplifyCodesSpec.gstates O El_o O1 El_o1 MC).

  (* From a state that holds such inputs, read at that state, what the
     meet answers has [holds] at the state after. *)
  Definition gmeet_answers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type ->
         SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c) -> m_state MC ->
         Prop)
      : Prop :=
    forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
      (t1 t2 : flambda_type),
      gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
        (fun s answer s' =>
           gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
           holds tenv t1 t2 answer s').

  (* Where it answers a type and an environment: ONE reading of the
     two AT THE STATE AFTER exists that has [holds]. *)
  Definition gok_answers_one (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
         flambda_type -> Prop)
      : Prop :=
    gmeet_answers St te_c ty_c Rs meet
      (fun tenv t1 t2 answer s' =>
         forall (ty : El ty_c) (te' : El te_c),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           exists (tenv' : Typing_env.t) (t : flambda_type),
             r_env (Rs s') te' tenv'
             /\ r_type (Rs s') ty = Some t
             /\ holds tenv t1 t2 tenv' t).

  (* THE GROUP OF A MEET: the two claims that the proofs of the unit of
     the equations use. *)
  Record gmeet_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    (* Where the meet answers a type and an environment, ONE reading
       of the two at the state after has TWO THINGS.
       THE MEET LOSES NO VALUE: a valuation of which the claims speak
       ([meet_valued]) and a value that has both types under it give a
       valuation that agrees with the first on what the environment
       given knew, satisfies the environment read strictly and gives
       the value the type read.
       AND THE TAGS OF THE ANSWER: in that valuation no name under a
       [Get_tag] relation of the environment read or of the type read
       holds an immediate ([tags_of_blocks], [type_tags_of_blocks]:
       the last clause).
       NOTHING OF WHAT MAY OCCUR IN TERMS: that is
       [gmeet_terms_calls] of SimplifyTermsCallsSpec.v, a premise on
       a call. *)
    (* ASSUMED. The evidence of [meet_answer_reads] and [meet_ok] of
       [environments], with their limits: [meet_ok] records NONE for
       its last clause, of the tags in the answer.
       [meet_answer_reads] says that a reading of the answer EXISTS;
       [meet_ok] is of every reading that is given. This field asks
       one reading that has the two things. *)
    g_meet_ok :
      gok_answers_one St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t
               /\ tags_of_blocks valuation' tenv'
               /\ type_tags_of_blocks valuation' t);
    (* Where the meet answers [Bottom]: no value has both types under a
       valuation of which the claims speak. It reads the inputs only. *)
    (* ASSUMED. The evidence of [meet_bottom] of [environments]. *)
    g_meet_bottom :
      gmeet_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 answer _ =>
           answer = SimplifyPort.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2))
  }.

  (* THE TWO CLAIMS OF A MEET THAT THE UNIT OF THE EQUATIONS DOES NOT
     USE, a group apart. Its form of the states is taken by
     [fold_meets_states_statement] of SimplifyFoldMeetsStatesSpec.v. *)
  Record gmeet_kept_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    (* The meet of an alias of a simple that may occur in terms, as its
       first type: THE TYPE ANSWERED IS THE FIRST TYPE GIVEN. An
       equality of the values of the machine. *)
    (* ASSUMED. Read: types/env/meet_env.ml 494 to 526 (where the
       compiler finds a canonical simple of the first type, the
       result is [Left_input] or [Both_inputs], or the answer is
       [Bottom]); types/meet_and_join.ml 64 to 69 (for both the value
       is the left one) and 2509 to 2521 (the type answered is that
       value, and the answer is [Bottom] where it is obviously
       bottom); the same in types/meet_and_n_way_join.ml 60 to 65 and
       3148 to 3160. THOSE LINES SHOW LESS THAN THE FIELD: the type
       answered is the first type given WHERE THE COMPILER FINDS A
       CANONICAL SIMPLE OF THE FIRST TYPE at the name mode of types
       (meet_env.ml 452 to 459). NOT READ, AND NOT GIVEN BY THE
       PREMISES OF THE FIELD: that a type that the reading reads as
       an alias of a simple that may occur in terms is, for the
       compiler, such an alias. *)
    g_meet_alias_left :
      forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
        (t1 t2 : flambda_type),
        gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
          (fun s answer _ =>
             gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
             forall (s_m : simple) (ty : El ty_c) (te' : El te_c),
               get_alias_opt t1 = Some s_m ->
               Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
               = true ->
               answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
               ty = ty1);
    (* WHAT A MEET WITH THE TYPE OF ONE CONSTANT KEEPS, where no type
       of the environment and neither type met has an extension: where
       the meet answers a type and an environment, ONE reading of the
       two at the state after exists of which the environment read
       keeps the one given, and the type read fits it and is of the
       kind of the types met. *)
    (* ASSUMED. The evidence of [meet_answer_reads] and [meet_kept] of
       [environments], with their limits; [meet_answer_reads] says
       that a reading exists, [meet_kept] is of every reading that
       is given, and this field asks one. THE WITNESS EXISTS WHETHER
       OR NOT THE CONDITIONS HOLD (no extension; no name of an
       equation; one constant): they guard what it keeps only. *)
    g_meet_kept :
      gok_answers_one St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1)
  }.

  (* ====================================================================== *)
  (* 2. The form before of the claims of a meet                             *)
  (* ====================================================================== *)

  (* Where it answers a type and an environment: EVERY reading of the
     two AT THE STATE AFTER has [holds]. *)
  Definition gok_answers (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      (holds :
         Typing_env.t -> flambda_type -> flambda_type -> Typing_env.t ->
         flambda_type -> Prop)
      : Prop :=
    gmeet_answers St te_c ty_c Rs meet
      (fun tenv t1 t2 answer s' =>
         forall (ty : El ty_c) (te' : El te_c) (tenv' : Typing_env.t)
           (t : flambda_type),
           answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
           r_env (Rs s') te' tenv' ->
           r_type (Rs s') ty = Some t ->
           holds tenv t1 t2 tenv' t).

  (* THE FORM BEFORE: the six fields that the group of a meet had
     before the codes (in a form of this file that this tree has
     not), each under its name with [ge_] in the place of [g_]. NOT
     THE GROUP: the premise of the statement below. *)
  Record gmeet_every_claims (St : gstates) (te_c ty_c : code)
      {Dacc Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc (El te_c) (El ty_c) Smp BVar)
      (meet :
         El te_c -> El ty_c -> El ty_c ->
         m_comp MC (SimplifyPort.decl.Or_bottom.t (El ty_c * El te_c)))
      : Prop := {
    ge_meet_answer_reads :
      gmeet_answers St te_c ty_c Rs meet
        (fun _ _ _ answer s' =>
           forall (ty : El ty_c) (te' : El te_c),
             answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
             (exists t : flambda_type, r_type (Rs s') ty = Some t)
             /\ exists tenv' : Typing_env.t, r_env (Rs s') te' tenv');
    ge_meet_ok :
      gok_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             type_satisfied statics valuation v t1 ->
             type_satisfied statics valuation v t2 ->
             exists valuation' : env,
               extended_from tenv valuation valuation'
               /\ typing_env_satisfied_strictly statics valuation' tenv'
               /\ type_satisfied statics valuation' v t
               /\ tags_of_blocks valuation' tenv'
               /\ type_tags_of_blocks valuation' t);
    ge_meet_bottom :
      gmeet_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 answer _ =>
           answer = SimplifyPort.decl.Or_bottom.Bottom ->
           forall (statics : static_env) (valuation : env) (v : value),
             meet_valued statics valuation tenv t1 t2 ->
             ~ (type_satisfied statics valuation v t1
                /\ type_satisfied statics valuation v t2));
    ge_meet_terms :
      gok_answers St te_c ty_c Rs meet
        (fun tenv _ _ tenv' _ =>
           forall s : simple,
             Typing_env.mem_simple
               (Some FlambdaBindingTime.Name_mode.normal) tenv' s
             = Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s);
    ge_meet_alias_left :
      forall (te : El te_c) (ty1 ty2 : El ty_c) (tenv : Typing_env.t)
        (t1 t2 : flambda_type),
        gif_returns_ok St (te, ty1, ty2) (meet te ty1 ty2)
          (fun s answer _ =>
             gmeet_asked (Rs s) te ty1 ty2 tenv t1 t2 ->
             forall (s_m : simple) (ty : El ty_c) (te' : El te_c),
               get_alias_opt t1 = Some s_m ->
               Typing_env.mem_simple
                 (Some FlambdaBindingTime.Name_mode.normal) tenv s_m
               = true ->
               answer = SimplifyPort.decl.Or_bottom.Ok (ty, te') ->
               ty = ty1);
    ge_meet_kept :
      gok_answers St te_c ty_c Rs meet
        (fun tenv t1 t2 tenv' t =>
           no_extensions tenv ->
           equation_names_with_kinds t1 = [] ->
           equation_names_with_kinds t2 = [] ->
           one_constant t1 \/ one_constant t2 ->
           typing_env_kept tenv tenv' /\ type_fits tenv' t
           /\ kind t = kind t1)
  }.

  (* ====================================================================== *)
  (* 3. The claims of the unknown type of a subkind                         *)
  (* ====================================================================== *)

  (* The unknown type of a subkind that reads, at the width [mw64]: from
     a state that holds the inputs, what the call answers has [holds]
     for the kind and the subkind of the model, at the state after. *)
  Definition gsubkind_type_answers (St : gstates) (am_c mw_c ks_c : code)
      {Ty : Type}
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      (holds : flambda_kind -> param_subkind -> Ty -> m_state MC -> Prop)
      : Prop :=
    forall (alloc_mode : option (El am_c)) (ks : El ks_c) (k : flambda_kind)
      (sk : param_subkind),
      subkind_of ks = Some (k, sk) ->
      gif_returns_ok St (alloc_mode, mw64, ks)
        (unknown_with_subkind alloc_mode mw64 ks)
        (fun _ ty s' => holds k sk ty s').

  (* THE GROUP OF THE UNKNOWN TYPE OF A SUBKIND. [subkind_of] is a
     reading of no state: a kind with a subkind holds numbers and
     tags, and no identifier. *)
  Record gsubkind_claims (St : gstates) (am_c mw_c ks_c : code)
      {Dacc Te Ty Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      : Prop := {
    (* THE UNKNOWN TYPE OF A SUBKIND IS TRUE OF THE VALUES OF THE
       SUBKIND: ONE reading of the type answered exists, at the state
       after, that is of the kind, is no alias, names nothing, is
       well formed, and that every value of the kind that is of the
       subkind in the model's sense has. *)
    (* ASSUMED. The evidence of [subkind_type_reads] and
       [subkind_type_ok] of [environments]. *)
    g_subkind_type_ok :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun k sk ty s' =>
           exists t : flambda_type,
             r_type (Rs s') ty = Some t
             /\ kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
  }.

  (* THE FORM BEFORE: the two fields that the group had before the
     codes (in a form of this file that this tree has not), each
     under its name with [ge_] in the place of [g_]. NOT THE GROUP:
     the premise of the statement below. *)
  Record gsubkind_every_claims (St : gstates) (am_c mw_c ks_c : code)
      {Dacc Te Ty Smp BVar : Type}
      (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
      (subkind_of : El ks_c -> option (flambda_kind * param_subkind))
      (mw64 : El mw_c)
      (unknown_with_subkind :
         option (El am_c) -> El mw_c -> El ks_c -> m_comp MC Ty)
      : Prop := {
    ge_subkind_type_reads :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun _ _ ty s' =>
           exists t : flambda_type, r_type (Rs s') ty = Some t);
    ge_subkind_type_ok :
      gsubkind_type_answers St am_c mw_c ks_c subkind_of mw64
        unknown_with_subkind
        (fun k sk ty s' =>
           forall t : flambda_type,
             r_type (Rs s') ty = Some t ->
             kind t = k
             /\ get_alias_opt t = None
             /\ names_nothing t
             /\ type_well_formed t = true
             /\ forall (statics : static_env) (valuation : env) (v : value),
                  kind_of_value v = k ->
                  value_at statics sk v = true ->
                  type_satisfied statics valuation v t)
  }.

End Environment_claims.


(* ======================================================================== *)
(* 4. The form before gives the group                                       *)
(* ======================================================================== *)

(* THE FORM BEFORE OF THE CLAIMS OF A MEET GIVES THE GROUP. No converse
   is stated. *)
Definition gmeet_every_gives_one_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (te_c ty_c : SimplifyCodesSpec.code O O1) (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (SimplifyCodesSpec.El El_o El_o1 te_c)
         (SimplifyCodesSpec.El El_o El_o1 ty_c) Smp BVar)
    (meet :
       SimplifyCodesSpec.El El_o El_o1 te_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       m_comp MC
         (SimplifyPort.decl.Or_bottom.t
            (SimplifyCodesSpec.El El_o El_o1 ty_c
             * SimplifyCodesSpec.El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    gmeet_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.

(* THE FORM BEFORE GIVES THE GROUP APART too. No converse is stated. *)
Definition gmeet_every_gives_kept_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (te_c ty_c : SimplifyCodesSpec.code O O1) (Dacc Smp BVar : Type)
    (Rs :
       m_state MC ->
       greadings Dacc (SimplifyCodesSpec.El El_o El_o1 te_c)
         (SimplifyCodesSpec.El El_o El_o1 ty_c) Smp BVar)
    (meet :
       SimplifyCodesSpec.El El_o El_o1 te_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       SimplifyCodesSpec.El El_o El_o1 ty_c ->
       m_comp MC
         (SimplifyPort.decl.Or_bottom.t
            (SimplifyCodesSpec.El El_o El_o1 ty_c
             * SimplifyCodesSpec.El El_o El_o1 te_c))),
    gmeet_every_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet ->
    gmeet_kept_claims O El_o O1 El_o1 MC St te_c ty_c Rs meet.

(* The same of the claims of the unknown type of a subkind. *)
Definition gsubkind_every_gives_one_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : SimplifyCodesSpec.gstates MC)
    (am_c mw_c ks_c : SimplifyCodesSpec.code O O1)
    (Dacc Te Ty Smp BVar : Type)
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (subkind_of :
       SimplifyCodesSpec.El El_o El_o1 ks_c ->
       option (flambda_kind * param_subkind))
    (mw64 : SimplifyCodesSpec.El El_o El_o1 mw_c)
    (unknown_with_subkind :
       option (SimplifyCodesSpec.El El_o El_o1 am_c) ->
       SimplifyCodesSpec.El El_o El_o1 mw_c ->
       SimplifyCodesSpec.El El_o El_o1 ks_c -> m_comp MC Ty),
    gsubkind_every_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of
      mw64 unknown_with_subkind ->
    gsubkind_claims O El_o O1 El_o1 MC St am_c mw_c ks_c Rs subkind_of mw64
      unknown_with_subkind.
