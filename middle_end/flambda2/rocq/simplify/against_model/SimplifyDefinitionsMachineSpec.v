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

(* CR mshinwell: [gdefinition_nest] asks the two calls of the definition
   of a variable in the order of the compiler's text. It is a predicate
   of these proofs, and not a transcription of that text as a function
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)


(* This file states again two groups of contracts over a machine
   (SimplifyMachineSpec.v) whose held values have codes (SimplifyCodesSpec.v):
   the claims of [definitions] (SimplifyBindingSpec.v) on the definition of a
   variable, as [gdefinitions_claims], and [result_flags]
   (SimplifyResultBindsSpec.v), as [gresult_flags_claims]. Their fields are
   unproved claims about the compiler. Their instances at the Rocq text of
   Simplify are in SimplifyDefinitionsStatesSpec.v. README.md explains the
   terms reading, contract, model, Rocq text of Simplify, over a machine,
   codes, [ok] and held.

   The contracts of the tree use [if_returns], at every state. A claim here
   is asked only from a state with [ok] that holds the inputs of the call;
   where it uses readings, it takes those of the inputs at the state of the
   call and that of the answer at the state after. [Vs] gives the readings of
   variables at a state; [kind_of], the reading of kinds, does not depend on
   the state.

   Where [definitions] has five fields on the definition itself, this group
   has the one field [g_definition_joined]. [gfive_give_joined_statement],
   proved in SimplifyDefinitionsMachineProofs.v, states that the forms of the
   five over a machine give it. This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaValueSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaBindingTime FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaMeetSpec
  FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyResultBindsSpec
  SimplifyMachineSpec SimplifyCodesSpec SimplifyMachineReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The bound variable                                                    *)
(* ======================================================================== *)

(* From the states with [ok] after [s0] that hold [x], [bv_var x] answers a
   variable with the reading [x_m] by [Vs] at the state after, and
   [bv_name_mode x] answers [normal], if they return. *)
Definition gbound_variable_reads (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (bvar_c : code O O1)
    {Var Mode : Type} (Vs : m_state MC -> Var -> variable) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (s0 : m_state MC) (x : El El_o El_o1 bvar_c) (x_m : variable) : Prop :=
  glater_ok St s0 x (bv_var x) (fun _ v s' => Vs s' v = x_m)
  /\ glater_ok St s0 x (bv_name_mode x) (fun _ mode _ => mode = normal).

(* ======================================================================== *)
(* 2. The definition of a variable                                          *)
(* ======================================================================== *)

(* The next four definitions are properties of the environment [tenv'] that
   the definition of [x_m] at the kind [kind_m] answers for [tenv]. *)

(* If a valuation satisfies [tenv] strictly, it satisfies [tenv'] strictly
   once [x_m] is bound to a value of the kind [kind_m], and the same goes for
   [tags_of_blocks] (no name under [Get_tag] holds an immediate). *)
Definition definition_ok_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    kind_of_value v = kind_m ->
    typing_env_satisfied_strictly statics ((x_m, v) :: valuation) tenv'
    /\ (tags_of_blocks valuation tenv ->
        tags_of_blocks ((x_m, v) :: valuation) tenv').

(* The simples that may occur in terms under [tenv'], with the normal name
   mode as minimum, are those under the model's definition of [x_m] in [tenv]
   ([variable_defined]). *)
Definition definition_terms_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall s : simple,
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' s
    = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
        (variable_defined tenv x_m kind_m) s.

(* With no minimum name mode, the names of [tenv'] are those of the model's
   definition of [x_m] in [tenv] ([variable_defined]). *)
Definition definition_names_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall n : name,
    Typing_env.mem None tenv' n
    = Typing_env.mem None (variable_defined tenv x_m kind_m) n.

(* If [typing_env_fits] holds of [tenv], [typing_env_kept] holds of [tenv]
   and [tenv']. *)
Definition definition_kept_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  typing_env_fits tenv -> typing_env_kept tenv tenv'.

(* [tenv'] has the four properties. *)
Definition definition_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  definition_ok_holds tenv x_m kind_m tenv'
  /\ definition_terms_holds tenv x_m kind_m tenv'
  /\ definition_names_holds tenv x_m kind_m tenv'
  /\ definition_kept_holds tenv x_m kind_m tenv'.

(* This states the two calls of lines 219 and 220 of
   middle_end/flambda2/simplify/env/downwards_env.ml. Where [x] has the reading
   [x_m] after [s0], [create_var x] is asked after [s0], then [add_definition]
   after the state where [create_var x] returns. If [te] has the reading
   [tenv] at the state of that call and [tenv] does not bind [x_m], [says]
   holds. *)
Definition gdefinition_nest (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c bvar_c bname_c kd_c : code O O1)
    {Dacc Ty Smp Var Mode : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> Var -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c))
    (says :
       m_state MC -> El El_o El_o1 te_c -> Typing_env.t -> variable ->
       flambda_kind -> Prop)
    : Prop :=
  forall (te : El El_o El_o1 te_c) (x : El El_o El_o1 bvar_c)
    (k : El El_o El_o1 kd_c) (tenv : Typing_env.t) (x_m : variable)
    (s0 : m_state MC),
    gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal bv_var
      bv_name_mode s0 x x_m ->
    glater_ok St s0 x (create_var x)
      (fun _ the_name s1 =>
         glater_ok St s1 (te, the_name, k) (add_definition te the_name k)
           (fun s te' s' =>
              r_env (Rs s) te tenv ->
              Typing_env.mem None tenv (Name_var x_m) = false ->
              says s' te' tenv x_m (kind_of k))).

(* This is [gdefinition_nest] where [says] is that the environment answered
   has, at the state after, a reading with [holds]. *)
Definition gdefinition_joined (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c bvar_c bname_c kd_c : code O O1)
    {Dacc Ty Smp Var Mode : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> Var -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c))
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  gdefinition_nest O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
    kind_of normal bv_var bv_name_mode create_var add_definition
    (fun s' te' tenv x_m kind_m =>
       exists tenv' : Typing_env.t,
         r_env (Rs s') te' tenv' /\ holds tenv x_m kind_m tenv').

(* This is the form over a machine of [definition_ok], [definition_terms],
   [definition_names] and [definition_kept]: every reading at the state after
   of the environment answered has [holds]. *)
Definition gdefinition_answers (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c bvar_c bname_c kd_c : code O O1)
    {Dacc Ty Smp Var Mode : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> Var -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c))
    (holds : Typing_env.t -> variable -> flambda_kind -> Typing_env.t -> Prop)
    : Prop :=
  gdefinition_nest O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
    kind_of normal bv_var bv_name_mode create_var add_definition
    (fun s' te' tenv x_m kind_m =>
       forall tenv' : Typing_env.t,
         r_env (Rs s') te' tenv' -> holds tenv x_m kind_m tenv').

(* This is the form over a machine of [definition_answer_reads]: the
   environment answered has a reading at the state after. *)
Definition gdefinition_answer_reads (O : Type) (El_o : O -> Type)
    (O1 : Type) (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c bvar_c bname_c kd_c : code O O1)
    {Dacc Ty Smp Var Mode : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> Var -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c))
    : Prop :=
  gdefinition_nest O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
    kind_of normal bv_var bv_name_mode create_var add_definition
    (fun s' te' _ _ _ => exists tenv' : Typing_env.t, r_env (Rs s') te' tenv').

(* The five forms above give [gdefinition_joined] at [definition_holds], for
   every machine, record of states, codes, readings and calls. *)
Definition gfive_give_joined_statement : Prop :=
  forall (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC) (te_c bvar_c bname_c kd_c : code O O1)
    (Dacc Ty Smp Var Mode : Type)
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> Var -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC Var)
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c)),
    gdefinition_answer_reads O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c
      Rs Vs kind_of normal bv_var bv_name_mode create_var add_definition ->
    gdefinition_answers O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_ok_holds ->
    gdefinition_answers O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_terms_holds ->
    gdefinition_answers O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_names_holds ->
    gdefinition_answers O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_kept_holds ->
    gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_holds.

(* The claims on the definition of a variable, over a machine. The six codes
   are those of the inputs of the calls, and [normal] is the normal name mode.
   The calls make a bound variable, project it, and define its bound name. *)
Record gdefinitions_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c bvar_c vr_c uid_c bname_c kd_c : code O O1)
    {Dacc Ty Smp Mode : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) Ty Smp
            (El El_o El_o1 bvar_c))
    (Vs : m_state MC -> El El_o El_o1 vr_c -> variable)
    (kind_of : El El_o El_o1 kd_c -> flambda_kind) (normal : Mode)
    (bv_create :
       El El_o El_o1 vr_c -> El El_o El_o1 uid_c -> Mode ->
       m_comp MC (El El_o El_o1 bvar_c))
    (bv_var : El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 vr_c))
    (bv_name_mode : El El_o El_o1 bvar_c -> m_comp MC Mode)
    (create_var :
       El El_o El_o1 bvar_c -> m_comp MC (El El_o El_o1 bname_c))
    (add_definition :
       El El_o El_o1 te_c -> El El_o El_o1 bname_c -> El El_o El_o1 kd_c ->
       m_comp MC (El El_o El_o1 te_c))
    : Prop := {
  (* [bound_variable_created] over a machine: a bound variable that
     [bv_create] makes of [v] at the normal name mode has the reading of [v]
     at the state of the call, from the states with [ok] after the call that
     hold it. *)
  g_bound_variable_created :
    forall (v : El El_o El_o1 vr_c) (uid : El El_o El_o1 uid_c),
      gif_returns_ok St (v, uid) (bv_create v uid normal)
        (fun s x s' =>
           gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal
             bv_var bv_name_mode s' x (Vs s v));
  (* The environment that the definition answers has, at the state after, a
     reading with the four properties ([definition_holds]). *)
  g_definition_joined :
    gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_holds
}.

(* ======================================================================== *)
(* 3. The flag of the results that two makers answer                        *)
(* ======================================================================== *)

(* The flag of a result, over a machine. The four codes are those of the
   inputs of the two makers of results. [flag_is r b] says what it means here
   for a result [r] to have the flag [b]. *)
Record gresult_flags_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (dacc_c bvar_c kd_c named_c : code O O1) {Res : Type}
    (flag_is : Res -> bool -> Prop)
    (spr_create :
       El El_o El_o1 named_c -> bool -> El El_o El_o1 dacc_c -> m_comp MC Res)
    (spr_create_unknown :
       El El_o El_o1 dacc_c -> El El_o El_o1 bvar_c -> El El_o El_o1 kd_c ->
       El El_o El_o1 named_c -> m_comp MC Res)
    : Prop := {
  (* [flag_of_create] over a machine: the result that [spr_create] makes of a
     term has the flag given. *)
  g_flag_of_create :
    forall (term : El El_o El_o1 named_c) (try_reify : bool)
      (dacc : El El_o El_o1 dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc)
        (fun _ r _ => flag_is r try_reify);
  (* [flag_of_create_unknown] over a machine: the result that
     [spr_create_unknown] makes has the flag false. *)
  g_flag_of_create_unknown :
    forall (dacc : El El_o El_o1 dacc_c) (x : El El_o El_o1 bvar_c)
      (kind : El El_o El_o1 kd_c) (term : El El_o El_o1 named_c),
      gif_returns_ok St (dacc, x, kind, term)
        (spr_create_unknown dacc x kind term)
        (fun _ r _ => flag_is r false)
}.
