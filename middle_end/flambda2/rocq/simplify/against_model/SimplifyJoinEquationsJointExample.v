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


(* THE JOINT EXAMPLE OF THE UNIT OF THE EQUATIONS ON THE PARAMETERS OF A
   CONTINUATION, ON THE KIT OF CODES: A CLOSED EXAMPLE, AND NOT A
   RESULT ABOUT THE COMPILER. Its machine, states, readings, views and
   calls are its own. It shows that THE WHOLE PREMISE of each of the
   two statements of the unit ([gequations_premise],
   [gequations_names_premise], SimplifyJoinEquationsPremiseSpec.v:
   the definitions whose instances at the machine of Simplify's Rocq
   text are the one premise of each statement) CAN HOLD, at a machine
   that has a maker of a variable before the start and a maker of a
   name in the nest. THE STATEMENTS ARE PROVED OF THE TEXT'S MACHINE
   AND ARE NOT APPLIED HERE: the toy runs no text of Simplify, and
   the toy's own calls are not walked as a loop. If no machine,
   states, readings and calls satisfied the laws, the claims and the
   premises on the calls together, this file would not compile.

   THE TOY.
   A STATE has two tables. THE TABLE OF THE VARIABLES is a count: the
   variable [i] has its entry where [i] is below the count, and its
   entry is its number. THE TABLE OF THE NAMES is a list of numbers,
   the variable that each name made so far is of. A VARIABLE ([jvar])
   is an identifier of the first table, A NAME ([jnm]) an index of
   the second. A TYPE ([jty]) is one of four: the type of the
   argument, the unknown type, the type with no value, THE ALIAS OF A
   NAME. A PARAMETER ([jbp]) has a variable and a kind with a subkind
   (one of two: its subkind gives no useful information, or says
   something). A
   TYPING ENVIRONMENT ([jte]) is the list of its equations, a name
   and a type each. A kind, an allocation mode: one value each; a
   machine width: the 64-bit one and another. What a meet answers is
   the declared sum of Simplify's Rocq text, of a pair of the toy.
   ITS CALLS ([jcalls], fourteen): the list of the parameters and the
   nine calls of the nests; and four that NO NEST ASKS: the maker of
   a variable, the two constructors (a parameter from a variable and
   a kind; the parameters from a list) and the alias of a name.
   THE MAKER OF A VARIABLE ([j_new_var]) adds one to the count and
   answers the new variable. THE NAME OF A PARAMETER IS THE MAKER OF
   A NAME ([j_name]): it adds the variable of the parameter at the
   end of the table of the names and answers the new index. THE
   ADDING OF AN EQUATION answers a new environment, which has the
   equation. THE WIDTH READS THE STATE ([j_width]): the 64-bit one
   where the table of the names has a name, the other where it is
   empty (a whim of the toy, so that a level of the first nest
   depends on its anchor). THE MEET answers [Bottom] where one of
   its two types is the type with no value, and else its second type
   and the environment given. The others answer a part of their
   input or a constant. No call raises.
   ITS STATES ([jstates]) ARE THE SET REACHED by that list from the
   first state (no variable, no name), at which are seeded the empty
   environment, the type of the argument and one kind with a
   subkind: [creached_states] of the kit. NO VARIABLE AND NO
   PARAMETER IS SEEDED. What is held is defined by the codes: a
   variable, a parameter, a name, a type, an environment is held at
   a reached state where it is reached there.
   ITS READINGS. THE THREE READINGS OF THE PARAMETERS ([jparams]: the
   list of the parameters; the variable of a parameter; its kind
   with a subkind) ARE OF NO STATE, as in the unit: they answer parts
   of a value. The first two answer values of the toy (a list of
   parameters; a variable). THE VIEW OF THE VARIABLES READS THE STATE
   ([jtv], [jvr]): the reading of a variable below the count is the
   model's variable of its number, and any other has none. THE VIEW OF
   THE NAMES ([jtn], [jnr]): the reading of the name whose entry is the
   number [x] is the name of the model's variable of [x]. An
   environment of the
   toy is read where each name of its equations has its entry, AND
   THEN AS ONE ENVIRONMENT OF THE MODEL ([tenv0], in which the
   model's variable of the first variable is defined): the equations
   of an environment of the toy are in its value, and not in its
   reading as the model's. The reading of the type of the argument is
   the model's alias of one constant; the readings of the unknown type
   and of the type with no value are the model's, of one kind; THE ALIAS OF A
   NAME READS THROUGH THE TABLE OF THE NAMES: where the entry of the
   name is the variable 0, its reading is the model's alias of the
   model's variable, and else it has none.
   THE START OF THE UNIT AT THE TOY IS NOT THE FIRST STATE: it is the
   state after the first variable was made ([jsv]), with the
   parameters that carry that variable.

   WHAT IS PROVED, on that ONE machine, record of states, codes,
   views and readings: every statement below names the same
   [jstates], [jreadings], [jparams], [jtv], [jvr], [jtn], [jnr] and
   the same calls.
   (a) and (b), THE NATIVE FORM, FOR THE READINGS OF THE PARAMETERS
       ([joint_variable_made]). The premises of the two statements
       name three readings whose answers are values of the machine:
       [r_params], [r_param_id], [r_param_ks] (the claims
       [g_params_to_list], [g_param_name], [g_param_kind], the start
       and both nests). THEY ARE OF NO STATE, so what (b) asks of
       them is said with what is held:
       - a call of the list (the maker of a variable), run from the
         first state, a state of the set that holds its input,
         ANSWERS AN IDENTIFIER THAT DID NOT READ BEFORE AND READS
         AFTER, through the view of the variables;
       - AT THE STATE BEFORE, that variable, the parameter that
         carries it and the parameters that have that parameter ARE
         NOT HELD (by the invariant);
       - AT THE STATE AFTER, the two constructors answer, at that
         same state, the parameter and the parameters, which are
         held there, and [r_param_id] ANSWERS, OF THE PARAMETER HELD,
         THE NEW VARIABLE, and [r_params], of the parameters held,
         the list that has that parameter.
       [r_param_ks] is no carrier: the toy's kind with a subkind
       carries no variable and no name.
       THE MAKER OF A VARIABLE IS NOT A CALL OF THE NESTS: it runs
       before the start of the unit. The nests of the unit ask no
       call that makes a variable.
   (a), FOR THE NAMES: THE MAKER OF A NAME IS A CALL OF THE NEST
       ([joint_maker_asked]): from the state of the start, the calls
       of the nest of the start run in its order and return, each at
       a state of the set that holds its input. The name of the
       parameter adds a name and answers the name 0, WHICH HAS NO
       READING BEFORE and has the name of the model's variable as its
       reading after.
       A CALL OF THE NESTS WHOSE ANSWER CARRIES THE NEW NAME: the
       adding of the equation, whose answer is an environment that
       has the equation of the new name. No call of the nests
       answers a type from a name: the alias of the new name is
       answered by a call that no nest asks.
   (ii) WHAT A MAKER MAKES IS NOT HELD BEFORE IT RAN: the variable,
       the parameter and the parameters at the first state
       ([joint_variable_made]); the new name, the environment that
       carries it and the alias of it at the state of the start
       ([joint_new_not_held_before]). By the invariant of the set
       reached ([joint_invariant]: every variable reached was made,
       and so was the variable of every parameter reached; every
       name reached is an index of the table of the names; every
       environment reached has only such names; the name of every
       alias reached is such a name; a later state has the variables
       of an earlier one and extends its table of the names).
   THE MODEL-IMAGE FORM, FOR THE NEW NAME ([joint_reading_of_the_new]).
       IT IS NOT (b): no reading that the premises name answers a
       value of the toy that carries a name. The reading of a type
       ([r_type]): before the maker of the name, the type of the
       argument, held, has as its reading the model's alias of the
       constant. After it, the alias of the new name is held and ITS
       READING IS THE MODEL'S ALIAS OF THE MODEL'S VARIABLE WHOSE NAME IS
       THE READING OF THE NEW NAME; at the state before it has no
       reading.
       (That model's
       variable is in the model's environment from the start: what
       is new is the name.) The reading of an environment ([r_env]):
       the environment that the equation of the nest answers carries
       the new name in its value; it reads, at the state after, as
       the one model's environment, and as nothing at the state
       before. What was held before reads after as it read.
   (c) THE LAWS, THE CLAIMS AND THE PREMISES ON THE CALLS:
       - [joint_type_env_follow]: THE LAW OF THE READINGS THAT THE
         STATEMENTS TAKE, in the kit's form over a machine
         ([gtype_env_follow]): the reading of a type held and the
         readings of an environment held are the same at a later
         state. At the toy EACH FIELD CAN FAIL WITHOUT "HELD": the
         alias of a name that the table does not have yet has no
         reading before the name is made and has a type as its reading
         after. (Not:
         it fails of every value that is not held.)
       - [joint_views_follow]: the two views follow the states, of
         every entry (this law has no guard of what is held).
       - [joint_meet_claims], [joint_equation_claims],
         [joint_subkind_claims], [joint_parameter_claims]: THE FOUR
         GROUPS, every field. [joint_equation_claims] is the claim
         of an equation with its part of the simples
         ([gequation_claims]); it gives the claim that the
         statements take, which is without that part
         ([gequation_sound_claims], by
         [gequation_claims_give_sound] of
         SimplifyTermsCallsProofs.v).
       - [joint_start]: THE START CONDITION OF THE SECOND STATEMENT,
         which has that of the first, at the state after the
         variable was made: the environment has a reading; the
         reading of the parameter is the model's variable, THROUGH THE
         VIEW THAT READS THE NEW VARIABLE THERE; the reading of the
         type is the alias of the argument; the inputs fit; THE TWO
         NESTS HOLD.
       - [joint_whole_premise], [joint_whole_names_premise]: THE
         WHOLE PREMISE OF EACH STATEMENT, the one definition, at the
         toy, for the inputs of the start, at that state.
       - [joint_premise_false_before]: THE WHOLE PREMISE IS FALSE AT
         THE FIRST STATE, of those parameters, whatever the model's
         side: the variable does not read there.
       - [joint_stays_laws], [joint_calls_keep]: the laws of [stays]
         of the set, and every call of the list keeps the states.
         They are not premises of the statements (at the states of
         record they are proved); they are what the nests lean on.
   (i) [joint_held_laws]: the laws of what is held, on the same
       machine, by computation.
   A LEVEL OF THE FIRST NEST THAT IS FALSE OFF ITS ANCHOR. The level
   of the width of the first nest, anchored where the nest anchors
   it (the state after the name was made), holds: from every state
   that follows, the width is the 64-bit one ([joint_width_level]).
   THE SAME LEVEL ANCHORED AT THE STATE OF THE START IS FALSE,
   whatever is asked after it ([joint_unscoped_false]): that state
   has [ok], follows itself, holds the environment, and answers the
   other width. WHAT IS REFUTED is the level "the width is the
   64-bit one" of the first nest with that anchor, with any
   continuation. NEITHER WHOLE NEST IS NEGATED. The second nest asks
   the width without asking that it is the 64-bit one, so this does
   NOT show that the anchors are needed for both nests. The proof of
   the first nest uses its anchor at that level and at no other
   ([jloop_asks_holds]).

   WHAT IT DOES NOT SHOW, AND THE LIMITS THAT STAND.
   - NOTHING OF THE STATEMENTS THEMSELVES: they are of a function of
     Simplify's Rocq text, which the toy does not run.
   - THE READING OF AN ENVIRONMENT AS THE MODEL'S IS ONE ENVIRONMENT
     and does not see the equations. So "the meet keeps", "the
     equation keeps", "keeps the simples at the normal name mode"
     and "no new name" (asked of every reading of the environment
     given at the state of the call and of every reading of the
     answer at the state after) ask OF THE ENVIRONMENT only that this
     environment is kept by itself, has its own simples and has its
     own names ("the meet keeps" asks ALSO that the type answered
     fits it and has the kind of the first type given): the toy
     does not show a meet or an equation that changes the model's
     environment, and at the toy the claim of an equation and the
     claim of a meet hold because the valuation given is the one
     given back: no value is lost, and what the claims say of the
     tags of the valuation given back is what their premises have
     of the valuation given. THE SECOND NEST ASKS OF A MEET WHAT IS
     KNOWN FALSE OF SOME MEETS OF THE COMPILER. THE FIRST NEST ASKS OF A
     MEET AND OF AN
     EQUATION THAT IT KEEPS THE SIMPLES AT THE NORMAL NAME MODE
     ([j_meet_terms], [j_equation_terms]), WHICH README.md RECORDS
     AS NOT HOLDING OF AN EQUATION AND OF A MEET OF THE COMPILER
     AFTER THE CURRENT UNIT CHANGES (the section "Claims that do not
     hold of the compiler").
   - AT THE TOY THE TWO NESTS HOLD OF EVERY ENVIRONMENT, PARAMETERS
     AND TYPES, ANCHORED AT ANY STATE ([jloop_asks_holds],
     [jloop_adds_holds]): every call of the toy returns from every
     state, and only the level of the width uses its anchor. The
     calls of the nest are shown to run in order, at states that
     hold their inputs, along the path from the state of the start
     only ([joint_maker_asked]). THE NEST OF THE START does not meet
     a [Bottom], nor a parameter whose subkind gives no useful
     information: of those the nests are proved, and no path is shown.
   - THE TOY HAS NO VALUE THAT TAKES AN ANSWER [Ok] OF A MEET APART:
     its meet answers its second type and the environment given,
     which the state already held.
   - THE MEET IS NOT A MEET OF THE MODEL: it answers its second type.
     The claims of a meet do not ask that it is one. WHAT THEY ASK
     ([gmeet_claims], SimplifyEnvironmentsMachineSpec.v: the two
     fields, with [gmeet_asked] and [gok_answers_one]), from a state
     with [gok] that holds the inputs, where the meet returns, OF
     EVERY READING at the state of the call of the environment and
     of the two types given that are inputs of which the model's
     contract of a meet speaks ([meet_inputs_well_formed]).
     OF AN ANSWER [Ok]: ONE reading of the type and of the
     environment answered exists, at the state after, such that a
     valuation of which the claims speak ([meet_valued]) and a value
     that has both types under it give a valuation that agrees with
     the first on the variables that the environment given knows
     ([extended_from]), satisfies the reading of the environment
     strictly, under which the value has the reading of the type (no
     value of both types is lost), AND IN WHICH NO NAME UNDER A
     [Get_tag] RELATION, IN A TYPE THAT THE READING OF THE ENVIRONMENT
     HAS FOR A NAME OR IN THE READING OF THE TYPE, HOLDS AN IMMEDIATE
     ([tags_of_blocks],
     [type_tags_of_blocks]; nothing is said of a name that has no
     value).
     OF AN ANSWER [Bottom]: no value has both types under a valuation
     of which the claims speak.
   - The model's side has one variable in its environment, one kind,
     one subkind and one constant: the start is shown for the one
     parameter whose variable is the first that was made, and the
     alias of a name whose entry is another variable has no reading.
   - No call raises: an exception is not exercised.
   Nothing of the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith PArith Bool Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec FlambdaClosuresSpec
  FlambdaSubkindSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs
  FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvInvariantProofs FlambdaTypingEnvKindedSpec
  FlambdaTypingEnvKindedProofs FlambdaMeetSpec FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From Simplify.decl Require Or_bottom.
From SimplifyAgainstModel Require Import SimplifyTypingEnvContractsSpec
  SimplifyJoinUseEnvSpec SimplifyJoinEquationsProofs SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyEquationClaimsSpec
  SimplifyEnvironmentsMachineSpec SimplifyJoinParametersMachineSpec
  SimplifyJoinEquationsMachineSpec SimplifyJoinEquationsPremiseSpec
  SimplifyStateLawsMachineSpec
  SimplifyTermsCallsSpec SimplifyTermsCallsProofs.
Import ListNotations.

#[local] Set Elimination Schemes.

Module PB := Simplify.decl.Or_bottom.
Module MM := FlambdaBindingTime.Name_mode.

(* ======================================================================== *)
(* 1. The machine and its codes                                             *)
(* ======================================================================== *)

(* A state: the count of the variables made so far (the table of the
   variables: the variable [i] has its entry where [i] is below the
   count), and the table of the names, a list of the variables that
   the names made so far are of. *)
Definition jstate : Type := (nat * list nat)%type.

Definition jvars (s : jstate) : nat := fst s.
Definition jnames (s : jstate) : list nat := snd s.

Definition jmachine : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

(* A variable: an identifier of the table of the variables. *)
Inductive jvar : Type := Jvar (i : nat).

Definition vidx (v : jvar) : nat := match v with Jvar i => i end.

(* A name: an index in the table of the names. *)
Inductive jnm : Type := Jnm (i : nat).

Definition idx (v : jnm) : nat := match v with Jnm i => i end.

(* A type: the type of the argument; the unknown type; the type with
   no value; the alias of a name. *)
Inductive jty : Type :=
| TArg
| TUnknown
| TBottom
| TAlias (nm : jnm).

(* A kind with a subkind: one whose subkind gives no useful information,
   one whose subkind says something. *)
Inductive jks : Type :=
| KPlain
| KUseful.

(* A parameter: its variable and its kind with a subkind. *)
Inductive jbp : Type := Jbp (x : jvar) (ks : jks).

Inductive jbps : Type := Jbps (l : list jbp).

(* A typing environment: its equations, the newest first. *)
Inductive jte : Type := Jte (eqs : list (jnm * jty)).

Inductive jkd : Type := JKd.

(* A machine width: the 64-bit one and another. *)
Inductive jmw : Type :=
| JMw64
| JMw32.

Inductive jam : Type := JAm.

Definition bp_var (p : jbp) : jvar := match p with Jbp x _ => x end.
Definition bp_ks (p : jbp) : jks := match p with Jbp _ ks => ks end.
Definition bps_list (b : jbps) : list jbp := match b with Jbps l => l end.
Definition te_eqs (te : jte) : list (jnm * jty) :=
  match te with Jte e => e end.

(* The names of the opaque types of the toy, and the type of each. *)
Inductive jo : Type :=
| o_te
| o_ty
| o_bps
| o_bp
| o_nm
| o_ks
| o_kd
| o_mw
| o_am
| o_var.

Definition jEl (o : jo) : Type :=
  match o with
  | o_te => jte
  | o_ty => jty
  | o_bps => jbps
  | o_bp => jbp
  | o_nm => jnm
  | o_ks => jks
  | o_kd => jkd
  | o_mw => jmw
  | o_am => jam
  | o_var => jvar
  end.

(* The one opaque type of one parameter: what a meet answers. *)
Inductive jo1 : Type := o_orb.

Definition jEl1 (o : jo1) (A : Type) : Type :=
  match o with o_orb => PB.t A end.

Abbreviation jcode := (code jo jo1).
Abbreviation jocode := (ocode jo jo1).
Abbreviation jElq := (El_oc jo jEl jo1 jEl1).

Definition c_te : jcode := c_opaque o_te.
Definition c_ty : jcode := c_opaque o_ty.
Definition c_bps : jcode := c_opaque o_bps.
Definition c_bp : jcode := c_opaque o_bp.
Definition c_nm : jcode := c_opaque o_nm.
Definition c_ks : jcode := c_opaque o_ks.
Definition c_kd : jcode := c_opaque o_kd.
Definition c_mw : jcode := c_opaque o_mw.
Definition c_am : jcode := c_opaque o_am.
Definition c_var : jcode := c_opaque o_var.
Definition c_answer : jcode := c_opaque1 o_orb (c_pair c_ty c_te).

(* The code of a type of the toy, from its text. *)
Ltac toy_leaf A :=
  lazymatch A with
  | jte => constr:(c_te)
  | jty => constr:(c_ty)
  | jbps => constr:(c_bps)
  | jbp => constr:(c_bp)
  | jnm => constr:(c_nm)
  | jks => constr:(c_ks)
  | jkd => constr:(c_kd)
  | jmw => constr:(c_mw)
  | jam => constr:(c_am)
  | jvar => constr:(c_var)
  end.

#[local] Hint Extern 0 (Coded jo jEl jo1 jEl1 ?A) =>
  let c := code_struct jo jo1 toy_leaf A in
  exact (@Build_Coded jo jEl jo1 jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 2. The calls                                                             *)
(* ======================================================================== *)

(* THE MAKER OF A VARIABLE: a new variable, the next of the count. IT
   IS NOT A CALL OF THE NESTS. *)
Definition j_new_var (_ : unit) : m_comp jmachine jvar :=
  fun _ s => GReturned (Jvar (jvars s)) (S (jvars s), jnames s).

(* Two constructors, which are not calls of the nests: a parameter
   from a variable and a kind with a subkind; the parameters from a
   list. Each answers at the state of the call. *)
Definition j_mk_param (x : jvar) (ks : jks) : m_comp jmachine jbp :=
  fun _ s => GReturned (Jbp x ks) s.

Definition j_mk_params (l : list jbp) : m_comp jmachine jbps :=
  fun _ s => GReturned (Jbps l) s.

Definition j_to_list (b : jbps) : m_comp jmachine (list jbp) :=
  fun _ s => GReturned (bps_list b) s.

(* THE MAKER OF A NAME: the name of a parameter is a new name, added at
   the end of the table of the names with the variable of the
   parameter. *)
Definition j_name (p : jbp) : m_comp jmachine jnm :=
  fun _ s =>
    GReturned (Jnm (length (jnames s)))
      (jvars s, jnames s ++ [vidx (bp_var p)]).

Definition j_kind (p : jbp) : m_comp jmachine jks :=
  fun _ s => GReturned (bp_ks p) s.

Definition j_useful (ks : jks) : m_comp jmachine bool :=
  fun _ s =>
    GReturned
      match ks with
      | KUseful => true
      | KPlain => false
      end
      s.

Definition j_raw (ks : jks) : m_comp jmachine jkd :=
  fun _ s => GReturned JKd s.

(* THE WIDTH READS THE STATE: the 64-bit one where the table of the
   names has a name, the other one where it is empty. *)
Definition j_width (te : jte) : m_comp jmachine jmw :=
  fun _ s =>
    GReturned
      match jnames s with
      | [] => JMw32
      | _ :: _ => JMw64
      end
      s.

Definition j_unknown (am : option jam) (w : jmw) (ks : jks)
    : m_comp jmachine jty :=
  fun _ s => GReturned TUnknown s.

(* The meet answers [Bottom] where one of the two types is the type
   with no value; else its second type and the environment given. *)
Definition j_meet_answer (te : jte) (ty1 ty2 : jty) : PB.t (jty * jte) :=
  match ty1, ty2 with
  | TBottom, _ => PB.Bottom
  | _, TBottom => PB.Bottom
  | _, _ => PB.Ok (ty2, te)
  end.

Definition j_meet (te : jte) (ty1 ty2 : jty)
    : m_comp jmachine (PB.t (jty * jte)) :=
  fun _ s => GReturned (j_meet_answer te ty1 ty2) s.

(* Where the meet answers a type and an environment, they are its
   second type and the environment given. *)
Lemma j_meet_ok_is (te te' : jte) (ty1 ty2 ty : jty) :
  j_meet_answer te ty1 ty2 = PB.Ok (ty, te') -> ty = ty2 /\ te' = te.
Proof.
  destruct ty1, ty2; cbn; intro E; try discriminate E;
    injection E as <- <-; split; reflexivity.
Qed.

(* Where it answers [Bottom], one of the two types is the type with
   no value. *)
Lemma j_meet_bottom_is (te : jte) (ty1 ty2 : jty) :
  j_meet_answer te ty1 ty2 = PB.Bottom -> ty1 = TBottom \/ ty2 = TBottom.
Proof.
  destruct ty1, ty2; cbn; intro E; try discriminate E;
    first [left; reflexivity | right; reflexivity].
Qed.

Definition j_bottom (k : jkd) : m_comp jmachine jty :=
  fun _ s => GReturned TBottom s.

(* The adding of an equation answers a new environment, which has the
   equation. *)
Definition j_add (te : jte) (nm : jnm) (ty : jty) : m_comp jmachine jte :=
  fun _ s => GReturned (Jte ((nm, ty) :: te_eqs te)) s.

(* A CALL THAT IS NOT OF THE NESTS: the type that is the alias of a
   name. *)
Definition j_alias (nm : jnm) : m_comp jmachine jty :=
  fun _ s => GReturned (TAlias nm) s.

Abbreviation jcall := (ccall jo jEl jo1 jEl1 jmachine).
Abbreviation jmk := (@mk_ccall jo jEl jo1 jEl1 jmachine).

(* THE LIST: the list of the parameters, the nine calls of the nests,
   the alias of a name, the maker of a variable and the two
   constructors. *)
Definition jcalls (c : jcall) : Prop :=
  c = jmk c_bps (c_list c_bp) j_to_list
  \/ c = jmk c_bp c_nm j_name
  \/ c = jmk c_bp c_ks j_kind
  \/ c = jmk c_ks c_bool j_useful
  \/ c = jmk c_ks c_kd j_raw
  \/ c = jmk c_te c_mw j_width
  \/ c = jmk (c_pair (c_pair (c_option c_am) c_mw) c_ks) c_ty
           (fun p => j_unknown (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_pair (c_pair c_te c_ty) c_ty) c_answer
           (fun p => j_meet (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_kd c_ty j_bottom
  \/ c = jmk (c_pair (c_pair c_te c_nm) c_ty) c_te
           (fun p => j_add (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_nm c_ty j_alias
  \/ c = jmk c_unit c_var j_new_var
  \/ c = jmk (c_pair c_var c_ks) c_bp (fun p => j_mk_param (fst p) (snd p))
  \/ c = jmk (c_list c_bp) c_bps j_mk_params.

(* THE FIRST STATE: no variable and no name. THE STATE OF THE START OF
   THE UNIT: the state after the first variable is made. *)
Definition jfirst : jstate := (0, []).
Definition jsv : jstate := (1, []).

(* THE INPUTS OF THE START: the empty environment; the one parameter,
   OF THE VARIABLE THAT THE MAKER MAKES FROM THE FIRST STATE, with a
   subkind that says something; the type of the argument. *)
Definition jte0 : jte := Jte [].
Definition jv0 : jvar := Jvar 0.
Definition jp0 : jbp := Jbp jv0 KUseful.
Definition jparams0 : jbps := Jbps [jp0].

(* THE STATES: the set reached by the list from the first state, at
   which are seeded the empty environment, the type of the argument
   and the kind with a subkind that says something. NO VARIABLE AND
   NO PARAMETER IS SEEDED: a variable is held only where it was made,
   and a parameter only where it was made from a variable held. *)
Definition jstart (s : jstate) : Prop := s = jfirst.

Definition jseed (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_te => fun v => s = jfirst /\ v = jte0
    | o_ty => fun v => s = jfirst /\ v = TArg
    | o_ks => fun v => s = jfirst /\ v = KUseful
    | _ => fun _ => False
    end
  | oc1 _ _ _ _ => fun _ => False
  end.

Definition jstates : cstates jo jEl jo1 jEl1 jmachine :=
  creached_states jcalls jstart jseed.

(* ======================================================================== *)
(* 3. The readings and the views                                            *)
(* ======================================================================== *)

Definition mkvar (x : nat) : variable := Pos.of_succ_nat x.

(* The model's side: the variable that is the reading of the first
   variable of the toy, the kind of the naked immediates, the environment
   in which the variable is defined, and the argument, a constant. *)
Definition x0 : variable := 1%positive.
Definition kni : flambda_kind := Naked_number Kind_naked_immediate.

Definition tenv0 : Typing_env.t :=
  Typing_env.add_variable_definition Typing_env.create x0 kni MM.normal.

Definition arg0 : simple := Const (Naked_immediate 7).

(* The reading of the type of the argument: the alias of the constant.
   The reading of the alias of a name whose entry is the variable 0:
   the alias of the model's variable. *)
Definition ty_arg : flambda_type := this_naked_immediate 7.
Definition ty_new : flambda_type := alias_type_of kni (Var x0).

(* THE READING OF A TYPE READS THE STATE: the alias of a name reads
   through the table, and only where the entry of the name is the
   variable 0 (the model's side has one variable). *)
Definition read_ty (s : jstate) (ty : jty) : option flambda_type :=
  match ty with
  | TArg => Some ty_arg
  | TUnknown => Some (unknown kni)
  | TBottom => Some (bottom kni)
  | TAlias nm =>
    match nth_error (jnames s) (idx nm) with
    | Some 0 => Some ty_new
    | _ => None
    end
  end.

(* An environment of the toy is read where each name of its equations
   has its entry in the table of the state. *)
Definition env_ok (s : jstate) (te : jte) : Prop :=
  all (fun e : jnm * jty => idx (fst e) < length (jnames s)) (te_eqs te).

(* THE READINGS READ THE STATE: an environment of the toy has, where the
   table has its names, the one environment of the model as its reading;
   the reading of a type is a type of the model, and that of the alias
   of a name is found through the table. *)
Definition jreadings (s : jstate) : greadings unit jte jty unit unit :=
  {| r_simple := fun _ => None;
     r_type := read_ty s;
     r_env := fun te tenv => env_ok s te /\ tenv = tenv0;
     r_type_of_variable := fun _ _ => None;
     r_accumulator := fun _ _ => False |}.

(* THE VIEW OF THE VARIABLES READS THE STATE: a variable has its entry
   where it is below the count of the variables made, and its entry
   is its number. The view of the names: the entry of the table of
   the names. *)
Definition jtv : gtable_view jmachine jvar nat :=
  Build_gtable_view jmachine jvar nat
    (fun s v => if vidx v <? jvars s then Some (vidx v) else None).

Definition jvr (d : nat) (x : variable) : Prop := x = mkvar d.

Definition jtn : gtable_view jmachine jnm nat :=
  Build_gtable_view jmachine jnm nat
    (fun s nm => nth_error (jnames s) (idx nm)).

Definition jnr (d : nat) (n : name) : Prop := n = Name_var (mkvar d).

(* THE READINGS OF THE PARAMETERS, OF NO STATE: the list of the
   parameters; the variable of a parameter (AN IDENTIFIER OF THE
   TOY); its kind with a subkind. *)
Definition jparams : gparam_readings jbps jbp jvar jks :=
  {| r_params := bps_list; r_param_id := bp_var; r_param_ks := bp_ks |}.

Definition jsubkind_of (ks : jks) : option (flambda_kind * param_subkind) :=
  Some (kni, (false, Subkind_anything)).

Definition jkind_of (k : jkd) : flambda_kind := kni.

(* ======================================================================== *)
(* 4. The invariant of the set reached                                      *)
(* ======================================================================== *)

(* The name of an alias has its entry in the table of the state. *)
Definition ty_ok (s : jstate) (ty : jty) : Prop :=
  match ty with
  | TAlias nm => idx nm < length (jnames s)
  | _ => True
  end.

(* The variable of a parameter was made. *)
Definition bp_ok (s : jstate) (p : jbp) : Prop :=
  vidx (bp_var p) < jvars s.

Definition inv_I (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_nm => fun v => idx v < length (jnames s)
    | o_te => fun te => env_ok s te
    | o_ty => fun ty => ty_ok s ty
    | o_var => fun v => vidx v < jvars s
    | o_bp => fun p => bp_ok s p
    | o_bps => fun b => all (bp_ok s) (bps_list b)
    | _ => fun _ => True
    end
  | oc1 _ _ _ _ => fun _ => True
  end.

Definition inv_J (s : jstate) : Prop := True.

Definition inv_K (s s' : jstate) : Prop :=
  jvars s <= jvars s' /\ exists r, jnames s' = jnames s ++ r.

Lemma inv_K_refl (s : jstate) : inv_K s s.
Proof. split; [lia | exists []; rewrite app_nil_r; reflexivity]. Qed.

Lemma env_ok_later (s s' : jstate) (te : jte) :
  inv_K s s' -> env_ok s te -> env_ok s' te.
Proof.
  intros [_ [r E]]. unfold env_ok. rewrite E.
  induction (te_eqs te) as [ | e l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [rewrite length_app; lia | exact (IH H2)].
Qed.

Lemma bps_ok_later (s s' : jstate) (l : list jbp) :
  inv_K s s' -> all (bp_ok s) l -> all (bp_ok s') l.
Proof.
  intros [Hv _]. unfold bp_ok.
  induction l as [ | p l IH]; cbn; [auto | ].
  intros [H1 H2]. split; [lia | exact (IH H2)].
Qed.

(* THE INVARIANT: every variable reached was made, and so was the
   variable of every parameter reached; every name reached is an
   index of the table of the names, every environment reached has
   only such names, the name of every alias reached is such a name;
   and a later state has the variables of an earlier one and a table
   of the names that extends the earlier one. *)
Lemma joint_invariant :
  (forall (q : jocode) (s : jstate) (v : jElq q),
     creached jcalls jstart jseed q s v -> inv_I q s v)
  /\ (forall s : jstate, cstate jcalls jstart jseed s -> inv_J s)
  /\ (forall s s' : jstate,
        cafter jcalls jstart jseed s s' -> inv_K s s').
Proof.
  apply (creached_invariant _ _ _ _ _ jcalls jstart jseed inv_I inv_J inv_K).
  - exact inv_K_refl.
  - intros s1 s2 s3 [H1 [r1 E1]] [H2 [r2 E2]]. split; [lia | ].
    exists (r1 ++ r2). rewrite E2, E1, app_assoc. reflexivity.
  - intros [o | e a] s s' v Hv HK; [ | exact I].
    pose proof HK as [Hvars [r E]].
    destruct o; cbn in *; try exact I.
    + exact (env_ok_later s s' v HK Hv).
    + destruct v as [ | | | nm]; cbn in *; try exact I.
      rewrite E, length_app. lia.
    + exact (bps_ok_later s s' _ HK Hv).
    + unfold bp_ok in *. lia.
    + rewrite E, length_app. lia.
    + lia.
  - intros s _. exact I.
  - intros [o | e a] s v Hv; [ | destruct Hv].
    destruct o; cbn in *; try exact I; try (destruct Hv; fail).
    + destruct Hv as [_ ->]. exact I.
    + destruct Hv as [_ ->]. exact I.
  - intros c x n s Hc _ Hx.
    pose proof (inv_K_refl s) as Hsame.
    destruct Hc
      as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [->
         | [-> | ->]]]]]]]]]]]]];
      cbn in *.
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [ | ]].
      * split; [cbn; lia | exists [vidx (bp_var x)]; reflexivity].
      * cbn. rewrite length_app. cbn. lia.
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | exact I]].
    + split; [exact I | split; [exact Hsame | ]].
      destruct Hx as [[Hte Hnm] _]. split; [exact Hnm | exact Hte].
    + split; [exact I | split; [exact Hsame | exact Hx]].
    + split; [exact I | split; [ | cbn; lia]].
      split; [cbn; lia | exists []; rewrite app_nil_r; reflexivity].
    + split; [exact I | split; [exact Hsame | exact (proj1 Hx)]].
    + split; [exact I | split; [exact Hsame | exact Hx]].
Qed.

(* ======================================================================== *)
(* 5. What the invariant gives, in the forms of the class                   *)
(* ======================================================================== *)

Ltac in_jcalls := repeat (first [left; reflexivity | right]); reflexivity.

Lemma j_ok_first : gok jstates jfirst.
Proof.
  exact (@cstate_start _ _ _ _ _ jcalls jstart jseed jfirst eq_refl).
Qed.

Lemma j_stays_later (s s' : jstate) : gstays jstates s s' -> inv_K s s'.
Proof. intro H. exact (proj2 (proj2 joint_invariant) s s' H). Qed.

Lemma j_same_or_ok (s s' : jstate) :
  gstays jstates s s' -> s' = s \/ gok jstates s.
Proof.
  intro H. exact (cafter_same_or_reached _ _ _ _ _ jcalls jstart jseed s s' H).
Qed.

Lemma j_stays_refl (s : jstate) : gstays jstates s s.
Proof. exact (cafter_refl _ _ _ _ _ jcalls jstart jseed s). Qed.

Lemma j_stays_trans (s1 s2 s3 : jstate) :
  gstays jstates s1 s2 -> gstays jstates s2 s3 -> gstays jstates s1 s3.
Proof. exact (cafter_trans _ _ _ _ _ jcalls jstart jseed s1 s2 s3). Qed.

Lemma j_held_nm (s : jstate) (v : jnm) :
  gok jstates s -> gheld jstates s v -> idx v < length (jnames s).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_nm) s v (H Hs)).
Qed.

Lemma j_held_te (s : jstate) (te : jte) :
  gok jstates s -> gheld jstates s te -> env_ok s te.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_te) s te (H Hs)).
Qed.

Lemma j_held_ty (s : jstate) (ty : jty) :
  gok jstates s -> gheld jstates s ty -> ty_ok s ty.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_ty) s ty (H Hs)).
Qed.

Lemma j_held_var (s : jstate) (v : jvar) :
  gok jstates s -> gheld jstates s v -> vidx v < jvars s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_var) s v (H Hs)).
Qed.

Lemma j_held_bp (s : jstate) (p : jbp) :
  gok jstates s -> gheld jstates s p -> bp_ok s p.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_bp) s p (H Hs)).
Qed.

Lemma j_held_bps (s : jstate) (b : jbps) :
  gok jstates s -> gheld jstates s b -> all (bp_ok s) (bps_list b).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_bps) s b (H Hs)).
Qed.

(* A call of the list that returns from a state with [ok] that holds
   its input: the state after has [ok] and holds the answer, holds
   what the state before held, and comes after. *)
Lemma j_returns_held (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  m_run jmachine _ (ccall_run c x) n s = GReturned r s' ->
  gok jstates s' /\ cheld jstates (ccall_out c) s' r
  /\ cgrows jstates s s' /\ gstays jstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed c x Hc n s
       Hok Hx) as H.
  unfold gwp in H. rewrite E in H. exact H.
Qed.

(* ======================================================================== *)
(* 6. The model's side of the toy                                           *)
(* ======================================================================== *)

Lemma mkvar_0 : mkvar 0 = x0.
Proof. reflexivity. Qed.

Lemma tenv0_fits : typing_env_fits tenv0.
Proof.
  split;
    [exact
       (add_variable_definition_invariant Typing_env.create x0 kni MM.normal
          create_invariant eq_refl) | ].
  split;
    [exact
       (add_variable_definition_types_well_formed Typing_env.create x0 kni
          MM.normal create_types_well_formed) | ].
  split;
    [exact
       (add_variable_definition_kinded Typing_env.create x0 kni MM.normal
          eq_refl eq_refl create_kinded) | ].
  split;
    [exact
       (add_variable_definition_equations_kinded Typing_env.create x0 kni
          MM.normal eq_refl create_equations_kinded) | ].
  intros _ n ty mode Hlookup. cbv in Hlookup.
  destruct n as [y | sy]; [ | discriminate Hlookup].
  destruct y; try discriminate Hlookup.
  injection Hlookup as <- _. reflexivity.
Qed.

Lemma tenv0_kept : typing_env_kept tenv0 tenv0.
Proof. exact (kept_refl tenv0 tenv0_fits). Qed.

Lemma tenv0_has_x0 : Typing_env.mem None tenv0 (Name_var x0) = true.
Proof. reflexivity. Qed.

(* The reading of a type of the toy, at a state, fits the model's
   environment and is of the kind of the naked immediates. The alias
   of the model's variable fits because the environment has the
   variable, at that kind. *)
Lemma read_ty_sound (s : jstate) (ty : jty) (t : flambda_type) :
  read_ty s ty = Some t ->
  type_fits tenv0 t /\ FlambdaTypeGrammar.kind t = kni.
Proof.
  destruct ty as [ | | | nm]; cbn [read_ty].
  - intro E. injection E as <-. split; [ | reflexivity].
    split; [reflexivity | ]. split; [intros x Hx; destruct Hx | ].
    split; [ | intros sm km Hin; destruct Hin].
    intros sm km Hin. destruct Hin as [E | []]. injection E as <- <-.
    reflexivity.
  - intro E. injection E as <-. split; [ | reflexivity].
    apply names_nothing_fits; [ | reflexivity].
    repeat split; intros sm km Hin; destruct Hin.
  - intro E. injection E as <-. split; [ | reflexivity].
    exact (bottom_fits tenv0 kni).
  - destruct (nth_error (jnames s) (idx nm)) as [[ | d] | ]; intro E;
      try discriminate E.
    injection E as <-. split; [ | reflexivity].
    split; [reflexivity | ].
    split; [intros x [<- | []]; reflexivity | ].
    split; [ | intros sm km Hin; destruct Hin].
    intros sm km Hin. destruct Hin as [E | []]. injection E as <- <-.
    eexists. reflexivity.
Qed.

(* What the two aliases carry: the constant, and the model's
   variable. *)
Lemma arg_alias : get_alias_opt ty_arg = Some arg0.
Proof. reflexivity. Qed.

Lemma new_alias : get_alias_opt ty_new = Some (Var x0).
Proof. reflexivity. Qed.

Lemma extended_refl (tenv : Typing_env.t) (valuation : env) :
  extended_from tenv valuation valuation.
Proof. intros x _. reflexivity. Qed.

Lemma no_new_refl (tenv : Typing_env.t) : no_new_name tenv tenv.
Proof. intros n H. exact H. Qed.

(* ======================================================================== *)
(* 7. The laws at the toy                                                   *)
(* ======================================================================== *)

(* THE READINGS FOLLOW THE STATES: THE LAW THAT THE TWO STATEMENTS
   TAKE, in the kit's form over a machine ([gtype_env_follow],
   SimplifyStateLawsMachineSpec.v), at the toy's codes (the toy has
   no accumulator, no simple and no bound variable: their code is
   that of the type of one value). The reading of a type held and
   the readings of an environment held are the same at a later
   state: at a reached state the name of an alias held, and every
   name of an environment held, has its entry, and a later table
   keeps the entries. EACH CAN FAIL OF A VALUE THAT IS NOT HELD (not:
   it fails of every such value): the alias of a name that the table
   does not have yet has no reading before the name is made and has a
   type as its reading after ([joint_reading_of_the_new]). *)
Lemma j_type_follows (s s' : jstate) (ty : jty) :
  gstays jstates s s' -> gheld jstates s ty ->
  r_type (jreadings s') ty = r_type (jreadings s) ty.
Proof.
  intros Hst Hty.
  destruct (j_same_or_ok s s' Hst) as [-> | Hok]; [reflexivity | ].
  pose proof (j_held_ty s ty Hok Hty) as Hi.
  destruct (j_stays_later s s' Hst) as [_ [r E]].
  change (read_ty s' ty = read_ty s ty).
  destruct ty as [ | | | nm]; try reflexivity.
  cbn in Hi. cbn [read_ty].
  rewrite E, (nth_error_app1 (jnames s) r Hi). reflexivity.
Qed.

Lemma j_env_follows (s s' : jstate) (te : jte) (tenv : Typing_env.t) :
  gstays jstates s s' -> gheld jstates s te ->
  (r_env (jreadings s') te tenv <-> r_env (jreadings s) te tenv).
Proof.
  intros Hst Hte.
  destruct (j_same_or_ok s s' Hst) as [-> | Hok]; [apply iff_refl | ].
  pose proof (j_held_te s te Hok Hte) as He.
  pose proof (j_stays_later s s' Hst) as HK.
  cbn. split; intros [_ ->]; (split; [ | reflexivity]).
  - exact He.
  - exact (env_ok_later s s' te HK He).
Qed.

Definition joint_type_env_follow_statement : Prop :=
  gtype_env_follow jo jEl jo1 jEl1 jmachine c_unit c_te c_ty c_unit c_unit
    jstates jreadings.

Theorem joint_type_env_follow : joint_type_env_follow_statement.
Proof.
  constructor.
  - exact j_type_follows.
  - exact j_env_follows.
Qed.

(* THE TWO VIEWS FOLLOW THE STATES. *)
Definition joint_views_follow_statement : Prop :=
  gview_follows jstates jtv /\ gview_follows jstates jtn.

Theorem joint_views_follow : joint_views_follow_statement.
Proof.
  split.
  - intros s s' Hst i d H. destruct (j_stays_later s s' Hst) as [Hv _].
    revert H.
    change
      ((if vidx i <? jvars s then Some (vidx i) else None) = Some d ->
       (if vidx i <? jvars s' then Some (vidx i) else None) = Some d).
    destruct (Nat.ltb_spec (vidx i) (jvars s)) as [L | L];
      [ | intro H; discriminate H].
    intro H.
    destruct (Nat.ltb_spec (vidx i) (jvars s')) as [L' | L'];
      [exact H | lia].
  - intros s s' Hst i d H. destruct (j_stays_later s s' Hst) as [_ [r E]].
    unfold jnames in E. cbn in H |- *. unfold jnames in H |- *. rewrite E.
    rewrite nth_error_app1; [exact H | ].
    apply nth_error_Some. rewrite H. discriminate.
Qed.

(* THE LAWS OF [cstays] OF THE SET, and every call of the list keeps
   the states. *)
Definition joint_stays_laws_statement : Prop := cstays_laws jstates.

Theorem joint_stays_laws : joint_stays_laws_statement.
Proof. exact (creached_stays_laws _ _ _ _ jmachine jcalls jstart jseed). Qed.

Definition joint_calls_keep_statement : Prop :=
  forall (c : jcall) (x : El jEl jEl1 (ccall_in c)),
    jcalls c ->
    ccall_keeps jstates (ccall_in c) (ccall_out c) x (ccall_run c x).

Theorem joint_calls_keep : joint_calls_keep_statement.
Proof. exact (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed). Qed.

(* ======================================================================== *)
(* 8. The four groups of claims at the toy                                  *)
(* ======================================================================== *)

Definition joint_parameter_claims_statement : Prop :=
  gparameter_claims jo jEl jo1 jEl1 jmachine jstates c_bps c_bp c_ks c_kd
    jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name
    j_kind j_raw j_bottom.

Theorem joint_parameter_claims : joint_parameter_claims_statement.
Proof.
  constructor.
  - intros params' n s _ _. unfold gwp. cbn. reflexivity.
  - intros p n s _ _. unfold gwp. cbn. intros x [d [Hd Hx]].
    change
      ((if vidx (bp_var p) <? jvars s then Some (vidx (bp_var p)) else None)
       = Some d)
      in Hd.
    destruct (vidx (bp_var p) <? jvars s); [ | discriminate Hd].
    injection Hd as <-. unfold jvr in Hx. subst x.
    exists (vidx (bp_var p)). split; [ | reflexivity]. cbn.
    rewrite nth_error_app2; [ | lia]. rewrite Nat.sub_diag. reflexivity.
  - intros p n s _ _. unfold gwp. cbn. reflexivity.
  - intros ks k sk Hk n s _ _. unfold gwp. cbn.
    injection Hk as <- _. reflexivity.
  - intros k' n s _ _. unfold gwp. cbn. reflexivity.
Qed.

Definition joint_subkind_claims_statement : Prop :=
  gsubkind_claims jo jEl jo1 jEl1 jmachine jstates c_am c_mw c_ks jreadings
    jsubkind_of JMw64 j_unknown.

Theorem joint_subkind_claims : joint_subkind_claims_statement.
Proof.
  constructor. intros am ks k sk Hk n s _ _. unfold gwp. cbn.
  injection Hk as <- <-. exists (unknown kni).
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [repeat split; intros sm km Hin; destruct Hin | ].
  split; [reflexivity | ].
  intros statics valuation v Hkv _.
  exact (proj2 (unknown_satisfied statics valuation v kni) Hkv).
Qed.

Definition joint_meet_claims_statement : Prop :=
  gmeet_claims jo jEl jo1 jEl1 jmachine jstates c_te c_ty jreadings j_meet.

Theorem joint_meet_claims : joint_meet_claims_statement.
Proof.
  constructor.
  - intros te ty1 ty2 tenv t1 t2 n s _ _. unfold gwp. cbn.
    intros (Hte & Ht1 & Ht2 & Hwf) ty te' E.
    destruct (j_meet_ok_is te te' ty1 ty2 ty E) as [-> ->].
    exists tenv, t2. split; [exact Hte | ]. split; [exact Ht2 | ].
    intros statics valuation v (Hvalid & Hsat & Htags & Htags1 & Htags2)
      Hv1 Hv2.
    exists valuation.
    split; [exact (extended_refl tenv valuation) | ].
    split; [exact Hsat | split; [exact Hv2 | ]].
    split; [exact Htags | exact Htags2].
  - intros te ty1 ty2 tenv t1 t2 n s _ _. unfold gwp. cbn.
    intros (_ & Ht1 & Ht2 & _) E statics valuation v _ [Hv1 Hv2].
    destruct (j_meet_bottom_is te ty1 ty2 E) as [-> | ->].
    + injection Ht1 as <-.
      exact (bottom_satisfied statics valuation v kni Hv1).
    + injection Ht2 as <-.
      exact (bottom_satisfied statics valuation v kni Hv2).
Qed.

Definition joint_equation_claims_statement : Prop :=
  gequation_claims jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty jreadings
    jtn jnr j_add.

Theorem joint_equation_claims : joint_equation_claims_statement.
Proof.
  constructor. intros te nm ty tenv n t fuel s _ _. unfold gwp. cbn.
  intros (Hte & Hnm & Hty & Hfits & Htfits). exists tenv.
  split.
  - destruct Hte as [He ->]. split; [ | reflexivity].
    split; [ | exact He].
    destruct Hnm as [d [Hd _]]. cbn in Hd |- *.
    apply nth_error_Some. rewrite Hd. discriminate.
  - split; [ | intro sm; reflexivity].
    intros statics valuation w Hvalid Hsat Htags Httags Hw Hsatw.
    exists valuation.
    split; [exact (extended_refl tenv valuation) | ].
    split; [exact Hsat | exact Htags].
Qed.

(* ======================================================================== *)
(* 9. The two nests at the toy                                              *)
(* ======================================================================== *)

(* The two nests of the unit, at the toy's machine, states, codes,
   readings and calls. *)
Definition jloop_asks (te : jte) (params : list jbp) (tys : list jty)
    (s0 : jstate) : Prop :=
  gloop_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bp c_nm c_ks
    c_kd c_mw c_am unit unit unit jreadings j_name j_kind j_useful j_raw
    j_width JMw64 j_unknown j_meet j_bottom j_add te params tys s0.

Definition jloop_adds (te : jte) (params : list jbp) (tys : list jty)
    (s0 : jstate) : Prop :=
  gloop_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bp
    c_nm c_ks c_kd c_mw c_am unit unit unit jreadings j_name j_kind j_useful
    j_raw j_width j_unknown j_meet j_bottom j_add te params tys s0.

(* A state that follows the state after a name was made has a name. *)
Lemma j_nonempty_after (nv : nat) (names : list nat) (s' : jstate)
    (v : nat) :
  gstays jstates (nv, names ++ [v]) s' -> snd s' <> [].
Proof.
  intros H E. destruct (j_stays_later _ _ H) as [_ [r Hr]].
  unfold jnames in Hr. cbn [snd] in Hr. rewrite E in Hr.
  destruct names; discriminate Hr.
Qed.

(* What the toy's meet and equation keep, and that they add no name:
   every environment of the toy can have only the one environment of the
   model as its reading, and the reading of every type of the toy that
   has one is a type that fits it, of one kind. *)
Lemma j_meet_keeps (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  gmeet_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty unit unit
    unit jreadings j_meet te ty1 ty2 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros ty te' tenv tenv' t1 t E [_ ->] [_ ->] H1 H2.
  destruct (read_ty_sound s ty1 t1 H1) as [_ K1].
  destruct (read_ty_sound s ty t H2) as [F2 K2].
  split; [exact tenv0_kept | ]. split; [exact F2 | ].
  rewrite K1. exact K2.
Qed.

Lemma j_equation_keeps (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
    jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn. intros tenv tenv' [_ ->] [_ ->].
  exact tenv0_kept.
Qed.

(* THE TWO PREMISES OF THE SIMPLES HOLD OF THE TOY'S MEET AND OF ITS
   EQUATION, of each reading: an environment of the toy and the one
   that the call answers read as the same environment of the model. *)
Lemma j_meet_terms (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  gmeet_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty jreadings
    j_meet te ty1 ty2 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros tenv t1 t2 [[_ ->] _] ty te' tenv' t E [_ ->] _.
  intro x. reflexivity.
Qed.

Lemma j_equation_terms (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
    jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros tenv tenv' t [_ ->] _ _ _ [_ ->] x. reflexivity.
Qed.

Lemma j_meet_adds (te : jte) (ty1 ty2 : jty) (s0 : jstate) :
  gmeet_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty unit
    unit unit jreadings j_meet te ty1 ty2 s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn.
  intros ty te' tenv tenv' E [_ ->] [_ ->]. exact (no_new_refl tenv0).
Qed.

Lemma j_equation_adds (te : jte) (nm : jnm) (ty : jty) (s0 : jstate) :
  gequation_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty
    c_nm unit unit unit jreadings j_add te nm ty s0.
Proof.
  intros n s _ _ _. unfold gwp. cbn. intros tenv tenv' [_ ->] [_ ->].
  exact (no_new_refl tenv0).
Qed.

(* THE FIRST NEST HOLDS AT THE TOY, of every environment, parameters and
   types, anchored at any state: level by level. THE LEVEL OF THE WIDTH
   NEEDS ITS ANCHOR: the state at which the width is asked follows the
   state after the name of the parameter was made, so its table has a
   name ([j_nonempty_after]). *)
Lemma jloop_asks_holds (params : list jbp) :
  forall (tys : list jty) (te : jte) (s0 : jstate),
    jloop_asks te params tys s0.
Proof.
  unfold jloop_asks.
  induction params as [ | param params IH]; intros tys te s0;
    [destruct tys; exact I | ].
  destruct tys as [ | ty tys]; [exact I | ].
  cbn [gloop_asks_calls].
  assert
    (Hstep :
      forall (te1 : jte) (nm : jnm) (ty1 : jty) (sa : jstate),
        gequation_keeps_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm c_ty
          jreadings j_add te1 nm ty1 sa
        /\ gequation_terms_calls jo jEl jo1 jEl1 jmachine jstates c_te c_nm
             c_ty jreadings j_add te1 nm ty1 sa
        /\ glater_ok jstates sa (te1, nm, ty1) (j_add te1 nm ty1)
             (fun _ te' sb =>
                gloop_asks_calls jo jEl jo1 jEl1 jmachine jstates c_te c_ty
                  c_bp c_nm c_ks c_kd c_mw c_am unit unit unit jreadings
                  j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet
                  j_bottom j_add te' params tys sb)).
  { intros te1 nm ty1 sa. split; [exact (j_equation_keeps te1 nm ty1 sa) | ].
    split; [exact (j_equation_terms te1 nm ty1 sa) | ].
    intros n s _ _ _. unfold gwp. cbn. exact (IH tys _ s). }
  intros n [nv names] _ _ _. unfold gwp. cbn.
  intros n1 s1 _ Hst1 _. unfold gwp. cbn.
  intros n2 s2 _ Hst2 _. unfold gwp. cbn.
  destruct (bp_ks param).
  - exact (Hstep te _ ty s2).
  - intros n3 s3 _ Hst3 _. unfold gwp. cbn.
    intros n4 s4 _ Hst4 _.
    assert (Hne : snd s4 <> []).
    { apply (j_nonempty_after nv names s4 (vidx (bp_var param))).
      exact
        (j_stays_trans _ _ _
           (j_stays_trans _ _ _ (j_stays_trans _ _ _ Hst1 Hst2) Hst3) Hst4). }
    destruct s4 as [nv4 [ | a names4]]; [exfalso; exact (Hne eq_refl) | ].
    unfold gwp. cbn. split; [reflexivity | ].
    intros n5 s5 _ _ _. unfold gwp. cbn.
    split; [exact (j_meet_keeps te TUnknown ty s5) | ].
    split; [exact (j_meet_terms te TUnknown ty s5) | ].
    intros n6 s6 _ _ _. unfold gwp. cbn.
    destruct ty as [ | | | nm]; cbn.
    + exact (Hstep te _ TArg s6).
    + exact (Hstep te _ TUnknown s6).
    + intros n7 s7 _ _ _. unfold gwp. cbn.
      exact (Hstep te _ TBottom s7).
    + exact (Hstep te _ (TAlias nm) s6).
Qed.

(* THE SECOND NEST HOLDS AT THE TOY, the same way. *)
Lemma jloop_adds_holds (params : list jbp) :
  forall (tys : list jty) (te : jte) (s0 : jstate),
    jloop_adds te params tys s0.
Proof.
  unfold jloop_adds.
  induction params as [ | param params IH]; intros tys te s0;
    [destruct tys; exact I | ].
  destruct tys as [ | ty tys]; [exact I | ].
  cbn [gloop_adds_no_name_calls].
  assert
    (Hstep :
      forall (te1 : jte) (nm : jnm) (ty1 : jty) (sa : jstate),
        gequation_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates c_te
          c_ty c_nm unit unit unit jreadings j_add te1 nm ty1 sa
        /\ glater_ok jstates sa (te1, nm, ty1) (j_add te1 nm ty1)
             (fun _ te' sb =>
                gloop_adds_no_name_calls jo jEl jo1 jEl1 jmachine jstates
                  c_te c_ty c_bp c_nm c_ks c_kd c_mw c_am unit unit unit
                  jreadings j_name j_kind j_useful j_raw j_width j_unknown
                  j_meet j_bottom j_add te' params tys sb)).
  { intros te1 nm ty1 sa. split; [exact (j_equation_adds te1 nm ty1 sa) | ].
    intros n s _ _ _. unfold gwp. cbn. exact (IH tys _ s). }
  intros n s _ _ _. unfold gwp. cbn.
  intros n1 s1 _ _ _. unfold gwp. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn.
  destruct (bp_ks param).
  - exact (Hstep te _ ty s2).
  - intros n3 s3 _ _ _. unfold gwp. cbn.
    intros n4 s4 _ _ _. unfold gwp. cbn.
    intros n5 s5 _ _ _. unfold gwp. cbn.
    split; [exact (j_meet_adds te TUnknown ty s5) | ].
    intros n6 s6 _ _ _. unfold gwp. cbn.
    destruct ty as [ | | | nm]; cbn.
    + exact (Hstep te _ TArg s6).
    + exact (Hstep te _ TUnknown s6).
    + intros n7 s7 _ _ _. unfold gwp. cbn.
      exact (Hstep te _ TBottom s7).
    + exact (Hstep te _ (TAlias nm) s6).
Qed.

(* ======================================================================== *)
(* 10. The start, and the whole premise of each statement                   *)
(* ======================================================================== *)

(* The model's side of the start: the one parameter is the variable
   [x0], of the kind of the naked immediates with a subkind that says
   anything; its argument is the constant. *)
Definition jkinds0 : list (flambda_kind * param_subkind) :=
  [(kni, (false, Subkind_anything))].

(* (i) THE LAWS OF WHAT IS HELD, at the toy's states and types: by
   computation. *)
Definition joint_held_laws_statement : Prop :=
  forall s : jstate,
    gheld jstates s tt
    /\ (forall b : bool, gheld jstates s b)
    /\ (forall (te : jte) (nm : jnm),
          gheld jstates s (te, nm)
          <-> gheld jstates s te /\ gheld jstates s nm)
    /\ gheld jstates s (@nil jty)
    /\ (forall (ty : jty) (l : list jty),
          gheld jstates s (ty :: l)
          <-> gheld jstates s ty /\ gheld jstates s l)
    /\ gheld jstates s (@None jam)
    /\ (forall a : jam, gheld jstates s (Some a) <-> gheld jstates s a)
    /\ (forall (a b : jcode) (x : El jEl jEl1 a) (y : El jEl jEl1 b),
          cheld jstates (c_pair a b) s (x, y)
          <-> cheld jstates a s x /\ cheld jstates b s y).

Theorem joint_held_laws : joint_held_laws_statement.
Proof.
  intro s.
  pose proof (cheld_laws _ _ _ _ jmachine jstates s)
    as (_ & _ & _ & _ & _ & H & _).
  split; [exact I | split; [intro b; exact I | ]].
  split; [intros te nm; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intros ty l; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intro a; split; intro Hv; exact Hv | exact H].
Qed.

(* ======================================================================== *)
(* 10a. The variable is made, then the parameter and the parameters         *)
(* ======================================================================== *)

(* What is seeded is held at the first state. *)
Lemma j_held_te0 : gheld jstates jfirst jte0.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_te) jfirst jte0 (conj eq_refl eq_refl)).
Qed.

Lemma j_held_targ : gheld jstates jfirst TArg.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_ty) jfirst TArg (conj eq_refl eq_refl)).
Qed.

Lemma j_held_useful : gheld jstates jfirst KUseful.
Proof.
  intros _.
  exact
    (@creached_seed jo jEl jo1 jEl1 jmachine jcalls jstart jseed
       (oc0 _ _ o_ks) jfirst KUseful (conj eq_refl eq_refl)).
Qed.

(* The maker of a variable, from the first state, and the two
   constructors at the state after: each from a state of the set that
   holds its input. *)
Lemma j_path0 :
  gok jstates jsv /\ gstays jstates jfirst jsv
  /\ gheld jstates jsv jv0 /\ gheld jstates jsv KUseful
  /\ gheld jstates jsv jp0 /\ gheld jstates jsv jparams0
  /\ gheld jstates jsv jte0 /\ gheld jstates jsv TArg.
Proof.
  destruct (j_returns_held (jmk c_unit c_var j_new_var) tt 0 jfirst jsv jv0
              ltac:(in_jcalls) j_ok_first I eq_refl)
    as (Hok & Hv & Hg & Hst).
  pose proof (Hg c_ks KUseful j_held_useful) as Hks.
  pose proof (Hg c_te jte0 j_held_te0) as Hte.
  pose proof (Hg c_ty TArg j_held_targ) as Hty.
  destruct (j_returns_held
              (jmk (c_pair c_var c_ks) c_bp
                 (fun p => j_mk_param (fst p) (snd p)))
              (jv0, KUseful) 0 jsv jsv jp0 ltac:(in_jcalls) Hok
              (conj Hv Hks) eq_refl)
    as (_ & Hp & _ & _).
  destruct (j_returns_held (jmk (c_list c_bp) c_bps j_mk_params) [jp0] 0 jsv
              jsv jparams0 ltac:(in_jcalls) Hok (conj Hp I) eq_refl)
    as (_ & Hps & _ & _).
  split; [exact Hok | split; [exact Hst | split; [exact Hv | ]]].
  split; [exact Hks | split; [exact Hp | split; [exact Hps | ]]].
  split; [exact Hte | exact Hty].
Qed.

Lemma j_ok_sv : gok jstates jsv.
Proof. exact (proj1 j_path0). Qed.

Lemma j_held_te0_sv : gheld jstates jsv jte0.
Proof. destruct j_path0 as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.

Lemma j_held_start : gheld jstates jsv (jte0, jparams0, [TArg]).
Proof.
  destruct j_path0 as (_ & _ & _ & _ & _ & Hps & Hte & Hty).
  split; [split; [exact Hte | exact Hps] | ].
  split; [exact Hty | exact I].
Qed.

(* (a) AND (b), THE NATIVE FORM, FOR THE READINGS OF THE PARAMETERS. The
   three readings of the parameters ([r_params], [r_param_id],
   [r_param_ks]: [jparams]) ARE OF NO STATE, and the first two answer
   values of the toy. For them (a) and (b) say:
   - A CALL OF THE LIST, RUN FROM A STATE OF THE SET THAT HOLDS ITS
     INPUT, ANSWERS AN IDENTIFIER THAT DID NOT READ BEFORE AND READS
     AFTER: the maker of a variable, from the first state, answers
     the variable 0; the view of the variables does not read it at
     the first state and reads it, at the state after, as the model's
     variable [x0].
   - AT THE STATE BEFORE, the variable, the parameter that carries it
     and the parameters that have that parameter ARE NOT HELD (by the
     invariant).
   - AT THE STATE AFTER, the two constructors answer, at that same
     state, the parameter and the parameters, WHICH ARE HELD THERE;
     and [r_param_id] ANSWERS, OF THAT PARAMETER, THE NEW VARIABLE,
     and [r_params], of those parameters, the list that has that
     parameter.
   [r_param_ks] answers a kind with a subkind, which carries no
   variable and no name: it is not a carrier. *)
Definition joint_variable_made_statement : Prop :=
  gok jstates jfirst /\ gheld jstates jfirst tt
  /\ gnew_at jtv jfirst jv0
  /\ ~ gheld jstates jfirst jv0 /\ ~ gheld jstates jfirst jp0
  /\ ~ gheld jstates jfirst jparams0
  /\ m_run jmachine _ (j_new_var tt) 0 jfirst = GReturned jv0 jsv
  /\ gok jstates jsv /\ gstays jstates jfirst jsv /\ gheld jstates jsv jv0
  /\ greads_at jtv jvr jsv jv0 x0
  /\ gheld jstates jsv (jv0, KUseful)
  /\ m_run jmachine _ (j_mk_param jv0 KUseful) 0 jsv = GReturned jp0 jsv
  /\ gheld jstates jsv jp0
  /\ gheld jstates jsv [jp0]
  /\ m_run jmachine _ (j_mk_params [jp0]) 0 jsv = GReturned jparams0 jsv
  /\ gheld jstates jsv jparams0
  /\ r_param_id jparams jp0 = jv0
  /\ r_params jparams jparams0 = [jp0].

Theorem joint_variable_made : joint_variable_made_statement.
Proof.
  destruct j_path0 as (Hok & Hst & Hv & Hks & Hp & Hps & _ & _).
  split; [exact j_ok_first | split; [exact I | split; [reflexivity | ]]].
  split.
  { intro H. pose proof (j_held_var jfirst jv0 j_ok_first H) as L.
    cbn in L. lia. }
  split.
  { intro H. pose proof (j_held_bp jfirst jp0 j_ok_first H) as L.
    cbv in L. lia. }
  split.
  { intro H. pose proof (j_held_bps jfirst jparams0 j_ok_first H) as [L _].
    cbv in L. lia. }
  split; [reflexivity | split; [exact Hok | split; [exact Hst | ]]].
  split; [exact Hv | split; [exists 0; split; reflexivity | ]].
  split; [exact (conj Hv Hks) | split; [reflexivity | split; [exact Hp | ]]].
  split; [exact (conj Hp I) | split; [reflexivity | split; [exact Hps | ]]].
  split; reflexivity.
Qed.

(* ======================================================================== *)
(* 10b. The start, and the whole premise of each statement                  *)
(* ======================================================================== *)

(* THE START CONDITION OF THE SECOND STATEMENT (which has that of the
   first) AT THE TOY, AT THE STATE AFTER THE VARIABLE WAS MADE: the
   environment has a reading, the reading of the parameter is the
   model's variable (through the view of the variables, WHICH READS THE
   NEW VARIABLE THERE), the reading of the type is the alias of the
   argument, the inputs fit, and THE TWO NESTS HOLD. *)
Definition joint_start_statement : Prop :=
  gequations_names_start jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
    c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_unit jvar nat jreadings
    jparams jtv jvr jsubkind_of j_name j_kind j_useful j_raw j_width JMw64
    j_unknown j_meet j_bottom j_add jte0 jparams0 [TArg] tenv0 [x0] jkinds0
    [arg0] jsv.

Theorem joint_start : joint_start_statement.
Proof.
  split; [ | exact (jloop_adds_holds [jp0] [TArg] jte0 jsv)].
  split; [split; [exact I | reflexivity] | ].
  split.
  { split.
    - constructor; [ | constructor]. exists 0. split; reflexivity.
    - constructor; [reflexivity | constructor]. }
  split.
  { constructor; [ | constructor]. exists ty_arg.
    split; reflexivity. }
  split; [ | exact (jloop_asks_holds [jp0] [TArg] jte0 jsv)].
  split; [exact tenv0_fits | ].
  split; [constructor; [exact tenv0_has_x0 | constructor] | ].
  constructor; [ | constructor]. intros t Ht.
  exact (read_ty_sound jsv TArg t Ht).
Qed.

(* WHAT BOTH STATEMENTS TAKE OF THE LAWS AND OF THE CLAIMS, at the toy. *)
Lemma joint_groups :
  gequations_groups jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_nm c_ks c_kd c_mw c_am c_unit c_unit c_unit jvar nat nat jreadings
    jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name j_kind
    j_raw JMw64 j_unknown j_meet j_bottom j_add.
Proof.
  split; [exact joint_type_env_follow | ].
  split; [exact (proj1 joint_views_follow) | ].
  split; [exact (proj2 joint_views_follow) | ].
  split; [exact joint_meet_claims | ].
  split.
  { exact
      (gequation_claims_give_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
         joint_equation_claims). }
  split; [exact joint_subkind_claims | exact joint_parameter_claims].
Qed.

(* THE WHOLE PREMISE OF EACH STATEMENT ([gequations_premise],
   [gequations_names_premise], SimplifyJoinEquationsPremiseSpec.v: the
   one definition whose instance at the machine of the text is the
   premise of the statement), AT THE TOY: the same definitions, at the
   toy's machine, states, codes, readings, views and calls, for the
   inputs of the start, AT THE STATE AFTER THE VARIABLE WAS MADE, with
   the parameters that carry the new variable. THEY HOLD. THE
   STATEMENTS ARE PROVED OF THE TEXT'S MACHINE AND ARE NOT APPLIED
   HERE: the toy runs no text of Simplify. *)
Definition joint_whole_premise_statement : Prop :=
  gequations_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps c_bp
    c_nm c_ks c_kd c_mw c_am c_unit c_unit c_unit jvar nat nat jreadings
    jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name j_kind
    j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom j_add jte0
    jparams0 [TArg] tenv0 [x0] jkinds0 [arg0] jsv.

Theorem joint_whole_premise : joint_whole_premise_statement.
Proof.
  split; [exact joint_groups | ].
  split; [exact j_ok_sv | ].
  split; [exact j_held_start | exact (proj1 joint_start)].
Qed.

Definition joint_whole_names_premise_statement : Prop :=
  gequations_names_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
    c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_unit jvar nat nat
    jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list j_name
    j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom j_add jte0
    jparams0 [TArg] tenv0 [x0] jkinds0 [arg0] jsv.

Theorem joint_whole_names_premise : joint_whole_names_premise_statement.
Proof.
  split; [exact joint_groups | ].
  split; [exact j_ok_sv | ].
  split; [exact j_held_start | exact joint_start].
Qed.

(* THE WHOLE PREMISE IS FALSE AT THE FIRST STATE, of those parameters,
   whatever the model's side: the variable of the parameter does not
   read there, so the parameters do not read. The premise holds at
   the later start BECAUSE the variable was made. *)
Definition joint_premise_false_before_statement : Prop :=
  forall (tenv : Typing_env.t) (params : list variable)
    (kinds : list (flambda_kind * param_subkind)) (args : list simple),
    ~ gequations_premise jo jEl jo1 jEl1 jmachine jstates c_te c_ty c_bps
        c_bp c_nm c_ks c_kd c_mw c_am c_unit c_unit c_unit jvar nat nat
        jreadings jparams jtv jvr jtn jnr jsubkind_of jkind_of j_to_list
        j_name j_kind j_useful j_raw j_width JMw64 j_unknown j_meet j_bottom
        j_add jte0 jparams0 [TArg] tenv params kinds args jfirst.

Theorem joint_premise_false_before : joint_premise_false_before_statement.
Proof.
  intros tenv params kinds args (_ & _ & _ & (_ & [Hp _] & _)).
  inversion Hp as [ | p x l l' [d [Hd _]] _]. discriminate Hd.
Qed.

(* ======================================================================== *)
(* 11. The maker of a name is a call of the nest                            *)
(* ======================================================================== *)

(* The state after the name of the parameter is made, the new name,
   the environment that the equation answers, and the type that is
   the alias of the new name. *)
Definition s1 : jstate := (1, [0]).
Definition jnm0 : jnm := Jnm 0.
Definition jte1 : jte := Jte [(jnm0, TArg)].
Definition jty1 : jty := TAlias jnm0.

(* The calls of the nest of the start, in its order, each from a state
   of the set that holds its input. *)
Lemma j_path :
  gok jstates s1 /\ gstays jstates jsv s1
  /\ gheld jstates s1 jnm0 /\ gheld jstates s1 jp0
  /\ gheld jstates s1 KUseful /\ gheld jstates s1 JKd
  /\ gheld jstates s1 jte0 /\ gheld jstates s1 JMw64
  /\ gheld jstates s1 TUnknown /\ gheld jstates s1 TArg
  /\ gheld jstates s1 jte1 /\ gheld jstates s1 jty1.
Proof.
  destruct j_path0 as (Hok0 & _ & _ & _ & Hp & Hps & Hte0 & Hty0).
  destruct (j_returns_held (jmk c_bp c_nm j_name) jp0 0 jsv s1 jnm0
              ltac:(in_jcalls) Hok0 Hp eq_refl)
    as (Hok & Hnm & Hg & Hst).
  pose proof (Hg c_bp jp0 Hp) as Hp1.
  pose proof (Hg c_te jte0 Hte0) as Hte.
  pose proof (Hg c_ty TArg Hty0) as Hty.
  destruct (j_returns_held (jmk c_bp c_ks j_kind) jp0 0 s1 s1 KUseful
              ltac:(in_jcalls) Hok Hp1 eq_refl)
    as (_ & Hks & _ & _).
  destruct (j_returns_held (jmk c_ks c_kd j_raw) KUseful 0 s1 s1 JKd
              ltac:(in_jcalls) Hok Hks eq_refl)
    as (_ & Hkd & _ & _).
  destruct (j_returns_held (jmk c_te c_mw j_width) jte0 0 s1 s1 JMw64
              ltac:(in_jcalls) Hok Hte eq_refl)
    as (_ & Hmw & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair (c_option c_am) c_mw) c_ks) c_ty
                 (fun p => j_unknown (fst (fst p)) (snd (fst p)) (snd p)))
              (None, JMw64, KUseful) 0 s1 s1 TUnknown ltac:(in_jcalls) Hok
              (conj (conj I Hmw) Hks) eq_refl)
    as (_ & Hun & _ & _).
  destruct (j_returns_held
              (jmk (c_pair (c_pair c_te c_nm) c_ty) c_te
                 (fun p => j_add (fst (fst p)) (snd (fst p)) (snd p)))
              (jte0, jnm0, TArg) 0 s1 s1 jte1 ltac:(in_jcalls) Hok
              (conj (conj Hte Hnm) Hty) eq_refl)
    as (_ & Hte1 & _ & _).
  destruct (j_returns_held (jmk c_nm c_ty j_alias) jnm0 0 s1 s1 jty1
              ltac:(in_jcalls) Hok Hnm eq_refl)
    as (_ & Hty1 & _ & _).
  split; [exact Hok | split; [exact Hst | split; [exact Hnm | ]]].
  split; [exact Hp1 | split; [exact Hks | split; [exact Hkd | ]]].
  split; [exact Hte | split; [exact Hmw | split; [exact Hun | ]]].
  split; [exact Hty | split; [exact Hte1 | exact Hty1]].
Qed.

(* (a), FOR THE NAMES: THE MAKER OF A NAME IS A CALL OF THE NEST. From
   the state of the start, a state of the set that holds the inputs
   of the start, the calls of the nest of the start run in its order
   and return: the list of the parameters; THE NAME OF THE PARAMETER,
   WHICH ADDS A NAME TO THE TABLE OF THE NAMES AND ANSWERS THE NEW
   NAME, which has no reading before and has the name of the model's
   variable as its reading after; then, at the state after, the kind,
   the test of the subkind (true), the kind of the subkind, the width
   (the 64-bit one), the unknown type, the meet (the type of the
   argument and the environment given) and the equation. Each call is
   made at a state of the set that holds its input. *)
Definition joint_maker_asked_statement : Prop :=
  gok jstates jsv /\ gheld jstates jsv (jte0, jparams0, [TArg])
  /\ m_run jmachine _ (j_to_list jparams0) 0 jsv = GReturned [jp0] jsv
  /\ gheld jstates jsv jp0
  /\ m_run jmachine _ (j_name jp0) 0 jsv = GReturned jnm0 s1
  /\ gok jstates s1 /\ gstays jstates jsv s1 /\ gheld jstates s1 jnm0
  /\ gnew_at jtn jsv jnm0
  /\ greads_at jtn jnr s1 jnm0 (Name_var x0)
  /\ gheld jstates s1 jp0
  /\ m_run jmachine _ (j_kind jp0) 0 s1 = GReturned KUseful s1
  /\ gheld jstates s1 KUseful
  /\ m_run jmachine _ (j_useful KUseful) 0 s1 = GReturned true s1
  /\ m_run jmachine _ (j_raw KUseful) 0 s1 = GReturned JKd s1
  /\ gheld jstates s1 jte0
  /\ m_run jmachine _ (j_width jte0) 0 s1 = GReturned JMw64 s1
  /\ gheld jstates s1 (@None jam, JMw64, KUseful)
  /\ m_run jmachine _ (j_unknown None JMw64 KUseful) 0 s1
     = GReturned TUnknown s1
  /\ gheld jstates s1 (jte0, TUnknown, TArg)
  /\ m_run jmachine _ (j_meet jte0 TUnknown TArg) 0 s1
     = GReturned (PB.Ok (TArg, jte0)) s1
  /\ gheld jstates s1 (jte0, jnm0, TArg)
  /\ m_run jmachine _ (j_add jte0 jnm0 TArg) 0 s1 = GReturned jte1 s1
  /\ gheld jstates s1 jte1.

Theorem joint_maker_asked : joint_maker_asked_statement.
Proof.
  destruct j_path0 as (_ & _ & _ & _ & Hp & _ & _ & _).
  destruct j_path
    as (Hok & Hst & Hnm & Hp1 & Hks & Hkd & Hte & Hmw & Hun & Hty & Hte1
        & _).
  split; [exact j_ok_sv | split; [exact j_held_start | ]].
  split; [reflexivity | split; [exact Hp | split; [reflexivity | ]]].
  split; [exact Hok | split; [exact Hst | split; [exact Hnm | ]]].
  split; [reflexivity | ].
  split; [exists 0; split; reflexivity | ].
  split; [exact Hp1 | split; [reflexivity | split; [exact Hks | ]]].
  split; [reflexivity | split; [reflexivity | split; [exact Hte | ]]].
  split; [reflexivity | ].
  split; [exact (conj (conj I Hmw) Hks) | split; [reflexivity | ]].
  split; [exact (conj (conj Hte Hun) Hty) | split; [reflexivity | ]].
  split; [exact (conj (conj Hte Hnm) Hty) | ].
  split; [reflexivity | exact Hte1].
Qed.

(* THE MODEL-IMAGE FORM, FOR THE NEW NAME (NOT (b): no reading that the
   premises name answers a value of the toy that carries a name). The
   reading of a type ([r_type], which the claims of a meet, of an
   equation and of the unknown type and the premises of the nests
   name):
   - BEFORE THE MAKER OF THE NAME, the type of the argument, held at
     the state of the start, has as its reading the model's alias of
     the constant.
   - AFTER IT, the alias of the new name (which a call of the list
     that no nest asks answers from the state after, that holds the
     new name) is held, and ITS READING IS THE MODEL'S ALIAS OF THE
     MODEL'S VARIABLE, THE ONE WHOSE NAME IS THE READING OF THE NEW NAME; AT
     THE STATE BEFORE IT HAS NO READING. The type held before reads
     after as it read.
   The reading of an environment ([r_env]): the environment that the
   equation of the nest answers carries the new name; its reading is
   the model's environment at the state after the maker, and it has
   none at the state before. The view of the names reads the new name as the
   name of the model's variable after and as nothing before. The
   environment held before reads after as it read. *)
Definition joint_reading_of_the_new_statement : Prop :=
  gheld jstates jsv TArg
  /\ r_type (jreadings jsv) TArg = Some ty_arg
  /\ get_alias_opt ty_arg = Some arg0
  /\ gok jstates s1 /\ gheld jstates s1 jnm0
  /\ m_run jmachine _ (j_alias jnm0) 0 s1 = GReturned jty1 s1
  /\ gheld jstates s1 jty1
  /\ r_type (jreadings s1) jty1 = Some ty_new
  /\ get_alias_opt ty_new = Some (Var x0)
  /\ greads_at jtn jnr s1 jnm0 (Name_var x0)
  /\ r_type (jreadings jsv) jty1 = None
  /\ (forall n : name, ~ greads_at jtn jnr jsv jnm0 n)
  /\ r_type (jreadings s1) TArg = Some ty_arg
  /\ gheld jstates s1 jte1
  /\ r_env (jreadings s1) jte1 tenv0
  /\ (forall tenv : Typing_env.t, ~ r_env (jreadings jsv) jte1 tenv)
  /\ r_env (jreadings jsv) jte0 tenv0
  /\ r_env (jreadings s1) jte0 tenv0.

Theorem joint_reading_of_the_new : joint_reading_of_the_new_statement.
Proof.
  destruct j_path0 as (_ & _ & _ & _ & _ & _ & _ & Hty0).
  destruct j_path
    as (Hok & _ & Hnm & _ & _ & _ & _ & _ & _ & _ & Hte1 & Hty1).
  split; [exact Hty0 | split; [reflexivity | ]].
  split; [reflexivity | split; [exact Hok | split; [exact Hnm | ]]].
  split; [reflexivity | split; [exact Hty1 | split; [reflexivity | ]]].
  split; [reflexivity | split; [exists 0; split; reflexivity | ]].
  split; [reflexivity | ].
  split; [intros n [d [H _]]; discriminate H | ].
  split; [reflexivity | split; [exact Hte1 | ]].
  split; [split; [cbn; split; [lia | exact I] | reflexivity] | ].
  split; [intros tenv [[H _] _]; cbn in H; lia | ].
  split; split; [exact I | reflexivity | exact I | reflexivity].
Qed.

(* (ii), FOR THE NAMES: WHAT THE MAKER OF A NAME MAKES IS NOT HELD BEFORE
   IT RAN: neither the new name, nor the environment that carries it,
   nor the alias of it, at the state of the start. A closed proof, by
   the invariant. (For the variable: [joint_variable_made].) *)
Definition joint_new_not_held_before_statement : Prop :=
  ~ gheld jstates jsv jnm0 /\ ~ gheld jstates jsv jte1
  /\ ~ gheld jstates jsv jty1.

Theorem joint_new_not_held_before : joint_new_not_held_before_statement.
Proof.
  split; [ | split].
  - intro H. pose proof (j_held_nm jsv jnm0 j_ok_sv H) as L.
    cbn in L. lia.
  - intro H. pose proof (j_held_te jsv jte1 j_ok_sv H) as [L _].
    cbn in L. lia.
  - intro H. pose proof (j_held_ty jsv jty1 j_ok_sv H) as L.
    cbn in L. lia.
Qed.

(* ======================================================================== *)
(* 12. A level of the first nest that is false off its anchor               *)
(* ======================================================================== *)

(* THE LEVEL OF THE WIDTH OF THE FIRST NEST, ANCHORED WHERE THE NEST
   ANCHORS IT (the state after the name was made): from every state
   that follows, the width is the 64-bit one. *)
Definition joint_width_level_statement : Prop :=
  glater_ok jstates s1 jte0 (j_width jte0) (fun _ w _ => w = JMw64).

Theorem joint_width_level : joint_width_level_statement.
Proof.
  intros n s _ Hst _.
  pose proof (j_nonempty_after 1 [] s 0 Hst) as Hne.
  destruct s as [nv [ | a names]]; [exfalso; exact (Hne eq_refl) | ].
  unfold gwp. cbn. reflexivity.
Qed.

(* THE SAME LEVEL, ANCHORED AT THE STATE OF THE START, IS FALSE, whatever
   is asked after it: that state has [ok], follows itself and holds
   the environment, and the width that it answers is not the 64-bit
   one. WHAT IS REFUTED is the level "the width is the 64-bit one" of
   the first nest with that anchor, with any continuation. NEITHER
   WHOLE NEST IS NEGATED, and the second nest asks the width without
   asking that it is the 64-bit one: this does not show that the
   anchors are needed for both nests. *)
Definition joint_unscoped_false_statement : Prop :=
  forall R : jstate -> jmw -> jstate -> Prop,
    ~ glater_ok jstates jsv jte0 (j_width jte0)
        (fun s w s' => w = JMw64 /\ R s w s').

Theorem joint_unscoped_false : joint_unscoped_false_statement.
Proof.
  intros R H.
  pose proof (H 0 jsv j_ok_sv (j_stays_refl jsv) j_held_te0_sv) as L.
  unfold gwp in L. cbn in L. destruct L as [E _]. discriminate E.
Qed.
