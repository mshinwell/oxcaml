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

(* CR mshinwell: two toy functions of this file are adaptations, for the
   toy machine, of two short functions of the Rocq text of Simplify:
   jadd_eq_var_text, of add_equation_on_variable (env/Downwards_env.v,
   lines 958 to 964: the name of the variable, the adding of the
   equation, the environment with the new typing environment);
   jwith_denv_text, of with_denv (env/Downwards_acc.v, lines 240 to
   241). Those files of the text follow files of
   middle_end/flambda2/simplify/env/ and carry their headers. This
   original file has the MIT header of the files written for these
   proofs; the transcription rule gives those donors' LGPL
   2.1/linking-exception notice. Are additional donor credits needed for
   these two definitions? *)

(* AN EXAMPLE: THE FORMS OVER A MACHINE THAT ARE STATED FOR
   THE PREMISES OF [try_to_reify_binds_states], TOGETHER, AT ONE TOY
   MACHINE WHOSE REIFICATION MAKES IDENTIFIERS, ON THE STATES OVER
   CODES (SimplifyCodesSpec.v). IT IS A CLOSED EXAMPLE, AND NOT A
   RESULT ABOUT THE COMPILER: its calls and its readings are not the
   compiler's, and it runs no text of Simplify. IT IS OF THE LISTED
   FORMS OVER A MACHINE (SimplifyReifyBindsMachineSpec.v,
   SimplifyEquationClaimsSpec.v, SimplifyNameKindMachineSpec.v,
   SimplifyValueTextsMachineSpec.v and
   SimplifyStateLawsMachineSpec.v) AND OF ONE START AT WHICH THEY
   HOLD. THE THEOREM IS PROVED OF THE TEXT'S MACHINE
   (SimplifyReifyBindsStatesProofs.v) AND IS NOT APPLIED TO THE TOY.
   What this file shows of it: THE WHOLE PREMISE OF THE THEOREM, which
   its statement takes as one conjunction over a machine
   ([greify_binds_premise]) at the machine of the text, HOLDS AT THE
   TOY, as the same definition ([joint_whole_premise]). The whole
   premise can hold together, at a machine that has a maker in the
   nest.

   WHAT THE TOY HAS. Its state is ONE TABLE, a list of entries: a
   constant (a description of ReifyToyModel.v: a tagged or a naked
   immediate of a number) or THE ONE VARIABLE. An identifier ([jid])
   is an index of the table; a simple, a variable and a name are an
   identifier. A type ([jty]) is the type of one immediate, AN ALIAS
   OF A SIMPLE at a kind, a type with no value at a kind, or one type
   that the toy does not read. A typing environment ([jenv]) is the
   list of the equations added to it: a value. AN ENVIRONMENT
   ([jdenv]) has a boolean and a typing environment; AN ACCUMULATOR
   ([jdacc]) has an environment and an identifier that it carries. A
   bound variable is a variable and a boolean, its name mode. An
   answer of the reification is a simple, a lifting, "cannot" or
   "invalid" ([janswer_case]: the four cases). A term and a
   simplified term are a simple; a kind and a name mode are booleans.
   ITS OPAQUE TYPES are the identifier, the type, the environment, the
   accumulator and one type of one value; a typing environment, a
   bound variable, an answer and the two texts are lists, pairs and
   options over them, so what is held of them is by the recursion on
   the code.
   ITS READINGS READ THE TABLE OF THE STATE. An identifier has, as a
   simple, the model's constant or variable of its entry as its
   reading, and no reading where the table has none; an alias has as
   its reading the model's alias of the reading of its simple at the
   state. A NAME HAS A READING THROUGH THE VIEW OF THE NAMES ([jtn],
   [jnmr]): the identifier whose entry is the variable has the name
   of the model's variable as its reading, and no other identifier
   has a name as its reading. THE TYPE OF THE VARIABLE
   OF AN ACCUMULATOR is the type of the newest equation of its typing
   environment. EVERY TYPING ENVIRONMENT AND EVERY ACCUMULATOR HAS AS
   ITS READING ONE ENVIRONMENT OF THE MODEL ([tenv0] of ReifyToyModel.v): the
   equations of a typing environment of the toy are in its VALUE and
   in the TEXTS, and not in its reading as the model's.
   ITS TEXTS. The text of an environment ([jde_text]) is its boolean
   and its typing environment: of the value. THE TEXT OF AN
   ACCUMULATOR ([jda_text]) READS THE STATE: it is the environment of
   the accumulator and what the table of the state gives the
   identifier that the accumulator carries. The typing environment of
   an accumulator that the nest takes ([jacc_te]) is, by definition,
   the typing environment of the text of the environment of the text
   of the accumulator.
   ITS CALLS ([jcalls], 25). THE REIFICATION IS THE MAKER ([jreify]),
   ONE CALL on an environment, a typing environment and a type: of
   the type of one immediate whose constant the table has, it answers
   its identifier; of one whose constant the table has not, IT ADDS
   THE CONSTANT AND ANSWERS THE NEW IDENTIFIER. Of an alias it answers
   the simple of the alias, or "cannot"; of the type with no value,
   "invalid"; of the type that the toy does not read, a lifting. THE
   ADDING OF AN EQUATION ANSWERS A NEW TYPING ENVIRONMENT, which has
   the equation. The others are those of the claims, of the
   nests (the name mode and the variable of a bound variable, the
   environment of an accumulator, the typing environment of an
   environment, whether a name mode is the normal one), the two
   declared calls of the claims of text ([jadd_eq_var],
   [jwith_denv]), those of the laws, the makers of types, the simple
   of an alias, the accumulator that carries another identifier and
   the maker of the one value. The two texts ([jadd_eq_var_text],
   [jwith_denv_text]) are computations of the toy and are not in the
   list.
   ITS STATES ([jstates]) ARE THE SET REACHED by that list from the
   table that has the one variable; the seed, at that table, is the
   identifier of the variable and the first accumulator.

   WHAT IS PROVED, on that ONE machine, record of states, codes,
   views and readings: every statement below names the same
   [jstates], [jreadings], [jtn], [jnmr], [jvar], [jtc], the same
   codes and the same calls.
   (a) THE MAKER IS A CALL OF THE NEST ([joint_maker_asked]): from
       the first state, the calls of the nest of the theorem run in
       its order; the reification, on the type that the find answers
       of the variable, adds the constant and answers the identifier
       1, which has no reading before and has the tagged immediate 7
       as its reading after, through the table of the state after;
       then the simple
       of the variable, the equality (false), the kind, the alias,
       the name and the equation.
   (ii) THE NEW IDENTIFIER IS NOT HELD AT THE STATE BEFORE; neither is
       its alias type, nor the new typing environment, nor the new
       environment and its text, nor the new accumulator.
   (b) WHICH READINGS CARRY THE NEW IDENTIFIER AFTER: THE TEXT OF THE
       NEW ENVIRONMENT ([jde_text], the second of the nine forms of
       the law of the texts), which has the alias of the identifier 1
       and is held after and not before; THE TYPE OF THE VARIABLE of
       the new accumulator, which is that alias; and the reading of
       the alias type, which reads after as the model's alias of the
       constant and as nothing before. The new environment and the
       new accumulator are answered by the two declared calls of the
       claims of text. EVERY VALUE HELD BEFORE READS AFTER AS IT READ:
       the identifier of the variable, the first accumulator and its
       text; and in general by the laws below.
   (c) THE LAWS, THE CLAIMS AND THE PREMISES ON THE CALLS:
       - [joint_state_laws]: the laws of the states, the fifteen
         clauses.
       - [joint_variable_follows]: a variable held reads the same at
         a state after.
       - [joint_text_held]: the nine forms of the law of the texts
         (the theorem takes the first two: [joint_reify_text_held]);
         [joint_text_follows]: the two texts follow the states.
       - [joint_reification_ok]: THE SIX CLAIMS of the reification;
         [joint_name_kind_claims]: the name of a variable and the
         kind of a type, the two claims of the shared file;
         [joint_equation_claims]: the claim of the adding of an
         equation, in its one form.
       - [joint_value_text_claims]: the two claims of text of a
         value, of the shared file; [joint_text_claims]: the two
         claims of text of a declared call and its text. THE FOUR
         CLAIMS OF TEXT.
       - [joint_calls_keep]: every call of the list keeps the states.
       - [joint_held_laws]: the laws of what is held, by computation,
         and the two laws of the states after.
       - [joint_start_instance]: A START AT WHICH THE START CONDITION
         HOLDS: the first state is reached and holds the first
         accumulator, the bound variable of the variable, the kind of
         the values and a term; the typing environment that the
         texts give the accumulator at the first state has there as
         its reading the model's environment; the variable of the
         bound variable has the model's variable as its reading at
         every state after; THE NEST
         OF THE THEOREM, WITH THE READING OF THE TYPE FOUND AT ITS
         LEVEL OF THE FIND, AND THE NEST OF THE COMPANION HOLD, with
         the flag true; the model's variable may occur in terms under
         the model's environment, which fits.
       - [joint_instance_ties]: what is stated beside the instance:
         the typing environment that the nest takes is the
         composition of the readings of the claims of text; an
         accumulator has the readings of that typing environment;
         the four cases of an answer are the constructors that the
         claims name, each exactly.
   - [joint_whole_premise]: THE WHOLE PREMISE OF THE THEOREM, the one
     conjunction [greify_binds_premise], at the toy, for the start of
     [joint_start_instance]: the laws of the states, the two forms of
     the law of the texts, the law of the reading of a variable, the
     four claims of text, the three groups of claims, the two
     conditions on the model's values, and, of the first state: it
     has [ok], it holds the inputs, and the start condition (the
     typing environment of the text of the accumulator reads, the
     bound variable reads after it, the nest).
     THE COMPANION takes no group of claims: its premise is that the
     start has [ok], holds its inputs and has its nest (a premise on
     what the calls answer), which [joint_start_instance] has.
   - [joint_text_reads_the_state]: the text of one accumulator, read
     at three states, is three texts; its environment is one at every
     state read, and the call that answers the environment answers
     it from every state. THE CLAIM "the environment of an
     accumulator is the environment of its text read at any state"
     FORCES THAT PART OF THE TEXT TO BE THE SAME AT EVERY STATE READ;
     it holds here with a text whose other part reads the state.
   - [joint_lift_arm]: the reification answers a lifting at a reached
     state, of inputs held; of that answer, with the flag true and
     the normal name mode, the premise on the calls is FALSE; with
     the flag false, or with another name mode, it holds. IT IS OF THE
     ANSWER ALONE: no nest of this file meets a lifting, and the type
     of which the lifting is answered has no reading as the model's,
     so this is not an instance of the claim of the reification.
   - [joint_two_histories]: A SECOND HISTORY from the first state: the
     naked 7 in the place of the tagged 7. THE SAME IDENTIFIER is
     answered, is held at the two states and reads there as two
     constants; neither state is after the other; no reading of no
     state reads it as the two.
   - [joint_unequal_read_as_one]: two identifiers of which the
     equality answers false read as one constant of the model, at a
     reached state that holds both.
   HOW "NOT HELD" IS PROVED ([joint_invariant]): every identifier
   reached at a state is an index of its table, every alias reached
   is of such an identifier, every environment and accumulator
   reached has such identifiers and aliases; and no table reached has
   an entry twice.

   WHAT IT DOES NOT SHOW, AND THE LIMITS THAT STAND.
   - THE THEOREM IS NOT APPLIED TO THE TOY: it is of a function of
     the Rocq text of Simplify, which the toy does not run, and its
     statement over a machine is of the machine of the text only.
     This file shows that its whole premise can hold together on a
     machine that makes identifiers, at one start. That the premise
     is all that the proof needs is shown by the proof
     (SimplifyReifyBindsStatesProofs.v), not here.
   - AT THE TOY THE TWO NESTS HOLD OF EVERY ARGUMENT AND FROM EVERY
     STATE ([jbinds_calls_hold], [jdoes_not_lift_calls_hold]): the
     find answers one type, of which the reification answers a
     simple, and every typing environment has as its reading one
     environment of the model, so "the equation keeps the environment" asks only
     that this environment is kept by itself. THE READING OF THE
     TYPE FOUND holds there of every environment and variable of the
     model: its conditions force the model's environment and
     variable of the toy, whose [find] gives the reading of the type
     that the toy's find answers. So the toy does not
     tell a nest asked after a state from one asked from every state.
     A nest asks nothing more where a call of it does not return: the
     calls of the nest are shown to RETURN along the path from the
     first state only ([joint_maker_asked]). THE NEST OF THE START
     DOES NOT MEET A LIFTING, a "cannot" or an "invalid".
   - THE READING OF AN ENVIRONMENT AND OF AN ACCUMULATOR AS THE
     MODEL'S IS ONE ENVIRONMENT and does not see the equations. The
     find answers for one kind.
   - A simple, a variable and a name share one type and one code. A
     kind and a name mode are booleans.
   - The two claims of a value hold at every state read because the
     part of the text that each names is of the value; the text of an
     environment does not read the state at all.
   - For the seven other texts the toy has one type of one value;
     the theorem takes none of the seven.
   - No call raises: an exception is not exercised. A number of the
     toy is an integer of any size.
   - The laws of the states are the group over a machine of
     SimplifyStateLawsMachineSpec.v ([gstate_laws]), in the form of
     this base: [g_variable_type_held] is asked at a state with
     [ok], and [g_numbers_fixed] of a number or a set held, between
     a state and a state after it. At the toy a number has itself as
     its reading at every state.
   Nothing of the compiler. If no machine, states, readings and calls
   satisfied the laws, the claims and the premises on the calls
   together, this file would not compile.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith Bool Lia.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaClosuresSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypeWellFormedSpec FlambdaTypeWellFormedProofs
  FlambdaTypeMeaningSpec FlambdaTypeMeaningProofs FlambdaTypingEnv
  FlambdaTypingEnvSpec FlambdaTypingEnvInvariantSpec
  FlambdaTypingEnvKindedSpec FlambdaProversSpec FlambdaMeetSpec
  FlambdaMeetProofs FlambdaMeetEnvProofs FlambdaMeetKeepsSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  FlambdaModelReifyRunsSpec SimplifyReifyWitnessSpec
  SimplifyReifyWitnessProofs SimplifyReifyBindsSpec SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyNameKindMachineSpec ReifyToyModel
  SimplifyEquationClaimsSpec SimplifyValueTextsMachineSpec
  SimplifyReifyBindsMachineSpec.
Import ListNotations.

#[local] Set Elimination Schemes.

(* ======================================================================== *)
(* 1. The toy's types, machine and readings                                 *)
(* ======================================================================== *)

(* The names of the opaque types of the toy: an identifier, a type, an
   environment, an accumulator, and the one type of the seven texts
   that the toy has not. It has no opaque type of one parameter. *)
Inductive joname : Type := OId | OTy | ODenv | OAcc | OOne.

Inductive jo1name : Type := .

Definition jEl1 (o : jo1name) (A : Type) : Type := match o with end.

Inductive jid : Type := Jid (n : nat).

Inductive jrow : Type :=
| ECst (d : descr)
| EVar.

(* A type: of one immediate, an alias of a simple at a kind, a type
   with no value at a kind, and one type that the toy does not read,
   of which the reification answers a lifting. *)
Inductive jty : Type :=
| JOne (d : descr)
| JAlias (k : bool) (v : jid)
| JBottom (k : bool)
| JLifts.

(* A typing environment of the toy: the equations added to it, the
   newest first. A value: a list of pairs. *)
Definition jenv : Type := list (jid * jty).

(* An environment: a boolean and a typing environment. An opaque
   type. *)
Inductive jdenv : Type := JDenv (flag : bool) (te : jenv).

(* An accumulator: an environment, and an identifier that it carries.
   An opaque type. *)
Inductive jdacc : Type := JAcc (denv : jdenv) (i : jid).

Inductive jone : Type := JThe.

Definition jEl (o : joname) : Type :=
  match o with
  | OId => jid
  | OTy => jty
  | ODenv => jdenv
  | OAcc => jdacc
  | OOne => jone
  end.

Definition jcode : Type := code joname jo1name.
Definition jocode : Type := ocode joname jo1name.
Definition jEl_oc (q : jocode) : Type := El_oc joname jEl jo1name jEl1 q.

Definition c_id : jcode := c_opaque OId.
Definition c_ty : jcode := c_opaque OTy.
Definition c_denv : jcode := c_opaque ODenv.
Definition c_acc : jcode := c_opaque OAcc.
Definition c_one : jcode := c_opaque OOne.
Definition c_env : jcode := c_list (c_pair c_id c_ty).

(* A bound variable: its variable, and whether its name mode is the
   normal one. *)
Definition c_bvar : jcode := c_pair c_id c_bool.
Definition jbvar : Type := (jid * bool)%type.

(* The text of an environment: its boolean and its typing
   environment. The text of an accumulator: its environment, and what
   the table of the state gives the identifier that it carries. *)
Definition c_detext : jcode := c_pair c_bool c_env.
Definition c_mark : jcode := c_option (c_pair c_bool c_nat).
Definition c_datext : jcode := c_pair c_denv c_mark.
Definition jmarkt : Type := option (bool * nat).

(* An answer of the reification: a simple, a lifting, "cannot", or
   "invalid". *)
Definition c_answer : jcode := c_option (c_option (c_option c_id)).
Definition janswer : Type := option (option (option jid)).
Definition JSimple (v : jid) : janswer := Some (Some (Some v)).
Definition JLift : janswer := Some (Some None).
Definition JCannot : janswer := Some None.
Definition JInvalid : janswer := None.

(* THE FOUR CASES OF AN ANSWER, as the premises on the calls take it
   apart. *)
Definition janswer_case (a : janswer) : answer_shape jid :=
  match a with
  | Some (Some (Some v)) => shape_simple v
  | Some (Some None) => shape_lift
  | Some None => shape_cannot
  | None => shape_invalid
  end.

Definition jstate : Type := list jrow.

Definition jm : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

(* The entry of an identifier at a state. *)
Definition jat (s : jstate) (i : jid) : option jrow :=
  match i with
  | Jid n => nth_error s n
  end.

(* THE READINGS OF A STATE: through its table. *)
Definition jread_entry (e : jrow) : simple :=
  match e with
  | ECst d => Const (const_of_descr d)
  | EVar => Var sum_variable
  end.

Definition jread_simple (s : jstate) (v : jid) : option simple :=
  option_map jread_entry (jat s v).

Definition jread_type (s : jstate) (ty : jty) : option flambda_type :=
  match ty with
  | JOne d => Some (type_of_descr d)
  | JAlias k v => option_map (alias_type_of (kind_of_toy k)) (jread_simple s v)
  | JBottom k => Some (bottom (kind_of_toy k))
  | JLifts => None
  end.

(* The type of the newest equation of the typing environment of an
   accumulator. *)
Definition jnewest (dacc : jdacc) : option jty :=
  match dacc with
  | JAcc (JDenv _ te) _ =>
    match te with
    | p :: _ => Some (snd p)
    | [] => None
    end
  end.

Definition jreadings (s : jstate) : greadings jdacc jenv jty jid jbvar :=
  {| r_simple := jread_simple s;
     r_type := jread_type s;
     r_env := fun _ tenv => tenv = tenv0;
     r_type_of_variable := fun dacc _ => jnewest dacc;
     r_accumulator := fun _ tenv => tenv = tenv0 |}.

Definition jnum (s : jstate) : gnum_readings Z (list Z) (list (Z * Z)) :=
  {| n_value := fun z => z;
     n_fits := fun _ => True;
     n_contents := fun l => l;
     n_pair_contents := fun l => l |}.

(* THE TWO VIEWS: of the constants and of the names. *)
Definition jtc : gtable_view jm jid descr :=
  Build_gtable_view jm jid descr
    (fun (s : jstate) (i : jid) =>
       match jat s i with
       | Some (ECst d) => Some d
       | _ => None
       end).

Definition jtn : gtable_view jm jid unit :=
  Build_gtable_view jm jid unit
    (fun (s : jstate) (i : jid) =>
       match jat s i with
       | Some EVar => Some tt
       | _ => None
       end).

(* The reading of a description of the view of the names: as a
   variable, and as a name. *)
Definition jnr (u : unit) (x : variable) : Prop := x = sum_variable.

Definition jnmr (u : unit) (n : name) : Prop := n = Name_var sum_variable.

(* THE READING OF A VARIABLE, through the table. *)
Definition jother : variable := 2%positive.

Definition jvar (s : jstate) (v : jid) : variable :=
  match jat s v with
  | Some EVar => sum_variable
  | _ => jother
  end.

(* THE TEXTS. The text of an environment is of the value. THE TEXT OF
   AN ACCUMULATOR READS THE STATE: its second part is what the table
   of the state gives the identifier that the accumulator carries (a
   constant, as a boolean and a number; nothing for the variable and
   where the table has no entry). *)
Definition jde_text (s : jstate) (denv : jdenv) : bool * jenv :=
  match denv with
  | JDenv flag te => (flag, te)
  end.

Definition jmark (s : jstate) (i : jid) : jmarkt :=
  match jat s i with
  | Some (ECst (Tagged n)) => Some (true, n)
  | Some (ECst (Naked n)) => Some (false, n)
  | _ => None
  end.

Definition jda_text (s : jstate) (dacc : jdacc) : jdenv * jmarkt :=
  match dacc with
  | JAcc denv i => (denv, jmark s i)
  end.

(* The environment of the text of an accumulator; the typing
   environment of an environment, through its text; the typing
   environment of an accumulator, THROUGH THE TWO TEXTS. *)
Definition jtext_denv (t : jdenv * jmarkt) : jdenv := fst t.

Definition jde_te (s : jstate) (denv : jdenv) : jenv := snd (jde_text s denv).

Definition jacc_te (s : jstate) (dacc : jdacc) : jenv :=
  jde_te s (jtext_denv (jda_text s dacc)).

(* The text of the one value of the seven other types: itself. *)
Definition jone_text (s : jstate) (x : jone) : jone := x.

(* ======================================================================== *)
(* 2. The toy's calls                                                       *)
(* ======================================================================== *)

Definition jret {A : Type} (a : A) : m_comp jm A :=
  fun _ s => GReturned a s.

Definition jbind {A B : Type} (m : m_comp jm A) (f : A -> m_comp jm B)
    : m_comp jm B :=
  fun n s =>
    match m n s with
    | GReturned a s' => f a n s'
    | GRaised e s' => GRaised e s'
    | GOut_of_fuel => GOut_of_fuel
    end.

Definition jrow_eqb (e1 e2 : jrow) : bool :=
  match e1, e2 with
  | ECst d1, ECst d2 => descr_eqb d1 d2
  | EVar, EVar => true
  | _, _ => false
  end.

Definition jrow_kind (e : jrow) : bool :=
  match e with
  | ECst d => descr_kind d
  | EVar => true
  end.

(* The index of the first entry that is the one given. *)
Fixpoint jindex (e : jrow) (s : jstate) : option nat :=
  match s with
  | [] => None
  | x :: s' =>
    if jrow_eqb e x then Some 0
    else
      match jindex e s' with
      | Some i => Some (Datatypes.S i)
      | None => None
      end
  end.

(* The find: the type of the one variable, for the kind of the values. *)
Definition jfind (te : jenv) (nm : jid) (k : option bool) : m_comp jm jty :=
  fun _ s =>
    match k with
    | Some true => GReturned (JOne (Tagged 7)) s
    | _ => GOut_of_fuel
    end.

Definition jflag (denv : jdenv) : bool :=
  match denv with
  | JDenv flag _ => flag
  end.

(* THE REIFICATION, AND THE MAKER OF THE TOY: ONE CALL on an
   environment, a typing environment and a type. Of the type of one
   immediate: the identifier of its constant where the table has it;
   else IT ADDS THE CONSTANT AT THE END OF THE TABLE AND ANSWERS THE
   NEW IDENTIFIER. Of an alias: its simple, where the boolean of the
   environment is true and the kind is that of the entry; else
   "cannot". Of the type with no value: invalid. Of the type that the
   toy does not read: a lifting. *)
Definition jreify (denv : jdenv) (te : jenv) (ty : jty) : m_comp jm janswer :=
  fun _ s =>
    match ty with
    | JOne d =>
      match jindex (ECst d) s with
      | Some i => GReturned (JSimple (Jid i)) s
      | None => GReturned (JSimple (Jid (length s))) (s ++ [ECst d])
      end
    | JAlias k v =>
      match jat s v with
      | Some e =>
        if jflag denv && Bool.eqb k (jrow_kind e)
        then GReturned (JSimple v) s
        else GReturned JCannot s
      | None => GReturned JCannot s
      end
    | JBottom _ => GReturned JInvalid s
    | JLifts => GReturned JLift s
    end.

(* The simple of a variable, and the name of a variable: its
   identifier, where its entry is the variable. *)
Definition jsimple_var (v : jid) : m_comp jm jid :=
  fun _ s =>
    match jat s v with
    | Some EVar => GReturned v s
    | _ => GOut_of_fuel
    end.

Definition jname_var (v : jid) : m_comp jm jid :=
  fun _ s =>
    match jat s v with
    | Some EVar => GReturned v s
    | _ => GOut_of_fuel
    end.

(* The equality of two simples: of the entries that the table gives
   them. *)
Definition jequal (a b : jid) : m_comp jm bool :=
  fun _ s =>
    GReturned
      (match jat s a, jat s b with
       | Some e1, Some e2 => jrow_eqb e1 e2
       | _, _ => match a, b with Jid n1, Jid n2 => Nat.eqb n1 n2 end
       end)
      s.

Definition jkind (ty : jty) : bool :=
  match ty with
  | JOne d => descr_kind d
  | JAlias k _ => k
  | JBottom k => k
  | JLifts => true
  end.

(* The calls that answer at once. *)
Definition jtype_kind (ty : jty) : m_comp jm bool := jret (jkind ty).

Definition jalias (k : bool) (v : jid) : m_comp jm jty := jret (JAlias k v).

(* THE ADDING OF AN EQUATION ANSWERS A NEW TYPING ENVIRONMENT, which
   has the equation. *)
Definition jadd_equation (te : jenv) (nm : jid) (ty : jty)
    : m_comp jm jenv :=
  jret ((nm, ty) :: te).

Definition jcreate_simple (v : jid) : m_comp jm jid := jret v.

Definition jcreate_term (mw : unit) (term : jid) : m_comp jm jid :=
  jret term.

Definition jelements (l : list Z) : m_comp jm (list Z) := jret l.

Definition jpair_elements (l : list (Z * Z)) : m_comp jm (list (Z * Z)) :=
  jret l.

(* The type of one immediate, tagged or naked, of a number; the type
   with no value; the type that the toy does not read. *)
Definition jimm (p : bool * nat) : m_comp jm jty :=
  jret (JOne (if fst p then Tagged (snd p) else Naked (snd p))).

Definition jbottom (k : bool) : m_comp jm jty := jret (JBottom k).

Definition jlifts (u : unit) : m_comp jm jty := jret JLifts.

(* The simple of an alias. *)
Definition jalias_simple (ty : jty) : m_comp jm (option jid) :=
  jret
    match ty with
    | JAlias _ v => Some v
    | _ => None
    end.

(* The name mode and the variable of a bound variable; whether a name
   mode is the normal one. *)
Definition jbv_mode (x : jbvar) : m_comp jm bool := jret (snd x).

Definition jbv_var (x : jbvar) : m_comp jm jid := jret (fst x).

Definition jis_normal (mode : bool) : m_comp jm bool := jret mode.

(* The environment of an accumulator; the typing environment of an
   environment. *)
Definition jda_denv (dacc : jdacc) : m_comp jm jdenv :=
  jret
    match dacc with
    | JAcc denv _ => denv
    end.

Definition jde_typing_env (denv : jdenv) : m_comp jm jenv :=
  jret
    match denv with
    | JDenv _ te => te
    end.

(* THE ADDING OF AN EQUATION ON A VARIABLE, to an environment: a NEW
   environment, where the entry of the variable is the variable. AND
   ITS TEXT, over the text of an environment: the name of the
   variable, the adding of the equation to the typing environment of
   the text, and the text with the typing environment answered. *)
Definition jadd_eq_var (denv : jdenv) (v : jid) (ty : jty)
    : m_comp jm jdenv :=
  fun _ s =>
    match jat s v with
    | Some EVar =>
      GReturned
        match denv with
        | JDenv flag te => JDenv flag ((v, ty) :: te)
        end
        s
    | _ => GOut_of_fuel
    end.

Definition jadd_eq_var_text (t : bool * jenv) (v : jid) (ty : jty)
    : m_comp jm (bool * jenv) :=
  jbind (jname_var v)
    (fun nm =>
       jbind (jadd_equation (snd t) nm ty) (fun te' => jret (fst t, te'))).

(* THE ACCUMULATOR WITH ANOTHER ENVIRONMENT: a NEW accumulator. AND
   ITS TEXT, over the text of an accumulator. *)
Definition jwith_denv (dacc : jdacc) (denv : jdenv) : m_comp jm jdacc :=
  jret
    match dacc with
    | JAcc _ i => JAcc denv i
    end.

Definition jwith_denv_text (t : jdenv * jmarkt) (denv : jdenv)
    : m_comp jm (jdenv * jmarkt) :=
  jret (denv, snd t).

(* The accumulator that carries another identifier; the one value of
   the seven other types. *)
Definition jwith_mark (dacc : jdacc) (i : jid) : m_comp jm jdacc :=
  jret
    match dacc with
    | JAcc denv _ => JAcc denv i
    end.

Definition jmake_one (u : unit) : m_comp jm jone := jret JThe.

(* THE LIST OF THE CALLS. A call of several arguments takes them as
   one value. *)
Definition jcall : Type := ccall joname jEl jo1name jEl1 jm.

Inductive jcalls : jcall -> Prop :=
| jc_find :
    jcalls
      (mk_ccall (c_pair (c_pair c_env c_id) (c_option c_bool)) c_ty
         (fun p => jfind (fst (fst p)) (snd (fst p)) (snd p)))
| jc_reify :
    jcalls
      (mk_ccall (c_pair (c_pair c_denv c_env) c_ty) c_answer
         (fun p => jreify (fst (fst p)) (snd (fst p)) (snd p)))
| jc_simple_var : jcalls (mk_ccall c_id c_id jsimple_var)
| jc_equal :
    jcalls
      (mk_ccall (c_pair c_id c_id) c_bool (fun p => jequal (fst p) (snd p)))
| jc_name_var : jcalls (mk_ccall c_id c_id jname_var)
| jc_type_kind : jcalls (mk_ccall c_ty c_bool jtype_kind)
| jc_alias :
    jcalls
      (mk_ccall (c_pair c_bool c_id) c_ty (fun p => jalias (fst p) (snd p)))
| jc_add_equation :
    jcalls
      (mk_ccall (c_pair (c_pair c_env c_id) c_ty) c_env
         (fun p => jadd_equation (fst (fst p)) (snd (fst p)) (snd p)))
| jc_create_simple : jcalls (mk_ccall c_id c_id jcreate_simple)
| jc_create_term :
    jcalls
      (mk_ccall (c_pair c_unit c_id) c_id
         (fun p => jcreate_term (fst p) (snd p)))
| jc_elements : jcalls (mk_ccall (c_list c_Z) (c_list c_Z) jelements)
| jc_pair_elements :
    jcalls
      (mk_ccall (c_list (c_pair c_Z c_Z)) (c_list (c_pair c_Z c_Z))
         jpair_elements)
| jc_imm : jcalls (mk_ccall (c_pair c_bool c_nat) c_ty jimm)
| jc_bottom : jcalls (mk_ccall c_bool c_ty jbottom)
| jc_lifts : jcalls (mk_ccall c_unit c_ty jlifts)
| jc_alias_simple : jcalls (mk_ccall c_ty (c_option c_id) jalias_simple)
| jc_bv_mode : jcalls (mk_ccall c_bvar c_bool jbv_mode)
| jc_bv_var : jcalls (mk_ccall c_bvar c_id jbv_var)
| jc_is_normal : jcalls (mk_ccall c_bool c_bool jis_normal)
| jc_da_denv : jcalls (mk_ccall c_acc c_denv jda_denv)
| jc_de_typing_env : jcalls (mk_ccall c_denv c_env jde_typing_env)
| jc_add_eq_var :
    jcalls
      (mk_ccall (c_pair (c_pair c_denv c_id) c_ty) c_denv
         (fun p => jadd_eq_var (fst (fst p)) (snd (fst p)) (snd p)))
| jc_with_denv :
    jcalls
      (mk_ccall (c_pair c_acc c_denv) c_acc
         (fun p => jwith_denv (fst p) (snd p)))
| jc_with_mark :
    jcalls
      (mk_ccall (c_pair c_acc c_id) c_acc
         (fun p => jwith_mark (fst p) (snd p)))
| jc_make_one : jcalls (mk_ccall c_unit c_one jmake_one).

(* THE STATES: reached by the list from the table that has the one
   variable. The seed, at that table: the identifier of the variable
   and the first accumulator. *)
Definition j0 : jstate := [EVar].

Definition jstart (s : jstate) : Prop := s = j0.

Definition jdenv0 : jdenv := JDenv true [].

Definition jacc0 : jdacc := JAcc jdenv0 (Jid 0).

Definition jseed0 (o : joname) (s : jstate) : jEl o -> Prop :=
  match o return jEl o -> Prop with
  | OId => fun v => s = j0 /\ v = Jid 0
  | OAcc => fun v => s = j0 /\ v = jacc0
  | _ => fun _ => False
  end.

Definition jseed (q : jocode) (s : jstate) : jEl_oc q -> Prop :=
  match q return jEl_oc q -> Prop with
  | oc0 _ _ o => jseed0 o s
  | oc1 _ _ _ _ => fun _ => False
  end.

Definition jstates : cstates joname jEl jo1name jEl1 jm :=
  creached_states jcalls jstart jseed.

Definition jok (s : jstate) : Prop := cstate jcalls jstart jseed s.

(* ======================================================================== *)
(* 3. What is reached is of the table                                       *)
(* ======================================================================== *)

Lemma jlen_snoc (s : jstate) (e : jrow) :
  length (s ++ [e]) = Datatypes.S (length s).
Proof.
  induction s as [ | a s IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma jlen_app_ge (s r : jstate) : length s <= length (s ++ r).
Proof. induction s as [ | a s IH]; cbn; lia. Qed.

Lemma jnth_app_lt (s r : jstate) (k : nat) :
  k < length s -> nth_error (s ++ r) k = nth_error s k.
Proof.
  revert k. induction s as [ | a s IH]; intros k H; cbn in H; [lia | ].
  destruct k as [ | k]; cbn; [reflexivity | apply IH; lia].
Qed.

Lemma jnth_snoc (s : jstate) (e : jrow) :
  nth_error (s ++ [e]) (length s) = Some e.
Proof. induction s as [ | a s IH]; cbn; [reflexivity | exact IH]. Qed.

Lemma jnth_some_lt (s : jstate) (k : nat) (e : jrow) :
  nth_error s k = Some e -> k < length s.
Proof.
  revert k. induction s as [ | a s IH]; intros k H.
  - destruct k; discriminate H.
  - destruct k as [ | k]; cbn in *; [lia | ]. apply IH in H. lia.
Qed.

Lemma jrow_eqb_eq (e1 e2 : jrow) : jrow_eqb e1 e2 = true -> e1 = e2.
Proof.
  destruct e1 as [d1 | ], e2 as [d2 | ]; cbn; intro H;
    try discriminate H; [ | reflexivity].
  rewrite (descr_eqb_eq d1 d2 H). reflexivity.
Qed.

Lemma jrow_eqb_refl (e : jrow) : jrow_eqb e e = true.
Proof. destruct e; cbn; [apply descr_eqb_refl | reflexivity]. Qed.

Lemma jindex_some (e : jrow) (s : jstate) (i : nat) :
  jindex e s = Some i -> nth_error s i = Some e.
Proof.
  revert i. induction s as [ | x s IH]; intros i H; cbn in H;
    [discriminate H | ].
  destruct (jrow_eqb e x) eqn:E.
  - injection H as <-. rewrite (jrow_eqb_eq e x E). reflexivity.
  - destruct (jindex e s) as [j | ]; [ | discriminate H].
    injection H as <-. exact (IH j eq_refl).
Qed.

Lemma jindex_none (e : jrow) (s : jstate) : jindex e s = None -> ~ In e s.
Proof.
  induction s as [ | x s IH]; cbn; intros H Hin; [exact Hin | ].
  destruct (jrow_eqb e x) eqn:E; [discriminate H | ].
  destruct (jindex e s) as [j | ] eqn:Ej; [discriminate H | ].
  destruct Hin as [-> | Hin];
    [rewrite jrow_eqb_refl in E; discriminate E | exact (IH eq_refl Hin)].
Qed.

Lemma jnodup_snoc (s : jstate) (e : jrow) :
  NoDup s -> ~ In e s -> NoDup (s ++ [e]).
Proof.
  induction s as [ | a s IH]; cbn; intros Hnd Hin.
  - constructor; [intros [] | constructor].
  - inversion Hnd as [ | a' s' Ha Hs]; subst. constructor.
    + intro H. apply in_app_or in H as [H | [H | []]]; [exact (Ha H) | ].
      apply Hin. left. symmetry. exact H.
    + apply IH; [exact Hs | ]. intro H. apply Hin. right. exact H.
Qed.

Lemma all_impl {A : Type} (P Q : A -> Prop) (l : list A) :
  (forall a : A, P a -> Q a) -> all P l -> all Q l.
Proof.
  intro H. induction l as [ | a l IH]; cbn; [intros _; exact I | ].
  intros [Ha Hl]. split; [exact (H a Ha) | exact (IH Hl)].
Qed.

(* WHAT HOLDS OF EVERY OPAQUE VALUE REACHED: an identifier is an index
   of the table; an alias is of such an identifier; the typing
   environment of an environment has such identifiers and types; the
   environment of an accumulator is such, and the identifier that it
   carries is an index of the table. *)
Definition jid_in (s : jstate) (i : jid) : Prop :=
  match i with
  | Jid n => n < length s
  end.

Definition jty_in (s : jstate) (ty : jty) : Prop :=
  match ty with
  | JAlias _ v => jid_in s v
  | _ => True
  end.

Definition jenv_in (s : jstate) (te : jenv) : Prop :=
  all (fun p : jid * jty => jid_in s (fst p) /\ jty_in s (snd p)) te.

Definition jdenv_in (s : jstate) (denv : jdenv) : Prop :=
  match denv with
  | JDenv _ te => jenv_in s te
  end.

Definition jinv0 (o : joname) (s : jstate) : jEl o -> Prop :=
  match o return jEl o -> Prop with
  | OId => jid_in s
  | OTy => jty_in s
  | ODenv => jdenv_in s
  | OAcc =>
    fun d =>
      match d with
      | JAcc denv i => jdenv_in s denv /\ jid_in s i
      end
  | OOne => fun _ => True
  end.

Definition jinv (q : jocode) (s : jstate) : jEl_oc q -> Prop :=
  match q return jEl_oc q -> Prop with
  | oc0 _ _ o => jinv0 o s
  | oc1 _ _ _ _ => fun _ => False
  end.

Definition jextends (s s' : jstate) : Prop := exists r : jstate, s' = s ++ r.

Lemma jextends_refl (s : jstate) : jextends s s.
Proof. exists []. rewrite app_nil_r. reflexivity. Qed.

Lemma jid_in_lasts (s r : jstate) (i : jid) : jid_in s i -> jid_in (s ++ r) i.
Proof. destruct i as [n]. cbn. pose proof (jlen_app_ge s r). lia. Qed.

Lemma jty_in_lasts (s r : jstate) (ty : jty) :
  jty_in s ty -> jty_in (s ++ r) ty.
Proof.
  destruct ty as [d | k v | k | ]; cbn; try (intros _; exact I).
  apply jid_in_lasts.
Qed.

Lemma jenv_in_lasts (s r : jstate) (te : jenv) :
  jenv_in s te -> jenv_in (s ++ r) te.
Proof.
  unfold jenv_in. apply all_impl. intros p [H1 H2].
  split; [exact (jid_in_lasts s r _ H1) | exact (jty_in_lasts s r _ H2)].
Qed.

Lemma jinv_lasts (q : jocode) (s s' : jstate) (v : jEl_oc q) :
  jinv q s v -> jextends s s' -> jinv q s' v.
Proof.
  intros H [r ->]. destruct q as [o | o a]; [ | destruct o].
  destruct o; cbn in *.
  - exact (jid_in_lasts s r v H).
  - exact (jty_in_lasts s r v H).
  - destruct v as [flag te]. exact (jenv_in_lasts s r te H).
  - destruct v as [[flag te] i]. destruct H as [H1 H2].
    split; [exact (jenv_in_lasts s r te H1) | exact (jid_in_lasts s r i H2)].
  - exact I.
Qed.

Ltac jsame Hnd :=
  split; [exact Hnd | split; [exact (jextends_refl _) | ]].

(* Each call of the list keeps it, and adds no entry twice. *)
Lemma jcalls_keep_jinv (c : jcall) :
  jcalls c ->
  forall (x : El jEl jEl1 (ccall_in c)) (n : nat) (s : jstate),
    NoDup s -> held_c jinv (ccall_in c) s x ->
    match m_run jm _ (ccall_run c x) n s with
    | GReturned r s' =>
      NoDup s' /\ jextends s s' /\ held_c jinv (ccall_out c) s' r
    | GRaised _ s' => NoDup s' /\ jextends s s'
    | GOut_of_fuel => True
    end.
Proof.
  intro Hc.
  destruct Hc; intros x n s Hnd Hx; cbn in *.
  - (* the find *)
    unfold jfind. destruct (snd x) as [[ | ] | ]; cbn; [ | exact I | exact I].
    jsame Hnd. exact I.
  - (* the reification *)
    destruct x as [[denv te] ty]. cbn in *. destruct Hx as [_ Hty].
    unfold jreify. destruct ty as [d | k v | k | ].
    + destruct (jindex (ECst d) s) as [i | ] eqn:E; cbn.
      * jsame Hnd. exact (jnth_some_lt s i _ (jindex_some _ _ _ E)).
      * split; [exact (jnodup_snoc s _ Hnd (jindex_none _ _ E)) | ].
        split; [exists [ECst d]; reflexivity | ].
        rewrite jlen_snoc. lia.
    + destruct (jat s v) as [e | ] eqn:Ee;
        [destruct (jflag denv && Bool.eqb k (jrow_kind e)) | ]; cbn;
        jsame Hnd; first [exact Hty | exact I].
    + cbn. jsame Hnd. exact I.
    + cbn. jsame Hnd. exact I.
  - (* the simple of a variable *)
    unfold jsimple_var. destruct (jat s x) as [[d | ] | ]; cbn;
      [exact I | | exact I].
    jsame Hnd. exact Hx.
  - (* the equality *)
    jsame Hnd. exact I.
  - (* the name of a variable *)
    unfold jname_var. destruct (jat s x) as [[d | ] | ]; cbn;
      [exact I | | exact I].
    jsame Hnd. exact Hx.
  - (* the kind of a type *)
    jsame Hnd. exact I.
  - (* the alias *)
    jsame Hnd. exact (proj2 Hx).
  - (* the equation *)
    destruct x as [[te nm] ty]. cbn in *. destruct Hx as [[Hte Hnm] Hty].
    jsame Hnd. split; [split; [exact Hnm | exact Hty] | exact Hte].
  - (* the term of a simple *)
    jsame Hnd. exact Hx.
  - (* the simplified term *)
    jsame Hnd. exact (proj2 Hx).
  - (* the elements *)
    jsame Hnd. exact Hx.
  - jsame Hnd. exact Hx.
  - (* the type of an immediate *)
    jsame Hnd. exact I.
  - (* the type with no value *)
    jsame Hnd. exact I.
  - (* the type that the toy does not read *)
    jsame Hnd. exact I.
  - (* the simple of an alias *)
    jsame Hnd. destruct x as [d | k v | k | ]; cbn; first [exact Hx | exact I].
  - (* the name mode of a bound variable *)
    jsame Hnd. exact I.
  - (* the variable of a bound variable *)
    jsame Hnd. exact (proj1 Hx).
  - (* whether a name mode is the normal one *)
    jsame Hnd. exact I.
  - (* the environment of an accumulator *)
    destruct x as [denv i]. cbn in *. jsame Hnd. exact (proj1 Hx).
  - (* the typing environment of an environment *)
    destruct x as [flag te]. cbn in *. jsame Hnd. exact Hx.
  - (* the equation on a variable *)
    destruct x as [[denv v] ty]. cbn in *. destruct Hx as [[Hd Hv] Hty].
    unfold jadd_eq_var. destruct (jat s v) as [[d | ] | ]; cbn;
      [exact I | | exact I].
    jsame Hnd. destruct denv as [flag te]. cbn in *.
    split; [split; [exact Hv | exact Hty] | exact Hd].
  - (* the accumulator with another environment *)
    destruct x as [[d0 i] denv]. cbn in *. destruct Hx as [[_ Hi] Hd].
    jsame Hnd. split; [exact Hd | exact Hi].
  - (* the accumulator that carries another identifier *)
    destruct x as [[denv i0] i]. cbn in *. destruct Hx as [[Hd _] Hi].
    jsame Hnd. split; [exact Hd | exact Hi].
  - (* the one value *)
    jsame Hnd. exact I.
Qed.

Definition joint_invariant_statement : Prop :=
  (forall (q : jocode) (s : jstate) (v : jEl_oc q),
     creached jcalls jstart jseed q s v -> jinv q s v)
  /\ (forall s : jstate, jok s -> NoDup s)
  /\ (forall s s' : jstate,
        cafter jcalls jstart jseed s s' -> jextends s s').

Theorem joint_invariant : joint_invariant_statement.
Proof.
  apply
    (creached_invariant joname jEl jo1name jEl1 jm jcalls jstart jseed jinv
       (fun s => NoDup s) jextends).
  - exact jextends_refl.
  - intros s1 s2 s3 [r1 ->] [r2 ->]. exists (r1 ++ r2).
    rewrite app_assoc. reflexivity.
  - exact jinv_lasts.
  - intros s Hs. unfold jstart in Hs. subst s.
    constructor; [intros [] | constructor].
  - intros q s v Hseed. destruct q as [o | o a]; [ | destruct Hseed].
    destruct o; cbn in *.
    + destruct Hseed as [-> ->]. cbn. lia.
    + destruct Hseed.
    + destruct Hseed.
    + destruct Hseed as [-> ->]. cbn. split; [exact I | lia].
    + destruct Hseed.
  - intros c x n s Hc Hnd Hx. exact (jcalls_keep_jinv c Hc x n s Hnd Hx).
Qed.

(* ======================================================================== *)
(* 4. The laws of the states                                                *)
(* ======================================================================== *)

Lemma jat_app (s r : jstate) (i : jid) (e : jrow) :
  jat s i = Some e -> jat (s ++ r) i = Some e.
Proof.
  destruct i as [n]. cbn. intro H.
  rewrite (jnth_app_lt s r n (jnth_some_lt s n e H)). exact H.
Qed.

Lemma jat_keep (s r : jstate) (i : jid) :
  jid_in s i -> jat (s ++ r) i = jat s i.
Proof. destruct i as [n]. cbn. intro H. exact (jnth_app_lt s r n H). Qed.

(* At a reached state, a held identifier is an index of the table, a
   held alias is of such an identifier, and the identifier that a held
   accumulator carries is such. *)
Lemma jheld_id_in (s : jstate) (v : jid) :
  jok s -> cheld jstates c_id s v -> jid_in s v.
Proof.
  intros Hok H. exact (proj1 joint_invariant (oc0 _ _ OId) s v (H Hok)).
Qed.

Lemma jheld_ty_in (s : jstate) (ty : jty) :
  jok s -> cheld jstates c_ty s ty -> jty_in s ty.
Proof.
  intros Hok H. exact (proj1 joint_invariant (oc0 _ _ OTy) s ty (H Hok)).
Qed.

Lemma jheld_acc_in (s : jstate) (denv : jdenv) (i : jid) :
  jok s -> cheld jstates c_acc s (JAcc denv i) -> jid_in s i.
Proof.
  intros Hok H.
  exact (proj2 (proj1 joint_invariant (oc0 _ _ OAcc) s _ (H Hok))).
Qed.

(* A state after another is the same, or the earlier one is reached
   and the later table extends the earlier. *)
Lemma jstays_cases (s s' : jstate) :
  cstays jstates s s' ->
  s' = s \/ (jok s /\ exists r : jstate, s' = s ++ r).
Proof.
  intro H.
  destruct
    (cafter_same_or_reached joname jEl jo1name jEl1 jm jcalls jstart jseed
       s s' H)
    as [-> | Hs]; [left; reflexivity | right].
  split; [exact Hs | exact (proj2 (proj2 joint_invariant) s s' H)].
Qed.

(* What a call of the list keeps, where it returns. *)
Lemma jkeeps (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> jok s -> cheld jstates (ccall_in c) s x ->
  m_run jm _ (ccall_run c x) n s = GReturned r s' ->
  jok s' /\ cheld jstates (ccall_out c) s' r /\ cgrows jstates s s'
  /\ cstays jstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps joname jEl jo1name jEl1 jm jcalls jstart jseed c x
       Hc n s Hok Hx)
    as H.
  unfold gwp in H. rewrite E in H. exact H.
Qed.

(* The simple of a held alias is held; the environment of a held
   accumulator is held; the typing environment of a held environment
   is held. Each by a call of the list. *)
Lemma jalias_part_held (s : jstate) (k : bool) (v : jid) :
  jok s -> cheld jstates c_ty s (JAlias k v) -> cheld jstates c_id s v.
Proof.
  intros Hok H.
  exact
    (proj1
       (proj2
          (jkeeps (mk_ccall c_ty (c_option c_id) jalias_simple) (JAlias k v)
             0 s s (Some v) jc_alias_simple Hok H eq_refl))).
Qed.

Lemma jdenv_part_held (s : jstate) (denv : jdenv) (i : jid) :
  jok s -> cheld jstates c_acc s (JAcc denv i) -> cheld jstates c_denv s denv.
Proof.
  intros Hok H.
  exact
    (proj1
       (proj2
          (jkeeps (mk_ccall c_acc c_denv jda_denv) (JAcc denv i) 0 s s denv
             jc_da_denv Hok H eq_refl))).
Qed.

Lemma jenv_part_held (s : jstate) (flag : bool) (te : jenv) :
  jok s -> cheld jstates c_denv s (JDenv flag te) -> cheld jstates c_env s te.
Proof.
  intros Hok H.
  exact
    (proj1
       (proj2
          (jkeeps (mk_ccall c_denv c_env jde_typing_env) (JDenv flag te) 0 s
             s te jc_de_typing_env Hok H eq_refl))).
Qed.

Definition joint_state_laws_statement : Prop :=
  gstate_laws joname jEl jo1name jEl1 jm c_acc c_env c_ty c_id c_bvar c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_bool jstates jreadings jnum jtc
    cr_toy jtn jnr jalias jelements jpair_elements.

Theorem joint_state_laws : joint_state_laws_statement.
Proof.
  constructor.
  - (* A held simple reads the same later. *)
    intros s s' v Hst Hv.
    destruct (jstays_cases s s' Hst) as [-> | [Hok [r ->]]]; [reflexivity | ].
    cbn. unfold jread_simple.
    rewrite (jat_keep s r v (jheld_id_in s v Hok Hv)). reflexivity.
  - (* A held type reads the same later. *)
    intros s s' t Hst Ht.
    destruct (jstays_cases s s' Hst) as [-> | [Hok [r ->]]]; [reflexivity | ].
    pose proof (jheld_ty_in s t Hok Ht) as Hin.
    destruct t as [d | k v | k | ]; cbn; try reflexivity.
    unfold jread_simple. rewrite (jat_keep s r v Hin). reflexivity.
  - intros s s' te tenv _ _. split; intro H; exact H.
  - (* The type of the variable is of the accumulator. *)
    intros s s' dacc x _ _. reflexivity.
  - (* THE TYPE OF THE VARIABLE IS HELD, at a state with [ok]: it is in
       the typing environment of the environment of the accumulator. *)
    intros s dacc x ty Hok [Hd _] Hread.
    destruct dacc as [[flag te] i]. cbn in Hread.
    destruct te as [ | p te]; [discriminate Hread | ].
    injection Hread as <-.
    pose proof (jdenv_part_held s _ i Hok Hd) as H1.
    pose proof (jenv_part_held s flag _ Hok H1) as H2.
    exact (proj2 (proj1 H2)).
  - (* A number, a set of numbers and a set of pairs read as
       themselves at every state. *)
    intros s s' _.
    split; [intros i _; split; [reflexivity | split; intro H; exact H] | ].
    split; intros l _; reflexivity.
  - intros s s' dacc tenv _ _. split; intro H; exact H.
  - (* A constant is read through the view of the constants. *)
    intros s v c _ _. unfold greads_at, cr_toy. cbn. unfold jread_simple.
    destruct (jat s v) as [[d | ] | ]; cbn.
    + split.
      * intro H. injection H as <-. exists d. split; reflexivity.
      * intros [d' [H ->]]. injection H as <-. reflexivity.
    + split; [discriminate | intros [d' [H _]]; discriminate].
    + split; [discriminate | intros [d' [H _]]; discriminate].
  - (* The view of the constants follows the states. *)
    intros s s' Hst i d H.
    destruct (proj2 (proj2 joint_invariant) s s' Hst) as [r ->]. cbn in *.
    destruct (jat s i) as [e | ] eqn:E; [ | discriminate H].
    rewrite (jat_app s r i e E). exact H.
  - (* The view of the names follows the states. *)
    intros s s' Hst i d H.
    destruct (proj2 (proj2 joint_invariant) s s' Hst) as [r ->]. cbn in *.
    destruct (jat s i) as [e | ] eqn:E; [ | discriminate H].
    rewrite (jat_app s r i e E). exact H.
  - (* A variable is read through the view of the names. *)
    intros s v x _ _. unfold greads_at, jnr. cbn. unfold jread_simple.
    destruct (jat s v) as [[d | ] | ]; cbn.
    + split; [discriminate | intros [u [H _]]; discriminate].
    + split.
      * intro H. injection H as <-. exists tt. split; reflexivity.
      * intros [u [_ ->]]. reflexivity.
    + split; [discriminate | intros [u [H _]]; discriminate].
  - intros s nums _ _. exists 0. reflexivity.
  - intros s ps _ _. exists 0. reflexivity.
  - (* One identifier for a name: the table has no entry twice. *)
    intros s i1 i2 x Hok [u1 [H1 _]] [u2 [H2 _]].
    pose proof (proj1 (proj2 joint_invariant) s Hok) as Hnd.
    destruct i1 as [n1], i2 as [n2]. cbn in *.
    destruct (nth_error s n1) as [[d | ] | ] eqn:Hn1; try discriminate.
    destruct (nth_error s n2) as [[d | ] | ] eqn:Hn2; try discriminate.
    f_equal. apply (proj1 (NoDup_nth_error s) Hnd).
    + apply nth_error_Some. rewrite Hn1. discriminate.
    + rewrite Hn1, Hn2. reflexivity.
  - (* An alias has as its reading the alias of the reading of its simple. *)
    intros k v n s _ _. unfold gwp. cbn. intros m ty_m H1 H2.
    rewrite H1 in H2. cbn in H2. injection H2 as <-.
    destruct k; reflexivity.
Qed.

(* A VARIABLE HELD READS THE SAME AT A STATE AFTER. *)
Definition joint_variable_follows_statement : Prop :=
  @creading_follows joname jEl jo1name jEl1 jm jstates c_id _ jvar.

Theorem joint_variable_follows : joint_variable_follows_statement.
Proof.
  intros s s' v Hst Hv.
  destruct (jstays_cases s s' Hst) as [-> | [Hok [r ->]]]; [reflexivity | ].
  unfold jvar. rewrite (jat_keep s r v (jheld_id_in s v Hok Hv)).
  reflexivity.
Qed.

(* THE NINE FORMS OF THE LAW "THE TEXT OF A VALUE HELD IS HELD" AT THE
   TOY. The text of an accumulator, read at a state, has its
   environment, which is held where the accumulator is, by the call of
   the list that answers it; its other part holds no opaque value.
   The text of an environment has its typing environment, held where
   the environment is, by the call of the list that answers it. For
   the seven other texts (of a record of uses of continuations, of
   its two parts, of the two accumulators of the way up, of a
   shortcut and of a rewrite) the toy has one type of one value,
   whose text is itself: the seven forms say of that value only that
   it is held where it is held. *)
Definition jcue_text : jstate -> jone -> jone := jone_text.
Definition jcu_text : jstate -> jone -> jone := jone_text.
Definition jocu_text : jstate -> jone -> jone := jone_text.
Definition jua_text : jstate -> jone -> jone := jone_text.
Definition jue_text : jstate -> jone -> jone := jone_text.
Definition jcs_text : jstate -> jone -> jone := jone_text.
Definition jacr_text : jstate -> jone -> jone := jone_text.

#[local] Abbreviation jreading_held :=
  (@creading_held joname jEl jo1name jEl1 jm jstates).

Definition joint_text_held_statement : Prop :=
  jreading_held c_acc c_datext jda_text
  /\ jreading_held c_denv c_detext jde_text
  /\ jreading_held c_one c_one jcue_text
  /\ jreading_held c_one c_one jcu_text
  /\ jreading_held c_one c_one jocu_text
  /\ jreading_held c_one c_one jua_text
  /\ jreading_held c_one c_one jue_text
  /\ jreading_held c_one c_one jcs_text
  /\ jreading_held c_one c_one jacr_text.

Theorem joint_text_held : joint_text_held_statement.
Proof.
  split.
  { intros s dacc Hok Hd. destruct dacc as [denv i].
    split; [exact (jdenv_part_held s denv i Hok Hd) | ].
    cbn. destruct (jmark s i) as [[b n] | ]; cbn;
      [split; exact I | exact I]. }
  split.
  { intros s denv Hok Hd. destruct denv as [flag te].
    split; [exact I | exact (jenv_part_held s flag te Hok Hd)]. }
  repeat split; intros s x _ H; exact H.
Qed.

(* THE TEXT OF AN ACCUMULATOR HELD FOLLOWS THE STATES: the identifier
   that it carries is an index of the table, whose entry is kept. The
   text of an environment is of the value. *)
Definition joint_text_follows_statement : Prop :=
  @creading_follows joname jEl jo1name jEl1 jm jstates c_acc _ jda_text
  /\ @creading_follows joname jEl jo1name jEl1 jm jstates c_denv _ jde_text.

Theorem joint_text_follows : joint_text_follows_statement.
Proof.
  split.
  - intros s s' dacc Hst Hd.
    destruct (jstays_cases s s' Hst) as [-> | [Hok [r ->]]]; [reflexivity | ].
    destruct dacc as [denv i]. cbn. unfold jmark.
    rewrite (jat_keep s r i (jheld_acc_in s denv i Hok Hd)). reflexivity.
  - intros s s' denv _ _. reflexivity.
Qed.

(* ======================================================================== *)
(* 5. The claims, of the same states and readings                           *)
(* ======================================================================== *)

(* THE SIX CLAIMS OF THE REIFICATION. *)
Definition joint_reification_ok_statement : Prop :=
  greification_ok joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty c_id
    c_bvar c_id c_bool c_denv c_answer c_id c_unit c_id jreadings jvar
    kind_of_toy jtc cr_toy JSimple JInvalid (fun v : jid => v)
    (fun term sn : jid => sn = term) jreify jsimple_var jequal jalias
    jcreate_simple jcreate_term.

Theorem joint_reification_ok : joint_reification_ok_statement.
Proof.
  split.
  - (* The reification. *)
    intros denv te ty tenv t fuel s Hok Hheld. destruct Hheld as [_ Hty].
    unfold gwp. cbn. unfold JSimple, JLift, JCannot, JInvalid.
    destruct ty as [d | k v | k | ].
    + (* One immediate. *)
      cbn. destruct (jindex (ECst d) s) as [i | ] eqn:E; cbn.
      * (* The table has its constant. *)
        pose proof (jindex_some _ _ _ E) as Hi.
        intros -> Ht _. injection Ht as <-.
        split; [ | intro H; discriminate H].
        intros v Hv. injection Hv as <-.
        exists (Const (const_of_descr d)).
        split.
        { right. exists d, (const_of_descr d). cbn. rewrite Hi.
          split; [reflexivity | split; reflexivity]. }
        split; [reflexivity | ].
        split.
        { exact
            (eq_trans (kind_of_const_descr d) (eq_sym (kind_of_descr d))). }
        exact (only_the_constant tenv0 d).
      * (* THE MAKER: the constant is added and the new identifier is
           answered; it reads through the table of the state after. *)
        intros -> Ht _. injection Ht as <-.
        split; [ | intro H; discriminate H].
        intros v Hv. injection Hv as <-.
        exists (Const (const_of_descr d)).
        split.
        { right. exists d, (const_of_descr d). cbn.
          rewrite (jnth_snoc s (ECst d)).
          split; [reflexivity | split; reflexivity]. }
        split; [reflexivity | ].
        split.
        { exact
            (eq_trans (kind_of_const_descr d) (eq_sym (kind_of_descr d))). }
        exact (only_the_constant tenv0 d).
    + (* An alias: its simple, held before. *)
      cbn. destruct (jat s v) as [e | ] eqn:Ee; cbn;
        [ | intros _ _ _; split; intros; discriminate].
      destruct (jflag denv && Bool.eqb k (jrow_kind e)) eqn:Eb; cbn;
        [ | intros _ _ _; split; intros; discriminate].
      apply andb_prop in Eb as [_ Ekk]. apply Bool.eqb_prop in Ekk.
      subst k. intros -> Ht _. split; [ | intro H; discriminate H].
      intros v0 Hv. injection Hv as <-.
      unfold jread_simple in Ht. rewrite Ee in Ht. cbn in Ht.
      injection Ht as <-. exists (jread_entry e).
      split.
      { left. split; [exact (jalias_part_held s _ v Hok Hty) | ].
        cbn. unfold jread_simple. rewrite Ee. reflexivity. }
      rewrite kind_of_alias.
      destruct e as [d | ]; cbn.
      * split; [reflexivity | ].
        split; [exact (kind_of_const_descr d) | ].
        exact (only_the_alias tenv0 _ _).
      * split; [exact variable_in_terms | ].
        split; [exact variable_of_kind | ].
        exact (only_the_alias tenv0 Value (Var sum_variable)).
    + (* No value. *)
      cbn. intros -> Ht _. split; [intros v H; discriminate H | ].
      intros _. injection Ht as <-. intros statics valuation v _.
      exact (bottom_satisfied statics valuation v _).
    + (* The type that the toy does not read. *)
      cbn. intros _ Ht _. discriminate Ht.
  - (* The simple of a variable. *)
    intros v fuel s _ _. unfold gwp. cbn -[jat].
    unfold jsimple_var, jvar, jread_simple.
    destruct (jat s v) as [[d | ] | ] eqn:E; try exact I.
    cbn -[jat]. rewrite E. reflexivity.
  - (* The equality of a simple and itself. *)
    intros a fuel s _ _. unfold gwp. cbn.
    destruct (jat s a) as [e | ];
      [apply jrow_eqb_refl | destruct a; apply Nat.eqb_refl].
  - (* The alias of a simple. *)
    intros k v s_m fuel s _ _. unfold gwp. cbn. intro Hv. rewrite Hv.
    reflexivity.
  - (* The term of a simple. *)
    intros v fuel s _ _. reflexivity.
  - (* The simplified term. *)
    intros mw term fuel s _ _. reflexivity.
Qed.

(* THE NAME OF A VARIABLE AND THE KIND OF A TYPE: the two claims of
   the shared file (SimplifyNameKindMachineSpec.v), at the toy. *)
Definition joint_name_kind_claims_statement : Prop :=
  gname_kind_claims joname jEl jo1name jEl1 jm jstates c_ty c_id c_bool
    jreadings jtn jnmr jvar kind_of_toy jname_var jtype_kind.

Theorem joint_name_kind_claims : joint_name_kind_claims_statement.
Proof.
  split.
  - (* The name of the variable, through the view of the names. *)
    intros v fuel s _ _. unfold gwp. cbn -[jat]. unfold jname_var.
    destruct (jat s v) as [[d | ] | ] eqn:E; try exact I.
    exists tt. split.
    + cbn -[jat]. rewrite E. reflexivity.
    + unfold jnmr, jvar. rewrite E. reflexivity.
  - (* The kind of a type. *)
    intros ty ty_m fuel s _ _. unfold gwp. cbn. intro Ht.
    destruct ty as [d | k v | k | ]; cbn in *.
    + injection Ht as <-. symmetry. apply kind_of_descr.
    + destruct (jread_simple s v); [ | discriminate Ht].
      injection Ht as <-. symmetry. apply kind_of_alias.
    + injection Ht as <-. symmetry. apply kind_of_bottom.
    + discriminate Ht.
Qed.

(* THE CLAIM OF THE ADDING OF AN EQUATION: a new environment, which
   has the readings of the one given. *)
Definition joint_equation_claims_statement : Prop :=
  gequation_claims joname jEl jo1name jEl1 jm jstates c_env c_id c_ty
    jreadings jtn jnmr jadd_equation.

Theorem joint_equation_claims : joint_equation_claims_statement.
Proof.
  split.
  intros te nm ty tenv n t fuel s _ _. unfold gwp. cbn.
  unfold gequation_asked. cbn. intros (-> & _ & _ & _ & _). exists tenv0.
  split; [reflexivity | ]. split; [ | intro s0; reflexivity].
  intros statics valuation w _ Hsat Htags _ _ _. exists valuation.
  split; [intros x _; reflexivity | ]. split; assumption.
Qed.

(* THE FOUR CLAIMS OF TEXT, in their two groups. The two of a value
   (the group of the shared file SimplifyValueTextsMachineSpec.v): the
   environment of an accumulator is the environment of its text READ
   AT ANY STATE (the text reads the state in its other part; its
   environment is of the value); the typing environment of an
   environment is that of its text. *)
Definition joint_value_text_claims_statement : Prop :=
  gvalue_text_claims jm jda_text jtext_denv jde_te jda_denv jde_typing_env.

Theorem joint_value_text_claims : joint_value_text_claims_statement.
Proof.
  split.
  - intros sx dacc n s. destruct dacc as [denv i]. reflexivity.
  - intros sx denv n s. destruct denv as [flag te]. reflexivity.
Qed.

(* The two of a declared call and its text (the group of
   SimplifyReifyBindsMachineSpec.v). *)
Definition joint_text_claims_statement : Prop :=
  greify_text_claims jm jda_text jde_text jadd_eq_var jadd_eq_var_text
    jwith_denv jwith_denv_text.

Theorem joint_text_claims : joint_text_claims_statement.
Proof.
  split.
  - intros sx denv v ty n s. destruct denv as [flag te]. cbn.
    unfold jadd_eq_var, jadd_eq_var_text, jbind, jname_var.
    destruct (jat s v) as [[d | ] | ]; reflexivity.
  - intros sx dacc denv n s. destruct dacc as [d0 i]. reflexivity.
Qed.

(* ======================================================================== *)
(* 6. Every call keeps the states; the laws of what is held                 *)
(* ======================================================================== *)

Definition joint_calls_keep_statement : Prop :=
  forall (c : jcall) (x : El jEl jEl1 (ccall_in c)),
    jcalls c ->
    ccall_keeps jstates (ccall_in c) (ccall_out c) x (ccall_run c x).

Theorem joint_calls_keep : joint_calls_keep_statement.
Proof.
  exact (creached_call_keeps joname jEl jo1name jEl1 jm jcalls jstart jseed).
Qed.

Definition joint_held_laws_statement : Prop :=
  forall s : jstate,
    cheld jstates c_unit s tt
    /\ (forall b : bool, cheld jstates c_bool s b)
    /\ (forall n : nat, cheld jstates c_nat s n)
    /\ (forall z : Z, cheld jstates c_Z s z)
    /\ (forall (a b : jcode) (p : El jEl jEl1 (c_pair a b)),
          cheld jstates (c_pair a b) s p
          <-> cheld jstates a s (fst p) /\ cheld jstates b s (snd p))
    /\ (forall a : jcode, cheld jstates (c_list a) s (@nil (El jEl jEl1 a)))
    /\ (forall (a : jcode) (x : El jEl jEl1 a) (l : list (El jEl jEl1 a)),
          cheld jstates (c_list a) s (x :: l)
          <-> cheld jstates a s x /\ cheld jstates (c_list a) s l)
    /\ (forall a : jcode,
          cheld jstates (c_option a) s (@None (El jEl jEl1 a)))
    /\ (forall (a : jcode) (x : El jEl jEl1 a),
          cheld jstates (c_option a) s (Some x) <-> cheld jstates a s x)
    /\ cstays jstates s s
    /\ (forall s2 s3 : jstate,
          cstays jstates s s2 -> cstays jstates s2 s3 ->
          cstays jstates s s3).

Theorem joint_held_laws : joint_held_laws_statement.
Proof.
  intro s.
  split; [exact I | ].
  split; [intro b; exact I | ].
  split; [intro n; exact I | ].
  split; [intro z; exact I | ].
  split; [intros a b p; split; intro H; exact H | ].
  split; [intro a; exact I | ].
  split; [intros a x l; split; intro H; exact H | ].
  split; [intro a; exact I | ].
  split; [intros a x; split; intro H; exact H | ].
  split.
  { exact (cafter_refl joname jEl jo1name jEl1 jm jcalls jstart jseed s). }
  intros s2 s3.
  exact (cafter_trans joname jEl jo1name jEl1 jm jcalls jstart jseed s s2 s3).
Qed.

(* ======================================================================== *)
(* 7. The premises on the calls, at the same calls and readings             *)
(* ======================================================================== *)

(* THE TWO NESTS AND THE READING OF THE BOUND VARIABLE, at the calls,
   the codes, the states and the readings of the claims above. *)
Definition janswer_binds_calls (te0 : jenv) (mode : bool) (v : jid)
    (ty : jty) (allow_lifting : bool) (answer : janswer) (s0 : jstate)
    : Prop :=
  ganswer_binds_calls joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty
    c_id c_bvar c_id c_id c_bool c_answer c_bool jreadings janswer_case
    jname_var jis_normal jsimple_var jequal jtype_kind jalias jadd_equation
    te0 mode v ty allow_lifting answer s0.

Definition jbinds_calls (dacc : jdacc) (x : jbvar) (kind : bool)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s0 : jstate) : Prop :=
  greify_binds_calls joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty c_id
    c_bvar c_id c_id c_bool c_denv c_answer c_bool jreadings unit jtn jnmr
    kind_of_toy jacc_te janswer_case jbv_mode jbv_var jda_denv jname_var
    jde_typing_env jfind jreify jis_normal jsimple_var jequal jtype_kind
    jalias jadd_equation dacc x kind allow_lifting tenv1 x_m s0.

Definition jdoes_not_lift_calls (dacc : jdacc) (x : jbvar) (kind : bool)
    (allow_lifting : bool) (s0 : jstate) : Prop :=
  greify_does_not_lift_calls joname jEl jo1name jEl1 jm jstates c_acc c_env
    c_ty c_id c_bvar c_id c_id c_bool c_denv c_answer c_bool janswer_case
    jbv_mode jbv_var jda_denv jname_var jde_typing_env jfind jreify
    jis_normal dacc x kind allow_lifting s0.

Definition jbound_var_reads (x : jbvar) (x_m : variable) (s0 : jstate)
    : Prop :=
  gbound_variable_var_reads joname jEl jo1name jEl1 jm jstates c_bvar c_id
    jbv_var jvar x x_m s0.

(* The model's environment of the toy is kept by itself. *)
Lemma jtenv0_kept : typing_env_kept tenv0 tenv0.
Proof.
  split; [exact tenv0_fits | ]. split; [auto | split; auto].
Qed.

(* Of an answer that is a simple: the simple of the variable, the
   equality, and, where it answers false, the kind, the alias, the
   name and the equation, whose environments read as one environment
   of the model. *)
Lemma jsimple_binds (te0 : jenv) (mode : bool) (v : jid) (ty : jty)
    (allow_lifting : bool) (j : jid) (s0 : jstate) :
  janswer_binds_calls te0 mode v ty allow_lifting (JSimple j) s0.
Proof.
  unfold janswer_binds_calls, ganswer_binds_calls. cbn.
  intros n1 s1 _ _ _. unfold gwp. cbn. unfold jsimple_var.
  destruct (jat s1 v) as [[d | ] | ]; try exact I.
  intros n2 s2 _ _ _. unfold gwp. cbn. intros _.
  unfold galias_equation_keeps_calls.
  intros n3 s3 _ _ _. unfold gwp. cbn.
  intros n4 s4 _ _ _. unfold gwp. cbn.
  intros n5 s5 _ _ _. unfold gwp. cbn. unfold jname_var.
  destruct (jat s5 v) as [[d | ] | ]; try exact I.
  unfold gequation_keeps_calls.
  intros n6 s6 _ _ _. unfold gwp. cbn. intros tenv tenv' -> ->.
  exact jtenv0_kept.
Qed.

(* AT THE TOY THE NEST OF THE THEOREM HOLDS OF EVERY ACCUMULATOR, BOUND
   VARIABLE, KIND AND FLAG, OF EVERY ENVIRONMENT AND VARIABLE OF THE
   MODEL, FROM EVERY STATE: the find answers one type, of one
   immediate, of which the reification answers a simple; and every
   typing environment has as its reading one environment of the model. THE
   READING OF THE TYPE FOUND, at the level of the find: its
   conditions say that the model's environment is the one of the toy
   and that, through the view, the reading of the name is the name of
   the model's variable, which is then the one variable of the toy; the
   model's [find] gives it the type of the immediate, which is the
   reading of the type answered. So does the nest of the companion hold. *)
Lemma jbinds_calls_hold (dacc : jdacc) (x : jbvar) (kind : bool)
    (allow_lifting : bool) (tenv1 : Typing_env.t) (x_m : variable)
    (s0 : jstate) :
  jbinds_calls dacc x kind allow_lifting tenv1 x_m s0.
Proof.
  unfold jbinds_calls, greify_binds_calls.
  intros n1 s1 _ _ _. unfold gwp. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn.
  intros n3 s3 _ _ _. unfold gwp. cbn.
  intros n4 s4 _ _ _. unfold gwp. cbn. unfold jname_var.
  destruct (jat s4 (fst x)) as [[d | ] | ]; try exact I.
  intros n5 s5 _ _ _. unfold gwp. cbn.
  intros n6 s6 _ _ _. unfold gwp. cbn.
  destruct kind; [ | exact I].
  split.
  { (* The reading of the type found. *)
    cbv beta delta [gfound_type_reads]. cbn. intros -> [u [_ Hn]] _.
    unfold jnmr in Hn. injection Hn as ->.
    exists type_of_seven. split; [exact variable_found | reflexivity]. }
  intros n7 s7 _ _ _. unfold gwp. cbn.
  intros n8 s8 _ _ _. unfold gwp. cbn -[ganswer_binds_calls].
  destruct (jindex (ECst (Tagged 7)) s8) as [i | ].
  - exact
      (jsimple_binds (jacc_te s1 dacc) (snd x) (fst x) (JOne (Tagged 7))
         allow_lifting (Jid i) s8).
  - exact
      (jsimple_binds (jacc_te s1 dacc) (snd x) (fst x) (JOne (Tagged 7))
         allow_lifting (Jid (length s8)) (s8 ++ [ECst (Tagged 7)])).
Qed.

Lemma jdoes_not_lift_calls_hold (dacc : jdacc) (x : jbvar) (kind : bool)
    (allow_lifting : bool) (s0 : jstate) :
  jdoes_not_lift_calls dacc x kind allow_lifting s0.
Proof.
  unfold jdoes_not_lift_calls, greify_does_not_lift_calls.
  intros n1 s1 _ _ _. unfold gwp. cbn.
  intros n2 s2 _ _ _. unfold gwp. cbn.
  intros n3 s3 _ _ _. unfold gwp. cbn.
  intros n4 s4 _ _ _. unfold gwp. cbn. unfold jname_var.
  destruct (jat s4 (fst x)) as [[d | ] | ]; try exact I.
  intros n5 s5 _ _ _. unfold gwp. cbn.
  intros n6 s6 _ _ _. unfold gwp. cbn.
  destruct kind; [ | exact I].
  intros n7 s7 _ _ _. unfold gwp. cbn.
  intros n8 s8 _ _ _. unfold gwp. cbn.
  destruct (jindex (ECst (Tagged 7)) s8) as [i | ]; exact I.
Qed.

(* ======================================================================== *)
(* 8. The first state: a start at which the start condition holds           *)
(* ======================================================================== *)

(* The bound variable of the instance: the variable, at the normal
   name mode. *)
Definition jx0 : jbvar := (Jid 0, true).

Lemma jok0 : jok j0.
Proof.
  exact
    (cstate_start joname jEl jo1name jEl1 jm jcalls jstart jseed j0 eq_refl).
Qed.

Lemma jid0_held0 : cheld jstates c_id j0 (Jid 0).
Proof.
  intros _.
  exact
    (creached_seed joname jEl jo1name jEl1 jm jcalls jstart jseed
       (oc0 _ _ OId) j0 (Jid 0) (conj eq_refl eq_refl)).
Qed.

Lemma jacc0_held0 : cheld jstates c_acc j0 jacc0.
Proof.
  intros _.
  exact
    (creached_seed joname jEl jo1name jEl1 jm jcalls jstart jseed
       (oc0 _ _ OAcc) j0 jacc0 (conj eq_refl eq_refl)).
Qed.

Lemma jdenv0_held0 : cheld jstates c_denv j0 jdenv0.
Proof. exact (jdenv_part_held j0 jdenv0 (Jid 0) jok0 jacc0_held0). Qed.

(* After the first state the table has the variable first. *)
Lemma jafter0_var (s : jstate) :
  cstays jstates j0 s -> jat s (Jid 0) = Some EVar.
Proof.
  intro H. destruct (proj2 (proj2 joint_invariant) j0 s H) as [r ->].
  reflexivity.
Qed.

(* THE START CONDITION OF THE THEOREM AT THE FIRST STATE, for the
   first accumulator, the bound variable of the variable, the kind of
   the values and the flag true; and what the theorem and its
   companion ask besides of that start and of the model's side. *)
Definition joint_start_instance_statement : Prop :=
  (* the start is reached and holds the inputs of the theorem and of
     the companion (the accumulator, the term, the bound variable and
     the kind) *)
  cok jstates j0
  /\ cheld jstates (c_pair (c_pair c_acc c_bvar) c_bool) j0 (jacc0, jx0, true)
  /\ cheld jstates (c_pair (c_pair (c_pair c_acc c_id) c_bvar) c_bool) j0
       (jacc0, Jid 0, jx0, true)
  (* the model's side *)
  /\ in_scope_in_terms tenv0 sum_variable
  /\ typing_env_fits tenv0
  (* THE START CONDITION: the typing environment that the texts give
     the accumulator at the first state reads there; the variable of
     the bound variable reads after the start; the nest *)
  /\ r_env (jreadings j0) (jacc_te j0 jacc0) tenv0
  /\ jbound_var_reads jx0 sum_variable j0
  /\ jbinds_calls jacc0 jx0 true true tenv0 sum_variable j0
  (* the nest of the companion *)
  /\ jdoes_not_lift_calls jacc0 jx0 true true j0.

Theorem joint_start_instance : joint_start_instance_statement.
Proof.
  split; [exact jok0 | ].
  split; [split; [split; [exact jacc0_held0 | ] | exact I] | ].
  { split; [exact jid0_held0 | exact I]. }
  split.
  { split; [split; [split; [exact jacc0_held0 | exact jid0_held0] | ]
           | exact I].
    split; [exact jid0_held0 | exact I]. }
  split; [exact variable_in_terms | ].
  split; [exact tenv0_fits | ].
  split; [reflexivity | ].
  split.
  { intros n s _ Hst _. unfold gwp. cbn. unfold jvar.
    rewrite (jafter0_var s Hst). reflexivity. }
  split; [exact (jbinds_calls_hold _ _ _ _ _ _ _) | ].
  exact (jdoes_not_lift_calls_hold _ _ _ _ _).
Qed.

(* WHAT IS STATED BESIDE THE INSTANCE. The typing environment of an
   accumulator, which the nest takes, is the composition of the
   readings of the claims of text; an accumulator has the readings of
   that typing environment. The four cases of an answer are the
   constructors that the claims of the reification name. *)
Definition joint_instance_ties_statement : Prop :=
  (forall (s : jstate) (dacc : jdacc),
     jacc_te s dacc = jde_te s (jtext_denv (jda_text s dacc)))
  /\ (forall (s sx : jstate) (dacc : jdacc) (tenv : Typing_env.t),
        r_env (jreadings s) (jacc_te sx dacc) tenv
        <-> r_accumulator (jreadings s) dacc tenv)
  /\ (forall (a : janswer) (v : jid),
        janswer_case a = shape_simple v <-> a = JSimple v)
  /\ (forall a : janswer, janswer_case a = shape_invalid <-> a = JInvalid)
  /\ (forall a : janswer, janswer_case a = shape_lift <-> a = JLift)
  /\ (forall a : janswer, janswer_case a = shape_cannot <-> a = JCannot).

Theorem joint_instance_ties : joint_instance_ties_statement.
Proof.
  split; [intros s dacc; reflexivity | ].
  split; [intros s sx dacc tenv; split; intro H; exact H | ].
  split.
  { intros a v. split.
    - destruct a as [[[w | ] | ] | ]; cbn; intro H; try discriminate H.
      injection H as ->. reflexivity.
    - intros ->. reflexivity. }
  split.
  { intro a. split; [ | intros ->; reflexivity].
    destruct a as [[[w | ] | ] | ]; cbn; intro H; try discriminate H.
    reflexivity. }
  split.
  { intro a. split; [ | intros ->; reflexivity].
    destruct a as [[[w | ] | ] | ]; cbn; intro H; try discriminate H.
    reflexivity. }
  intro a. split; [ | intros ->; reflexivity].
  destruct a as [[[w | ] | ] | ]; cbn; intro H; try discriminate H.
  reflexivity.
Qed.

(* ======================================================================== *)
(* 9. The maker's call is a call of the nest; what is not held before       *)
(* ======================================================================== *)

(* The calls of the list that the histories below make. *)
Definition jfind_call : jcall :=
  mk_ccall (c_pair (c_pair c_env c_id) (c_option c_bool)) c_ty
    (fun p => jfind (fst (fst p)) (snd (fst p)) (snd p)).

Definition jreify_call : jcall :=
  mk_ccall (c_pair (c_pair c_denv c_env) c_ty) c_answer
    (fun p => jreify (fst (fst p)) (snd (fst p)) (snd p)).

Definition jalias_call : jcall :=
  mk_ccall (c_pair c_bool c_id) c_ty (fun p => jalias (fst p) (snd p)).

Definition jadd_call : jcall :=
  mk_ccall (c_pair (c_pair c_env c_id) c_ty) c_env
    (fun p => jadd_equation (fst (fst p)) (snd (fst p)) (snd p)).

Definition jaddv_call : jcall :=
  mk_ccall (c_pair (c_pair c_denv c_id) c_ty) c_denv
    (fun p => jadd_eq_var (fst (fst p)) (snd (fst p)) (snd p)).

Definition jwith_call : jcall :=
  mk_ccall (c_pair c_acc c_denv) c_acc (fun p => jwith_denv (fst p) (snd p)).

Definition jmark_call : jcall :=
  mk_ccall (c_pair c_acc c_id) c_acc (fun p => jwith_mark (fst p) (snd p)).

Definition jimm_call : jcall := mk_ccall (c_pair c_bool c_nat) c_ty jimm.

Definition jlifts_call : jcall := mk_ccall c_unit c_ty jlifts.

Definition jone_call : jcall := mk_ccall c_unit c_one jmake_one.

(* The state after the maker ran; the new typing environment, the new
   environment and the new accumulator; the accumulator that carries
   the new identifier; the state of a second history. *)
Definition j1 : jstate := [EVar; ECst (Tagged 7)].

Definition je1 : jenv := [(Jid 0, JAlias true (Jid 1))].

Definition jdenv1 : jdenv := JDenv true je1.

Definition jacc1 : jdacc := JAcc jdenv1 (Jid 0).

Definition jacc2 : jdacc := JAcc jdenv1 (Jid 1).

Definition j1n : jstate := [EVar; ECst (Naked 7)].

(* The find answers the type of the variable, at the first state. *)
Lemma jfound0 :
  jok j0 /\ cheld jstates c_ty j0 (JOne (Tagged 7)) /\ cgrows jstates j0 j0
  /\ cstays jstates j0 j0.
Proof.
  assert (Hx :
            cheld jstates (ccall_in jfind_call) j0
              (([] : jenv), Jid 0, Some true)).
  { split; [split; [exact I | exact jid0_held0] | exact I]. }
  exact
    (jkeeps jfind_call _ 0 j0 j0 (JOne (Tagged 7)) jc_find jok0 Hx eq_refl).
Qed.

Lemma jreify_input0 :
  cheld jstates (ccall_in jreify_call) j0
    (jdenv0, ([] : jenv), JOne (Tagged 7)).
Proof.
  split; [split; [exact jdenv0_held0 | exact I] | ].
  exact (proj1 (proj2 jfound0)).
Qed.

(* THE MAKER RAN. *)
Lemma jmade1 :
  jok j1 /\ cheld jstates c_id j1 (Jid 1) /\ cgrows jstates j0 j1
  /\ cstays jstates j0 j1.
Proof.
  exact
    (jkeeps jreify_call _ 0 j0 j1 (JSimple (Jid 1)) jc_reify jok0
       jreify_input0 eq_refl).
Qed.

Lemma jid0_held1 : cheld jstates c_id j1 (Jid 0).
Proof. exact (proj1 (proj2 (proj2 jmade1)) c_id (Jid 0) jid0_held0). Qed.

Lemma jacc0_held1 : cheld jstates c_acc j1 jacc0.
Proof. exact (proj1 (proj2 (proj2 jmade1)) c_acc jacc0 jacc0_held0). Qed.

Lemma jdenv0_held1 : cheld jstates c_denv j1 jdenv0.
Proof. exact (proj1 (proj2 (proj2 jmade1)) c_denv jdenv0 jdenv0_held0). Qed.

Lemma jalias1 : cheld jstates c_ty j1 (JAlias true (Jid 1)).
Proof.
  assert (Hx : cheld jstates (ccall_in jalias_call) j1 (true, Jid 1)).
  { split; [exact I | exact (proj1 (proj2 jmade1))]. }
  exact
    (proj1
       (proj2
          (jkeeps jalias_call _ 0 j1 j1 (JAlias true (Jid 1)) jc_alias
             (proj1 jmade1) Hx eq_refl))).
Qed.

Lemma jenv1 : cheld jstates c_env j1 je1.
Proof.
  assert (Hx :
            cheld jstates (ccall_in jadd_call) j1
              (([] : jenv), Jid 0, JAlias true (Jid 1))).
  { split; [split; [exact I | exact jid0_held1] | exact jalias1]. }
  exact
    (proj1
       (proj2
          (jkeeps jadd_call _ 0 j1 j1 je1 jc_add_equation (proj1 jmade1) Hx
             eq_refl))).
Qed.

Lemma jdenv1_held1 : cheld jstates c_denv j1 jdenv1.
Proof.
  assert (Hx :
            cheld jstates (ccall_in jaddv_call) j1
              (jdenv0, Jid 0, JAlias true (Jid 1))).
  { split; [split; [exact jdenv0_held1 | exact jid0_held1] | exact jalias1]. }
  exact
    (proj1
       (proj2
          (jkeeps jaddv_call _ 0 j1 j1 jdenv1 jc_add_eq_var (proj1 jmade1) Hx
             eq_refl))).
Qed.

Lemma jacc1_held1 : cheld jstates c_acc j1 jacc1.
Proof.
  assert (Hx : cheld jstates (ccall_in jwith_call) j1 (jacc0, jdenv1)).
  { split; [exact jacc0_held1 | exact jdenv1_held1]. }
  exact
    (proj1
       (proj2
          (jkeeps jwith_call _ 0 j1 j1 jacc1 jc_with_denv (proj1 jmade1) Hx
             eq_refl))).
Qed.

Lemma jacc2_held1 : cheld jstates c_acc j1 jacc2.
Proof.
  assert (Hx : cheld jstates (ccall_in jmark_call) j1 (jacc1, Jid 1)).
  { split; [exact jacc1_held1 | exact (proj1 (proj2 jmade1))]. }
  exact
    (proj1
       (proj2
          (jkeeps jmark_call _ 0 j1 j1 jacc2 jc_with_mark (proj1 jmade1) Hx
             eq_refl))).
Qed.

(* NOT HELD BEFORE. *)
Lemma jnot_id1_0 : ~ cheld jstates c_id j0 (Jid 1).
Proof.
  intro H. pose proof (jheld_id_in j0 (Jid 1) jok0 H) as Hk. cbn in Hk. lia.
Qed.

Lemma jnot_alias1_0 : ~ cheld jstates c_ty j0 (JAlias true (Jid 1)).
Proof.
  intro H. pose proof (jheld_ty_in j0 (JAlias true (Jid 1)) jok0 H) as Hk.
  cbn in Hk. lia.
Qed.

Lemma jnot_env1_0 : ~ cheld jstates c_env j0 je1.
Proof. intros [[_ H] _]. exact (jnot_alias1_0 H). Qed.

Lemma jnot_denv1_0 : ~ cheld jstates c_denv j0 jdenv1.
Proof.
  intro H.
  pose proof (proj1 joint_invariant (oc0 _ _ ODenv) j0 jdenv1 (H jok0)) as Hk.
  cbn in Hk. destruct Hk as [[_ Hk] _]. lia.
Qed.

Lemma jnot_acc1_0 : ~ cheld jstates c_acc j0 jacc1.
Proof.
  intro H.
  pose proof (proj1 joint_invariant (oc0 _ _ OAcc) j0 jacc1 (H jok0)) as Hk.
  cbn in Hk. destruct Hk as [[[_ Hk] _] _]. lia.
Qed.

Definition joint_maker_asked_statement : Prop :=
  (* THE CALLS OF THE NEST from the first state, in the order of the
     nest, down to the find *)
  m_run jm _ (jbv_mode jx0) 0 j0 = GReturned true j0
  /\ m_run jm _ (jbv_var jx0) 0 j0 = GReturned (Jid 0) j0
  /\ m_run jm _ (jda_denv jacc0) 0 j0 = GReturned jdenv0 j0
  /\ m_run jm _ (jname_var (Jid 0)) 0 j0 = GReturned (Jid 0) j0
  /\ m_run jm _ (jde_typing_env jdenv0) 0 j0 = GReturned [] j0
  /\ m_run jm _ (jfind [] (Jid 0) (Some true)) 0 j0
     = GReturned (JOne (Tagged 7)) j0
  (* the input of the reification is held at the first state *)
  /\ cheld jstates (c_pair (c_pair c_denv c_env) c_ty) j0
       (jdenv0, ([] : jenv), JOne (Tagged 7))
  (* (a) THE MAKER IS THE REIFICATION OF THE NEST: it adds the constant
     and answers the new identifier, which reads after and not before *)
  /\ m_run jm _ (jreify jdenv0 [] (JOne (Tagged 7))) 0 j0
     = GReturned (JSimple (Jid 1)) j1
  /\ janswer_case (JSimple (Jid 1)) = shape_simple (Jid 1)
  /\ cok jstates j1
  /\ cstays jstates j0 j1
  /\ r_simple (jreadings j0) (Jid 1) = None
  /\ r_simple (jreadings j1) (Jid 1) = Some (Const (Tagged_immediate 7))
  /\ glookup jtc j0 (Jid 1) = None
  /\ greads_at jtc cr_toy j1 (Jid 1) (Tagged_immediate 7)
  /\ cheld jstates c_id j1 (Jid 1)
  (* (ii) THE NEW IDENTIFIER IS NOT HELD BEFORE *)
  /\ ~ cheld jstates c_id j0 (Jid 1)
  (* what was held before reads after as it read *)
  /\ r_simple (jreadings j0) (Jid 0) = Some (Var sum_variable)
  /\ r_simple (jreadings j1) (Jid 0) = r_simple (jreadings j0) (Jid 0)
  /\ jvar j1 (Jid 0) = jvar j0 (Jid 0)
  (* THE REST OF THE NEST, from the state after the maker: the simple of
     the variable, the equality (false), the kind, the alias, the name,
     the equation *)
  /\ m_run jm _ (jsimple_var (Jid 0)) 0 j1 = GReturned (Jid 0) j1
  /\ m_run jm _ (jequal (Jid 1) (Jid 0)) 0 j1 = GReturned false j1
  /\ m_run jm _ (jtype_kind (JOne (Tagged 7))) 0 j1 = GReturned true j1
  /\ m_run jm _ (jalias true (Jid 1)) 0 j1
     = GReturned (JAlias true (Jid 1)) j1
  (* the alias type of the new simple: held after and not before; it
     reads after as the model's alias of the constant, and as nothing
     before *)
  /\ cheld jstates c_ty j1 (JAlias true (Jid 1))
  /\ ~ cheld jstates c_ty j0 (JAlias true (Jid 1))
  /\ r_type (jreadings j1) (JAlias true (Jid 1))
     = Some (alias_type_of Value (Const (Tagged_immediate 7)))
  /\ r_type (jreadings j0) (JAlias true (Jid 1)) = None
  /\ m_run jm _ (jname_var (Jid 0)) 0 j1 = GReturned (Jid 0) j1
  (* the equation, on the typing environment of the accumulator read at
     the first state: a NEW typing environment; the two read as one
     environment of the model, which is kept *)
  /\ m_run jm _ (jadd_equation (jacc_te j0 jacc0) (Jid 0) (JAlias true (Jid 1)))
       0 j1
     = GReturned je1 j1
  /\ cheld jstates c_env j1 je1
  /\ ~ cheld jstates c_env j0 je1
  /\ r_env (jreadings j1) (jacc_te j0 jacc0) tenv0
  /\ r_env (jreadings j1) je1 tenv0
  /\ typing_env_kept tenv0 tenv0
  (* (b) A NEW ENVIRONMENT AND A NEW ACCUMULATOR, answered by the two
     declared calls of the claims of text; the text of the new
     environment carries the new identifier, and is held after and not
     before *)
  /\ m_run jm _ (jadd_eq_var jdenv0 (Jid 0) (JAlias true (Jid 1))) 0 j1
     = GReturned jdenv1 j1
  /\ cheld jstates c_denv j1 jdenv1
  /\ ~ cheld jstates c_denv j0 jdenv1
  /\ jde_text j1 jdenv1 = (true, [(Jid 0, JAlias true (Jid 1))])
  /\ cheld jstates c_detext j1 (jde_text j1 jdenv1)
  /\ ~ cheld jstates c_detext j0 (jde_text j0 jdenv1)
  /\ m_run jm _ (jwith_denv jacc0 jdenv1) 0 j1 = GReturned jacc1 j1
  /\ cheld jstates c_acc j1 jacc1
  /\ ~ cheld jstates c_acc j0 jacc1
  (* the type of the variable of the new accumulator is the alias of the
     new identifier; the new accumulator has as its reading the one
     environment of the model *)
  /\ r_type_of_variable (jreadings j1) jacc1 jx0 = Some (JAlias true (Jid 1))
  /\ r_accumulator (jreadings j1) jacc1 tenv0
  (* the accumulator held before is held after, and its text is the same *)
  /\ cheld jstates c_acc j0 jacc0
  /\ cheld jstates c_acc j1 jacc0
  /\ jda_text j1 jacc0 = jda_text j0 jacc0.

Theorem joint_maker_asked : joint_maker_asked_statement.
Proof.
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact jreify_input0 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact (proj1 jmade1) | ].
  split; [exact (proj2 (proj2 (proj2 jmade1))) | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exists (Tagged 7); split; reflexivity | ].
  split; [exact (proj1 (proj2 jmade1)) | ].
  split; [exact jnot_id1_0 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact jalias1 | ].
  split; [exact jnot_alias1_0 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact jenv1 | ].
  split; [exact jnot_env1_0 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact jtenv0_kept | ].
  split; [reflexivity | ].
  split; [exact jdenv1_held1 | ].
  split; [exact jnot_denv1_0 | ].
  split; [reflexivity | ].
  split; [split; [exact I | exact jenv1] | ].
  split; [intros [_ H]; exact (jnot_env1_0 H) | ].
  split; [reflexivity | ].
  split; [exact jacc1_held1 | ].
  split; [exact jnot_acc1_0 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact jacc0_held0 | ].
  split; [exact jacc0_held1 | ].
  reflexivity.
Qed.

Lemma jone_held0 : cheld jstates c_one j0 JThe.
Proof.
  exact
    (proj1
       (proj2
          (jkeeps jone_call tt 0 j0 j0 JThe jc_make_one jok0 I eq_refl))).
Qed.
(* THE TEXT OF AN ACCUMULATOR READS THE STATE. The two claims of a
   value hold of it at every state read: the part of the text that
   they name is of the value. *)
Definition joint_text_reads_the_state_statement : Prop :=
  (* the accumulator that carries the new identifier, by a call of the
     list after the maker *)
  m_run jm _ (jwith_mark jacc1 (Jid 1)) 0 j1 = GReturned jacc2 j1
  /\ cheld jstates c_acc j1 jacc2
  (* ITS TEXT, READ AT THREE STATES, IS THREE TEXTS *)
  /\ jda_text j1 jacc2 = (jdenv1, Some (true, 7))
  /\ jda_text j0 jacc2 = (jdenv1, None)
  /\ jda_text j1n jacc2 = (jdenv1, Some (false, 7))
  /\ jda_text j1 jacc2 <> jda_text j0 jacc2
  /\ jda_text j1 jacc2 <> jda_text j1n jacc2
  (* THE ENVIRONMENT OF THE TEXT IS ONE at every state read, and the call
     answers it from every state *)
  /\ (forall sx : jstate, jtext_denv (jda_text sx jacc2) = jdenv1)
  /\ (forall (sx : jstate) (n : nat) (s : jstate),
        m_run jm _ (jda_denv jacc2) n s
        = GReturned (jtext_denv (jda_text sx jacc2)) s)
  (* the one value of the seven other texts is made by a call of the
     list, and is held *)
  /\ m_run jm _ (jmake_one tt) 0 j0 = GReturned JThe j0
  /\ cheld jstates c_one j0 JThe.

Theorem joint_text_reads_the_state : joint_text_reads_the_state_statement.
Proof.
  split; [reflexivity | ].
  split; [exact jacc2_held1 | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [intro H; discriminate H | ].
  split; [intro H; discriminate H | ].
  split; [intro sx; reflexivity | ].
  split; [intros sx n s; reflexivity | ].
  split; [reflexivity | ].
  exact jone_held0.
Qed.

(* ======================================================================== *)
(* 10. An answer that is a lifting                                          *)
(* ======================================================================== *)

Lemma jlifts_held0 : cheld jstates c_ty j0 JLifts.
Proof.
  exact
    (proj1
       (proj2
          (jkeeps jlifts_call tt 0 j0 j0 JLifts jc_lifts jok0 I eq_refl))).
Qed.

(* THE CASE OF A LIFTING IS A CASE OF THE TOY: its reification answers
   a lifting at a reached state, of inputs held; and of that answer the
   premise on the calls does not hold where the flag is true and the
   name mode is the normal one. The nest at the start of section 8
   does not meet it: the find answers another type. *)
Definition joint_lift_arm_statement : Prop :=
  (* the type that the toy does not read is made, and held with the first
     environment at the first state *)
  m_run jm _ (jlifts tt) 0 j0 = GReturned JLifts j0
  /\ cheld jstates (c_pair (c_pair c_denv c_env) c_ty) j0
       (jdenv0, ([] : jenv), JLifts)
  (* THE REIFICATION ANSWERS A LIFTING *)
  /\ m_run jm _ (jreify jdenv0 [] JLifts) 0 j0 = GReturned JLift j0
  /\ janswer_case JLift = shape_lift
  (* OF THAT ANSWER, WITH THE FLAG TRUE AND THE NORMAL NAME MODE, THE
     PREMISE ON THE CALLS IS FALSE *)
  /\ ~ janswer_binds_calls [] true (Jid 0) JLifts true JLift j0
  (* with the flag false, or with another name mode, it holds *)
  /\ janswer_binds_calls [] true (Jid 0) JLifts false JLift j0
  /\ janswer_binds_calls [] false (Jid 0) JLifts true JLift j0.

Theorem joint_lift_arm : joint_lift_arm_statement.
Proof.
  split; [reflexivity | ].
  split.
  { split; [split; [exact jdenv0_held0 | exact I] | exact jlifts_held0]. }
  split; [reflexivity | ].
  split; [reflexivity | ].
  split.
  { intro H.
    pose proof
      (H 0 j0 jok0
         (cafter_refl joname jEl jo1name jEl1 jm jcalls jstart jseed j0) I)
      as H1.
    unfold gwp in H1. cbn in H1. discriminate H1. }
  split; [intros n s _ _ _; reflexivity | ].
  intros n s _ _ _; reflexivity.
Qed.

(* ======================================================================== *)
(* 11. A second history; two entries that read as one constant              *)
(* ======================================================================== *)

(* The type of an immediate is made and reified at a table that does
   not have its constant: the constant is added, and its identifier is
   held after. *)
Lemma jmake (s : jstate) (b : bool) (n : nat) :
  jok s -> cheld jstates c_denv s jdenv0 ->
  jindex (ECst (if b then Tagged n else Naked n)) s = None ->
  jok (s ++ [ECst (if b then Tagged n else Naked n)])
  /\ cheld jstates c_id (s ++ [ECst (if b then Tagged n else Naked n)])
       (Jid (length s))
  /\ cgrows jstates s (s ++ [ECst (if b then Tagged n else Naked n)])
  /\ cstays jstates s (s ++ [ECst (if b then Tagged n else Naked n)]).
Proof.
  intros Hok Hd E.
  pose proof
    (jkeeps jimm_call (b, n) 0 s s
       (JOne (if b then Tagged n else Naked n)) jc_imm Hok (conj I I)
       eq_refl) as H1.
  assert (Hx :
            cheld jstates (ccall_in jreify_call) s
              (jdenv0, ([] : jenv), JOne (if b then Tagged n else Naked n))).
  { split; [split; [exact Hd | exact I] | exact (proj1 (proj2 H1))]. }
  assert (Hrun :
            m_run jm _
              (ccall_run jreify_call
                 (jdenv0, ([] : jenv),
                  JOne (if b then Tagged n else Naked n)))
              0 s
            = GReturned (JSimple (Jid (length s)))
                (s ++ [ECst (if b then Tagged n else Naked n)])).
  { cbn. unfold jreify. rewrite E. reflexivity. }
  exact
    (jkeeps jreify_call _ 0 s _ (JSimple (Jid (length s))) jc_reify Hok Hx
       Hrun).
Qed.

(* THE SECOND HISTORY: from the first state, the naked 7 in the place
   of the tagged 7. *)
Definition joint_two_histories_statement : Prop :=
  m_run jm _ (jimm (false, 7)) 0 j0 = GReturned (JOne (Naked 7)) j0
  /\ m_run jm _ (jreify jdenv0 [] (JOne (Naked 7))) 0 j0
     = GReturned (JSimple (Jid 1)) j1n
  /\ cok jstates j1n
  /\ cstays jstates j0 j1n
  (* ONE IDENTIFIER, held at the two states, read as two constants *)
  /\ cheld jstates c_id j1n (Jid 1)
  /\ cheld jstates c_id j1 (Jid 1)
  /\ r_simple (jreadings j1n) (Jid 1) = Some (Const (Naked_immediate 7))
  /\ r_simple (jreadings j1) (Jid 1) = Some (Const (Tagged_immediate 7))
  /\ r_simple (jreadings j1) (Jid 1) <> r_simple (jreadings j1n) (Jid 1)
  /\ greads_at jtc cr_toy j1n (Jid 1) (Naked_immediate 7)
  /\ greads_at jtc cr_toy j1 (Jid 1) (Tagged_immediate 7)
  (* neither state is after the other *)
  /\ ~ cstays jstates j1 j1n
  /\ ~ cstays jstates j1n j1
  (* no reading of no state reads the identifier as the two *)
  /\ ~ (exists r : jid -> option simple,
          r (Jid 1) = r_simple (jreadings j1) (Jid 1)
          /\ r (Jid 1) = r_simple (jreadings j1n) (Jid 1)).

Theorem joint_two_histories : joint_two_histories_statement.
Proof.
  pose proof (jmake j0 false 7 jok0 jdenv0_held0 eq_refl) as Hn.
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact (proj1 Hn) | ].
  split; [exact (proj2 (proj2 (proj2 Hn))) | ].
  split; [exact (proj1 (proj2 Hn)) | ].
  split; [exact (proj1 (proj2 jmade1)) | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [intro H; vm_compute in H; discriminate H | ].
  split; [exists (Naked 7); split; reflexivity | ].
  split; [exists (Tagged 7); split; reflexivity | ].
  split.
  { intro H. destruct (proj2 (proj2 joint_invariant) _ _ H) as [r Hr].
    discriminate Hr. }
  split.
  { intro H. destruct (proj2 (proj2 joint_invariant) _ _ H) as [r Hr].
    discriminate Hr. }
  intros [r [H1 H2]]. rewrite H1 in H2. vm_compute in H2. discriminate H2.
Qed.

(* TWO IDENTIFIERS OF WHICH THE EQUALITY ANSWERS FALSE HAVE ONE
   CONSTANT OF THE MODEL AS THEIR READING, at a reached state that
   holds both: the table of the variable, [Tagged 0] and [Tagged 9]
   (the number 9 has the reading 0: [num_of], ReifyToyModel.v). A
   claim that the equality answers true exactly where two simples
   have one simple of the model as their reading is false at that
   state; the claim of the group, of a simple
   and itself, holds there of each. *)
Definition ju1 : jstate := [EVar; ECst (Tagged 0)].

Definition ju : jstate := [EVar; ECst (Tagged 0); ECst (Tagged 9)].

Definition joint_unequal_read_as_one_statement : Prop :=
  cok jstates ju
  /\ cheld jstates (c_pair c_id c_id) ju (Jid 1, Jid 2)
  /\ r_simple (jreadings ju) (Jid 1) = Some (Const (Tagged_immediate 0))
  /\ r_simple (jreadings ju) (Jid 2) = Some (Const (Tagged_immediate 0))
  /\ m_run jm _ (jequal (Jid 1) (Jid 2)) 0 ju = GReturned false ju
  /\ ~ (false = true
        <-> Const (Tagged_immediate 0) = Const (Tagged_immediate 0))
  /\ m_run jm _ (jequal (Jid 1) (Jid 1)) 0 ju = GReturned true ju
  /\ m_run jm _ (jequal (Jid 2) (Jid 2)) 0 ju = GReturned true ju.

Theorem joint_unequal_read_as_one : joint_unequal_read_as_one_statement.
Proof.
  pose proof (jmake j0 true 0 jok0 jdenv0_held0 eq_refl) as H1.
  pose proof
    (jmake ju1 true 9 (proj1 H1)
       (proj1 (proj2 (proj2 H1)) c_denv jdenv0 jdenv0_held0) eq_refl)
    as H2.
  split; [exact (proj1 H2) | ].
  split.
  { split; [ | exact (proj1 (proj2 H2))].
    exact (proj1 (proj2 (proj2 H2)) c_id (Jid 1) (proj1 (proj2 H1))). }
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [reflexivity | ].
  split; [intros [_ H]; discriminate (H eq_refl) | ].
  split; reflexivity.
Qed.

Print Assumptions joint_invariant.
Print Assumptions joint_state_laws.
Print Assumptions joint_variable_follows.
Print Assumptions joint_text_held.
Print Assumptions joint_text_follows.
Print Assumptions joint_reification_ok.
Print Assumptions joint_equation_claims.
Print Assumptions joint_text_claims.
Print Assumptions joint_calls_keep.
Print Assumptions joint_held_laws.
Print Assumptions joint_start_instance.
Print Assumptions joint_instance_ties.
Print Assumptions joint_maker_asked.
Print Assumptions joint_text_reads_the_state.
Print Assumptions joint_lift_arm.
Print Assumptions joint_two_histories.
Print Assumptions joint_unequal_read_as_one.

(* ======================================================================== *)
(* 12. The whole premise of the theorem, at the toy                         *)
(* ======================================================================== *)

(* THE TWO FORMS OF THE LAW OF THE TEXTS THAT THE THEOREM TAKES: the
   first two of the nine above. *)
Definition joint_reify_text_held_statement : Prop :=
  greify_text_held joname jEl jo1name jEl1 jm jstates c_acc c_datext c_denv
    c_detext jda_text jde_text.

Theorem joint_reify_text_held : joint_reify_text_held_statement.
Proof.
  destruct joint_text_held as (Hda & Hde & _).
  constructor; [exact Hda | exact Hde].
Qed.

(* THE WHOLE PREMISE OF THE THEOREM ([greify_binds_premise],
   SimplifyReifyBindsMachineSpec.v: the one conjunction that the
   statement of the theorem takes at the machine of the text), AT THE
   TOY: the same definition, at the toy's machine, states, codes,
   readings, views, texts and calls, for the first accumulator, the
   bound variable of the variable, the kind of the values, the flag
   true, the model's environment and variable of ReifyToyModel.v, at
   the first state. IT HOLDS. THE THEOREM IS PROVED OF THE TEXT'S
   MACHINE AND IS NOT APPLIED HERE: the toy runs no text of Simplify.
   What is shown is that the whole premise can hold together, at a
   machine that has a maker in the nest. *)
Definition joint_whole_premise_statement : Prop :=
  greify_binds_premise joname jEl jo1name jEl1 jm jstates c_acc c_env c_ty
    c_id c_bvar c_id c_id c_bool c_denv c_answer c_id c_unit c_id c_bool c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_datext c_detext descr unit unit
    jreadings jnum jtc cr_toy jtn jnr jtn jnmr jvar kind_of_toy jda_text
    jde_text jtext_denv jde_te janswer_case JSimple JInvalid
    (fun v : jid => v) (fun term sn : jid => sn = term) jbv_mode jbv_var
    jda_denv jname_var jde_typing_env jfind jreify jis_normal jsimple_var
    jequal jtype_kind jalias jadd_equation jcreate_simple jcreate_term
    jelements jpair_elements jadd_eq_var jadd_eq_var_text jwith_denv
    jwith_denv_text jacc0 jx0 true true tenv0 sum_variable j0.

Theorem joint_whole_premise : joint_whole_premise_statement.
Proof.
  destruct joint_start_instance
    as (Hok & Hheld & _ & Hscope & Hfits & Hacc & Hbv & Hnest & _).
  unfold joint_whole_premise_statement, greify_binds_premise.
  (* the laws *)
  split; [exact joint_state_laws | ].
  split; [exact joint_reify_text_held | ].
  split; [exact joint_variable_follows | ].
  (* the claims of text *)
  split; [exact joint_value_text_claims | ].
  split; [exact joint_text_claims | ].
  (* the three groups of claims *)
  split; [exact joint_reification_ok | ].
  split; [exact joint_name_kind_claims | ].
  split; [exact joint_equation_claims | ].
  (* the two conditions on the model's values *)
  split; [exact Hscope | ].
  split; [exact Hfits | ].
  (* the state of the call *)
  split; [exact Hok | ].
  split; [exact Hheld | ].
  split; [exact Hacc | split; [exact Hbv | exact Hnest]].
Qed.

Print Assumptions joint_name_kind_claims.
Print Assumptions joint_value_text_claims.
Print Assumptions joint_reify_text_held.
Print Assumptions joint_whole_premise.
