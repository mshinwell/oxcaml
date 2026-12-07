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

(* CR mshinwell: two toy functions, [jde_add_variable_text] and
   [jda_add_variable_text], are made of the toy's calls in the order in
   which the compiler's text of the adding of a variable makes its
   calls. The arguments, types and answers of the toy are its own
   (PROVENANCE.md has the row). This file has the MIT header of an
   original file: are more credits owed? *)


(* THE JOINT EXAMPLE OF THE BINDING OF THE VARIABLE OF A RESULT: A
   CLOSED EXAMPLE, NOT A RESULT ABOUT THE COMPILER. Its machine, calls,
   readings and codes are its own. The theorem is
   [add_variable_starts_carried] (SimplifyBindingStatesSpec.v); its
   statement over a machine takes ONE PREMISE, the conjunction
   [gbinding_premise] (SimplifyBindingMachineSpec.v). HERE THAT
   CONJUNCTION HOLDS, of one toy machine that has a maker, one record
   of states, one record of readings, one set of codes and views: AT A
   START ([jb_whole_premise]), AND AT THE STATE AFTER THE MAKER OF A
   VARIABLE HAS RUN FROM THAT START, of the variable made
   ([jb_whole_premise_made]).

   THE TOY. A state is a table, a list of variables of the model. ITS
   OPAQUE TYPES: a variable and a name, each an index of the table
   (THE NAME OF A VARIABLE IS THE INDEX OF THE VARIABLE); a type and a
   kind, which are the model's; A TYPING ENVIRONMENT, WHICH IS AN
   ENVIRONMENT OF THE MODEL AND THE LIST OF THE EQUATIONS ADDED TO IT
   (each a name of the toy and a type): a native value that carries
   identifiers; an environment, which has a typing environment; an
   accumulator, which has an environment. A bound variable, and a
   bound name, is a variable and a boolean (its name mode; true is
   the normal one); the text of an accumulator is its environment and
   the unit, the text of an environment is its typing environment and
   the unit: pairs, so what is held of them is by the recursion on
   the code.
   ITS CALLS ([jcalls], 15). ONE WRITES THE STATE: THE MAKER OF A
   VARIABLE ([jvar_create]), which adds at the end of the table the
   entry of a variable of the model, the one whose index is the
   length of the table and three, and answers the index of the entry.
   THE NAME OF A VARIABLE ([jname_var]) ANSWERS THE INDEX OF THE
   VARIABLE AND WRITES NOTHING. The definition answers the model's
   definition, in the environment given, of the reading of the
   variable of the bound name at the state of the call, and keeps the
   equations. THE EQUATION OF THE TOY puts the name and the type
   before the equations of the typing environment, and leaves its
   environment of the model as it is. The others: the making of a
   bound variable and its two projections, the bound name, the kind
   of a type, the environment of an accumulator, the typing
   environment of an environment, the elements of a set of numbers
   and of pairs, and THE TWO DECLARED CALLS OF THE UNIT'S OWN CLAIMS OF
   TEXT ([jde_add_variable], [jda_add_variable]). The two texts
   ([jde_add_variable_text], [jda_add_variable_text]) are
   computations of the toy made of the calls above in the order of
   the text of the compiler, and are not in the list. The alias of
   the laws of the states does not return and is not in the list: the
   toy has no simple.

   WHICH CALL OF THE COMPILER EACH OF THE TWO STANDS FOR, WHETHER THAT
   CALL MAKES AN ENTRY OF A TABLE IN THE COMPILER, AND WHETHER THE TOY'S
   CALL WRITES A TABLE (by the source of the compiler; the lines are
   of its file identifiers/int_ids.ml).
   - [jvar_create] stands for [Variable.create] (508 to 511;
     [Variable_.create] in the Rocq text). It calls
     [create_in_compilation_unit] (492), which draws a new name stamp
     (493 to 497) and adds the data of the variable to the table of
     the variables (506; the table, 474). IT MAKES AN ENTRY IN THE
     COMPILER: the data has a new name stamp, and the adding adds
     where the table does not have the data
     (algorithms/table_by_int_id.ml 75 to 83). THE TOY'S CALL WRITES
     THE TABLE. IT IS NOT A CALL OF THE BINDING: the variable that the
     binding takes is made before the binding is called. So it is
     run here BEFORE THE START OF THE UNIT. THE TOY DIFFERS: its maker
     takes nothing, where the compiler's takes a name and a kind and
     reads the current unit; and it adds an entry at every call.
   - [jname_var] stands for [Name.var], WHICH IS THE IDENTITY (645)
     AND MAKES NO ENTRY: in the compiler the name of a variable is the
     identifier of the variable. THE TOY'S CALL WRITES NO TABLE: it
     answers the index of the variable.

   ITS STATES ([jstates]) ARE THE SET REACHED by that list from TWO
   STARTS: the table that has the one variable [x0], and the table
   that has the one variable [x1]. The seed, at a start: the variable
   0 of the toy, the unknown type of the naked immediates, and the
   accumulator that has the model's empty environment and no
   equation.
   ITS READINGS. THE READING OF A VARIABLE is the variable of its entry
   in the table of the state ([jvars]). THAT READING IS TOTAL: of an index
   that the table does not have it answers a fixed variable. So
   nothing here says that a variable has no reading; that a
   variable is new is said of the table, of what is held and of the
   view of the names. A NAME HAS ITS READING THROUGH THE VIEW OF THE
   NAMES ([jnames], [jnmr]), WHICH IS PARTIAL: the reading of a name
   whose index the table has is the name of the variable of that
   entry, and a name whose index the table does not have has no
   reading. THE READING OF A TYPING ENVIRONMENT IS THE MODEL'S
   ENVIRONMENT THAT IT HAS, where that one has the model's invariant
   and no type of it has a name under a [Get_tag] relation
   ([jenv_reads]): a reading of no state, which does not see the
   equations. An accumulator and its typing environment have the
   same readings. The reading of a type is the model's type that it
   is. No simple reads; the two views of the simples are empty.

   WHAT IS PROVED, on that one machine, record of states, codes,
   views and readings.
   (a) THE MAKER, AND THE CALL THAT MAKES NOTHING: THREE LINES.
       WITH THE TOY'S MAKER, WHICH IS A MAKER THAT STANDS FOR A CALL
       THAT MAKES AN ENTRY IN THE COMPILER, RUN BEFORE THE START OF THE
       UNIT ([jb_variable_maker_run]). The maker of a variable, run
       from the first start, a state with [ok], answers the variable
       1, and the table has one entry more: none at the index 1
       before, the variable [x2] after, which neither start has. The
       variable is held after and NOT HELD BEFORE. What was held
       before reads after as it read. THE STATE AFTER IS A START OF
       THE UNIT: THE WHOLE PREMISE HOLDS THERE, of the variable made
       ([jb_whole_premise_made]).
       THE STAND-IN FOR A CALL THAT MAKES NO ENTRY IN THE COMPILER
       MAKES NO ENTRY IN THE TOY, WHILE THE TABLE GROWS BY ANOTHER CALL
       (the same theorem). The name of the variable made, asked at
       the state after the maker's call, is the name 1, and THE STATE
       IS LEFT AS IT IS. That name is held there and NOT HELD BEFORE
       THE MAKER'S CALL; it reads there, through the view of the
       names, as the name of [x2], and as nothing before.
       THE BINDING, RUN TWICE ([jb_binding_run],
       [jb_binding_of_the_made]): from the first start, of the
       variable 0; and from the state after the maker's call, of the
       variable made. Of the first, each step is run: the kind, the
       bound name, the definition (which answers the model's
       definition of [x0]), the variable of the bound variable, its
       name, the equation, whose five premises hold at the state of
       its call. NO STEP WRITES THE STATE. The typing environment of
       the text of the accumulator returned reads at the state after
       as the model's definition, which has the variable at the
       normal mode and keeps the empty environment. Of the second:
       the two declared calls, the equation with its five premises,
       and the same reading, of [x2].
   (b) THE READINGS OF THE NEW, IN THE NATIVE FORM
       ([jb_reading_of_the_new]). The premises of the theorem name
       two readings whose answers are native values: the text of an
       accumulator and the text of an environment (the two laws of
       the texts and the claims of text). AT THE STATE AFTER THE
       MAKER'S CALL, of the environment and of the accumulator that
       the binding of the variable made answers, which are held
       there: THE TEXT OF THE ENVIRONMENT IS THE TYPING ENVIRONMENT
       THAT HAS THE EQUATION OF THE NAME OF THE VARIABLE MADE, and the
       text of the accumulator is that environment. The two values
       and their texts are held there and NOT HELD BEFORE THE MAKER'S
       CALL. What was held before reads after as it read: the first
       accumulator, its text, the variable 0; and in general by the
       laws of (c).
       WHERE THE CARRIERS ARE: at the state after the maker's call.
       The binding writes nothing, so the state after it is that
       state.
       THE READINGS THAT CARRY THE NEW IDENTIFIER ARE READINGS THAT THE
       PREMISE TAKES: the text of an accumulator and the text of an
       environment are the two readings of the second and the third
       conjuncts of the premise (the text of a value held is held),
       of the fourth (the claims of text of a value) and of the fifth
       (the claims of text of the adding of a variable). The typing
       environment that the premise reads of an accumulator (the
       composition of those readings: the reading of the twelfth
       conjunct) has that equation too.
   (c) THE LAWS, THE CLAIMS AND THE WHOLE PREMISE, with the same
       readings as in (b).
       - THE TWO LAWS THAT THE THEOREM TAKES ([jb_type_env_follow]):
         the reading of a type and of an environment follows the
         states. THE FIFTEEN LAWS OF THE STATES HOLD AT THE TOY TOO
         ([jb_state_laws]); the theorem does not take them.
         [jb_text_held], the text of a held accumulator and of a held
         environment is held (by the two calls of the list that
         answer the environment and the typing environment);
         [jb_stays_laws]; [jb_calls_keep], every call of the list
         keeps the states.
       - THE FOUR CLAIMS OF TEXT: [jb_value_text_claims], the two of
         a value; [jb_binding_text_claims], the unit's own two.
       - THE CLAIMS ABOUT CALLS: [jb_name_kind_claims];
         [jb_definition_joined], the joined field of the definition,
         which the theorem takes alone (the group of the definitions
         holds whole at the toy too, [jb_definitions_claims]);
         [jb_equation_claims].
       - [jb_whole_premise]: THE WHOLE PREMISE OF THE THEOREM, the one
         conjunction, at the first start: the two laws, the two laws
         of the texts, the four claims of text, the claims about
         calls, the nine premises of the model alone
         (BindingToyModel.v), and of the first start: it has [ok]; it
         holds the first accumulator, the bound variable and the
         type; the typing environment of the text of the accumulator
         has as its reading the model's empty environment; the type has a
         reading; the bound variable has the reading [x0] from the states
         after it.
       - [jb_whole_premise_made]: THE WHOLE PREMISE AGAIN, AT THE STATE
         AFTER THE MAKER OF A VARIABLE: the same laws and claims; the
         nine premises of the model alone at [x2]
         (BindingToyModelX2.v); and of that state: it has [ok]; it
         holds the first accumulator, the bound variable of the
         variable made and the type; the same two readings; the
         bound variable has the reading [x2] from the states after it.
       - [jb_accumulator_ties]: the typing environment whose reading the
         premise takes is the composition of the readings of the claims
         of text of a value, and an accumulator has the same readings as
         that typing environment.
       - THE NEST OF THE START CONDITION NEEDS ITS SCOPING.
         [jb_other_history]: the second start is a state of the
         record, not after the first, that holds the same bound
         variable; there its variable has the reading [x1]. So the reading
         of the bound variable as [x0] asked from every state that
         holds it is FALSE of the toy. [jb_unscoped_nest_false]: the
         whole nest, unscoped (the two claims of the reading of the
         bound variable, asked from every state that holds it), is
         FALSE of the toy. The theorem asks it from the states after
         the state of the call.
   (d) This head.
   HOW A VALUE IS SHOWN NOT HELD ([joint_invariant]): every variable
   and every name reached at a state is an index of its table; so is
   every name of an equation of a typing environment, of an
   environment and of an accumulator reached; and the table of a
   later state begins with the table of the earlier one.

   WHAT IT DOES NOT SHOW, AND THE LIMITS THAT STAND.
   - THE THEOREM IS NOT APPLIED TO THE TOY: it is of a function of the
     Rocq text of Simplify, which the toy does not run, and its
     statement over a machine is of the machine of the text only.
     This file shows that its whole premise can hold together on a
     machine that has a maker, at a start and at the state after the
     maker has run. That the premise is all that the proof needs is
     shown by the proof (SimplifyBindingStatesProofs.v), not here.
   - THE MAKER IS NOT A CALL OF THE NEST, NOR OF THE TEXT OF THE
     DECLARED CALL: the nest of the start condition is the two
     projections of the bound variable, which make nothing; NO CALL
     OF THE BINDING WRITES THE STATE. NO RUN HERE MAKES A VARIABLE
     BETWEEN THE START OF THE UNIT AND THE END OF THE BINDING. The laws
     and the claims hold at every state reached, so also after more
     calls of the maker.
   - NO FAILURE OF THE PREMISE OF THE VARIABLE MADE IS SHOWN: the maker
     makes, at the index that is the length of the table, the
     variable of that length and three, on every history. The failure
     shown is of the premise of the variable 0, at the second start.
   - THE TWO TEXTS DO NOT READ THE STATE: the text of an accumulator
     is its environment, of the value. So the two claims of text of a
     value hold at every state read because the part of the text that
     each names is of the value. The texts carry the new name because
     the value does.
   - THE READING OF AN ENVIRONMENT AS THE MODEL'S IS OF NO STATE AND
     DOES NOT SEE THE EQUATIONS: the new name is in the value and in
     the texts, and not in the reading as the model's. The law that
     the reading of an environment follows the states, one of the
     two that the theorem takes, holds for that reason; so does, of
     the fifteen, the one of the reading of an accumulator. The
     readings that read the table are those of a variable and of a
     name.
   - THE EQUATION ADDS NOTHING TO THE MODEL'S ENVIRONMENT. The claim of
     an equation asks that it loses no valuation and keeps the
     simples that may occur in terms; an equation that leaves the
     model's environment as it is has both.
   - NO SIMPLE READS: of the fifteen, the laws of the states on the
     simples, the two tables of the simples and the alias hold with
     nothing to read; the theorem takes none of them. The identifier
     that the maker makes is a variable; its name is the same index;
     neither is a simple.
   - The calls are shown to RETURN along the paths from the first
     start only. No call raises: an exception is not exercised. A
     number of the toy is an integer of any size. A kind is the
     model's; a name mode is a boolean.
   - The nine premises of the model alone hold at two instances, the
     variables [x0] and [x2], with a property after the binding that
     holds of everything (BindingToyModel.v, BindingToyModelX2.v).
   Nothing of the compiler. If no machine, states, readings and calls
   satisfied the two laws, the two laws of the texts, the claims of
   text, the claims about calls and the start condition together,
   this file would not compile.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List Arith Lia.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaKind
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaBindingTime
  FlambdaTypeGrammar FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaTypingEnvInvariantProofs
  FlambdaTypingEnvOperationsSpec FlambdaTypingEnvOperationsProofs
  FlambdaMeetSpec FlambdaMeetKeepsSpec FlambdaMeetStepsProofs.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import FlambdaModelTagsSpec
  SimplifyBindingSpec SimplifyUnaryBindsProofs SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyValueTextsMachineSpec
  SimplifyNameKindMachineSpec SimplifyDefinitionsMachineSpec
  SimplifyEquationClaimsSpec SimplifyBindingMachineSpec BindingToyModel
  BindingToyModelX2.
Import ListNotations.

#[local] Set Elimination Schemes.

(* ======================================================================== *)
(* 1. The machine and its codes                                             *)
(* ======================================================================== *)

(* An entry of the table: a variable of the model. *)
Inductive jcell : Type := EVar (x : variable).

Definition jstate : Type := list jcell.

Definition jb : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

Definition jret {A : Type} (a : A) : m_comp jb A :=
  fun _ s => GReturned a s.

Definition jbind {A B : Type} (m : m_comp jb A) (k : A -> m_comp jb B)
    : m_comp jb B :=
  fun n s =>
    match m n s with
    | GReturned a s' => k a n s'
    | GRaised e s' => GRaised e s'
    | GOut_of_fuel => GOut_of_fuel
    end.

(* The opaque types: a variable and a name are indices of the table; a
   type and a kind are the model's; A TYPING ENVIRONMENT IS AN
   ENVIRONMENT OF THE MODEL AND THE LIST OF THE EQUATIONS THAT WERE
   ADDED TO IT, each a name of the toy and a type; an environment has
   a typing environment; an accumulator has an environment. *)
Inductive jvar : Type := Jv (i : nat).
Inductive jname : Type := Jn (i : nat).
Inductive jty : Type := JTy (t : flambda_type).
Inductive jkind : Type := JKind (k : flambda_kind).
Inductive jte : Type :=
  JTe (e : Typing_env.t) (eqs : list (jname * jty)).
Inductive jdenv : Type := JDenv (te : jte).
Inductive jdacc : Type := JDacc (denv : jdenv).

Definition vidx (v : jvar) : nat := match v with Jv i => i end.
Definition nidx (nm : jname) : nat := match nm with Jn i => i end.
Definition ty_of (t : jty) : flambda_type := match t with JTy t' => t' end.
Definition kd_of (k : jkind) : flambda_kind :=
  match k with JKind k' => k' end.
Definition te_env (te : jte) : Typing_env.t :=
  match te with JTe e _ => e end.
Definition te_eqs (te : jte) : list (jname * jty) :=
  match te with JTe _ eqs => eqs end.
Definition denv_te (e : jdenv) : jte := match e with JDenv te => te end.
Definition dacc_denv (d : jdacc) : jdenv := match d with JDacc e => e end.

(* The names of the opaque types of the toy, and the type of each. *)
Inductive jo : Type :=
| o_var | o_name | o_ty | o_kd | o_te | o_denv | o_dacc.

Definition jEl (o : jo) : Type :=
  match o with
  | o_var => jvar
  | o_name => jname
  | o_ty => jty
  | o_kd => jkind
  | o_te => jte
  | o_denv => jdenv
  | o_dacc => jdacc
  end.

Definition jEl1 (e : Empty_set) : Type -> Type := match e with end.

Abbreviation jcode := (code jo Empty_set).
Abbreviation jocode := (ocode jo Empty_set).
Abbreviation jElq := (El_oc jo jEl Empty_set jEl1).

Definition c_var : jcode := c_opaque o_var.
Definition c_name : jcode := c_opaque o_name.
Definition c_ty : jcode := c_opaque o_ty.
Definition c_kd : jcode := c_opaque o_kd.
Definition c_te : jcode := c_opaque o_te.
Definition c_denv : jcode := c_opaque o_denv.
Definition c_dacc : jcode := c_opaque o_dacc.

(* A bound variable, and a bound name, is a variable and a boolean, its
   name mode (true is the normal one). The text of an accumulator is
   its environment and the unit; the text of an environment is its
   typing environment and the unit. *)
Definition c_bvar : jcode := c_pair c_var c_bool.
Definition c_dat : jcode := c_pair c_denv c_unit.
Definition c_det : jcode := c_pair c_te c_unit.

(* The code of a type of the toy, from its text. *)
Ltac toy_leaf A :=
  lazymatch A with
  | jvar => constr:(c_var)
  | jname => constr:(c_name)
  | jty => constr:(c_ty)
  | jkind => constr:(c_kd)
  | jte => constr:(c_te)
  | jdenv => constr:(c_denv)
  | jdacc => constr:(c_dacc)
  end.

#[local] Hint Extern 0 (Coded jo jEl Empty_set jEl1 ?A) =>
  let c := code_struct jo Empty_set toy_leaf A in
  exact (@Build_Coded jo jEl Empty_set jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 2. The calls                                                             *)
(* ======================================================================== *)

(* THE READING OF A VARIABLE: the variable of its entry in the table of
   the state. *)
Definition jvars (s : jstate) (v : jvar) : variable :=
  match nth_error s (vidx v) with
  | Some (EVar x) => x
  | None => 1%positive
  end.

(* THE NAME OF A VARIABLE: the index of the variable. IT WRITES
   NOTHING. *)
Definition jname_var (v : jvar) : m_comp jb jname := jret (Jn (vidx v)).

(* THE MAKER OF A VARIABLE: it adds at the end of the table the entry
   of the variable of the model whose index is the length of the table
   and three, and answers the index of the entry. *)
Definition jvar_create (_ : unit) : m_comp jb jvar :=
  fun _ s =>
    GReturned (Jv (length s)) (s ++ [EVar (Pos.of_nat (length s + 3))]).

Definition jbv_create (v : jvar) (_ : unit) (mode : bool)
    : m_comp jb (jvar * bool) :=
  jret (v, mode).

Definition jbv_var (x : jvar * bool) : m_comp jb jvar := jret (fst x).

Definition jbv_mode (x : jvar * bool) : m_comp jb bool := jret (snd x).

Definition jkind_of (ty : jty) : m_comp jb jkind :=
  jret (JKind (FlambdaTypeGrammar.kind (ty_of ty))).

Definition jcreate_var (x : jvar * bool) : m_comp jb (jvar * bool) :=
  jret x.

(* THE DEFINITION: the model's definition, in the environment given,
   of the reading of the variable of the bound name at the state of the
   call. The equations are kept. *)
Definition jadd_definition (te : jte) (bn : jvar * bool) (k : jkind)
    : m_comp jb jte :=
  fun _ s =>
    GReturned
      (JTe
         (Typing_env.add_variable_definition (te_env te) (jvars s (fst bn))
            (kd_of k) (mode_of (snd bn)))
         (te_eqs te))
      s.

(* THE EQUATION OF THE TOY: it puts the name and the type before the
   equations of the typing environment, and leaves the model's
   environment as it is. *)
Definition jadd_equation (te : jte) (nm : jname) (ty : jty)
    : m_comp jb jte :=
  jret (JTe (te_env te) ((nm, ty) :: te_eqs te)).

Definition jda_denv (d : jdacc) : m_comp jb jdenv := jret (dacc_denv d).

Definition jde_typing_env (e : jdenv) : m_comp jb jte := jret (denv_te e).

(* The toy has no simple: its alias does not return. *)
Definition jalias (_ : jkind) (_ : unit) : m_comp jb jty :=
  fun _ _ => GOut_of_fuel.

Definition jelements (l : list Z) : m_comp jb (list Z) := jret l.

Definition jpair_elements (l : list (Z * Z)) : m_comp jb (list (Z * Z)) :=
  jret l.

(* THE TEXTS. The text of an accumulator: its environment. The text of
   an environment: its typing environment. Neither reads the state. *)
Definition jda_text (_ : jstate) (d : jdacc) : jdenv * unit :=
  (dacc_denv d, tt).

Definition jde_text (_ : jstate) (e : jdenv) : jte * unit := (denv_te e, tt).

Definition jtext_denv (t : jdenv * unit) : jdenv := fst t.

Definition jde_te (_ : jstate) (e : jdenv) : jte := denv_te e.

(* THE TEXT OF THE ADDING OF A VARIABLE TO AN ENVIRONMENT: the calls of
   the three groups, in the order of the text of the compiler: the
   kind of the type; the bound name and the definition; the variable
   of the bound variable, its name, and the equation. *)
Definition jde_add_variable_text (t : jte * unit) (x : jvar * bool)
    (ty : jty) : m_comp jb (jte * unit) :=
  jbind (jkind_of ty) (fun k =>
  jbind (jcreate_var x) (fun bn =>
  jbind (jadd_definition (fst t) bn k) (fun te1 =>
  jbind (jbv_var x) (fun v =>
  jbind (jname_var v) (fun nm =>
  jbind (jadd_equation te1 nm ty) (fun te2 => jret (te2, tt))))))).

(* THE DECLARED CALL: it runs that text on the text of its argument,
   and answers the environment that has the typing environment
   answered. *)
Definition jde_add_variable (e : jdenv) (x : jvar * bool) (ty : jty)
    : m_comp jb jdenv :=
  jbind (jde_add_variable_text (denv_te e, tt) x ty)
    (fun t => jret (JDenv (fst t))).

(* THE TEXT OF THE ADDING OF A VARIABLE TO AN ACCUMULATOR: the adding
   to its environment, and the accumulator with the environment
   answered. *)
Definition jda_add_variable_text (t : jdenv * unit) (x : jvar * bool)
    (ty : jty) : m_comp jb (jdenv * unit) :=
  jbind (jde_add_variable (fst t) x ty) (fun e' => jret (e', tt)).

Definition jda_add_variable (d : jdacc) (x : jvar * bool) (ty : jty)
    : m_comp jb jdacc :=
  jbind (jda_add_variable_text (dacc_denv d, tt) x ty)
    (fun t => jret (JDacc (fst t))).

Abbreviation jcall := (ccall jo jEl Empty_set jEl1 jb).
Abbreviation jmk := (@mk_ccall jo jEl Empty_set jEl1 jb).

(* THE LIST. The two texts are computations of the toy and are not in
   it. *)
Definition jcalls (c : jcall) : Prop :=
  c = jmk c_var c_name jname_var
  \/ c = jmk (c_pair (c_pair c_var c_unit) c_bool) c_bvar
           (fun p => jbv_create (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_bvar c_var jbv_var
  \/ c = jmk c_bvar c_bool jbv_mode
  \/ c = jmk c_ty c_kd jkind_of
  \/ c = jmk c_bvar c_bvar jcreate_var
  \/ c = jmk (c_pair (c_pair c_te c_bvar) c_kd) c_te
           (fun p => jadd_definition (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_pair (c_pair c_te c_name) c_ty) c_te
           (fun p => jadd_equation (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk c_dacc c_denv jda_denv
  \/ c = jmk c_denv c_te jde_typing_env
  \/ c = jmk (c_pair (c_pair c_denv c_bvar) c_ty) c_denv
           (fun p => jde_add_variable (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_pair (c_pair c_dacc c_bvar) c_ty) c_dacc
           (fun p => jda_add_variable (fst (fst p)) (snd (fst p)) (snd p))
  \/ c = jmk (c_list c_Z) (c_list c_Z) jelements
  \/ c = jmk (c_list (c_pair c_Z c_Z)) (c_list (c_pair c_Z c_Z))
           jpair_elements
  \/ c = jmk c_unit c_var jvar_create.

(* THE STARTS: the table that has the one variable [x0]; and, FOR A
   STATE OF ANOTHER HISTORY, the table that has the one variable [x1].
   THE SEED, at a start: the variable 0 of the toy, the unknown type of
   the naked immediates, and the accumulator that has the model's
   empty environment and no equation. *)
Definition js0 : jstate := [EVar x0].
Definition jt0 : jstate := [EVar x1].
Definition jty0 : jty := JTy (unknown kni).
Definition jdacc0 : jdacc := JDacc (JDenv (JTe Typing_env.create [])).

Definition jstart (s : jstate) : Prop := s = js0 \/ s = jt0.

Definition jseed (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_var => fun v => jstart s /\ v = Jv 0
    | o_ty => fun t => jstart s /\ t = jty0
    | o_dacc => fun d => jstart s /\ d = jdacc0
    | o_name => fun _ => False
    | o_kd => fun _ => False
    | o_te => fun _ => False
    | o_denv => fun _ => False
    end
  | oc1 _ _ e _ => match e with end
  end.

(* THE STATES: the set reached by the list from the starts. *)
Definition jstates : cstates jo jEl Empty_set jEl1 jb :=
  creached_states jcalls jstart jseed.

(* ======================================================================== *)
(* 3. The readings and the views                                            *)
(* ======================================================================== *)

(* THE READING OF AN ENVIRONMENT: the model's environment that it has,
   where that one has the model's invariant and is free of tags. A
   reading of no state; it does not see the equations. *)
Definition jenv_reads (te : jte) (tenv : Typing_env.t) : Prop :=
  tenv = te_env te /\ typing_env_invariant (te_env te)
  /\ tag_free (te_env te).

Definition jreadings (s : jstate)
    : greadings jdacc jte jty unit (jvar * bool) :=
  {| r_simple := fun _ => None;
     r_type := fun ty => Some (ty_of ty);
     r_env := jenv_reads;
     r_type_of_variable := fun _ _ => None;
     r_accumulator := fun d => jenv_reads (denv_te (dacc_denv d)) |}.

Definition jnum (s : jstate) : gnum_readings Z (list Z) (list (Z * Z)) :=
  {| n_value := fun z => z;
     n_fits := fun _ => True;
     n_contents := fun l => l;
     n_pair_contents := fun l => l |}.

(* THE VIEW OF THE NAMES: the variable of the entry at the index of a
   name, where the table has that index; and the reading of that
   description. *)
Definition jnames : gtable_view jb jname variable :=
  Build_gtable_view jb jname variable
    (fun (s : jstate) (nm : jname) =>
       match nth_error s (nidx nm) with
       | Some (EVar x) => Some x
       | None => None
       end).

Definition jnmr (x : variable) (n : name) : Prop := n = Name_var x.

(* The two views of the simples: empty. *)
Definition jno_view : gtable_view jb unit unit :=
  Build_gtable_view jb unit unit (fun _ _ => None).

Definition jno_const (_ : unit) (_ : const) : Prop := False.
Definition jno_var (_ : unit) (_ : variable) : Prop := False.

(* ======================================================================== *)
(* 4. The invariant of the set reached                                      *)
(* ======================================================================== *)

(* Every name of an equation of a typing environment is an index of
   the table. *)
Definition te_ok (s : jstate) (te : jte) : Prop :=
  Forall (fun p : jname * jty => nidx (fst p) < length s) (te_eqs te).

Definition inv_I (q : jocode) (s : jstate) : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_var => fun v => vidx v < length s
    | o_name => fun nm => nidx nm < length s
    | o_ty => fun _ => True
    | o_kd => fun _ => True
    | o_te => fun te => te_ok s te
    | o_denv => fun e => te_ok s (denv_te e)
    | o_dacc => fun d => te_ok s (denv_te (dacc_denv d))
    end
  | oc1 _ _ e _ => match e with end
  end.

Lemma te_ok_app (s r : jstate) (te : jte) :
  te_ok s te -> te_ok (s ++ r) te.
Proof.
  unfold te_ok. apply Forall_impl. intros p Hp. rewrite length_app. lia.
Qed.

Definition inv_J (s : jstate) : Prop := True.

Definition inv_K (s s' : jstate) : Prop := exists r, s' = s ++ r.

(* The typing environment that the adding of a variable answers: the
   model's definition of [x_m], and the equation of the name [i] and
   the type before the equations given. *)
Definition te_added (te : jte) (x_m : variable) (ty : jty) (mode : bool)
    (i : nat) : jte :=
  JTe
    (Typing_env.add_variable_definition (te_env te) x_m
       (FlambdaTypeGrammar.kind (ty_of ty)) (mode_of mode))
    ((Jn i, ty) :: te_eqs te).

(* WHAT THE TEXT OF THE ADDING TO AN ENVIRONMENT ANSWERS: the model's
   definition of the reading of the variable of the bound variable at
   the state of the call, in the typing environment given, WITH THE
   EQUATION OF THE NAME OF THAT VARIABLE; AND THE STATE IS LEFT AS IT
   IS. *)
Lemma jde_add_variable_text_run (t : jte * unit) (x : jvar * bool)
    (ty : jty) (n : nat) (s : jstate) :
  jde_add_variable_text t x ty n s
  = GReturned
      (te_added (fst t) (jvars s (fst x)) ty (snd x) (vidx (fst x)), tt) s.
Proof. reflexivity. Qed.

Lemma jde_add_variable_run (e : jdenv) (x : jvar * bool) (ty : jty)
    (n : nat) (s : jstate) :
  jde_add_variable e x ty n s
  = GReturned
      (JDenv
         (te_added (denv_te e) (jvars s (fst x)) ty (snd x) (vidx (fst x))))
      s.
Proof. reflexivity. Qed.

Lemma jda_add_variable_run (d : jdacc) (x : jvar * bool) (ty : jty)
    (n : nat) (s : jstate) :
  jda_add_variable d x ty n s
  = GReturned
      (JDacc
         (JDenv
            (te_added (denv_te (dacc_denv d)) (jvars s (fst x)) ty (snd x)
               (vidx (fst x)))))
      s.
Proof. reflexivity. Qed.

(* The typing environment answered has names that are indices of the
   table, where the one given had and the name added is one. *)
Lemma te_added_ok (s : jstate) (te : jte) (x_m : variable) (ty : jty)
    (mode : bool) (i : nat) :
  te_ok s te -> i < length s -> te_ok s (te_added te x_m ty mode i).
Proof. intros Hte Hi. constructor; [exact Hi | exact Hte]. Qed.

Lemma inv_K_refl (s : jstate) : inv_K s s.
Proof. exists []. rewrite app_nil_r. reflexivity. Qed.

(* THE INVARIANT: every variable and every name reached is an index of
   the table; so is every name of an equation of a typing environment
   reached, of an environment reached, of an accumulator reached; and
   a later state's table begins with the earlier one. *)
Lemma joint_invariant :
  (forall (q : jocode) (s : jstate) (v : jElq q),
     creached jcalls jstart jseed q s v -> inv_I q s v)
  /\ (forall s : jstate, cstate jcalls jstart jseed s -> inv_J s)
  /\ (forall s s' : jstate,
        cafter jcalls jstart jseed s s' -> inv_K s s').
Proof.
  apply (creached_invariant _ _ _ _ _ jcalls jstart jseed inv_I inv_J inv_K).
  - exact inv_K_refl.
  - intros s1 s2 s3 [r1 ->] [r2 ->]. exists (r1 ++ r2).
    rewrite app_assoc. reflexivity.
  - intros [o | e a] s s' v Hv [r ->]; [ | destruct e].
    destruct o; cbn in *; try exact I;
      first [rewrite length_app; lia | exact (te_ok_app s r _ Hv)].
  - intros s _. exact I.
  - intros [o | e a] s v Hv; [ | destruct e].
    destruct o; cbn in *;
      first
        [ exact I
        | destruct Hv as [[-> | ->] ->]; cbn; lia
        | destruct Hv as [_ ->]; constructor
        | destruct Hv ].
  - intros c x n s Hc _ Hx.
    destruct Hc
      as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [->
          | [-> | [-> | [-> | ->]]]]]]]]]]]]]];
      cbn [ccall_run ccall_in ccall_out m_run jb] in *.
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | ]].
      exact (conj (proj1 (proj1 Hx)) I).
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | ]].
      exact (proj1 Hx).
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact I]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact I]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | ]].
      exact (proj1 (proj1 Hx)).
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | ]].
      constructor; [exact (proj2 (proj1 Hx)) | exact (proj1 (proj1 Hx))].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + rewrite (jde_add_variable_run (fst (fst x)) (snd (fst x)) (snd x) n s).
      split; [exact I | split; [exact (inv_K_refl s) | ]].
      exact
        (te_added_ok s _ _ _ _ _ (proj1 (proj1 Hx))
           (proj1 (proj2 (proj1 Hx)))).
    + rewrite (jda_add_variable_run (fst (fst x)) (snd (fst x)) (snd x) n s).
      split; [exact I | split; [exact (inv_K_refl s) | ]].
      exact
        (te_added_ok s _ _ _ _ _ (proj1 (proj1 Hx))
           (proj1 (proj2 (proj1 Hx)))).
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + cbn in *. split; [exact I | split; [exact (inv_K_refl s) | exact Hx]].
    + cbn in *. split; [exact I | split; [eexists; reflexivity | ]].
      cbn. rewrite length_app. cbn. lia.
Qed.

(* ======================================================================== *)
(* 5. What the invariant gives, in the forms of the class                   *)
(* ======================================================================== *)

Ltac in_jcalls := repeat (first [left; reflexivity | right]); reflexivity.

Lemma j_ok_start : gok jstates js0.
Proof.
  exact (@cstate_start _ _ _ _ _ jcalls jstart jseed js0 (or_introl eq_refl)).
Qed.

Lemma j_ok_other : gok jstates jt0.
Proof.
  exact (@cstate_start _ _ _ _ _ jcalls jstart jseed jt0 (or_intror eq_refl)).
Qed.

Lemma j_stays_app (s s' : jstate) :
  gstays jstates s s' -> exists r, s' = s ++ r.
Proof. intro H. exact (proj2 (proj2 joint_invariant) s s' H). Qed.

Lemma j_stays_trans (s1 s2 s3 : jstate) :
  gstays jstates s1 s2 -> gstays jstates s2 s3 -> gstays jstates s1 s3.
Proof.
  exact
    (cstays_trans jstates
       (creached_stays_laws _ _ _ _ jb jcalls jstart jseed) s1 s2 s3).
Qed.

Lemma j_same_or_ok (s s' : jstate) :
  gstays jstates s s' -> s' = s \/ gok jstates s.
Proof.
  intro H. exact (cafter_same_or_reached _ _ _ _ _ jcalls jstart jseed s s' H).
Qed.

Lemma j_held_var (s : jstate) (v : jvar) :
  gok jstates s -> gheld jstates s v -> vidx v < length s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_var) s v (H Hs)).
Qed.

Lemma j_held_name (s : jstate) (nm : jname) :
  gok jstates s -> gheld jstates s nm -> nidx nm < length s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_name) s nm (H Hs)).
Qed.

(* An index below the length at a state with [ok] reads the same at a
   later state. *)
Lemma j_idx_follows (s s' : jstate) (i : nat) :
  gstays jstates s s' -> (gok jstates s -> i < length s) ->
  nth_error s' i = nth_error s i.
Proof.
  intros Hst Hi. destruct (j_same_or_ok s s' Hst) as [-> | Hok];
    [reflexivity | ].
  destruct (j_stays_app s s' Hst) as [r ->].
  apply nth_error_app1. exact (Hi Hok).
Qed.

(* A VARIABLE HELD READS THE SAME AT A LATER STATE. *)
Lemma j_vars_follow (s s' : jstate) (v : jvar) :
  gstays jstates s s' -> gheld jstates s v -> jvars s' v = jvars s v.
Proof.
  intros Hst Hv. unfold jvars.
  rewrite (j_idx_follows s s' (vidx v) Hst
             (fun Hok => j_held_var s v Hok Hv)).
  reflexivity.
Qed.

(* A call of the list that returns from a state with [ok] that holds
   its input: the state after has [ok] and holds the answer, and comes
   after. *)
Lemma j_returns_held (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  m_run jb _ (ccall_run c x) n s = GReturned r s' ->
  gok jstates s' /\ cheld jstates (ccall_out c) s' r
  /\ gstays jstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ jb jcalls jstart jseed c x Hc n s Hok Hx)
    as H.
  unfold gwp in H. rewrite E in H. destruct H as (H1 & H2 & _ & H4).
  split; [exact H1 | split; [exact H2 | exact H4]].
Qed.

(* The environment of a held accumulator is held, and the typing
   environment of a held environment: the list has the calls that
   answer them. *)
Lemma j_denv_held (s : jstate) (d : jdacc) :
  gheld jstates s d -> gheld jstates s (dacc_denv d).
Proof.
  intros Hd Hs.
  apply (@creached_returns jo jEl Empty_set jEl1 jb jcalls jstart jseed
           (jmk c_dacc c_denv jda_denv) d 0 s s (dacc_denv d)
           (existT jElq (oc0 _ _ o_denv) (dacc_denv d))).
  - in_jcalls.
  - exact Hs.
  - intros q [Hq | []]. subst q. exact (Hd Hs).
  - reflexivity.
  - left. reflexivity.
Qed.

Lemma j_te_held (s : jstate) (e : jdenv) :
  gheld jstates s e -> gheld jstates s (denv_te e).
Proof.
  intros He Hs.
  apply (@creached_returns jo jEl Empty_set jEl1 jb jcalls jstart jseed
           (jmk c_denv c_te jde_typing_env) e 0 s s (denv_te e)
           (existT jElq (oc0 _ _ o_te) (denv_te e))).
  - in_jcalls.
  - exact Hs.
  - intros q [Hq | []]. subst q. exact (He Hs).
  - reflexivity.
  - left. reflexivity.
Qed.

(* The seed is held at the first start. *)
Lemma j_seed_held : gheld jstates js0 (jdacc0, (Jv 0, true), jty0).
Proof.
  split; [split; [ | split; [ | exact I]] | ]; intros _;
    apply creached_seed; exact (conj (or_introl eq_refl) eq_refl).
Qed.

(* ======================================================================== *)
(* 6. The laws                                                              *)
(* ======================================================================== *)

(* THE WHOLE GROUP OF LAWS OVER A MACHINE, its fifteen fields. *)
Definition jb_state_laws_statement : Prop :=
  gstate_laws jo jEl Empty_set jEl1 jb c_dacc c_te c_ty c_unit c_bvar c_Z
    (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_kd jstates jreadings jnum
    jno_view jno_const jno_view jno_var jalias jelements jpair_elements.

Theorem jb_state_laws : jb_state_laws_statement.
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - intros s s' te tenv _ _. split; intro H; exact H.
  - reflexivity.
  - intros s dacc x ty _ _ H. discriminate H.
  - intros s s' _. repeat split; intro H; exact H.
  - intros s s' dacc tenv _ _. split; intro H; exact H.
  - intros s v c _ _. split; [discriminate | ].
    intros [d [H _]]. discriminate H.
  - intros s s' _ i d H. discriminate H.
  - intros s s' _ i d H. discriminate H.
  - intros s v x _ _. split; [discriminate | ].
    intros [d [H _]]. discriminate H.
  - intros s nums _ _. exists 0. reflexivity.
  - intros s ps _ _. exists 0. reflexivity.
  - intros s i1 i2 x _ [d [H _]]. discriminate H.
  - intros k v n s _ _. exact I.
Qed.

(* THE TWO LAWS THAT THE THEOREM TAKES: the reading of a type and of an
   environment follows the states. They are the second and the third
   of the fifteen. *)
Definition jb_type_env_follow_statement : Prop :=
  gtype_env_follow jo jEl Empty_set jEl1 jb c_dacc c_te c_ty c_unit c_bvar
    jstates jreadings.

Theorem jb_type_env_follow : jb_type_env_follow_statement.
Proof.
  destruct jb_state_laws as [_ F2 F3 _ _ _ _ _ _ _ _ _ _ _ _].
  constructor; [exact F2 | exact F3].
Qed.

(* THE TEXT OF A VALUE HELD IS HELD, of the two texts. *)
Definition jb_text_held_statement : Prop :=
  creading_held jstates c_dacc c_dat jda_text
  /\ creading_held jstates c_denv c_det jde_text.

Theorem jb_text_held : jb_text_held_statement.
Proof.
  split.
  - intros s d _ Hd. exact (conj (j_denv_held s d Hd) I).
  - intros s e _ He. exact (conj (j_te_held s e He) I).
Qed.

(* THE LAWS OF [cstays] OF THE SET, and every call of the list keeps
   the states. *)
Definition jb_stays_laws_statement : Prop := cstays_laws jstates.

Theorem jb_stays_laws : jb_stays_laws_statement.
Proof. exact (creached_stays_laws _ _ _ _ jb jcalls jstart jseed). Qed.

Definition jb_calls_keep_statement : Prop :=
  forall (c : jcall) (x : El jEl jEl1 (ccall_in c)),
    jcalls c ->
    ccall_keeps jstates (ccall_in c) (ccall_out c) x (ccall_run c x).

Theorem jb_calls_keep : jb_calls_keep_statement.
Proof. exact (creached_call_keeps _ _ _ _ jb jcalls jstart jseed). Qed.

(* ======================================================================== *)
(* 7. The claims of text                                                    *)
(* ======================================================================== *)

(* THE TWO CLAIMS OF TEXT OF A VALUE. *)
Definition jb_value_text_claims_statement : Prop :=
  gvalue_text_claims jb jda_text jtext_denv jde_te jda_denv jde_typing_env.

Theorem jb_value_text_claims : jb_value_text_claims_statement.
Proof. constructor; intros sx x n s; reflexivity. Qed.

(* THE UNIT'S OWN TWO: each declared call runs as its text, through the
   reading of its answer as a text. *)
Definition jb_binding_text_claims_statement : Prop :=
  gbinding_text_claims jb jda_text jde_text jda_add_variable
    jda_add_variable_text jde_add_variable jde_add_variable_text.

Theorem jb_binding_text_claims : jb_binding_text_claims_statement.
Proof.
  constructor.
  - intros sx d x ty n s.
    change
      (gresult_map (jda_text sx) (jda_add_variable d x ty n s)
       = jda_add_variable_text (dacc_denv d, tt) x ty n s).
    unfold jda_add_variable, jbind.
    destruct (jda_add_variable_text (dacc_denv d, tt) x ty n s)
      as [[e' []] s' | e s' | ]; reflexivity.
  - intros sx e x ty n s.
    change
      (gresult_map (jde_text sx) (jde_add_variable e x ty n s)
       = jde_add_variable_text (denv_te e, tt) x ty n s).
    unfold jde_add_variable, jbind.
    destruct (jde_add_variable_text (denv_te e, tt) x ty n s)
      as [[te' []] s' | e' s' | ]; reflexivity.
Qed.

(* ======================================================================== *)
(* 8. The three groups of claims                                            *)
(* ======================================================================== *)

(* THE NAME OF A VARIABLE AND THE KIND OF A TYPE. *)
Definition jb_name_kind_claims_statement : Prop :=
  gname_kind_claims jo jEl Empty_set jEl1 jb jstates c_ty c_var c_kd
    jreadings jnames jnmr jvars kd_of jname_var jkind_of.

Theorem jb_name_kind_claims : jb_name_kind_claims_statement.
Proof.
  split.
  - intros v n s Hok Hv. unfold gwp. cbn [m_run jb].
    unfold jname_var, jret.
    pose proof (j_held_var s v Hok Hv) as Hlt.
    exists (jvars s v). split; [ | reflexivity].
    cbn. unfold jvars.
    destruct (nth_error s (vidx v)) as [[y] | ] eqn:E; [reflexivity | ].
    apply nth_error_None in E. lia.
  - intros ty ty_m n s _ _. cbn. intro H. injection H as <-. reflexivity.
Qed.

(* THE DEFINITION. *)
Definition jb_definitions_claims_statement : Prop :=
  gdefinitions_claims jo jEl Empty_set jEl1 jb jstates c_te c_bvar c_var
    c_unit c_bvar c_kd jreadings jvars kd_of true jbv_create jbv_var
    jbv_mode jcreate_var jadd_definition.

Theorem jb_definitions_claims : jb_definitions_claims_statement.
Proof.
  split.
  - intros v uid n s _ Hh. cbn.
    split; intros n2 s2 _ Hst _; cbn; [ | reflexivity].
    exact (j_vars_follow s s2 v Hst (proj1 Hh)).
  - intros te x k tenv x_m s0 [Hv Hm] n s _ Hst _. cbn.
    intros n2 s2 Hok2 Hst2 Hh2. unfold gwp. cbn.
    intros [-> [Hinv Htf]] Hmem.
    pose proof
      (Hv n2 s2 Hok2 (j_stays_trans s0 s s2 Hst Hst2) (proj2 (proj1 Hh2)))
      as E.
    pose proof
      (Hm n2 s2 Hok2 (j_stays_trans s0 s s2 Hst Hst2) (proj2 (proj1 Hh2)))
      as Em.
    cbn in E, Em. rewrite E, Em. cbn [mode_of].
    exists (variable_defined (te_env te) x_m (kd_of k)). split.
    + split; [reflexivity | split].
      * exact (add_variable_definition_invariant (te_env te) x_m (kd_of k)
                 MM.normal Hinv Hmem).
      * exact (defined_tag_free (te_env te) x_m (kd_of k) Htf).
    + exact (defined_holds (te_env te) x_m (kd_of k) Hinv Htf Hmem).
Qed.

(* THE JOINED FIELD OF THE DEFINITION, ALONE: what the theorem takes of
   that group. *)
Definition jb_definition_joined_statement : Prop :=
  gdefinition_joined jo jEl Empty_set jEl1 jb jstates c_te c_bvar c_bvar c_kd
    jreadings jvars kd_of true jbv_var jbv_mode jcreate_var jadd_definition
    definition_holds.

Theorem jb_definition_joined : jb_definition_joined_statement.
Proof. destruct jb_definitions_claims as [_ H]. exact H. Qed.

(* THE ADDING OF AN EQUATION. *)
Definition jb_equation_claims_statement : Prop :=
  gequation_claims jo jEl Empty_set jEl1 jb jstates c_te c_name c_ty
    jreadings jnames jnmr jadd_equation.

Theorem jb_equation_claims : jb_equation_claims_statement.
Proof.
  split. intros te nm ty tenv n t fuel s _ _. cbn.
  intros [[-> [Hinv Htf]] _]. exists (te_env te).
  split; [split; [reflexivity | split; assumption] | ]. split.
  - intros statics valuation w _ Hsat Htags _ _ _. exists valuation.
    split; [apply extended_from_refl | ]. split; assumption.
  - intro sm. reflexivity.
Qed.

(* ======================================================================== *)
(* 9. The whole premise, at a start                                         *)
(* ======================================================================== *)

Definition jx0 : jvar * bool := (Jv 0, true).

(* THE BOUND VARIABLE HAS THE READING [x0] FROM THE STATES AFTER THE
   FIRST START. *)
Lemma j_bound_reads :
  gbound_variable_reads jo jEl Empty_set jEl1 jb jstates c_bvar jvars true
    jbv_var jbv_mode js0 jx0 x0.
Proof.
  split; intros n s _ Hst _; cbn; [ | reflexivity].
  destruct (j_stays_app js0 s Hst) as [r ->]. reflexivity.
Qed.

(* THE WHOLE PREMISE OF THE THEOREM, the one conjunction
   [gbinding_premise] (SimplifyBindingMachineSpec.v), AT THE TOY: of
   the first start, the first accumulator, the bound variable of the
   variable 0 at the normal mode, the unknown type of the naked
   immediates, and the values of the model of BindingToyModel.v. *)
Definition jb_whole_premise_statement : Prop :=
  gbinding_premise jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty c_unit
    c_bvar c_kd c_name c_var c_bvar c_denv c_dat c_det variable bool
    jreadings jnames jnmr jvars kd_of true jda_text jde_text jtext_denv
    jde_te jda_denv jde_typing_env jda_add_variable jda_add_variable_text
    jde_add_variable jde_add_variable_text jname_var jkind_of jbv_var
    jbv_mode jcreate_var jadd_definition jadd_equation toy_good toy_good'
    jdacc0 jx0 jty0 Typing_env.create x0 (unknown kni) toy_d js0.

Theorem jb_whole_premise : jb_whole_premise_statement.
Proof.
  unfold jb_whole_premise_statement, gbinding_premise.
  split; [exact jb_type_env_follow | ].
  split; [exact (proj1 jb_text_held) | ].
  split; [exact (proj2 jb_text_held) | ].
  split; [exact jb_value_text_claims | ].
  split; [exact jb_binding_text_claims | ].
  split; [exact jb_name_kind_claims | ].
  split; [exact jb_definition_joined | ].
  split; [exact jb_equation_claims | ].
  split; [exact toy_model_premises | ].
  split; [exact j_ok_start | ].
  split; [exact j_seed_held | ].
  split.
  { split; [reflexivity | ].
    split; [exact create_invariant | exact create_tag_free]. }
  split; [reflexivity | exact j_bound_reads].
Qed.

(* WHAT IS STATED BESIDE THE INSTANCE: an accumulator has the same
   readings as the typing environment of its text, at every state; that
   typing environment is the composition of the readings of the
   claims of text of a value. *)
Definition jb_accumulator_ties_statement : Prop :=
  forall (s : jstate) (d : jdacc) (tenv : Typing_env.t),
    gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
      jda_text jtext_denv jde_te s d
    = jde_te s (jtext_denv (jda_text s d))
    /\ (r_accumulator (jreadings s) d tenv
        <-> r_env (jreadings s)
              (gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv
                 c_dat jda_text jtext_denv jde_te s d)
              tenv).

Theorem jb_accumulator_ties : jb_accumulator_ties_statement.
Proof.
  intros s d tenv. split; [reflexivity | ]. split; intro H; exact H.
Qed.

(* ======================================================================== *)
(* 10. The binding, run from the start                                      *)
(* ======================================================================== *)

(* The model's definition of [x0] in the empty environment; the typing
   environment answered, which has the equation of the name of the
   variable 0; the environment and the accumulator returned. *)
Definition je1 : Typing_env.t := variable_defined Typing_env.create x0 kni.
Definition jte1 : jte := JTe je1 [(Jn 0, jty0)].
Definition jdenv1 : jdenv := JDenv jte1.
Definition jdacc1 : jdacc := JDacc jdenv1.

Lemma je1_reads (eqs : list (jname * jty)) : jenv_reads (JTe je1 eqs) je1.
Proof.
  split; [reflexivity | ]. split.
  - exact (add_variable_definition_invariant Typing_env.create x0 kni
             MM.normal create_invariant eq_refl).
  - exact (defined_tag_free Typing_env.create x0 kni create_tag_free).
Qed.

(* THE DECLARED CALL, RUN FROM THE FIRST START, and each of its steps.
   NO STEP WRITES THE STATE: the name of the variable 0 is the name
   0. *)
Definition jb_binding_run_statement : Prop :=
  (* the declared call, from the first start *)
  m_run jb _ (jda_add_variable jdacc0 jx0 jty0) 0 js0 = GReturned jdacc1 js0
  (* its steps: the kind; the bound name and the definition *)
  /\ m_run jb _ (jkind_of jty0) 0 js0 = GReturned (JKind kni) js0
  /\ m_run jb _ (jcreate_var jx0) 0 js0 = GReturned jx0 js0
  /\ m_run jb _ (jadd_definition (JTe Typing_env.create []) jx0 (JKind kni))
       0 js0
     = GReturned (JTe je1 []) js0
  (* the variable of the bound variable *)
  /\ m_run jb _ (jbv_var jx0) 0 js0 = GReturned (Jv 0) js0
  /\ gok jstates js0 /\ gheld jstates js0 (Jv 0)
  (* ITS NAME: THE STATE IS LEFT AS IT IS *)
  /\ m_run jb _ (jname_var (Jv 0)) 0 js0 = GReturned (Jn 0) js0
  /\ gheld jstates js0 (Jn 0)
  /\ greads_at jnames jnmr js0 (Jn 0) (Name_var x0)
  (* the equation: its five premises at the state of its call *)
  /\ @gequation_asked jb jdacc jte jty unit (jvar * bool) jname variable
       jreadings jnames jnmr js0 (JTe je1 []) (Jn 0) jty0 je1 (Name_var x0)
       (unknown kni)
  /\ m_run jb _ (jadd_equation (JTe je1 []) (Jn 0) jty0) 0 js0
     = GReturned jte1 js0
  (* the typing environment of the text of the accumulator returned
     reads at the state after *)
  /\ r_env (jreadings js0)
       (gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
          jda_text jtext_denv jde_te js0 jdacc1)
       je1
  /\ Typing_env.mem_simple (Some MM.normal) je1 (Var x0) = true
  /\ typing_env_kept Typing_env.create je1.

Theorem jb_binding_run : jb_binding_run_statement.
Proof.
  unfold jb_binding_run_statement.
  assert (Hmem : Typing_env.mem None Typing_env.create (Name_var x0) = false)
    by reflexivity.
  pose proof (defined_kept Typing_env.create x0 kni Hmem create_fits)
    as Hkept.
  destruct j_seed_held as [[Hd0 [Hv0 _]] Hty0].
  destruct
    (j_returns_held (jmk c_var c_name jname_var) (Jv 0) 0 js0 js0 (Jn 0)
       ltac:(in_jcalls) j_ok_start Hv0 eq_refl)
    as (_ & Hn0 & _).
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ]. split; [exact j_ok_start | ].
  split; [exact Hv0 | ]. split; [reflexivity | ].
  split; [exact Hn0 | ].
  split; [exists x0; split; reflexivity | ].
  split.
  { split; [exact (je1_reads []) | ].
    split; [exists x0; split; reflexivity | ].
    split; [reflexivity | ].
    split; [exact (proj1 Hkept) | exact (unknown_fits je1 kni)]. }
  split; [reflexivity | ].
  split; [exact (je1_reads _) | ].
  split; [reflexivity | exact Hkept].
Qed.

(* What the invariant gives of a typing environment, an environment
   and an accumulator held. *)
Lemma j_held_te (s : jstate) (te : jte) :
  gok jstates s -> gheld jstates s te -> te_ok s te.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_te) s te (H Hs)).
Qed.

Lemma j_held_denv (s : jstate) (e : jdenv) :
  gok jstates s -> gheld jstates s e -> te_ok s (denv_te e).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_denv) s e (H Hs)).
Qed.

Lemma j_held_dacc (s : jstate) (d : jdacc) :
  gok jstates s -> gheld jstates s d -> te_ok s (denv_te (dacc_denv d)).
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_dacc) s d (H Hs)).
Qed.

(* ======================================================================== *)
(* 11. A maker of a variable, run before the start of the unit              *)
(* ======================================================================== *)

(* THE STATE AFTER THE MAKER OF A VARIABLE HAS RUN FROM THE FIRST START,
   and the bound variable of the variable that it made, at the normal
   mode. That state is a start of the unit: the whole premise is shown
   there, of the variable made. *)
Definition jsv : jstate := js0 ++ [EVar x2].
Definition jx2 : jvar * bool := (Jv 1, true).

(* The maker's call from the first start: the state after is of the
   record, holds the variable made, and comes after the first
   start. *)
Lemma j_variable_maker_call :
  gok jstates jsv /\ gheld jstates jsv (Jv 1) /\ gstays jstates js0 jsv.
Proof.
  exact
    (j_returns_held (jmk c_unit c_var jvar_create) tt 0 js0 jsv (Jv 1)
       ltac:(in_jcalls) j_ok_start I eq_refl).
Qed.

(* A call of the list that returns from a state with [ok] that holds
   its input: what the state before held, the state after holds. *)
Lemma j_returns_grows (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  m_run jb _ (ccall_run c x) n s = GReturned r s' ->
  forall (c0 : jcode) (v : El jEl jEl1 c0),
    cheld jstates c0 s v -> cheld jstates c0 s' v.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ jb jcalls jstart jseed c x Hc n s Hok Hx)
    as H.
  unfold gwp in H. rewrite E in H. destruct H as (_ & _ & H3 & _).
  exact H3.
Qed.

(* The state after the maker's call holds the first accumulator, the
   bound variable of the variable made, and the type. *)
Lemma j_seed_held_made : gheld jstates jsv (jdacc0, jx2, jty0).
Proof.
  destruct j_seed_held as [[Hd0 _] Hty0].
  pose proof
    (j_returns_grows (jmk c_unit c_var jvar_create) tt 0 js0 jsv (Jv 1)
       ltac:(in_jcalls) j_ok_start I eq_refl)
    as G.
  split; [split; [exact (G c_dacc jdacc0 Hd0) | split; [ | exact I]] | ].
  - exact (proj1 (proj2 j_variable_maker_call)).
  - exact (G c_ty jty0 Hty0).
Qed.

(* THE BOUND VARIABLE OF THE VARIABLE MADE HAS THE READING [x2] FROM THE
   STATES AFTER THE MAKER'S CALL. *)
Lemma j_bound_reads_made :
  gbound_variable_reads jo jEl Empty_set jEl1 jb jstates c_bvar jvars true
    jbv_var jbv_mode jsv jx2 x2.
Proof.
  split; intros n s _ Hst _; cbn; [ | reflexivity].
  destruct (j_stays_app jsv s Hst) as [r ->]. reflexivity.
Qed.

(* THE WHOLE PREMISE OF THE THEOREM, the one conjunction
   [gbinding_premise], AT THE STATE AFTER THE MAKER'S CALL: of that
   state, the first accumulator, THE BOUND VARIABLE OF THE VARIABLE
   MADE, the unknown type of the naked immediates, and the values of
   the model of BindingToyModelX2.v. *)
Definition jb_whole_premise_made_statement : Prop :=
  gbinding_premise jo jEl Empty_set jEl1 jb jstates c_dacc c_te c_ty c_unit
    c_bvar c_kd c_name c_var c_bvar c_denv c_dat c_det variable bool
    jreadings jnames jnmr jvars kd_of true jda_text jde_text jtext_denv
    jde_te jda_denv jde_typing_env jda_add_variable jda_add_variable_text
    jde_add_variable jde_add_variable_text jname_var jkind_of jbv_var
    jbv_mode jcreate_var jadd_definition jadd_equation toy_good toy_good'
    jdacc0 jx2 jty0 Typing_env.create x2 (unknown kni) toy_d jsv.

Theorem jb_whole_premise_made : jb_whole_premise_made_statement.
Proof.
  unfold jb_whole_premise_made_statement, gbinding_premise.
  split; [exact jb_type_env_follow | ].
  split; [exact (proj1 jb_text_held) | ].
  split; [exact (proj2 jb_text_held) | ].
  split; [exact jb_value_text_claims | ].
  split; [exact jb_binding_text_claims | ].
  split; [exact jb_name_kind_claims | ].
  split; [exact jb_definition_joined | ].
  split; [exact jb_equation_claims | ].
  split; [exact toy_model_premises_x2 | ].
  split; [exact (proj1 j_variable_maker_call) | ].
  split; [exact j_seed_held_made | ].
  split.
  { split; [reflexivity | ].
    split; [exact create_invariant | exact create_tag_free]. }
  split; [reflexivity | exact j_bound_reads_made].
Qed.

(* THE MAKER OF A VARIABLE, RUN BEFORE THE START OF THE UNIT. From the
   first start, a state with [ok], it answers the variable 1 and the
   table has one entry more. The variable is held after and NOT HELD
   BEFORE. The entry 1 of the table: none before, the variable [x2]
   after, which neither start has. THE NAME OF THE VARIABLE MADE, asked
   at the state after: THE STATE IS LEFT AS IT IS; the name is held
   there and NOT HELD BEFORE THE MAKER'S CALL; it reads there, through
   the view of the names, as the name of [x2], and as nothing before.
   What was held before reads after as it read. THE WHOLE PREMISE
   HOLDS AT THE STATE AFTER, of the variable made. *)
Definition jb_variable_maker_run_statement : Prop :=
  gok jstates js0
  /\ m_run jb _ (jvar_create tt) 0 js0 = GReturned (Jv 1) jsv
  /\ gok jstates jsv /\ gstays jstates js0 jsv
  (* the variable is held after, and NOT HELD BEFORE *)
  /\ gheld jstates jsv (Jv 1) /\ ~ gheld jstates js0 (Jv 1)
  (* the entry 1 of the table *)
  /\ nth_error js0 1 = None /\ nth_error jsv 1 = Some (EVar x2)
  /\ jvars jsv (Jv 1) = x2 /\ x2 <> x0 /\ x2 <> x1
  (* THE NAME OF THE VARIABLE MADE: the state is left as it is *)
  /\ m_run jb _ (jname_var (Jv 1)) 0 jsv = GReturned (Jn 1) jsv
  /\ gheld jstates jsv (Jn 1) /\ ~ gheld jstates js0 (Jn 1)
  /\ greads_at jnames jnmr jsv (Jn 1) (Name_var x2)
  /\ (forall n : name, ~ greads_at jnames jnmr js0 (Jn 1) n)
  (* what was held before reads after as it read *)
  /\ jvars jsv (Jv 0) = jvars js0 (Jv 0)
  /\ jda_text jsv jdacc0 = jda_text js0 jdacc0
  (* THE WHOLE PREMISE HOLDS AT THE STATE AFTER *)
  /\ jb_whole_premise_made_statement.

Theorem jb_variable_maker_run : jb_variable_maker_run_statement.
Proof.
  unfold jb_variable_maker_run_statement.
  destruct j_variable_maker_call as (Hok & Hv & Hst).
  destruct
    (j_returns_held (jmk c_var c_name jname_var) (Jv 1) 0 jsv jsv (Jn 1)
       ltac:(in_jcalls) Hok Hv eq_refl)
    as (_ & Hn1 & _).
  split; [exact j_ok_start | ]. split; [reflexivity | ].
  split; [exact Hok | ]. split; [exact Hst | ]. split; [exact Hv | ].
  split.
  { intro H. pose proof (j_held_var js0 (Jv 1) j_ok_start H) as L.
    cbn in L. lia. }
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [intro H; discriminate H | ].
  split; [intro H; discriminate H | ].
  split; [reflexivity | ]. split; [exact Hn1 | ].
  split.
  { intro H. pose proof (j_held_name js0 (Jn 1) j_ok_start H) as L.
    cbn in L. lia. }
  split; [exists x2; split; reflexivity | ].
  split; [intros n [d [Hd _]]; discriminate Hd | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  exact jb_whole_premise_made.
Qed.

(* ======================================================================== *)
(* 12. The binding of the variable made, and the readings of the new       *)
(* ======================================================================== *)

(* The model's definition of [x2] in the empty environment; the typing
   environment answered, WHICH HAS THE EQUATION OF THE NAME OF THE
   VARIABLE MADE; the environment and the accumulator returned. *)
Definition je2 : Typing_env.t := variable_defined Typing_env.create x2 kni.
Definition jte2 : jte := JTe je2 [(Jn 1, jty0)].
Definition jdenv2 : jdenv := JDenv jte2.
Definition jdacc2 : jdacc := JDacc jdenv2.

Lemma je2_reads (eqs : list (jname * jty)) : jenv_reads (JTe je2 eqs) je2.
Proof.
  split; [reflexivity | ]. split.
  - exact (add_variable_definition_invariant Typing_env.create x2 kni
             MM.normal create_invariant eq_refl).
  - exact (defined_tag_free Typing_env.create x2 kni create_tag_free).
Qed.

(* THE BINDING OF THE VARIABLE MADE, RUN FROM THE STATE AFTER THE MAKER'S
   CALL. THE STATE IS LEFT AS IT IS. The two declared calls of the
   claims of text answer the accumulator and the environment that have
   the equation of the name of the variable made; the five premises of
   the equation hold at the state of its call; the typing environment
   of the text of the accumulator returned reads there as the model's
   definition of [x2], which has the variable at the normal mode and
   keeps the empty environment. *)
Definition jb_binding_of_the_made_statement : Prop :=
  m_run jb _ (jda_add_variable jdacc0 jx2 jty0) 0 jsv = GReturned jdacc2 jsv
  /\ m_run jb _ (jde_add_variable (JDenv (JTe Typing_env.create [])) jx2 jty0)
       0 jsv
     = GReturned jdenv2 jsv
  /\ @gequation_asked jb jdacc jte jty unit (jvar * bool) jname variable
       jreadings jnames jnmr jsv (JTe je2 []) (Jn 1) jty0 je2 (Name_var x2)
       (unknown kni)
  /\ m_run jb _ (jadd_equation (JTe je2 []) (Jn 1) jty0) 0 jsv
     = GReturned jte2 jsv
  /\ r_env (jreadings jsv)
       (gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
          jda_text jtext_denv jde_te jsv jdacc2)
       je2
  /\ Typing_env.mem_simple (Some MM.normal) je2 (Var x2) = true
  /\ typing_env_kept Typing_env.create je2.

Theorem jb_binding_of_the_made : jb_binding_of_the_made_statement.
Proof.
  unfold jb_binding_of_the_made_statement.
  assert (Hmem : Typing_env.mem None Typing_env.create (Name_var x2) = false)
    by reflexivity.
  pose proof (defined_kept Typing_env.create x2 kni Hmem create_fits)
    as Hkept.
  split; [reflexivity | ]. split; [reflexivity | ].
  split.
  { split; [exact (je2_reads []) | ].
    split; [exists x2; split; reflexivity | ].
    split; [reflexivity | ].
    split; [exact (proj1 Hkept) | exact (unknown_fits je2 kni)]. }
  split; [reflexivity | ].
  split; [exact (je2_reads _) | ].
  split; [reflexivity | exact Hkept].
Qed.

(* The typing environment that has the equation of the name of the
   variable made does not have its names in the table of the first start. *)
Lemma jte2_not_ok : ~ te_ok js0 jte2.
Proof.
  intro L. inversion L as [ | p l Hp Hl]. cbn in Hp. lia.
Qed.

(* (b) THE READINGS OF THE NEW, IN THE NATIVE FORM. At the state after
   the maker's call, the two readings of the claims of text whose
   answers are native values (the text of an accumulator, the text of
   an environment), of the values that the binding of the variable
   made answers, which are held there, ANSWER NATIVE VALUES THAT CARRY
   THE NAME OF THE VARIABLE MADE: the text of the environment returned
   is the typing environment that has the equation of the name 1, and
   the text of the accumulator returned is that environment; so is
   the typing environment that the premise reads of the accumulator.
   The values and their texts are held there and NOT HELD BEFORE THE
   MAKER'S CALL. A value held before reads after as it read: the first
   accumulator and its text, the variable 0. *)
Definition jb_reading_of_the_new_statement : Prop :=
  (* held at the state after the maker's call *)
  gheld jstates jsv jdacc2 /\ gheld jstates jsv jdenv2
  (* THE TEXTS, read there, carry the new name *)
  /\ jda_text jsv jdacc2 = (jdenv2, tt)
  /\ jde_text jsv jdenv2 = (jte2, tt)
  /\ te_eqs jte2 = [(Jn 1, jty0)]
  /\ gaccumulator_te jo jEl Empty_set jEl1 jb c_dacc c_te c_denv c_dat
       jda_text jtext_denv jde_te jsv jdacc2
     = jte2
  /\ gheld jstates jsv (jda_text jsv jdacc2)
  /\ gheld jstates jsv (jde_text jsv jdenv2)
  (* NOT HELD BEFORE THE MAKER'S CALL: the values and their texts *)
  /\ ~ gheld jstates js0 jdacc2 /\ ~ gheld jstates js0 jdenv2
  /\ ~ gheld jstates js0 jte2
  /\ ~ gheld jstates js0 (jda_text jsv jdacc2)
  /\ ~ gheld jstates js0 (jde_text jsv jdenv2)
  (* what was held before reads after as it read *)
  /\ jda_text jsv jdacc0 = jda_text js0 jdacc0
  /\ (forall tenv : Typing_env.t,
        r_accumulator (jreadings jsv) jdacc0 tenv
        <-> r_accumulator (jreadings js0) jdacc0 tenv)
  /\ jvars jsv (Jv 0) = jvars js0 (Jv 0).

Theorem jb_reading_of_the_new : jb_reading_of_the_new_statement.
Proof.
  unfold jb_reading_of_the_new_statement.
  pose proof (proj1 j_variable_maker_call) as Hok.
  destruct
    (j_returns_held
       (jmk (c_pair (c_pair c_dacc c_bvar) c_ty) c_dacc
          (fun p => jda_add_variable (fst (fst p)) (snd (fst p)) (snd p)))
       (jdacc0, jx2, jty0) 0 jsv jsv jdacc2 ltac:(in_jcalls) Hok
       j_seed_held_made eq_refl)
    as (_ & Hd2 & _).
  pose proof (j_denv_held jsv jdacc2 Hd2) as He2.
  split; [exact Hd2 | ]. split; [exact He2 | ].
  split; [reflexivity | ]. split; [reflexivity | ]. split; [reflexivity | ].
  split; [reflexivity | ].
  split; [exact (proj1 jb_text_held jsv jdacc2 Hok Hd2) | ].
  split; [exact (proj2 jb_text_held jsv jdenv2 Hok He2) | ].
  split.
  { intro H. exact (jte2_not_ok (j_held_dacc js0 jdacc2 j_ok_start H)). }
  split.
  { intro H. exact (jte2_not_ok (j_held_denv js0 jdenv2 j_ok_start H)). }
  split.
  { intro H. exact (jte2_not_ok (j_held_te js0 jte2 j_ok_start H)). }
  split.
  { intros [H _].
    exact (jte2_not_ok (j_held_denv js0 jdenv2 j_ok_start H)). }
  split.
  { intros [H _]. exact (jte2_not_ok (j_held_te js0 jte2 j_ok_start H)). }
  split; [reflexivity | ].
  split; [intro tenv; split; intro H; exact H | reflexivity].
Qed.

(* ======================================================================== *)
(* 13. A state of another history                                          *)
(* ======================================================================== *)

(* THE SECOND START is a state of the record that holds the same bound
   variable, and it is not after the first start. There the variable
   of the bound variable has the reading [x1]. So the reading of the bound
   variable as [x0], asked from every state that holds it, IS FALSE OF
   THE TOY; asked from the states after the first start, it holds
   ([j_bound_reads]). *)
Definition jb_other_history_statement : Prop :=
  gok jstates jt0 /\ gheld jstates jt0 jx0
  /\ ~ gstays jstates js0 jt0
  /\ m_run jb _ (jbv_var jx0) 0 jt0 = GReturned (Jv 0) jt0
  /\ jvars jt0 (Jv 0) = x1
  /\ x1 <> x0
  /\ ~ gif_returns_ok jstates jx0 (jbv_var jx0)
         (fun _ v s' => jvars s' v = x0).

Theorem jb_other_history : jb_other_history_statement.
Proof.
  unfold jb_other_history_statement.
  assert (Hh : gheld jstates jt0 jx0).
  { split; [ | exact I]. intros _. apply creached_seed.
    exact (conj (or_intror eq_refl) eq_refl). }
  split; [exact j_ok_other | ]. split; [exact Hh | ].
  split.
  { intro H. destruct (j_stays_app js0 jt0 H) as [r E]. discriminate E. }
  split; [reflexivity | ]. split; [reflexivity | ].
  split; [intro H; discriminate H | ].
  intro H. specialize (H 0 jt0 j_ok_other Hh). cbn in H. discriminate H.
Qed.

(* THE WHOLE NEST OF THE START CONDITION, UNSCOPED: the two claims of
   the reading of the bound variable, each asked from every state with
   [ok] that holds it, in the place of the states after the first
   start. FALSE OF THE TOY: the second start is such a state. *)
Definition jb_unscoped_nest_false_statement : Prop :=
  ~ (gif_returns_ok jstates jx0 (jbv_var jx0)
       (fun _ v s' => jvars s' v = x0)
     /\ gif_returns_ok jstates jx0 (jbv_mode jx0)
          (fun _ mode _ => mode = true)).

Theorem jb_unscoped_nest_false : jb_unscoped_nest_false_statement.
Proof.
  intros [H _].
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 jb_other_history))))) H).
Qed.
