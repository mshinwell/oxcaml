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

(* CR mshinwell: [type_this_bool_states] asks the two calls of the
   branch Proved of [simplify_phys_equal] in the order of the compiler's
   text. It is a predicate of these proofs, and not a transcription of
   that text as a function (PROVENANCE.md has the row). This file has
   the MIT header of an original file: are more credits owed? *)


(* PHYSICAL EQUALITY WITH ITS RESULT BOUND, AT THE STATES OF RECORD: THE
   STATEMENTS. NOTHING IS PROVED HERE; the proofs are in
   SimplifyPhysBoundStatesPremiseProofs.v and
   SimplifyPhysBoundStatesProofs.v.

   WHAT IS STATED AGAIN. The landed theorem [simplify_phys_equal_binds]
   (SimplifyPhysEqualBindsSpec.v), which is about the function of
   Simplify's Rocq text that simplifies the physical equality of two
   values ([simplify_phys_equal], Simplify_binary_primitive.v). The
   landed theorem stays as it is.

   WHAT THE THEOREM IS ABOUT. The function does two things at each of
   its two ends: it gives the variable of the result its type in the
   accumulator ([DA.add_variable]), and THEN it makes the result with
   the accumulator that this call returned ([SPR.create]). So the
   binding of the variable is inside the function, before the result
   is made. The theorem ([phys_equal_bound_statement]) says, of the
   result that the function returns and of the state after it
   ([result_binds_text]):
    - the result is not rewritten;
    - its term reads as a defining expression that the physical
      equality runs as; the typing environment of the text of ITS
      ACCUMULATOR reads, at the state after, as an environment under
      which the [Let] starts ([let_starts], FlambdaModelExitsSpec.v);
      the variable is in scope in terms under that environment; and
      that accumulator reads as that environment at every later
      state of record;
    - it does not ask for reification ([does_not_reify]).
   An Invalid result is not excluded by the form of the conclusion,
   which says of one that the expression never runs; the function
   makes none. The statement with the landed [result_binds]
   (SimplifyResultBindsSpec.v) in the place of the first two is a
   corollary ([phys_equal_binds_scoped_statement]): IT IS THE LANDED
   STATEMENT AT THE STATES OF RECORD.

   HOW IT IS MADE OF THE TWO THEOREMS BEFORE IT. Physical equality
   ([phys_equal_correct_states], SimplifyPhysEqualStatesSpec.v) is a
   walk of the function with a claim on [DA.add_variable] at its two
   ends. The binding ([add_variable_starts_carried],
   SimplifyBindingStatesSpec.v) is a theorem about [DA.add_variable].
   Here the walk is taken again, and at each end the binding is in
   the place of that claim. THE CONCLUSION OF PHYSICAL EQUALITY IS NOT
   USED: it is of the type of the variable in the accumulator.

   WHAT A CALLER GIVES MORE THAN THE TWO THEOREMS TAKE.
    - THE TYPE OF ONE BOOLEAN ([type_this_bool_states]): where the
      prover has an answer, the function makes the number of a
      boolean ([Target_ocaml_int.bool_]) and the type of that number
      ([T.this_naked_immediate]), and gives the variable that type.
      The binding asks what that type reads as. Physical equality
      does not: it asks only that the two calls keep the states. The
      claim is the landed field [type_this_bool] of [unary_makers]
      (SimplifyUnaryContractsSpec.v), with the second call asked
      from the states after the state where the first ended, and the
      type read at the state after the second.
    - THE FLAG OF A RESULT MADE OF A TERM: one of the two fields of
      the group of the flags ([result_flags_claims],
      SimplifyDefinitionsStatesSpec.v), for [does_not_reify].
    - THE MODEL'S PREMISES OF THE BINDING ([binds_premises_states]) and
      the type of each argument in the wider form
      ([argument_typed]), as the landed statement has them.
   WHAT IS NO LONGER ASKED, against the theorem of physical equality:
    - its claim on [DA.add_variable] ([make_variable_ok]): the claims
      of the binding are in its place;
    - that the variable has no type in the accumulator at the start;
    - that the environment is not bottom;
    - the reading of the accumulator by the landed
      [accumulator_reads] at the start: the accumulator is read
      through its text, as the binding reads it, and that gives the
      landed reading ([phys_equal_inputs_read_of_text_statement]);
    - TEN OF THE FIFTEEN LAWS OF THE STATES ([state_laws]): the theorem
      takes the five that say that the readings follow the states
      ([readings_follow], the first group of that record), and not
      the law of the landed reading of an accumulator, the laws of
      the numbers or the laws of the tables. OF THE FIVE THE PROOF
      USES THREE (of a simple, of a type, of an environment); the two
      of the type of a variable in an accumulator are not used, and
      they come with the group.
   So of the seven claims of the group of physical equality the
   premise takes six, AS THEY ARE THERE, with the two above: EIGHT
   CLAIMS ([phys_bound_claims]). A caller that has the group of
   physical equality whole, the group of the flags and the type of
   one boolean has the eight
   ([groups_give_phys_bound_claims_statement]).

   WHAT IS ASKED AT EVERY STATE. Each claim of the eight is asked
   from EVERY state of record with [ok] that holds the inputs of its
   call. Of the five laws, the first four are each of a state, a
   state that stays after it, and a value held at the first; they
   have no [ok]. The fifth is of ONE state with [ok] that holds an
   accumulator and a variable: a type that the reading answers
   there is held there. The two laws that the text of a value held
   is held are each of one state with [ok] that holds the value. The
   claims of text, of a value and of the adding of a variable, are
   asked at the reading of expressions of every state. Only the
   start ([phys_bound_start]) is of the state of the call alone. ONE
   CLAIM OF THE EIGHT NAMES A READING THAT IS OF EVERY STATE: the
   first (the typing environment of an accumulator) has the landed
   [accumulator_reads] as the condition of what it says, and that
   reading is of runs of two declared calls from every state and at
   every fuel. It is so in the theorem of physical equality too. The
   law of that reading, which that theorem takes with the laws of the
   states, is not taken here. A claim of text for [DA.typing_env]
   would remove that condition; it is not a field of the group of
   physical equality and it is not taken.

   THE PREMISE IS ONE DEFINITION ([phys_bound_premise]): the groups,
   each in the form of the states. THE STATEMENT OVER A MACHINE
   ([phys_bound_machine_statement]) takes one conjunction, the
   instance at the machine of the text of [gphys_bound_premise]
   (SimplifyPhysBoundMachineSpec.v); the two statements are one
   ([phys_bound_machine_statement_iff_statement]).

   WHAT THE STATEMENTS DO NOT SAY, as landed: which environment of
   the model the accumulator of the result reads as; that the
   function returns; that the environment after fits.

   REACH: reach not shown. No count of the premises of these on a run
   of the compiler exists. NOTHING HERE IS PROVED OF THE COMPILER: the
   laws and the groups are premises, and each claim of a group is
   assumed.

   This file follows no file of the compiler: it names the functions
   of the Rocq text of Simplify, and writes out none of them. *)

From Stdlib Require Import ZArith Bool List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_binary_primitive.
Require SimplifyPort.env.Downwards_acc SimplifyPort.env.Downwards_env.
From SimplifyPort.decl Require Bound_name Bound_var Debuginfo Downwards_acc
  Downwards_env Flambda Flambda2_types Flambda_kind Flambda_primitive
  Int_ids Name Name_mode Or_invalid Simple Simplified_named
  Simplify_primitive_result Target_ocaml_int Target_system Variable_.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
  FlambdaMapSpec FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaTypingEnv FlambdaTypingEnvSpec
  FlambdaTypingEnvInvariantSpec FlambdaMeetSpec FlambdaMeetKeepsSpec.
From OxCamlFlambda2Types Require FlambdaProvers FlambdaProversSpec
  FlambdaSimplifyPassSpec.
From SimplifyPortAgainstModel Require Export FlambdaModelPrimitiveRunsSpec
  SimplifyResultBindsSpec SimplifyUnaryContractsSpec
  SimplifyPhysEqualStatesSpec SimplifyPhysEqualMachineSpec
  SimplifyDefinitionsStatesSpec SimplifyBindingStatesSpec
  SimplifyPhysBoundMachineSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What the result gives the [Let], read through the text                *)
(* ======================================================================== *)

(* THE LANDED [result_binds] (SimplifyResultBindsSpec.v), AT A STATE:
   [d] is the defining expression of the [Let], [x_m] its variable and
   [kind] its kind; [tenv] is the environment where the [Let] is. The
   result is read at the state [s']. A result that is rewritten is
   rejected. Of a result that is not Invalid, in the place of the
   landed reading of its accumulator: THE TYPING ENVIRONMENT OF THE
   TEXT OF ITS ACCUMULATOR, read at [s'], reads as [tenv']; the
   variable is in scope in terms under [tenv']; and at every state
   [s1] of the record that comes after [s'], the typing environment
   of the text of that accumulator, READ AT [s1], reads as [tenv'].
   NOT SAID: that the term of the result reads at a later state as
   it reads at [s']. *)
Definition result_binds_text
    (good good' : Typing_env.t -> static_env -> env -> Prop) (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (x_m : variable) (kind : flambda_kind) (tenv : Typing_env.t) (d : named)
    (r : SPR.t) (s' : ocaml_state) : Prop :=
  match r with
  | SimplifyPort.decl.Simplified_named.Rewritten _ => False
  | SimplifyPort.decl.Simplified_named.Simplified simplified =>
    match SPR.simplified_named simplified with
    | SimplifyPort.decl.Or_invalid.Invalid => never_runs tenv d
    | SimplifyPort.decl.Or_invalid.Ok sn =>
      exists (d' : named) (tenv' : Typing_env.t),
        result_term_reads (Rs s')
          (SimplifyPort.decl.Simplified_named.named sn) d'
        /\ runs_as tenv d d'
        /\ env_reads (Rs s')
             (accumulator_typing_env (Xs s') (SPR.dacc simplified)) tenv'
        /\ in_scope_in_terms tenv' x_m
        /\ (forall s1 : ocaml_state,
              stays St s' s1 ->
              env_reads (Rs s1)
                (accumulator_typing_env (Xs s1) (SPR.dacc simplified)) tenv')
        /\ let_starts good good' tenv x_m kind d tenv'
    end
  end.

(* It gives the landed [result_binds], under the two claims of text
   of a value at the reading of expressions of the state. *)
Definition result_binds_text_gives_landed_statement : Prop :=
  forall (good good' : Typing_env.t -> static_env -> env -> Prop)
    (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings) (x_m : variable)
    (kind : flambda_kind) (tenv : Typing_env.t) (d : named) (r : SPR.t)
    (s' : ocaml_state),
    value_text_claims (Xs s') ->
    result_binds_text good good' St Rs Xs x_m kind tenv d r s' ->
    result_binds good good' (Rs s') x_m kind tenv d r.

(* ======================================================================== *)
(* 2. The eight claims on the calls of the walk and of the ends             *)
(* ======================================================================== *)

(* THE TYPE OF ONE BOOLEAN, IN THE FORM OF THE STATES. Two calls: the
   number of a boolean at a width, and the type of one number. From a
   state of record that holds the width and the boolean, if the
   first returns: from the states of record after the state where it
   ended that hold the number, if the second returns, the type reads,
   AT THE STATE AFTER THE SECOND, as the model's type of the one naked
   immediate 1 or 0. *)
(* ASSUMED, NOT PROVED. It is the landed field [type_this_bool] of
   [unary_makers] (SimplifyUnaryContractsSpec.v), whose evidence is
   said there and was gathered for a reading of no state. MAY FAIL IF
   the readings at a state do not read the type of one number
   through what that state has of the number. *)
Definition type_this_bool_states (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
    if_returns_ok St (mw, b) (SimplifyPort.decl.Target_ocaml_int.bool_ mw b)
      (fun _ i s' =>
         later_ok St s' i (T.this_naked_immediate i)
           (fun _ ty s'' =>
              type_reads (Rs s'') ty
                (this_naked_immediate (if b then 1%Z else 0%Z)))).

(* The landed group at one reading gives it at that reading taken at
   every state, at every record of states. *)
Definition type_this_bool_gives_statement : Prop :=
  forall R : readings,
    unary_makers R ->
    forall St : states, type_this_bool_states St (fun _ => R).

(* THE CALLS OF THE WALK AND OF THE ENDS, IN THE FORM OF THE STATES. THE
   CLAIMS ARE ASSUMED, NOT PROVED. THE FIRST SIX are fields of the group
   of physical equality ([phys_equal_state_claims],
   SimplifyPhysEqualStatesSpec.v) at the declared calls, AS THEY ARE
   THERE, where each is said. The seventh is one of the two fields of
   the flags ([result_flags_claims], SimplifyDefinitionsStatesSpec.v),
   as it is there, with its evidence. The eighth is the type of one
   boolean, above. Each is asked from the states with [ok] that hold
   the input of its call. *)
Record phys_bound_claims (St : states) (Rs : ocaml_state -> readings)
    : Prop := {
  (* [DA.typing_env]. The field [typing_env_ok]. *)
  bound_typing_env_ok :
    forall (dacc : DA.t) (tenv : Typing_env.t),
      if_returns_ok St dacc (DA.typing_env dacc)
        (fun s te s' =>
           accumulator_reads (Rs s) dacc tenv -> env_reads (Rs s') te tenv);
  (* [T.prove_physical_equality]. The field [prover_ok]. *)
  bound_prover_ok :
    forall (te : T.Typing_env.t) (ty1 ty2 : T.t) (tenv : Typing_env.t)
      (ty1_m ty2_m : flambda_type),
      if_returns_ok St (te, ty1, ty2) (T.prove_physical_equality te ty1 ty2)
        (fun s answer _ =>
           env_reads (Rs s) te tenv ->
           type_reads (Rs s) ty1 ty1_m ->
           type_reads (Rs s) ty2 ty2_m ->
           FlambdaProversSpec.well_formed_input tenv ty1_m ->
           FlambdaProversSpec.well_formed_input tenv ty2_m ->
           ~ two_poisons_of_one_kind ty1_m ty2_m ->
           forall b : bool,
             answer = T.Proved b ->
             FlambdaProvers.Provers.prove_physical_equality tenv ty1_m ty2_m
             = Some (FlambdaProvers.Proof_of_property.Proved b));
  (* [Simple.untagged_const_bool]. The field
     [make_bool_constant_ok]. *)
  bound_bool_constant_ok :
    forall (mw : SimplifyPort.decl.Target_system.Machine_width.t) (b : bool),
      if_returns_ok St (mw, b) (Simple.untagged_const_bool mw b)
        (fun _ v s' =>
           simple_reads (Rs s') v (FlambdaSimplifyPassSpec.naked_bool_const b));
  (* [Target_ocaml_int.all_bools], then [T.these_naked_immediates],
     asked from the states after the end of the first. The field
     [all_bools_ok]. *)
  bound_all_bools_ok :
    forall mw : SimplifyPort.decl.Target_system.Machine_width.t,
      if_returns_ok St mw (SimplifyPort.decl.Target_ocaml_int.all_bools mw)
        (fun _ bools s' =>
           later_ok St s' bools (T.these_naked_immediates bools)
             (fun _ ty s'' => type_reads (Rs s'') ty any_naked_bool));
  (* [Named.create_simple]. The field [make_simple_ok]. *)
  bound_term_of_simple_ok :
    forall v : Simple.t,
      if_returns_ok St v (Named.create_simple v)
        (fun _ named _ => named = SimplifyPort.decl.Flambda.Simple v);
  (* [SPR.create]: the result is not rewritten and not Invalid, its
     term is the term given and its accumulator the accumulator
     given. The field [make_result_ok]. *)
  bound_result_of_term_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => port_result_is r term dacc);
  (* [SPR.create]: where the result returned is [Simplified], its flag
     is the flag given. The field [flag_of_create_ok] of the flags. *)
  bound_flag_of_result_ok :
    forall (term : Named.t) (try_reify : bool) (dacc : DA.t),
      if_returns_ok St (term, try_reify, dacc)
        (SPR.create term try_reify dacc)
        (fun _ r _ => result_flag_is r try_reify);
  (* The type of one boolean. *)
  bound_type_this_bool_ok : type_this_bool_states St Rs
}.

(* THE INSTANCE OF THE GROUP OVER A MACHINE: the machine of the text,
   the codes of the declared types, the declared structure and the
   declared calls. *)
Definition port_phys_bound_claims (St : states)
    (Rs : ocaml_state -> readings) : Prop :=
  gphys_bound_claims opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.Set_.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t) SPR.t
    (fun st => port_readings (Rs st)) (@T.Proved bool)
    SimplifyPort.decl.Flambda.Simple port_result_is result_flag_is
    DA.typing_env T.prove_physical_equality Simple.untagged_const_bool
    SimplifyPort.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    SimplifyPort.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create.

(* The instance is the group in the form of the states. *)
Definition port_phys_bound_claims_iff_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    port_phys_bound_claims St Rs <-> phys_bound_claims St Rs.

(* The group of physical equality whole, the group of the flags
   whole and the type of one boolean give the eight claims. *)
Definition groups_give_phys_bound_claims_statement : Prop :=
  forall (St : states) (Rs : ocaml_state -> readings),
    phys_equal_state_claims St Rs DA.typing_env T.prove_physical_equality
      Simple.untagged_const_bool
      SimplifyPort.decl.Target_ocaml_int.all_bools T.these_naked_immediates
      Named.create_simple SPR.create DA.add_variable ->
    result_flags_claims St ->
    type_this_bool_states St Rs ->
    phys_bound_claims St Rs.

(* ======================================================================== *)
(* 3. The premise, and the start                                            *)
(* ======================================================================== *)

(* THE INPUTS READ, with the accumulator read through its text: the
   landed [phys_equal_inputs_read] (SimplifyPhysEqualContractsSpec.v)
   with, in the place of [accumulator_reads], the typing environment
   of the text of the accumulator read as the environment. *)
Definition phys_equal_inputs_read_text (R : readings) (X : expr_readings)
    (dacc : DA.t) (term : Named.t) (op : P.equality_comparison)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
    (arg2_m : simple) (ty2_m : flambda_type) : Prop :=
  env_reads R (accumulator_typing_env X dacc) tenv
  /\ simple_reads R arg1 arg1_m
  /\ type_reads R arg1_ty ty1_m
  /\ simple_reads R arg2 arg2_m
  /\ type_reads R arg2_ty ty2_m
  /\ (exists a1 a2 : Simple.t,
        port_prim_args op term a1 a2
        /\ simple_reads R a1 arg1_m
        /\ simple_reads R a2 arg2_m).

(* It gives the landed reading of the inputs, under the two claims
   of text of a value. *)
Definition phys_equal_inputs_read_of_text_statement : Prop :=
  forall (R : readings) (X : expr_readings) (dacc : DA.t) (term : Named.t)
    (op : P.equality_comparison) (arg1 : Simple.t) (arg1_ty : T.t)
    (arg2 : Simple.t) (arg2_ty : T.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type),
    value_text_claims X ->
    phys_equal_inputs_read_text R X dacc term op arg1 arg1_ty arg2 arg2_ty
      tenv arg1_m ty1_m arg2_m ty2_m ->
    phys_equal_inputs_read R dacc term op arg1 arg1_ty arg2 arg2_ty tenv
      arg1_m ty1_m arg2_m ty2_m.

(* THE PREMISE OF THE THEOREM, AS ONE DEFINITION: the groups, over a
   record of states and the readings of each state.
    - the five laws that the readings follow the states; the two
      laws that the text of a value held is held (of an accumulator,
      of an environment);
    - the claims of text: of a value, of the adding of a variable,
      each at the reading of expressions of every state;
    - the eight claims on the calls of the walk and of the ends;
    - the claims of the binding: the name of a variable and the kind
      of a type; the definition; the equation.
   [tnm], [nmr] are the view of the names; [Vs] is the reading of a
   variable at a state; [kind_of] the reading of a kind. *)
Definition phys_bound_premise (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind) : Prop :=
  readings_follow St Rs
  /\ reading_held St (fun s => da_text (Xs s))
  /\ reading_held St (fun s => de_text (Xs s))
  /\ (forall s : ocaml_state, value_text_claims (Xs s))
  /\ (forall s : ocaml_state, binding_text_claims (Xs s))
  /\ phys_bound_claims St Rs
  /\ name_kind_claims St Rs tnm nmr Vs kind_of
  /\ definition_joined St Rs Vs kind_of definition_holds
  /\ equation_claims St Rs tnm nmr.

(* WHAT THE THEOREM ASKS OF THE STATE FROM WHICH THE FUNCTION RUNS: the
   inputs read there, with the accumulator read through its text; and
   THE BOUND VARIABLE READS, from the states after it: the variable of
   the result reads as [x_m], at the normal mode. *)
Definition phys_bound_start (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  phys_equal_inputs_read_text (Rs s) (Xs s) dacc term op arg1 arg1_ty arg2
    arg2_ty tenv arg1_m ty1_m arg2_m ty2_m
  /\ bound_variable_reads_after St Vs s x x_m.

(* ======================================================================== *)
(* 4. The statements                                                        *)
(* ======================================================================== *)

(* THE THEOREM. [term] is the term that Simplify is given, [x] the
   variable of the result; [tenv] is the environment of the [Let],
   [x_m] its variable; its defining expression is the model's
   physical equality [op] of the two arguments, its kind that of the
   naked immediates. The state from which the function runs holds the
   accumulator, the term, the two types and the variable. *)
Definition phys_equal_bound_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_bound_start (record_states starts) Rs Xs Vs op dacc term arg1
           arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds_text good good' (record_states starts) Rs Xs x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r s'
           /\ does_not_reify r).

(* THE STATEMENT WITH THE LANDED [result_binds]: the same premises; the
   accumulator of the result is read by the landed reading, at the
   state after. A COROLLARY OF THE THEOREM: it concludes less. *)
Definition phys_equal_binds_scoped_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind),
    phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of ->
    forall (good good' : Typing_env.t -> static_env -> env -> Prop)
      (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
      (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t)
      (arg2 : Simple.t) (arg2_ty : T.t) (x : Bound_var.t)
      (tenv : Typing_env.t) (arg1_m : simple) (ty1_m : flambda_type)
      (arg2_m : simple) (ty2_m : flambda_type) (x_m : variable),
      argument_typed tenv arg1_m ty1_m ->
      argument_typed tenv arg2_m ty2_m ->
      FlambdaProversSpec.well_formed_input tenv ty1_m ->
      FlambdaProversSpec.well_formed_input tenv ty2_m ->
      ~ two_poisons_of_one_kind ty1_m ty2_m ->
      binds_premises_states good good' tenv x_m (phys_equal op arg1_m arg2_m)
        (Naked_number Kind_naked_immediate) ->
      if_returns_okp (record_states starts)
        (phys_bound_start (record_states starts) Rs Xs Vs op dacc term arg1
           arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m arg2_m ty2_m x_m)
        (dacc, term, arg1_ty, arg2_ty, x)
        (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
           term dbg arg1 arg1_ty arg2 arg2_ty x)
        (fun _ r s' =>
           result_binds good good' (Rs s') x_m
             (Naked_number Kind_naked_immediate) tenv
             (phys_equal op arg1_m arg2_m) r
           /\ does_not_reify r).

(* ======================================================================== *)
(* 5. The statement over a machine                                          *)
(* ======================================================================== *)

(* THE WHOLE PREMISE OF THE THEOREM AT THE MACHINE OF THE TEXT: the
   instance of the one conjunction over a machine
   ([gphys_bound_premise], SimplifyPhysBoundMachineSpec.v) at the
   codes of the declared types and of the two records of the text,
   the readings of each state, the texts of an accumulator and of an
   environment read at each state, the declared normal mode, the
   declared structure, the declared calls and the two functions of
   the text that add a variable. The defining expression is the
   model's physical equality of the two arguments. *)
Definition port_phys_bound_premise (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    {Dn : Type} (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t) (arg2_ty : T.t)
    (x : Bound_var.t) (tenv : Typing_env.t) (arg1_m : simple)
    (ty1_m : flambda_type) (arg2_m : simple) (ty2_m : flambda_type)
    (x_m : variable) (s : ocaml_state) : Prop :=
  gphys_bound_premise opaque0 El_o0 opaque1 El_o1 port_machine St
    (dcode_of DA.t) (dcode_of T.Typing_env.t) (dcode_of T.t)
    (dcode_of Simple.t) (dcode_of Bound_var.t) (dcode_of K.t)
    (dcode_of SimplifyPort.decl.Target_system.Machine_width.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.Set_.t)
    (dcode_of SimplifyPort.decl.Target_ocaml_int.t)
    (dcode_of (T.proof_of_property bool)) (dcode_of Named.t)
    (dcode_of SimplifyPort.decl.Name.t)
    (dcode_of SimplifyPort.decl.Variable_.t)
    (dcode_of SimplifyPort.decl.Bound_name.t)
    (dcode_of SimplifyPort.decl.Downwards_env.t)
    (dcode_of SimplifyPort.env.Downwards_acc.t)
    (dcode_of SimplifyPort.env.Downwards_env.t)
    Dn SPR.t SimplifyPort.decl.Name_mode.t (fun st => port_readings (Rs st))
    tnm nmr Vs kind_of
    SimplifyPort.decl.Name_mode.normal (fun st => da_text (Xs st))
    (fun st => de_text (Xs st)) SimplifyPort.env.Downwards_acc.denv
    (fun st denv => denv_typing_env (Xs st) denv) (@T.Proved bool)
    SimplifyPort.decl.Flambda.Simple port_result_is result_flag_is
    (port_prim_args op) SimplifyPort.decl.Downwards_acc.denv
    SimplifyPort.decl.Downwards_env.typing_env
    SimplifyPort.decl.Downwards_acc.add_variable
    SimplifyPort.env.Downwards_acc.add_variable
    SimplifyPort.decl.Downwards_env.add_variable
    SimplifyPort.env.Downwards_env.add_variable DA.typing_env
    T.prove_physical_equality Simple.untagged_const_bool
    SimplifyPort.decl.Target_ocaml_int.all_bools T.these_naked_immediates
    SimplifyPort.decl.Target_ocaml_int.bool_ T.this_naked_immediate
    Named.create_simple SPR.create SimplifyPort.decl.Name.var T.kind
    SimplifyPort.decl.Bound_var.var SimplifyPort.decl.Bound_var.name_mode
    SimplifyPort.decl.Bound_name.create_var T.Typing_env.add_definition
    T.Typing_env.add_equation good good' dacc term arg1 arg1_ty arg2 arg2_ty
    x tenv arg1_m ty1_m arg2_m ty2_m x_m (phys_equal op arg1_m arg2_m) s.

(* THE STATEMENT WITH THAT CONJUNCTION AS ITS ONE PREMISE: no premise
   of it is in a form over [M]. *)
Definition phys_bound_machine_statement : Prop :=
  forall (starts : run_start -> Prop) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Dn : Type) (tnm : table_view SimplifyPort.decl.Name.t Dn)
    (nmr : Dn -> name -> Prop)
    (Vs : ocaml_state -> SimplifyPort.decl.Variable_.t -> variable)
    (kind_of : K.t -> flambda_kind)
    (good good' : Typing_env.t -> static_env -> env -> Prop)
    (op : P.equality_comparison) (dacc : DA.t) (term : Named.t)
    (dbg : Debuginfo.t) (arg1 : Simple.t) (arg1_ty : T.t) (arg2 : Simple.t)
    (arg2_ty : T.t) (x : Bound_var.t) (tenv : Typing_env.t)
    (arg1_m : simple) (ty1_m : flambda_type) (arg2_m : simple)
    (ty2_m : flambda_type) (x_m : variable) (n : nat) (s : ocaml_state),
    port_phys_bound_premise (record_states starts) Rs Xs tnm nmr Vs kind_of
      good good' op dacc term arg1 arg1_ty arg2 arg2_ty x tenv arg1_m ty1_m
      arg2_m ty2_m x_m s ->
    wp
      (SimplifyPort.Simplify_binary_primitive.simplify_phys_equal op dacc
         term dbg arg1 arg1_ty arg2 arg2_ty x)
      (fun r s' =>
         result_binds_text good good' (record_states starts) Rs Xs x_m
           (Naked_number Kind_naked_immediate) tenv
           (phys_equal op arg1_m arg2_m) r s'
         /\ does_not_reify r)
      any_exn n s.

(* The statement over a machine and the theorem are one. *)
Definition phys_bound_machine_statement_iff_statement : Prop :=
  phys_bound_machine_statement <-> phys_equal_bound_statement.
