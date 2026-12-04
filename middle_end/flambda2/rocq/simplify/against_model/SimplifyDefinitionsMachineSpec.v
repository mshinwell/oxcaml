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


(* THE DEFINITION OF A VARIABLE AND THE FLAG OF A RESULT, OVER A MACHINE
   AND OVER CODES: the groups [definitions] (SimplifyBindingSpec.v) and
   [result_flags] (SimplifyResultBindsSpec.v) stated again, UNDER NEW
   NAMES, each as a group over a machine (SimplifyMachineSpec.v) whose
   held values have codes (SimplifyCodesSpec.v): [gdefinitions_claims]
   (2 fields) and [gresult_flags_claims] (2). The groups in the tree stay
   as they are.

   TWO FIELDS OF THE GROUP IN THE TREE ARE NOT HERE: the name of a variable
   ([variable_name]) and the kind of a type ([kind_of_type]). They
   are stated once, for every group that needs them, in
   SimplifyNameKindMachineSpec.v ([gname_kind_claims]). A statement
   that needs them with the definition takes both groups.

   WHAT A CLAIM IS ASKED OF. A claim in the tree is asked at every state,
   with one reading of variables. Here a claim is asked only from a
   state of the record of states given that holds the inputs of the
   call; THE INPUTS ARE READ AT THE STATE OF THE CALL AND THE ANSWER
   AT THE STATE AFTER. A variable is read by [Vs], at a state. A kind
   holds no identifier: [kind_of] is of no state.

   THE CODES. Every type of an input of a call is [El] of a code that
   the group takes (a typing environment, a bound variable, a
   variable, a debugging identifier, a bound name, a kind; for the
   flags: the accumulator, a term), or [bool], or a pair of those. A
   type that no claim asks to be held stays an ordinary type.

   THE BOUND VARIABLE ([gbound_variable_reads]): what the two
   projections of a bound variable answer FROM THE STATES THAT COME
   AFTER ONE STATE ([s0]) AND HOLD IT: the variable answered reads, at
   the state after, as the model's variable; the mode answered is the
   normal one. NOTHING IS SAID FROM A STATE THAT DOES NOT COME AFTER
   [s0].

   THE DEFINITION IS ONE FIELD WITH ONE WITNESS
   ([g_definition_joined]). The definition is two calls: the bound
   name of the variable, then the adding of the definition. EACH IS A
   CALL AFTER ANOTHER ([glater_ok]): the first is asked from the
   states after [s0] that hold the bound variable; the second from
   the states AFTER THE END OF THE FIRST that hold the environment,
   the bound name that the first answered, and the kind. THE
   ENVIRONMENT GIVEN IS READ AT THE STATE OF THE SECOND CALL. The
   field says: THERE IS ONE READING, AT THE STATE AFTER, OF THE
   ENVIRONMENT ANSWERED THAT HAS THE FOUR PROPERTIES
   ([definition_holds]): it loses no valuation; its simples in terms
   and its names are those of the model's definition; and it keeps
   the environment given IF THAT ONE FITS. That last conditional is
   inside the field, under the same guards as the other three.
   - THE FORM BEFORE had five fields on the same two calls: there is
     a reading of the environment answered, and EVERY reading of it
     has each of the four properties. THE FIVE GIVE THE ONE
     ([gfive_give_joined_statement], proved in
     SimplifyDefinitionsMachineProofs.v). THE ONE DOES NOT GIVE THE
     FIVE, and nothing here says that it does: it speaks of one
     reading, not of every reading.
   - WHAT THE NEST DOES NOT SAY: that the state after a call comes
     after the state of the call. Over an arbitrary record of states
     the bare nest does not give it. At states for which each call of
     a list keeps the states, that keeping gives it; with that, and
     with [gstays] reflexive and transitive, every state asked along
     the nest comes after [s0]. This file states none of those facts.
   - THE NEST ASKS OF EVERY FUTURE of the state that it is anchored
     at. The guard takes away only what the relation [gstays] takes
     away.

   [gresult_flags_claims]: the two claims read nothing as the
   model's: the flag of the compiler's result is compared with a
   boolean. What a result's flag is ([flag_is]) is a piece of
   structure, an argument of the group.

   NOTHING HERE IS PROVED OF THE COMPILER. Each field is a claim, as
   the field in the tree of which it is the new form. A field that reads
   at the state after MAY FAIL IF the readings at a state do not read
   a variable or an environment through the tables of that state. THE
   INSTANCES AT SIMPLIFY'S ROCQ TEXT are not here: they are in
   SimplifyDefinitionsStatesSpec.v.

   WHAT A COUNT ON RUNS FOUND AT ONE CALL OF THE DEFINITION, of the
   part [definition_terms_holds] of the field [g_definition_joined].
   A COUNT IS NOT THE CLAIM: what this one does not show is at the
   end of this paragraph. It was made by a test outside this tree
   (no file of this tree records it), on 2 December 2026, on the
   compiler of this tree, with a probe after the call of
   [TE.add_definition] in [define_variable0]
   (middle_end/flambda2/simplify/env/downwards_env.ml, line 220), and
   with marks that say which caller made the call. IT IS A COUNT AT
   THE COMPILER'S CALL, and not at a run of Simplify's Rocq text; the
   instances of the field at that text are in
   SimplifyDefinitionsStatesSpec.v.
   THE PROGRAMS, eight sets, AND THE ORDER OF EACH ROW. ONE SETTING OF
   THE COMPILER DECIDES THE JOIN AND THE MEET. With the flag
   -flambda2-join-algorithm n-way, Simplify runs the n-way join and
   the meet of types/meet_and_n_way_join.ml: THOSE ARE THE ONES OF
   THE MODEL. With no such flag (the default, at each optimisation
   level) it runs the binary join and the meet of
   types/meet_and_join.ml, WHICH THE MODEL DOES NOT HAVE. The call
   that is counted here is on the way of the join of the uses of a
   continuation; in a default set the environments of the calls are
   made by a join and a meet that are not the model's.
   A ROW HAS THE FOUR SETS OF THE N-WAY JOIN, THEN A DOUBLE BAR, THEN
   THE FOUR DEFAULT SETS. In each four: the tests; the tests at -O3;
   the standard library; the standard library at -O3. The tests are
   the 1021 .fl units of the tests of this tree (975 of them are
   simplified), run by a driver of the count that sets the join
   algorithm as the flag does. The standard library is its 79
   implementations, each compiled by the compiler's own driver with
   the tree's own rules, with -O3 and with -flambda2-join-algorithm
   n-way put before them where the set has them.
   WHICH CALLS. ONLY THE CALLS ON ONE PATH ARE ASKED: the definition
   of each parameter at a use of a continuation
   ([DE.define_parameters] at line 312 of simplify/join_points.ml, in
   [compute_use_env_with_ids], which is called at lines 330 and 388
   of that file). The calls of [define_variable0] from another caller
   are counted, and nothing is asked of them:
     29621 | 32105 | 194984 | 211340 || 29621 | 32014 | 194595 | 210829
   THE CALLS ASKED. Each returned, and each is read whole: no sample
   is taken.
     4544 | 4809 | 25035 | 27449 || 4544 | 4809 | 25010 | 27424
   BY THE COMPILER'S OWN ANSWERS, at each of them: the name mode of
   the bound variable is the normal one; the compiler's membership,
   at no minimum name mode, says that the environment given does not bind
   the variable; and BY THE COMPILER'S OWN MEMBERSHIP AT THE NORMAL
   NAME MODE no name is lost, none is added but the variable defined,
   and that variable is a member after and was not before. It was
   asked of the names that the two environments define or give an
   equation, of their defined symbols and of the variable defined.
   BY THE READING OF THE COUNT, which is one reading and not each,
   and by a second form of it (a name of another compilation unit
   that the compiler's membership knows is counted as known). The
   environment given and the environment answered are replayed in
   the model. Where the environment given reads, the variable reads,
   and the environment as read does not bind the variable, the simples at
   the normal name mode of the environment answered, as read, are
   compared with those of the model's definition of the variable
   ([variable_defined]) on the environment given, as read. Constants
   are not compared: the model's membership of a constant is true in
   each environment. The part was asked at
     4396 | 4655 | 10954 | 11438 || 4396 | 4655 | 10954 | 11438
   calls, and AT EACH OF THEM THE SIMPLES ARE THOSE OF THE MODEL'S
   DEFINITION: at none is a simple lost or added, at none is the
   variable defined not a member after, and at none does the
   environment answered not read. The second form has the same
   rows. The part was not asked, a guard not holding (mostly the
   environment given does not read: it has a type of arrays, which
   the model has not), at
     148 | 154 | 14081 | 16011 || 148 | 154 | 14056 | 15986
   calls; there the compiler's own membership is all that was
   compared.
   WHAT THE COUNT DOES NOT SHOW.
   (a) The field is of EACH state of the record that comes after an
   anchor and holds the inputs, and of EACH reading of the
   environment given; and it says that ONE reading of the
   environment answered EXISTS that has the four properties. The
   count is of the states at which those runs made the call; and of
   the compiler's own membership, of ONE reading for both
   environments, and of a second form of it.
   (b) ONLY THE PART [definition_terms_holds] IS COUNTED: not the
   three other properties of [definition_holds] (that no valuation
   is lost; the names at any mode; that the environment given is
   kept). The field asks one reading that has the four together.
   (c) THE READING OF THE COUNT DEFINES A VARIABLE OF AN ENVIRONMENT
   BY THE MODEL'S OWN DEFINITION. Where the compiler's two
   environments differ by one defined variable, the reading of the
   environment answered and the model's definition on the reading of
   the environment given are made by the same function of the model.
   So, by the reading, the count tests little more than that the
   compiler's answer differs from the environment given, as the
   replay sees the two, by that one variable at the normal name
   mode.
   (d) The field reads the environment given at the state of the
   call and the environment answered at the state after. The count
   read both after the call, in one process.
   (e) The compiler's own membership was asked of the names that the
   count takes from an environment (above). A name that an
   environment knows and that is none of them is not asked.
   (f) ONE PATH ONLY: nothing is asked of the other calls of the
   definition of a variable (the row of them above), and the field
   is of each call at which a statement takes it.
   (g) That the state of a call comes after an anchor that holds the
   inputs is not tested. That Simplify's Rocq text makes these calls
   with these arguments is not the count.
   (h) WHICH JOIN AND WHICH MEET RAN AT A CALL IS NOT RECORDED. By the
   compiler's text the setting is read at each call (types/meet.ml,
   lines 17 to 21; types/join_levels.ml, line 62). What the count
   has is the join algorithm that the compiler answered at the end
   of each process: N_way in each process of the four sets of the
   n-way join, Binary in each process of the four default sets. The
   parameters that the compiler reads from its environment
   (OCAMLPARAM) at the time of the runs are not recorded, nor
   whether the setting match-in-match, which also gives the n-way
   join, was on in a set of the n-way join.
   (i) Where the words say "at none", none was found in those runs;
   no more is said.
   WHERE THESE WORDS ARE FROM: the form of this paragraph, and most
   of the words of (d), are those of the item WHAT A COUNT ON RUNS
   FOUND AT THE CALLS OF THE LOOP of the head of
   SimplifyJoinEquationsMachineSpec.v, a file of this folder.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith Bool List.
From Simplify Require Import Port_monad.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaKindModel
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

(* A bound variable reads as the model's variable [x_m] AT THE NORMAL
   NAME MODE, from the states of the record that come after [s0]:
   from such a state that holds it, the variable that its first
   projection answers reads as [x_m] at the state after, and the mode
   that its second projection answers is the normal one. [Vs] is the
   reading of a variable at a state. *)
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

(* The four properties of an environment [tenv'] that the definition of
   the variable [x_m] at the kind [kind_m] answers for the environment
   [tenv]. *)

(* IT LOSES NO VALUATION: a valuation that satisfies the environment
   given strictly, with the variable bound to a value of the kind,
   satisfies the environment answered strictly. And if no name under a
   [Get_tag] relation of the environment given holds an immediate in
   the valuation, none of the environment answered does in the
   valuation with the variable bound. *)
Definition definition_ok_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall (statics : static_env) (valuation : env) (v : value),
    typing_env_satisfied_strictly statics valuation tenv ->
    kind_of_value v = kind_m ->
    typing_env_satisfied_strictly statics ((x_m, v) :: valuation) tenv'
    /\ (tags_of_blocks valuation tenv ->
        tags_of_blocks ((x_m, v) :: valuation) tenv').

(* The simples that may occur in terms under the environment answered
   are those of the model's definition of the variable at the normal
   mode ([variable_defined]). ON RUNS: a count of this part at one
   call of the compiler is in the head of this file (WHAT A COUNT ON
   RUNS FOUND AT ONE CALL OF THE DEFINITION); a count is not the
   claim. *)
Definition definition_terms_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall s : simple,
    Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal) tenv' s
    = Typing_env.mem_simple (Some FlambdaBindingTime.Name_mode.normal)
        (variable_defined tenv x_m kind_m) s.

(* The names that the environment answered has, at any mode, are those
   of the model's definition of the variable. *)
Definition definition_names_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  forall n : name,
    Typing_env.mem None tenv' n
    = Typing_env.mem None (variable_defined tenv x_m kind_m) n.

(* The environment answered keeps the one given, IF THAT ONE FITS
   ([typing_env_kept]). *)
Definition definition_kept_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  typing_env_fits tenv -> typing_env_kept tenv tenv'.

(* THE FOUR TOGETHER, of one environment answered. *)
Definition definition_holds (tenv : Typing_env.t) (x_m : variable)
    (kind_m : flambda_kind) (tenv' : Typing_env.t) : Prop :=
  definition_ok_holds tenv x_m kind_m tenv'
  /\ definition_terms_holds tenv x_m kind_m tenv'
  /\ definition_names_holds tenv x_m kind_m tenv'
  /\ definition_kept_holds tenv x_m kind_m tenv'.

(* THE NEST OF THE DEFINITION, with what is said of the environment
   answered as an argument ([says]): of a bound variable that reads as
   [x_m] from the states after [s0]: from such a state that holds it,
   for the bound name that the first call answers, and from a state
   after the end of the first call that holds the environment, that
   bound name and the kind, where the environment reads as [tenv] AT
   THAT STATE and [tenv] does not bind the variable: [says], of the state
   after, the environment answered, [tenv], [x_m] and the model's
   kind. *)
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

(* THE ONE FIELD: there is ONE reading, at the state after, of the
   environment answered that has [holds]. *)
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

(* THE FORM BEFORE, of one property: EVERY reading, at the state after,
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

(* THE FORM BEFORE, of the reading: the environment answered reads, at
   the state after. *)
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

(* THE FIVE FIELDS OF THE FORM BEFORE GIVE THE ONE FIELD: where the
   environment answered reads, and every reading of it has each of the
   four properties, there is one reading of it that has the four. Over
   every machine, record of states, codes, readings and calls. NO
   CONVERSE IS STATED. *)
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

(* THE DEFINITION OF A VARIABLE, over a machine. The six codes are
   those of the inputs of the calls. [Vs] is the reading of a variable
   at a state; [kind_of] is the reading of a kind. The piece of
   structure: the normal name mode ([normal]). The calls: the making
   of a bound variable and its two projections; the bound name of a
   bound variable; the definition. *)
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
  (* A bound variable made of a variable at the normal mode reads,
     FROM THE STATES AFTER THE STATE IN WHICH ITS MAKING ENDS that hold
     it, as what the variable read as at the state of the call. The
     [bound_variable_created]. MAY FAIL IF a variable held reads
     otherwise at a state after. *)
  g_bound_variable_created :
    forall (v : El El_o El_o1 vr_c) (uid : El El_o El_o1 uid_c),
      gif_returns_ok St (v, uid) (bv_create v uid normal)
        (fun s x s' =>
           gbound_variable_reads O El_o O1 El_o1 MC St bvar_c Vs normal
             bv_var bv_name_mode s' x (Vs s v));
  (* THE DEFINITION, ONE FIELD WITH ONE WITNESS: there is one reading,
     at the state after, of the environment that the definition
     answers that has the four properties. In the place of the
     [definition_answer_reads], [definition_ok], [definition_terms],
     [definition_names] and [definition_kept], which give it and which
     it does not give. A CLAIM, NOT SHOWN. A count on runs of one of
     the four properties ([definition_terms_holds]), at one call of
     the compiler: the head of this file. *)
  g_definition_joined :
    gdefinition_joined O El_o O1 El_o1 MC St te_c bvar_c bname_c kd_c Rs Vs
      kind_of normal bv_var bv_name_mode create_var add_definition
      definition_holds
}.

(* ======================================================================== *)
(* 3. The flag of the results that two makers answer                        *)
(* ======================================================================== *)

(* THE FLAG OF A RESULT, over a machine. The four codes are those of
   the inputs of the calls. The piece of structure: what the flag of a
   result is ([flag_is]). The calls: the two makers of results. *)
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
  (* The flag of the result made of a term is the flag given. The
     [flag_of_create]. *)
  g_flag_of_create :
    forall (term : El El_o El_o1 named_c) (try_reify : bool)
      (dacc : El El_o El_o1 dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc)
        (fun _ r _ => flag_is r try_reify);
  (* The flag of the result made for an unknown is false. The
     [flag_of_create_unknown]. *)
  g_flag_of_create_unknown :
    forall (dacc : El El_o El_o1 dacc_c) (x : El El_o El_o1 bvar_c)
      (kind : El El_o El_o1 kd_c) (term : El El_o El_o1 named_c),
      gif_returns_ok St (dacc, x, kind, term)
        (spr_create_unknown dacc x kind term)
        (fun _ r _ => flag_is r false)
}.
