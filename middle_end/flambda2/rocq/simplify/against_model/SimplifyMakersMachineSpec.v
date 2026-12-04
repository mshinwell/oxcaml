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

(* CR mshinwell: three fields ([g_make_constant_of_number],
   [g_make_zero] and [g_make_naked_constant]) each ask two calls in the
   order of the compiler's text. It is a predicate of these proofs, and
   not a transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more
   credits owed? *)


(* THE MAKERS, THE MAKERS OF RESULTS AND THE PROVERS, OVER A MACHINE AND
   OVER CODES. PROPOSED FORMS: NOTHING IS PROVED HERE. THREE FILES TAKE
   THESE FORMS: SimplifyMakersStatesSpec.v,
   SimplifyUnaryArithKnownMachineSpec.v and
   SimplifyUnaryArithInvalidJointExample.v. The three groups [makers]
   and [provers]
   (SimplifyContractsSpec.v) and [result_makers]
   (SimplifyIntCompContractsSpec.v) stated again, UNDER NEW NAMES, in
   the form of a group over a machine (SimplifyMachineSpec.v) whose
   held values have codes (SimplifyCodesSpec.v), with the readings of
   SimplifyMachineReadingsSpec.v. The landed groups stay as they are.

   WHAT A CLAIM IS ASKED OF. A landed claim is asked at every state,
   with one reading of identifiers. Here a claim is asked from the
   states with [gok] that hold the inputs; the inputs are read BY THE
   READINGS OF THE STATE OF THE CALL, and a value that the call returns
   BY THE READINGS OF THE STATE AFTER. So the claim of a maker of a
   constant says what its answer reads as at the state after, whatever
   identifier the table gave it.

   THE CODES. What is held is asked of a value of a type that has a
   code: [gif_returns_ok St x m Q] finds the code of the type of [x]
   from its text. So EVERY TYPE OF AN INPUT OF A CALL OF A GROUP IS
   [El] OF A CODE THAT THE GROUP TAKES (the accumulator, a type, a
   simple, a bound variable, a term, a primitive, the debugging
   information, a number, a set of numbers, a constant, a kind, the
   machine width; a naked immediate and a set of them; a typing
   environment), or [bool], or the integers, or a pair of those. A TYPE
   THAT NO CLAIM ASKS TO BE HELD stays an ordinary type that the group
   takes: the answer of a call that no call of the group is given (a
   result, the answer of a prover), and a type that a group only reads
   or compares (a typing environment in the makers, the standard
   integers). An instance may give such a type as the [El] of a code.
   No group takes a function as an input, and no field quantifies over
   an instance of the class of the codes.

   A CALL AFTER ANOTHER. Three fields are of two calls, the second on
   what the first answered: [g_make_constant_of_number], [g_make_zero]
   and [g_make_naked_constant]. The first call is asked by
   [gif_returns_ok]. THE SECOND IS ASKED BY [glater_ok], ANCHORED AT
   THE STATE AFTER THE FIRST: from the states with [gok] that follow
   that state ([gstays]) and hold the inputs of the second call.
   [glater_ok St s1 x m Q] is, by definition,
   [gif_returns_okp St (fun s => gstays St s1 s) x m Q].
   - WHAT THIS NO LONGER ASKS. In the form before the codes the second
     call was asked from EVERY state with [gok] that holds its input:
     also from a state that has nothing to do with the run of the
     first call. Here nothing is asked of the second call from a state
     that does not follow the state after the first.
   - WHAT THE NEST DOES NOT SAY: that the state after a call follows
     the state of the call. Over an arbitrary record of states the
     bare nest does not give it. At states for which each call of a
     list keeps the states, that keeping gives it; with that, and with
     [gstays] reflexive and transitive, every state asked along a
     nested path follows the state of the first call. A proof that
     takes a nest uses those facts; this file states none of them.
   - THE NEST ASKS OF EVERY FUTURE of the state that it is anchored
     at, not only of the state itself or of one run: calls may come
     between the two. The guard takes away only what the relation
     [gstays] of the states takes away: with a relation that lets
     unrelated histories follow, those histories are still asked.
   - Each is a claim on what is returned, if the call returns: nothing
     says that a call returns.

   THE READING OF AN ACCUMULATOR HAS NO CALL. In the two fields on the
   variable of a result ([g_make_variable],
   [g_make_variable_of_one_constant]) the accumulator given is read
   through [acc_te]: the typing environment that the group takes for
   an accumulator at a state (at the instance of Simplify's Rocq
   text, the typing environment of the text of the accumulator), and
   the reading of an environment of the state of the call. The
   reading of an accumulator of the record of readings
   ([r_accumulator], which at that instance is two declared calls
   asked at every state) is not used.

   THE ANSWER OF A PROVER IS READ AT THE STATE AFTER. A set of numbers
   that a prover answers is a value that the call returns: its
   contents and the integers of its numbers are read by the readings
   of the state after the call ([g_prover_known]). The environment and
   the type given are read at the state of the call.

   WHAT IS NOT HERE. THE INSTANCES AT SIMPLIFY'S ROCQ TEXT: they need
   the names of the declared types, which are not in the three files
   that this one imports; with them go the definitions that are of the
   declared types (what a result made of a term is). No field reads a
   name, so no view of a table of names is taken; a simple and a type
   are read by the readings of a state, as before. No field is a claim
   of text.

   THE FIELDS KEEP THEIR TEXT, but for the types (the [El] of a code
   where a type stood) and for the three nests. Each field is a claim
   about the compiler, as the landed field of which it is the new
   form; the evidence of each is that of the landed field, which was
   gathered for a reading that is not of a state. A field that reads
   at the state after MAY FAIL IF the readings at a state do not read
   a constant through the table of that state.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings that the groups add                                      *)
(* ======================================================================== *)

(* THE READINGS OF NUMBERS AND OF THEIR SETS, over the types of a
   number and of a set: the integer of a number, that it fits, the
   contents of a set. *)
Record gnumber_readings (Num NumSet : Type) : Type := {
  n_value : Num -> Z;
  n_fits : Num -> Prop;
  n_contents : NumSet -> list Num
}.

Arguments n_value {Num NumSet} _ _.
Arguments n_fits {Num NumSet} _ _.
Arguments n_contents {Num NumSet} _ _.

(* THE READINGS OF THE NUMBERS OF A RESULT: the integer of a number,
   the contents of a set. They are of no state. *)
Record gresult_readings (Imm ImmSet : Type) : Type := {
  q_value : Imm -> Z;
  q_contents : ImmSet -> list Imm
}.

Arguments q_value {Imm ImmSet} _ _.
Arguments q_contents {Imm ImmSet} _ _.

(* ======================================================================== *)
(* 2. The makers                                                            *)
(* ======================================================================== *)

(* THE MAKERS, over a machine and over the names [O], [O1] of opaque
   types. The twelve codes are those of the inputs of the calls. [Ns]
   and [Ps] are the readings of numbers and of a primitive at a state;
   [acc_te] is the typing environment of an accumulator at a state.
   The pieces of structure: the term of a simple and of a primitive
   ([named_simple], [named_prim]), what a result made of a term is and
   what an Invalid result is ([result_is], [result_invalid]), the
   tagged immediates among the standard integers ([tagged_int]), the
   two kinds of the module of the tagged immediates and what they are
   asked to be, and the type of any tagged immediate ([any_tagged]). *)
Record gmakers_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (dacc_c ty_c smp_c bvar_c named_c prim_c dbg_c num_c numset_c cst_c
       kind_c mw_c : code O O1)
    {Te Res StdInt StdIntOrFloat : Type}
    (Rs : m_state MC ->
          greadings (El El_o El_o1 dacc_c) Te (El El_o El_o1 ty_c)
            (El El_o El_o1 smp_c) (El El_o El_o1 bvar_c))
    (Ns : m_state MC ->
          gnumber_readings (El El_o El_o1 num_c) (El El_o El_o1 numset_c))
    (Ps : m_state MC -> El El_o El_o1 prim_c -> FlambdaModel.named -> Prop)
    (acc_te : m_state MC -> El El_o El_o1 dacc_c -> Te)
    (named_simple : El El_o El_o1 smp_c -> El El_o El_o1 named_c)
    (named_prim :
       El El_o El_o1 prim_c -> El El_o El_o1 dbg_c -> El El_o El_o1 named_c)
    (result_is :
       Res -> El El_o El_o1 named_c -> El El_o El_o1 dacc_c -> Prop)
    (result_invalid : Res -> Prop)
    (tagged_int : StdInt)
    (sif_kind sif_tagged : StdIntOrFloat) (si_kind si_tagged : StdInt)
    (any_tagged : El El_o El_o1 ty_c)
    (create_simple :
       El El_o El_o1 smp_c -> m_comp MC (El El_o El_o1 named_c))
    (create_prim :
       El El_o El_o1 prim_c -> El El_o El_o1 dbg_c ->
       m_comp MC (El El_o El_o1 named_c))
    (prim_compare :
       El El_o El_o1 prim_c -> El El_o El_o1 prim_c -> m_comp MC int)
    (term_unboxed :
       El El_o El_o1 num_c -> m_comp MC (El El_o El_o1 named_c))
    (to_const : El El_o El_o1 num_c -> m_comp MC (El El_o El_o1 cst_c))
    (const : El El_o El_o1 cst_c -> m_comp MC (El El_o El_o1 smp_c))
    (to_kind : StdInt -> m_comp MC (El El_o El_o1 kind_c))
    (const_int_of_kind :
       El El_o El_o1 mw_c -> El El_o El_o1 kind_c -> int ->
       m_comp MC (El El_o El_o1 smp_c))
    (spr_create :
       El El_o El_o1 named_c -> bool -> El El_o El_o1 dacc_c ->
       m_comp MC Res)
    (spr_create_invalid : El El_o El_o1 dacc_c -> m_comp MC Res)
    (add_variable :
       El El_o El_o1 dacc_c -> El El_o El_o1 bvar_c -> El El_o El_o1 ty_c ->
       m_comp MC (El El_o El_o1 dacc_c))
    (these_unboxed :
       El El_o El_o1 numset_c -> m_comp MC (El El_o El_o1 ty_c))
    : Prop := {
  (* The term of a simple. The landed [make_simple]. *)
  g_make_simple :
    forall v : El El_o El_o1 smp_c,
      gif_returns_ok St v (create_simple v)
        (fun _ named _ => named = named_simple v);
  (* The term of a primitive. The landed [make_prim]. *)
  g_make_prim :
    forall (prim : El El_o El_o1 prim_c) (dbg : El El_o El_o1 dbg_c),
      gif_returns_ok St (prim, dbg) (create_prim prim dbg)
        (fun _ named _ => named = named_prim prim dbg);
  (* The comparison of two primitives answers 0 only where the second
     reads as every term that the first reads as, BY THE READINGS OF
     THE STATE OF THE CALL. The landed [prim_compare]. *)
  g_prim_compare :
    forall p1 p2 : El El_o El_o1 prim_c,
      gif_returns_ok St (p1, p2) (prim_compare p1 p2)
        (fun s c _ =>
           c = 0%Z ->
           forall d : FlambdaModel.named, Ps s p1 d -> Ps s p2 d);
  (* The term of a number is the term of a simple that reads, AT THE
     STATE AFTER, as the model's tagged immediate of the integer of the
     number. The landed [make_term_of_number]. *)
  g_make_term_of_number :
    forall i : El El_o El_o1 num_c,
      gif_returns_ok St i (term_unboxed i)
        (fun _ named s' =>
           exists v : El El_o El_o1 smp_c,
             named = named_simple v
             /\ r_simple (Rs s') v
                = Some
                    (FlambdaModel.Const
                       (FlambdaModel.Tagged_immediate (n_value (Ns s') i))));
  (* The simple of the constant of a number reads so too, at the state
     after the second call. The landed [make_constant_of_number], which
     is of the two calls one after the other. A CALL AFTER ANOTHER: the
     second is asked from the states that follow the state [s1] after
     the first and hold what the first answered. *)
  g_make_constant_of_number :
    forall i : El El_o El_o1 num_c,
      gif_returns_ok St i (to_const i)
        (fun _ c s1 =>
           glater_ok St s1 c (const c)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some
                    (FlambdaModel.Const
                       (FlambdaModel.Tagged_immediate (n_value (Ns s2) i)))));
  (* The simple of the integer 0 at the kind of the tagged immediates
     reads, at the state after, as the model's tagged immediate 0. The
     landed [make_zero]. A CALL AFTER ANOTHER, as the field before. *)
  g_make_zero :
    forall mw : El El_o El_o1 mw_c,
      gif_returns_ok St mw (to_kind tagged_int)
        (fun _ kind s1 =>
           glater_ok St s1 (mw, kind) (const_int_of_kind mw kind 0%Z)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some (FlambdaModel.Const (FlambdaModel.Tagged_immediate 0))));
  (* The result made of a term. The landed [make_result]. *)
  g_make_result :
    forall (term : El El_o El_o1 named_c) (try_reify : bool)
      (dacc : El El_o El_o1 dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc)
        (fun _ r _ => result_is r term dacc);
  (* The Invalid result. The landed [make_invalid]. *)
  g_make_invalid :
    forall dacc : El El_o El_o1 dacc_c,
      gif_returns_ok St dacc (spr_create_invalid dacc)
        (fun _ r _ => result_invalid r);
  (* The variable of a result gets its type: the premises are read at
     the state of the call, the type that the accumulator answered has
     for the variable at the state after. The landed [make_variable],
     with its three exclusions (a bottom environment, a variable that
     has a type, a type that shows one constant). *)
  g_make_variable :
    forall (dacc : El El_o El_o1 dacc_c) (x : El El_o El_o1 bvar_c)
      (ty : El El_o El_o1 ty_c) (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
        (fun s dacc' s' =>
           r_env (Rs s) (acc_te s dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           r_type_of_variable (Rs s) dacc x = None ->
           r_type (Rs s) ty = Some ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some None ->
           exists ty' : El El_o El_o1 ty_c,
             r_type_of_variable (Rs s') dacc' x = Some ty'
             /\ r_type (Rs s') ty' = Some ty_m);
  (* The same, of a type that shows one constant: the variable gets the
     alias type of that constant, read at the state after. The landed
     [make_variable_of_one_constant]. *)
  g_make_variable_of_one_constant :
    forall (dacc : El El_o El_o1 dacc_c) (x : El El_o El_o1 bvar_c)
      (ty : El El_o El_o1 ty_c) (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaModel.const),
      gif_returns_ok St (dacc, x, ty) (add_variable dacc x ty)
        (fun s dacc' s' =>
           r_env (Rs s) (acc_te s dacc) tenv ->
           FlambdaTypingEnv.Typing_env.is_bottom tenv = false ->
           r_type_of_variable (Rs s) dacc x = None ->
           r_type (Rs s) ty = Some ty_m ->
           FlambdaTypeGrammar.get_alias_opt ty_m = None ->
           FlambdaTypeGrammar.must_be_singleton ty_m = Some (Some c) ->
           exists ty' : El El_o El_o1 ty_c,
             r_type_of_variable (Rs s') dacc' x = Some ty'
             /\ r_type (Rs s') ty' = Some (FlambdaTypeGrammar.this_const c));
  (* The two kinds of the module of the tagged immediates. The landed
     [kind_is_tagged] and [int_kind_is_tagged]: no call. *)
  g_kind_is_tagged : sif_kind = sif_tagged;
  g_int_kind_is_tagged : si_kind = si_tagged;
  (* The type of any tagged immediate reads as the model's, at every
     state with [gok]. The landed [type_any_tagged]. *)
  g_type_any_tagged :
    forall s : m_state MC,
      gok St s ->
      r_type (Rs s) any_tagged = Some FlambdaTypeGrammar.any_tagged_immediate;
  (* The type of the numbers of a set reads, at the state after, as the
     model's type of the tagged immediates of the integers of its
     contents. The landed [type_these]. *)
  g_type_these :
    forall set : El El_o El_o1 numset_c,
      gif_returns_ok St set (these_unboxed set)
        (fun _ ty s' =>
           r_type (Rs s') ty
           = Some
               (FlambdaTypeGrammar.these_tagged_immediates
                  (map (n_value (Ns s')) (n_contents (Ns s') set))))
}.

(* ======================================================================== *)
(* 3. The makers of results                                                 *)
(* ======================================================================== *)

(* THE MAKERS OF RESULTS, over a machine. The three codes are those of
   a naked immediate, of a set of them and of a constant. [Q] is the
   reading of the numbers of a result. *)
Record gresult_makers_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (imm_c immset_c cst_c : code O O1)
    {Dacc Te Ty Smp BVar : Type}
    (Rs : m_state MC -> greadings Dacc Te Ty Smp BVar)
    (Q : gresult_readings (El El_o El_o1 imm_c) (El El_o El_o1 immset_c))
    (these_naked : El El_o El_o1 immset_c -> m_comp MC Ty)
    (naked_immediate :
       El El_o El_o1 imm_c -> m_comp MC (El El_o El_o1 cst_c))
    (const : El El_o El_o1 cst_c -> m_comp MC Smp) : Prop := {
  (* The type of the naked immediates of a set reads, at the state
     after, as the model's type of the naked immediates of the integers
     of its contents. The landed [type_these_naked]. *)
  g_type_these_naked :
    forall set : El El_o El_o1 immset_c,
      gif_returns_ok St set (these_naked set)
        (fun _ ty s' =>
           r_type (Rs s') ty
           = Some
               (FlambdaTypeGrammar.these_naked_immediates
                  (map (q_value Q) (q_contents Q set))));
  (* The simple of the constant of a naked immediate reads, at the
     state after, as the model's naked immediate of the integer of the
     number. The landed [make_naked_constant]. A CALL AFTER ANOTHER:
     the second is asked from the states that follow the state [s1]
     after the first and hold what the first answered. *)
  g_make_naked_constant :
    forall i : El El_o El_o1 imm_c,
      gif_returns_ok St i (naked_immediate i)
        (fun _ c s1 =>
           glater_ok St s1 c (const c)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some
                    (FlambdaModel.Const
                       (FlambdaModel.Naked_immediate (q_value Q i)))))
}.

(* ======================================================================== *)
(* 4. The provers                                                           *)
(* ======================================================================== *)

(* THE PROVERS, over a machine. The two codes are those of a typing
   environment and of a type. The environment and the type are read BY
   THE READINGS OF THE STATE OF THE CALL; the answer is numbers, READ
   BY THE READINGS OF THE STATE AFTER. The
   pieces of structure: the answer of a set of numbers ([known]) and
   the answer Invalid ([invalid]). *)
Record gprovers_claims (O : Type) (El_o : O -> Type) (O1 : Type)
    (El_o1 : O1 -> Type -> Type) (MC : machine)
    (St : @gstates O El_o O1 El_o1 MC)
    (te_c ty_c : code O O1)
    {Dacc Smp BVar Num NumSet Answer : Type}
    (Rs : m_state MC ->
          greadings Dacc (El El_o El_o1 te_c) (El El_o El_o1 ty_c) Smp BVar)
    (Ns : m_state MC -> gnumber_readings Num NumSet)
    (known : NumSet -> Answer) (invalid : Answer)
    (prover :
       El El_o El_o1 te_c -> El El_o El_o1 ty_c -> m_comp MC Answer)
    : Prop := {
  (* Where it answers a set of numbers: every integer that is possible
     in the model for the type is read from a number of the set. The
     landed [prover_known]. *)
  g_prover_known :
    forall (te : El El_o El_o1 te_c) (ty : El El_o El_o1 ty_c)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      gif_returns_ok St (te, ty) (prover te ty)
        (fun s answer s' =>
           r_env (Rs s) te tenv ->
           r_type (Rs s) ty = Some ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           forall nums : NumSet,
             answer = known nums ->
             forall i : Z,
               possible_tagged_immediate tenv ty_m i ->
               exists c : Num,
                 In c (n_contents (Ns s') nums) /\ n_value (Ns s') c = i);
  (* Where it answers Invalid: no integer is possible in the model for
     the type. The landed [prover_invalid]. *)
  g_prover_invalid :
    forall (te : El El_o El_o1 te_c) (ty : El El_o El_o1 ty_c)
      (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type),
      gif_returns_ok St (te, ty) (prover te ty)
        (fun s answer _ =>
           r_env (Rs s) te tenv ->
           r_type (Rs s) ty = Some ty_m ->
           FlambdaProversSpec.well_formed_input tenv ty_m ->
           answer = invalid ->
           forall i : Z, ~ possible_tagged_immediate tenv ty_m i)
}.
