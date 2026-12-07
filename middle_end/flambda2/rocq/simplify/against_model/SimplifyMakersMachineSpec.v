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


(* This file states the contracts [makers] and [provers]
   (SimplifyContractsSpec.v) and [result_makers]
   (SimplifyIntCompContractsSpec.v) over a machine, as the records
   [gmakers_claims], [gresult_makers_claims] and [gprovers_claims], with a
   reading at each state (SimplifyMachineReadingsSpec.v). Their fields are
   unproved claims about the compiler. The comment of each field names the
   field of the tree to which it corresponds. SimplifyMakersStatesSpec.v
   gives the instances at the Rocq text of Simplify. README.md explains the
   terms contract, reading, codes, held, over a machine and anchored.

   A claim on a call is asked from the states with [gok] that hold the
   values that the claim lists, all of which have codes, and says what
   holds if the call returns. The primitives, simples, types and typing
   environments given to a call have their readings at the state of the
   call. A value that the call returns has its readings at the state after,
   and so does a number or set of numbers of [makers] or [provers]; the
   readings [Q] of [result_makers] do not depend on the state. So the claim
   of a maker of a constant says what reading its answer has at the state
   after, whatever identifier the table gives it.

   [g_make_constant_of_number], [g_make_zero] and [g_make_naked_constant]
   are about two calls, the second on what the first answers. The second is
   asked by [glater_ok], anchored at the state after the first: from every
   state with [gok] that comes after it and holds the inputs of the second
   call, so other calls may run between the two. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require Import FlambdaSimplifyArithSpec.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv
  FlambdaProversSpec.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. The readings that the groups add                                      *)
(* ======================================================================== *)

(* The readings of numbers and of sets of numbers: the integer of a number,
   that it fits, and the contents of a set. *)
Record gnumber_readings (Num NumSet : Type) : Type := {
  n_value : Num -> Z;
  n_fits : Num -> Prop;
  n_contents : NumSet -> list Num
}.

Arguments n_value {Num NumSet} _ _.
Arguments n_fits {Num NumSet} _ _.
Arguments n_contents {Num NumSet} _ _.

(* The readings of the naked immediates of a result and of their sets: the
   integer and the contents. They do not depend on the state. *)
Record gresult_readings (Imm ImmSet : Type) : Type := {
  q_value : Imm -> Z;
  q_contents : ImmSet -> list Imm
}.

Arguments q_value {Imm ImmSet} _ _.
Arguments q_contents {Imm ImmSet} _ _.

(* ======================================================================== *)
(* 2. The makers                                                            *)
(* ======================================================================== *)

(* The group [makers] over a machine. At each state, [Ns] and [Ps] give
   the readings of numbers and of primitives, and [acc_te], with no call,
   the typing environment of an accumulator. A field that gives the reading
   of an answer at the state after can fail if the readings there do not
   interpret a constant through the table of that state. *)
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
    (Ps : m_state MC -> El El_o El_o1 prim_c -> FlambdaTermLanguage.named -> Prop)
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
  (* As [make_simple]: [create_simple] returns the term of the simple. *)
  g_make_simple :
    forall v : El El_o El_o1 smp_c,
      gif_returns_ok St v (create_simple v)
        (fun _ named _ => named = named_simple v);
  (* As [make_prim]: [create_prim] returns the term of the primitive, with
     the debugging information. *)
  g_make_prim :
    forall (prim : El El_o El_o1 prim_c) (dbg : El El_o El_o1 dbg_c),
      gif_returns_ok St (prim, dbg) (create_prim prim dbg)
        (fun _ named _ => named = named_prim prim dbg);
  (* As [prim_compare]: the comparison answers 0 only if every reading of
     the first primitive at the state of the call is a reading of the
     second. *)
  g_prim_compare :
    forall p1 p2 : El El_o El_o1 prim_c,
      gif_returns_ok St (p1, p2) (prim_compare p1 p2)
        (fun s c _ =>
           c = 0%Z ->
           forall d : FlambdaTermLanguage.named, Ps s p1 d -> Ps s p2 d);
  (* As [make_term_of_number]: [term_unboxed] returns the term of a simple
     whose reading at the state after is the model's tagged immediate of the
     integer of the number. *)
  g_make_term_of_number :
    forall i : El El_o El_o1 num_c,
      gif_returns_ok St i (term_unboxed i)
        (fun _ named s' =>
           exists v : El El_o El_o1 smp_c,
             named = named_simple v
             /\ r_simple (Rs s') v
                = Some
                    (FlambdaIdentifiers.Const
                       (FlambdaIdentifiers.Tagged_immediate (n_value (Ns s') i))));
  (* As [make_constant_of_number], for [to_const] and then [const]: the
     simple returned has, at the state after, the reading of the model's
     tagged immediate of the integer of the number at that state. *)
  g_make_constant_of_number :
    forall i : El El_o El_o1 num_c,
      gif_returns_ok St i (to_const i)
        (fun _ c s1 =>
           glater_ok St s1 c (const c)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some
                    (FlambdaIdentifiers.Const
                       (FlambdaIdentifiers.Tagged_immediate (n_value (Ns s2) i)))));
  (* As [make_zero], for [to_kind] and then [const_int_of_kind] at 0: the
     simple returned has, at the state after, the reading of the model's
     tagged immediate 0. *)
  g_make_zero :
    forall mw : El El_o El_o1 mw_c,
      gif_returns_ok St mw (to_kind tagged_int)
        (fun _ kind s1 =>
           glater_ok St s1 (mw, kind) (const_int_of_kind mw kind 0%Z)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 0))));
  (* As [make_result]: [spr_create] returns a result made of the term and
     the accumulator given. *)
  g_make_result :
    forall (term : El El_o El_o1 named_c) (try_reify : bool)
      (dacc : El El_o El_o1 dacc_c),
      gif_returns_ok St (term, try_reify, dacc)
        (spr_create term try_reify dacc)
        (fun _ r _ => result_is r term dacc);
  (* As [make_invalid]: [spr_create_invalid] returns an Invalid result. *)
  g_make_invalid :
    forall dacc : El El_o El_o1 dacc_c,
      gif_returns_ok St dacc (spr_create_invalid dacc)
        (fun _ r _ => result_invalid r);
  (* As [make_variable]: under the premises, which hold at the state of the
     call, [add_variable] gives [x] in the new accumulator a type with the
     reading [ty_m] at the state after. *)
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
  (* As [make_variable_of_one_constant]: the same where [must_be_singleton]
     returns [Some (Some c)]; the type that [x] gets has as reading the
     alias type of [c]. *)
  g_make_variable_of_one_constant :
    forall (dacc : El El_o El_o1 dacc_c) (x : El El_o El_o1 bvar_c)
      (ty : El El_o El_o1 ty_c) (tenv : FlambdaTypingEnv.Typing_env.t)
      (ty_m : FlambdaTypeGrammar.flambda_type) (c : FlambdaIdentifiers.const),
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
  (* As [kind_is_tagged] and [int_kind_is_tagged]: [sif_kind] is
     [sif_tagged] and [si_kind] is [si_tagged]. These make no call. *)
  g_kind_is_tagged : sif_kind = sif_tagged;
  g_int_kind_is_tagged : si_kind = si_tagged;
  (* As [type_any_tagged]: at every state with [gok], the reading of
     [any_tagged] is the model's type of any tagged immediate. *)
  g_type_any_tagged :
    forall s : m_state MC,
      gok St s ->
      r_type (Rs s) any_tagged = Some FlambdaTypeGrammar.any_tagged_immediate;
  (* As [type_these]: [these_unboxed] returns a type whose reading at the
     state after is the model's type of the tagged immediates of the
     integers of the set. *)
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

(* The group [result_makers] over a machine. The three codes are those of
   a naked immediate, of a set of them and of a constant; [Q] gives the
   readings of the naked immediates of a result. *)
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
  (* As [type_these_naked]: [these_naked] returns a type whose reading at
     the state after is the model's type of the naked immediates of the
     integers of the set. *)
  g_type_these_naked :
    forall set : El El_o El_o1 immset_c,
      gif_returns_ok St set (these_naked set)
        (fun _ ty s' =>
           r_type (Rs s') ty
           = Some
               (FlambdaTypeGrammar.these_naked_immediates
                  (map (q_value Q) (q_contents Q set))));
  (* As [make_naked_constant], for [naked_immediate] and then [const]: the
     simple returned has, at the state after, the reading of the model's
     naked immediate of the integer of the number. *)
  g_make_naked_constant :
    forall i : El El_o El_o1 imm_c,
      gif_returns_ok St i (naked_immediate i)
        (fun _ c s1 =>
           glater_ok St s1 c (const c)
             (fun _ v s2 =>
                r_simple (Rs s2) v
                = Some
                    (FlambdaIdentifiers.Const
                       (FlambdaIdentifiers.Naked_immediate (q_value Q i)))))
}.

(* ======================================================================== *)
(* 4. The provers                                                           *)
(* ======================================================================== *)

(* The group [provers] over a machine. In both claims, the readings [tenv]
   and [ty_m] of the environment and the type at the state of the call
   satisfy [well_formed_input], and the set of a known answer and its
   numbers have their readings at the state after. *)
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
  (* As [prover_known]: where the prover answers a set of numbers, every
     tagged immediate possible for [ty_m] under [tenv] is the integer of a
     number of the set. *)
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
  (* As [prover_invalid]: where the prover answers Invalid, no tagged
     immediate is possible for [ty_m] under [tenv]. *)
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
