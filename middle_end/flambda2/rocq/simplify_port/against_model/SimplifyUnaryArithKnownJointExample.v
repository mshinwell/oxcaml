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

(* THE JOINT EXAMPLE OF THE UNIT unary-arith-known (the lead's
   RULE-JOINT-EXAMPLE.txt with its addenda 1 to 6). A CLOSED EXAMPLE ON A
   TOY MACHINE, NOT A RESULT ABOUT THE COMPILER: the premises of the
   unit's theorem and of its companion, each said over a machine, hold
   together on ONE machine, ONE record of states and ONE record of
   readings: those of the joint Example of unary-arith-binds ([jm],
   [jSt], [jRs]), and the calls of the joint Example of
   unary-arith-invalid ([jadd_variable_i], [jadd_tagged], [jret],
   [jNm]), both imported and not changed. Print Assumptions at the end.

   WHAT IS SAID OVER A MACHINE, EXACTLY THE DEFINITIONS WHOSE INSTANCES
   AT THE MACHINE OF THE TEXT ARE PROVED EQUIVALENT TO THE UNIT'S
   PREMISES (SimplifyUnaryArithKnownPortProofs.v): [gknown_laws]
   ([port_known_laws_iff]), [gknown_claims] ([port_known_claims_iff]),
   [gmap_keeps] ([port_map_keeps_iff]), the start [gknown_start] with
   THE NEST [ganswered_with] ([port_known_start_iff]). The larger
   groups of which the laws and the claims are fields are not proved
   here.

   WHAT THE TOY ADDS. A result is the term, the flag and the
   accumulator ([jcreate_k]). THE TYPE OF THE NUMBERS OF A SET
   ([jthese_k]): of one number, it ADDS THE MODEL'S TAGGED IMMEDIATE TO
   THE TABLE UNDER A NEW IDENTIFIER and answers its alias (as the
   compiler's [T.these_tagged_immediates] of one number makes
   [this_tagged_immediate], the equation to [Simple.const] of
   [RWC.tagged_immediate], an entry of the table of constants:
   types/grammar/more_type_creators.ml 103 to 105,
   types/grammar/type_grammar.ml 4680 to 4681,
   identifiers/int_ids.ml 378); of another set, the model's type. THE
   MAP OF A SET ([jmap]) applies the function to each number in turn,
   from state to state. THE PROVER OF THE BRANCH ([jprover_k]) answers
   [JKnown] exactly where the table marks its environment and
   [Need_meet] elsewhere. The typing environment of an accumulator, at
   a state, is the identifier 0 ([jacc_te]).

   THE CHECK OF NAMES (addenda 4 and 5). The readings that the
   statement TAKES (in its laws, its claims, its start): [r_type],
   [r_env], [r_type_of_variable], and the readings of numbers
   ([n_value], [n_contents], in [gkc_these]). [r_type_of_variable]
   answers an option of a type of the toy, a value that can carry an
   identifier (an alias). So THE NATIVE FORM OF (b) IS OWED, and is
   shown.

   ONE HISTORY FOR (a) AND (b) ([joint_new_identifiers_k]): from the
   table [t0] = [(0, mark)] (where the start is given), THE CALL OF THE
   NEST, the typing environment, to [t1] = [(0, mark); (1, mark)]; then,
   from [t1], THE CALL OF THE MAKER of the type of the set of the one
   number 5 ([jthese_k], the maker of [gkc_these]), to [t2] = [(0,
   mark); (1, mark); (2, the tagged 5)]. (a) and (b) are of THAT CALL
   OF THE MAKER, from [t1], and of [t2], THE STATE AFTER IT.
   (a) The NEW identifier 2, AN ENTRY OF THE TABLE OF CONSTANTS (the
       source lines above), reads as nothing at [t1] and as the model's
       tagged 5 at [t2]; the alias answered is not held at [t1] and is
       held at [t2].
   (b) NATIVE FORM: at [t2], the type of the variable 0 of the
       accumulator with that alias ([r_type_of_variable], named by
       [gkc_variable] and the start) is the alias of 2, a native value
       that carries 2; it reads there as the model's
       [these_tagged_immediates] of [5]; that accumulator is held at
       [t2] and not at [t1]. What was held reads after as it read: the
       two laws of [gknown_laws] that follow ([joint_known_laws]).
   The identifier 1 that the call of the nest makes is the mark of an
   environment, not an entry of a table of the compiler in the sense of
   addendum 6; it is not counted for (a).
   (c) EVERY PREMISE OF THE THEOREM AND OF THE COMPANION, in the forms
       named above, HOLDS THERE TOGETHER ([joint_known_premises]): at ONE
       instance of the arguments (the table [t0], the empty accumulator,
       the term 0, a type of the model, the variable 0, [tenv0]) a state
       with [ok] that holds the inputs and has the start.
   MORE.
   - THE INNER LEVEL OF THE NEST, WRONGLY ANCHORED, IS FALSE
     ([joint_unscoped_false_k]): the level of the prover, of the
     identifier 1, asked from the states after [t0] and not after the
     end of the call of the typing environment: the table [(0, mark);
     (1, the naked 1)] has [ok], comes after [t0], holds the
     identifier 1 and the type, and there the prover answers
     [Need_meet]. Only the inner level is so shown.
   - THE CLAIMS THAT THE THEOREM USES ARE NOT VACUOUS THERE
     ([joint_answers_k]): the result made of the term with the flag
     true; the map applies the function; the type of a set of two
     numbers is the model's; the adding of a variable at it returns
     with the type; the prover answers [JKnown] after the typing
     environment and [Need_meet] before it.
   WHAT IT DOES NOT DO. The theorem is of the text of Simplify, stated
   at the machine of the text; it is not used at the toy. The states
   are made by hand. The toy's prover never answers a set (its answer
   [JKnown] carries none); its typing environment of an accumulator is
   constant. Nothing here is about the compiler.

   This file follows no file of the compiler. *)

From Stdlib Require Import List ZArith Bool Arith.
From OxCamlFlambda2 Require FlambdaModel FlambdaKindModel.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyMakersMachineSpec
  SimplifyUnaryArithKnownMachineSpec SimplifyUnaryArithBindsJointExample
  SimplifyUnaryArithInvalidJointExample.
Import ListNotations.

(* ======================================================================== *)
(* 1. The calls of the toy                                                  *)
(* ======================================================================== *)

Definition jres_k : Type := option (nat * bool * jEl c_dacc).
Definition jresult_is_k (r : jres_k) (term : nat) (dacc : jEl c_dacc)
    : Prop :=
  exists b : bool, r = Some (term, b, dacc).
Definition jflag_is_k (r : jres_k) (b : bool) : Prop :=
  match r with
  | Some (_, b', _) => b' = b
  | None => True
  end.
Definition jcreate_k (term : jEl c_nat) (b : bool) (dacc : jEl c_dacc)
    : m_comp jm jres_k :=
  jret (Some (term, b, dacc)).

(* THE TYPE OF THE NUMBERS OF A SET: of one number, a new entry of the
   table and its alias. *)
Definition jthese_k (set : list nat) : m_comp jm (jEl c_ty) :=
  match set with
  | [i] =>
    fun _ s =>
      GReturned (TAlias (length s))
        (s ++ [(length s, EConst (FM.Tagged_immediate (Z.of_nat i)))])
  | _ => jret (TModel (TG.these_tagged_immediates (map Z.of_nat set)))
  end.

(* THE MAP OF A SET: the function on each number in turn. *)
Fixpoint jmap_run (g : nat -> m_comp jm nat) (l : list nat) (n : nat)
    (s : jstate) : gresult jstate (list nat) :=
  match l with
  | [] => GReturned [] s
  | a :: l' =>
    match g a n s with
    | GReturned b s1 =>
      match jmap_run g l' n s1 with
      | GReturned bs s2 => GReturned (b :: bs) s2
      | GRaised e s2 => GRaised e s2
      | GOut_of_fuel => GOut_of_fuel
      end
    | GRaised e s1 => GRaised e s1
    | GOut_of_fuel => GOut_of_fuel
    end
  end.
Definition jmap (g : nat -> m_comp jm nat) (l : list nat)
    : m_comp jm (list nat) :=
  fun n s => jmap_run g l n s.

(* THE PROVER OF THE BRANCH. *)
Definition jprover_k (te : jEl c_id) (ty : jEl c_ty)
    : m_comp jm (jEl c_ans) :=
  fun _ s =>
    GReturned (match jlookup s te with
               | Some EEnv => JKnown
               | _ => JNeed
               end) s.

(* ======================================================================== *)
(* 2. Facts of the toy                                                      *)
(* ======================================================================== *)

Lemma jstays_trans (s1 s2 s3 : jstate) :
  jstays s1 s2 -> jstays s2 s3 -> jstays s1 s3.
Proof. intros H1 H2 i e H. exact (H2 i e (H1 i e H)). Qed.

Lemma jheld_nats (s : jstate) (l : list nat) : cheld jSt (c_list c_nat) s l.
Proof. induction l as [ | a l IH]; cbn; [exact I | split; [exact I | exact IH]].
Qed.

(* ======================================================================== *)
(* 3. The laws, the claims, the map                                         *)
(* ======================================================================== *)

Theorem joint_known_laws :
  gknown_laws jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_id c_nat
    jRs.
Proof.
  constructor.
  - intros s s' dacc x _ _. reflexivity.
  - intros s s' t Hst Hh. change (jtype s' t = jtype s t).
    destruct t as [i | u]; [ | reflexivity].
    change (jlookup s i <> None) in Hh. cbn.
    destruct (jlookup s i) as [e | ] eqn:E; [ | contradiction].
    rewrite (Hst i e E). reflexivity.
  - intros s dacc x ty _ Hh E. exact (jassoc_held s dacc x ty (proj1 Hh) E).
Qed.

Theorem joint_known_claims :
  gknown_claims jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_nat c_nat
    c_nat (c_list c_nat) jRs jNm jacc_te jresult_is_k jflag_is_k jcreate_k
    jthese_k jadd_variable_i.
Proof.
  constructor.
  - intros term b dacc n s _ _. exists b. reflexivity.
  - intros term b dacc n s _ _. reflexivity.
  - intros set n s Hok _. change (jwf s) in Hok. unfold gwp; cbn [m_run jm].
    destruct set as [ | i [ | j l]].
    + reflexivity.
    + cbn [jthese_k]. change (jtype (s ++ [(length s, EConst
        (FM.Tagged_immediate (Z.of_nat i)))]) (TAlias (length s))
        = Some (TG.these_tagged_immediates [Z.of_nat i])).
      cbn [jtype]. rewrite (jsnoc_new s _ Hok). reflexivity.
    + reflexivity.
  - intros dacc x ty tenv ty_m n s _ _. unfold gwp; cbn [m_run jm].
    unfold jadd_variable_i.
    destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t) as [[c | ] | ] eqn:F; try exact I.
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G. discriminate.
      * intros _ _ _ H _ _. exists ty. split;
          [cbn; rewrite Nat.eqb_refl; reflexivity | exact H].
    + intros _ _ _ H. change (jtype s ty = Some ty_m) in H.
      rewrite E in H. discriminate.
  - intros dacc x ty tenv ty_m c n s _ _. unfold gwp; cbn [m_run jm].
    unfold jadd_variable_i.
    destruct (jtype s ty) as [t | ] eqn:E.
    + destruct (TG.must_be_singleton t) as [[c' | ] | ] eqn:F; try exact I.
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G.
        injection G as ->. exists (TModel (TG.this_const c)). split;
          [cbn; rewrite Nat.eqb_refl; reflexivity | reflexivity].
      * intros _ _ _ H _ G. change (jtype s ty = Some ty_m) in H.
        rewrite E in H. injection H as <-. rewrite F in G. discriminate.
    + intros _ _ _ H. change (jtype s ty = Some ty_m) in H.
      rewrite E in H. discriminate.
Qed.

(* THE MAP KEEPS WHERE ITS FUNCTION KEEPS: by induction on the set,
   from state to state. *)
Lemma jmap_run_keeps (g : nat -> m_comp jm nat) :
  (forall a : nat, gcall_keeps jSt a (g a)) ->
  forall (l : list nat) (n : nat) (s : jstate),
    jwf s ->
    match jmap_run g l n s with
    | GReturned _ s' => jwf s' /\ jstays s s'
    | GRaised _ s' => jwf s' /\ jstays s s'
    | GOut_of_fuel => True
    end.
Proof.
  intros Hg l. induction l as [ | a l IH]; intros n s Hok.
  - split; [exact Hok | apply jstays_refl].
  - cbn [jmap_run]. pose proof (Hg a n s Hok I) as Ha.
    unfold gwp in Ha; cbn [m_run jm] in Ha.
    destruct (g a n s) as [b s1 | e s1 | ]; [ | | exact I].
    + destruct Ha as (Hok1 & _ & _ & Hst1). change (jwf s1) in Hok1.
      change (jstays s s1) in Hst1.
      pose proof (IH n s1 Hok1) as Hl.
      destruct (jmap_run g l n s1) as [bs s2 | e s2 | ]; [ | | exact I];
        destruct Hl as [Hok2 Hst2];
        (split; [exact Hok2 | exact (jstays_trans _ _ _ Hst1 Hst2)]).
    + destruct Ha as (Hok1 & _ & _ & Hst1).
      split; [exact Hok1 | exact Hst1].
Qed.

Theorem joint_map_keeps :
  gmap_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_nat (c_list c_nat) jmap.
Proof.
  intros g set Hg n s Hok _. change (jwf s) in Hok.
  pose proof (jmap_run_keeps g Hg set n s Hok) as H.
  unfold gwp; cbn [m_run jm]. unfold jmap.
  destruct (jmap_run g set n s) as [l s' | e s' | ]; [ | | exact I];
    destruct H as [Hok' Hst'].
  - split; [exact Hok' | split; [apply jheld_nats | split;
      [exact (jgrows s s' Hst') | exact Hst']]].
  - split; [exact Hok' | split; [exact I | split;
      [exact (jgrows s s' Hst') | exact Hst']]].
Qed.

(* ======================================================================== *)
(* 4. The start, with the nest                                              *)
(* ======================================================================== *)

Definition jt0 : jstate := [(0, EEnv)].

Theorem joint_known_start :
  gknown_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_nat jRs
    jacc_te jtyping_env jprover_k (fun a => a = JKnown) jdacc0 jarg_ty 0
    tenv0 jt0.
Proof.
  split; [reflexivity | split; [reflexivity | split]].
  - intros s' _ Hst _. change (jstays jt0 s') in Hst.
    split; [exact (Hst 0 EEnv eq_refl) | reflexivity].
  - intros n s Hok _ _. change (jwf s) in Hok. unfold gwp; cbn.
    intros n' s' _ Hst' _.
    change (jstays (s ++ [(length s, EEnv)]) s') in Hst'.
    change (match jlookup s' (length s) with
            | Some EEnv => JKnown
            | _ => JNeed
            end = JKnown).
    rewrite (Hst' (length s) EEnv (jsnoc_new s EEnv Hok)). reflexivity.
Qed.

(* ======================================================================== *)
(* 5. One history: a new entry of the table, a native reading that carries *)
(*    it                                                                    *)
(* ======================================================================== *)

Theorem joint_new_identifiers_k :
  let t1 := [(0, EEnv); (1, EEnv)] in
  let t2 := [(0, EEnv); (1, EEnv); (2, EConst (FM.Tagged_immediate 5))] in
  jtyping_env jdacc0 0 jt0 = GReturned 1 t1
  /\ jprover_k 1 jarg_ty 0 t1 = GReturned JKnown t1
  /\ jthese_k [5] 0 t1 = GReturned (TAlias 2) t2
  /\ jsimple t1 2 = None /\ ~ cheld jSt c_ty t1 (TAlias 2)
  /\ jsimple t2 2 = Some (FM.Const (FM.Tagged_immediate 5))
  /\ cheld jSt c_ty t2 (TAlias 2)
  /\ r_type_of_variable (jRs t2) [(0, TAlias 2)] 0 = Some (TAlias 2)
  /\ r_type (jRs t2) (TAlias 2) = Some (TG.these_tagged_immediates [5%Z])
  /\ cheld jSt c_dacc t2 [(0, TAlias 2)]
  /\ ~ cheld jSt c_dacc t1 [(0, TAlias 2)].
Proof.
  cbn. repeat split; try reflexivity; try discriminate;
    first [ intros [[_ H] _]; apply H; reflexivity
          | intro H; apply H; reflexivity ].
Qed.

(* ======================================================================== *)
(* 6. The inner level of the nest needs its anchor; not vacuous            *)
(* ======================================================================== *)

Definition jother_k : jstate := [(0, EEnv); (1, EConst (FM.Naked_immediate 1))].

Theorem joint_unscoped_false_k :
  gok jSt jother_k
  /\ jstays jt0 jother_k
  /\ cheld jSt (c_pair c_id c_ty) jother_k (1, jarg_ty)
  /\ jtyping_env jdacc0 0 jt0 = GReturned 1 [(0, EEnv); (1, EEnv)]
  /\ ~ jstays [(0, EEnv); (1, EEnv)] jother_k
  /\ ~ glater_ok jSt jt0 (1 : jEl c_id, jarg_ty) (jprover_k 1 jarg_ty)
         (fun _ answer _ => answer = JKnown).
Proof.
  assert (Hok : gok jSt jother_k) by reflexivity.
  assert (Hst : jstays jt0 jother_k)
    by exact (jstays_snoc jt0 (1, EConst (FM.Naked_immediate 1))).
  assert (H1 : cheld jSt (c_pair c_id c_ty) jother_k (1, jarg_ty))
    by (cbn; split; [discriminate | exact I]).
  split; [exact Hok | split; [exact Hst | split; [exact H1 | split;
    [reflexivity | split]]]].
  - intro H. pose proof (H 1 EEnv eq_refl) as E. discriminate E.
  - intro H. pose proof (H 0 jother_k Hok Hst H1) as L.
    unfold gwp in L. cbn in L. discriminate L.
Qed.

Theorem joint_answers_k :
  jcreate_k 0 true jdacc0 0 jt0 = GReturned (Some (0, true, jdacc0)) jt0
  /\ jflag_is_k (Some (0, true, jdacc0)) true
  /\ jmap (fun a => jret (S a)) [1; 2] 0 jt0 = GReturned [2; 3] jt0
  /\ jthese_k [2; 3] 0 jt0
     = GReturned (TModel (TG.these_tagged_immediates [2%Z; 3%Z])) jt0
  /\ (exists d', jadd_variable_i jdacc0 0
                   (TModel (TG.these_tagged_immediates [2%Z; 3%Z])) 0 jt0
                 = GReturned d' jt0
                 /\ r_type_of_variable (jRs jt0) d' 0
                    = Some (TModel (TG.these_tagged_immediates [2%Z; 3%Z])))
  /\ jprover_k 1 jarg_ty 0 [(0, EEnv); (1, EEnv)]
     = GReturned JKnown [(0, EEnv); (1, EEnv)]
  /\ jprover_k 1 jarg_ty 0 jt0 = GReturned JNeed jt0.
Proof.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split;
    [reflexivity | split]]]].
  - eexists. split; [vm_compute; reflexivity | vm_compute; reflexivity].
  - split; reflexivity.
Qed.

(* ======================================================================== *)
(* 7. All together                                                         *)
(* ======================================================================== *)

Theorem joint_known_premises :
  gknown_laws jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_id c_nat
    jRs
  /\ gknown_claims jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_nat
       c_nat c_nat (c_list c_nat) jRs jNm jacc_te jresult_is_k jflag_is_k
       jcreate_k jthese_k jadd_variable_i
  /\ gmap_keeps jo jEl_o Empty_set jEl_o1 jm jSt c_nat (c_list c_nat) jmap
  /\ gok jSt jt0
  /\ cheld jSt (c_pair (c_pair (c_pair c_dacc c_nat) c_ty) c_nat) jt0
       (jdacc0, 0, jarg_ty, 0)
  /\ gknown_start jo jEl_o Empty_set jEl_o1 jm jSt c_dacc c_id c_ty c_nat jRs
       jacc_te jtyping_env jprover_k (fun a => a = JKnown) jdacc0 jarg_ty 0
       tenv0 jt0.
Proof.
  split; [exact joint_known_laws | split; [exact joint_known_claims | ]].
  split; [exact joint_map_keeps | split; [reflexivity | split;
    [cbn; tauto | exact joint_known_start]]].
Qed.

Print Assumptions joint_known_premises.
Print Assumptions joint_new_identifiers_k.
Print Assumptions joint_unscoped_false_k.
Print Assumptions joint_answers_k.
