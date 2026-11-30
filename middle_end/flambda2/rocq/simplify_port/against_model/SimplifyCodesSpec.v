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


(* [held] AND THE SET REACHED OVER A FAMILY OF TYPES NAMED BY CODES,
   and not over every type, over any machine and any names of opaque
   types; the codes of Simplify's types are in SimplifyCodesDecl.v. No
   equality of types is stated or used anywhere in this file.

   1. THE CODES ([code]): the unit, four literals, exceptions, pairs,
      the tuples of three to six of Port_monad.v, lists,
      options, and one code for each OPAQUE type ([c_opaque o], [o] of
      a type [O] of names given with the types that they name,
      [El_o]). [El] gives the type of a code, by recursion.
   2. WHAT IS HELD ([held_c]) is DEFINED by recursion on the code from
      a predicate on the opaque codes ([base]): a pair is held where
      its two parts are, a list where each element is, [None] always,
      [Some x] where [x] is, the unit and the literals always. So the
      laws of what is held for them hold BY COMPUTATION, in both
      directions, of ANY states ([cheld_laws]); they are not claims.
      [parts] lists the opaque values that a value carries, and a
      value is held exactly where each of them is ([held_c_parts]).
   3. THE SET REACHED by a list of calls from a seed ([creached],
      [cstate], [cafter]) is over the OPAQUE codes only. A call has a
      code for its input and one for its answer ([ccall]). Where a
      call of the list, from a reached state at which each opaque
      part of its input is reached, returns, each opaque part of its
      answer is reached at the state after. There is no rule for
      pairs, lists or options, and no inversion is needed.
   4. THE STATES OF THE SET ([creached_states]); every call of the
      list keeps them ([creached_call_keeps]).
   5. THE TOOL FOR "IS NOT HELD" ([creached_invariant]): a property of
      the opaque values that the seed has, that each call of the list
      keeps, and that lasts along a relation of the states that each
      call respects, holds of every value reached. Two facts of the
      states after: a state after another is the same or the earlier
      one is reached ([cafter_same_or_reached]); [cafter] is
      transitive ([cafter_trans]); the laws of [cstays] ([cstays_laws],
      reflexive and transitive) hold of the set ([creached_stays_laws]).
   6. A VALUE OF A TYPE WITHOUT A CODE (a function, a closure) is not
      an [El c] for any code that this file gives: [cheld] cannot be
      asked of it. The class [Coded] finds the code of a type from
      the type, so that a statement can say [held St s v] without the
      code; for a type with no instance the statement does not
      typecheck.
      THE CLASS IS ONLY A WAY OF WRITING CONCRETE TYPES. An instance
      is a code and a function into its type, and nothing says that
      the function tells two values apart: an instance to [c_unit]
      would make every value of its type held. So NO CLAIM THAT IS
      ASSUMED AND NO LAW MAY QUANTIFY OVER AN INSTANCE: a statement
      over every type quantifies over a CODE and a value of [El] of
      it, as [cheld_laws] does. [held_laws_by_class] quantifies over
      instances and is PROVED, by computation; it is here to show
      that the laws keep their text. THE CODE OF A TYPE IS FOUND FROM
      ITS TEXT BY ONE RULE ([code_struct], and a hint of the class):
      the unit, the literals, pairs, lists, options, and [El c],
      whose code is [c]; any other type is given to the names of an
      instance (SimplifyCodesDecl.v), and a type with none has no
      code. The map into the type of the code is the identity. The
      instances of this file (#[local]) are not used outside it.
      THIS IS OF THE FAMILY OF NAMES THAT IS GIVEN, NOT OF THIS FILE:
      [El_o] is a parameter here, and a family could give a name a
      type of functions; SimplifyCodesDecl.v gives none.
   7. THE GUARDS. The unit, the literals, exceptions, [None] and
      [nil] are held at EVERY state, with [ok] or without, with no
      premise. A pair, a [cons] and a [Some] are held exactly where
      their parts are, at every state. An opaque value is held, at
      the states of the set reached, at a state that is not reached,
      and at a reached state where the value is reached there
      ([creached_states]). So the laws of what is held keep the form
      in which the proofs use them.
   8. AN EQUALITY OF TYPES CAN STILL BE WRITTEN IN ROCQ. Nothing here
      moves a held value along one: what is held is asked at a code,
      and the code of a value does not change with its type.
   9. THE FORMS WRITTEN WITH THE CLASS, over a machine ([gheld],
      [gif_returns_ok], [gif_returns_okp], [glater_ok],
      [glater_answers], [glater_same], [glater_answers_only], the rest
      given [gdown_rest_ok], [gcall_keeps], [gcallback_keeps], a view
      of a table and what a call does to it): definitions, each at a
      concrete type where it is used.

   This file follows no file of the compiler. *)

From Stdlib Require Import List ZArith String Bool Setoid.
From SimplifyPort Require Import Port_monad.
From SimplifyPortAgainstModel Require Import SimplifyMachineSpec.
Import ListNotations.

(* Port_monad.v turns the making of the principles of induction off;
   this file needs them. *)
#[local] Set Elimination Schemes.

(* Every element of a list has the property: by recursion, so that
   the law of [cons] holds by computation. *)
Fixpoint all {A : Type} (P : A -> Prop) (l : list A) : Prop :=
  match l with
  | [] => True
  | a :: l' => P a /\ all P l'
  end.

Lemma all_in {A : Type} (P : A -> Prop) (l : list A) :
  all P l <-> forall a : A, In a l -> P a.
Proof.
  induction l as [ | a l IH]; cbn.
  - split; [intros _ a [] | intros _; exact I].
  - split.
    + intros [Ha Hl] b [<- | Hb]; [exact Ha | exact (proj1 IH Hl b Hb)].
    + intro H. split; [apply H; left; reflexivity | ].
      apply IH. intros b Hb. apply H. right. exact Hb.
Qed.

Section Codes.

  (* The names of the opaque types, and the type of each. *)
  Variable O : Type.
  Variable El_o : O -> Type.
  (* The names of the opaque types of one parameter, and the type of
     each at a type. *)
  Variable O1 : Type.
  Variable El_o1 : O1 -> Type -> Type.

  (* ====================================================================== *)
  (* 1. The codes                                                           *)
  (* ====================================================================== *)

  Inductive code : Type :=
  | c_unit
  | c_bool
  | c_Z
  | c_nat
  | c_string
  | c_exn
  | c_pair (a b : code)
  | c_list (a : code)
  | c_option (a : code)
  | c_tuple3 (a b c : code)
  | c_tuple4 (a b c d : code)
  | c_tuple5 (a b c d e : code)
  | c_tuple6 (a b c d e f : code)
  | c_opaque (o : O)
  | c_opaque1 (o : O1) (a : code).

  Fixpoint El (c : code) : Type :=
    match c with
    | c_unit => unit
    | c_bool => bool
    | c_Z => Z
    | c_nat => nat
    | c_string => string
    | c_exn => exn
    | c_pair a b => (El a * El b)%type
    | c_list a => list (El a)
    | c_option a => option (El a)
    | c_tuple3 a b c => tuple3 (El a) (El b) (El c)
    | c_tuple4 a b c d => tuple4 (El a) (El b) (El c) (El d)
    | c_tuple5 a b c d e => tuple5 (El a) (El b) (El c) (El d) (El e)
    | c_tuple6 a b c d e f =>
      tuple6 (El a) (El b) (El c) (El d) (El e) (El f)
    | c_opaque o => El_o o
    | c_opaque1 o a => El_o1 o (El a)
    end.

  (* The opaque-headed codes, and the type of each. *)
  Inductive ocode : Type :=
  | oc0 (o : O)
  | oc1 (o : O1) (a : code).

  Definition El_oc (q : ocode) : Type :=
    match q with
    | oc0 o => El_o o
    | oc1 o a => El_o1 o (El a)
    end.

  (* An opaque value: a name and a value of its type. *)
  Definition opaque_value : Type := {q : ocode & El_oc q}.

  (* The opaque values that a value carries. *)
  Fixpoint parts (c : code) : El c -> list opaque_value :=
    match c return El c -> list opaque_value with
    | c_unit => fun _ => []
    | c_bool => fun _ => []
    | c_Z => fun _ => []
    | c_nat => fun _ => []
    | c_string => fun _ => []
    | c_exn => fun _ => []
    | c_pair a b => fun p => parts a (fst p) ++ parts b (snd p)
    | c_list a => fun l => flat_map (parts a) l
    | c_option a =>
      fun o =>
        match o with
        | Some x => parts a x
        | None => []
        end
    | c_tuple3 a b c =>
      fun v => match v with T3 x y z => parts a x ++ parts b y ++ parts c z end
    | c_tuple4 a b c d =>
      fun v =>
        match v with
        | T4 x y z w =>
          parts a x ++ parts b y ++ parts c z ++ parts d w
        end
    | c_tuple5 a b c d e =>
      fun v =>
        match v with
        | T5 x y z w u =>
          parts a x ++ parts b y ++ parts c z ++ parts d w ++ parts e u
        end
    | c_tuple6 a b c d e f =>
      fun v =>
        match v with
        | T6 x y z w u t =>
          parts a x ++ parts b y ++ parts c z ++ parts d w ++ parts e u
          ++ parts f t
        end
    | c_opaque o => fun v => [existT El_oc (oc0 o) v]
    | c_opaque1 o a => fun v => [existT El_oc (oc1 o a) v]
    end.

  (* ====================================================================== *)
  (* 2. What is held, by recursion on the code                              *)
  (* ====================================================================== *)

  Section Held.

    Variable S : Type.
    Variable base : forall o : ocode, S -> El_oc o -> Prop.

    Fixpoint held_c (c : code) (s : S) : El c -> Prop :=
      match c return El c -> Prop with
      | c_unit => fun _ => True
      | c_bool => fun _ => True
      | c_Z => fun _ => True
      | c_nat => fun _ => True
      | c_string => fun _ => True
      | c_exn => fun _ => True
      | c_pair a b => fun p => held_c a s (fst p) /\ held_c b s (snd p)
      | c_list a => fun l => all (held_c a s) l
      | c_option a =>
        fun o =>
          match o with
          | Some x => held_c a s x
          | None => True
          end
      | c_tuple3 a b c =>
        fun v =>
          match v with
          | T3 x y z => held_c a s x /\ held_c b s y /\ held_c c s z
          end
      | c_tuple4 a b c d =>
        fun v =>
          match v with
          | T4 x y z w =>
            held_c a s x /\ held_c b s y /\ held_c c s z /\ held_c d s w
          end
      | c_tuple5 a b c d e =>
        fun v =>
          match v with
          | T5 x y z w u =>
            held_c a s x /\ held_c b s y /\ held_c c s z /\ held_c d s w
            /\ held_c e s u
          end
      | c_tuple6 a b c d e f =>
        fun v =>
          match v with
          | T6 x y z w u t =>
            held_c a s x /\ held_c b s y /\ held_c c s z /\ held_c d s w
            /\ held_c e s u /\ held_c f s t
          end
      | c_opaque o => fun v => base (oc0 o) s v
      | c_opaque1 o a => fun v => base (oc1 o a) s v
      end.

    (* A property of every element of a list made of two. *)
    Lemma every_app (P : opaque_value -> Prop) (l1 l2 : list opaque_value) :
      (forall q : opaque_value, In q (l1 ++ l2) -> P q)
      <-> (forall q : opaque_value, In q l1 -> P q)
          /\ (forall q : opaque_value, In q l2 -> P q).
    Proof.
      split.
      - intro H. split; intros q Hq; apply H; apply in_or_app;
          [left | right]; exact Hq.
      - intros [H1 H2] q Hq. apply in_app_or in Hq.
        destruct Hq as [Hq | Hq]; [exact (H1 q Hq) | exact (H2 q Hq)].
    Qed.

    (* A value is held exactly where each opaque value that it carries
       is. *)
    Lemma held_c_parts (c : code) (s : S) (v : El c) :
      held_c c s v
      <-> forall q : opaque_value,
            In q (parts c v) -> base (projT1 q) s (projT2 q).
    Proof.
      revert v.
      induction c as [ | | | | | | a IHa b IHb | a IHa | a IHa
                      | a IHa b IHb c IHc | a IHa b IHb c IHc d IHd
                      | a IHa b IHb c IHc d IHd e IHe
                      | a IHa b IHb c IHc d IHd e IHe f IHf | o
                      | o a IHa];
        intro v; cbn.
      - split; [intros _ q [] | intros _; exact I].
      - split; [intros _ q [] | intros _; exact I].
      - split; [intros _ q [] | intros _; exact I].
      - split; [intros _ q [] | intros _; exact I].
      - split; [intros _ q [] | intros _; exact I].
      - split; [intros _ q [] | intros _; exact I].
      - split.
        + intros [Ha Hb] q Hq. apply in_app_or in Hq.
          destruct Hq as [Hq | Hq].
          * exact (proj1 (IHa (fst v)) Ha q Hq).
          * exact (proj1 (IHb (snd v)) Hb q Hq).
        + intro H. split.
          * apply (IHa (fst v)). intros q Hq. apply H. apply in_or_app.
            left. exact Hq.
          * apply (IHb (snd v)). intros q Hq. apply H. apply in_or_app.
            right. exact Hq.
      - split.
        + intros H q Hq. apply in_flat_map in Hq.
          destruct Hq as [x [Hx Hq]].
          exact (proj1 (IHa x) (proj1 (all_in _ v) H x Hx) q Hq).
        + intro H. apply (all_in (held_c a s) v). intros x Hx.
          apply (IHa x). intros q Hq. apply H. apply in_flat_map.
          exists x. split; assumption.
      - destruct v as [x | ].
        + exact (IHa x).
        + split; [intros _ q [] | intros _; exact I].
      - destruct v as [x y z].
        rewrite (IHa x), (IHb y), (IHc z), !every_app. reflexivity.
      - destruct v as [x y z w].
        rewrite (IHa x), (IHb y), (IHc z), (IHd w), !every_app.
        reflexivity.
      - destruct v as [x y z w u].
        rewrite (IHa x), (IHb y), (IHc z), (IHd w), (IHe u), !every_app.
        reflexivity.
      - destruct v as [x y z w u t].
        rewrite (IHa x), (IHb y), (IHc z), (IHd w), (IHe u), (IHf t),
          !every_app.
        reflexivity.
      - split.
        + intros H q [<- | []]. exact H.
        + intro H. exact (H (existT El_oc (oc0 o) v) (or_introl eq_refl)).
      - split.
        + intros H q [<- | []]. exact H.
        + intro H. exact (H (existT El_oc (oc1 o a) v) (or_introl eq_refl)).
    Qed.

  End Held.

  Arguments held_c {S} base c s v.
  Arguments held_c_parts {S} base c s v.

  (* ====================================================================== *)
  (* 3. The states, the calls and the set reached                           *)
  (* ====================================================================== *)

  Section Reached.

    Variable MC : machine.

    Record cstates : Type := {
      cok : m_state MC -> Prop;
      cheld_base : forall o : ocode, m_state MC -> El_oc o -> Prop;
      cstays : m_state MC -> m_state MC -> Prop
    }.

    Definition cheld (St : cstates) (c : code) (s : m_state MC) (v : El c)
        : Prop :=
      held_c (cheld_base St) c s v.

    (* THE LAWS OF WHAT IS HELD, of any states: by computation. *)
    Definition cheld_laws_statement : Prop :=
      forall (St : cstates) (s : m_state MC),
        cheld St c_unit s tt
        /\ (forall b : bool, cheld St c_bool s b)
        /\ (forall z : Z, cheld St c_Z s z)
        /\ (forall n : nat, cheld St c_nat s n)
        /\ (forall x : string, cheld St c_string s x)
        /\ (forall (a b : code) (x : El a) (y : El b),
              cheld St (c_pair a b) s (x, y)
              <-> cheld St a s x /\ cheld St b s y)
        /\ (forall (a b : code) (p : El (c_pair a b)),
              cheld St (c_pair a b) s p
              <-> cheld St a s (fst p) /\ cheld St b s (snd p))
        /\ (forall a : code, cheld St (c_list a) s (@nil (El a)))
        /\ (forall (a : code) (x : El a) (l : list (El a)),
              cheld St (c_list a) s (x :: l)
              <-> cheld St a s x /\ cheld St (c_list a) s l)
        /\ (forall a : code, cheld St (c_option a) s (@None (El a)))
        /\ (forall (a : code) (x : El a),
              cheld St (c_option a) s (Some x) <-> cheld St a s x).

    Theorem cheld_laws : cheld_laws_statement.
    Proof.
      intros St s.
      split; [exact I | ].
      split; [intro b; exact I | ].
      split; [intro z; exact I | ].
      split; [intro n; exact I | ].
      split; [intro x; exact I | ].
      split; [intros a b x y; split; intro H; exact H | ].
      split; [intros a b p; split; intro H; exact H | ].
      split; [intro a; exact I | ].
      split; [intros a x l; split; intro H; exact H | ].
      split; [intro a; exact I | ].
      intros a x; split; intro H; exact H.
    Qed.

    (* THE LAWS OF [cstays], a premise of a statement over any record of
       states that needs them; proved of the set reached
       ([creached_stays_laws]). *)
    Record cstays_laws (St : cstates) : Prop := {
      cstays_refl : forall s : m_state MC, cstays St s s;
      cstays_trans :
        forall s1 s2 s3 : m_state MC,
          cstays St s1 s2 -> cstays St s2 s3 -> cstays St s1 s3
    }.

    Definition cgrows (St : cstates) (s s' : m_state MC) : Prop :=
      forall (c : code) (v : El c), cheld St c s v -> cheld St c s' v.

    (* A claim, asked from a state with [ok] that holds the input. *)
    Definition cif_returns_ok (St : cstates) (ci : code) (x : El ci)
        {A : Type} (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        cok St s -> cheld St ci s x -> gwp MC m (Q s) (fun _ _ => True) n s.

    (* The same with a premise [P] on the start state. *)
    Definition cif_returns_okp (St : cstates) (P : m_state MC -> Prop)
        (ci : code) (x : El ci) {A : Type} (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        cok St s -> P s -> cheld St ci s x ->
        gwp MC m (Q s) (fun _ _ => True) n s.

    (* THE FORM OF A CALL AFTER ANOTHER: asked only from the states with
       [ok] that come after [s0] ([cstays St s0 s]) and hold the input.
       In a nest of calls, [s0] is the state after the end of the call
       before. That the state after a call comes after the state of the
       call is not said by the nest: at the set reached, the keeping of
       the calls of the list says it ([creached_call_keeps]). *)
    Definition clater_ok (St : cstates) (s0 : m_state MC) (ci : code)
        (x : El ci) {A : Type} (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      cif_returns_okp St (fun s => cstays St s0 s) ci x m Q.

    (* A call keeps the states. Of an exception raised it says only
       that the state after is kept: an exception is held at every
       state. *)
    Definition ccall_keeps (St : cstates) (ci co : code) (x : El ci)
        (m : m_comp MC (El co)) : Prop :=
      forall (n : nat) (s : m_state MC),
        cok St s -> cheld St ci s x ->
        gwp MC m
          (fun a s' =>
             cok St s' /\ cheld St co s' a /\ cgrows St s s'
             /\ cstays St s s')
          (fun _ s' => cok St s' /\ cgrows St s s' /\ cstays St s s')
          n s.

    Record ccall : Type := mk_ccall {
      ccall_in : code;
      ccall_out : code;
      ccall_run : El ccall_in -> m_comp MC (El ccall_out)
    }.

    Variable calls : ccall -> Prop.
    Variable start : m_state MC -> Prop.
    Variable seed : forall o : ocode, m_state MC -> El_oc o -> Prop.

    Inductive creached : forall o : ocode, m_state MC -> El_oc o -> Prop :=
    | creached_seed :
        forall (o : ocode) (s : m_state MC) (v : El_oc o),
          seed o s v -> creached o s v
    | creached_returns :
        forall (c : ccall) (x : El (ccall_in c)) (n : nat)
          (s s' : m_state MC) (r : El (ccall_out c)) (p : opaque_value),
          calls c -> cstate s ->
          (forall q : opaque_value,
             In q (parts (ccall_in c) x) ->
             creached (projT1 q) s (projT2 q)) ->
          m_run MC _ (ccall_run c x) n s = GReturned r s' ->
          In p (parts (ccall_out c) r) ->
          creached (projT1 p) s' (projT2 p)
    | creached_later :
        forall (o : ocode) (s s' : m_state MC) (v : El_oc o),
          creached o s v -> cafter s s' -> creached o s' v
    with cstate : m_state MC -> Prop :=
    | cstate_start : forall s : m_state MC, start s -> cstate s
    | cstate_step :
        forall (c : ccall) (x : El (ccall_in c)) (n : nat)
          (s s' : m_state MC),
          calls c -> cstate s ->
          (forall q : opaque_value,
             In q (parts (ccall_in c) x) ->
             creached (projT1 q) s (projT2 q)) ->
          gends_in (m_run MC _ (ccall_run c x) n s) s' ->
          cstate s'
    with cafter : m_state MC -> m_state MC -> Prop :=
    | cafter_refl : forall s : m_state MC, cafter s s
    | cafter_step :
        forall (c : ccall) (x : El (ccall_in c)) (n : nat)
          (s1 s2 s3 : m_state MC),
          cafter s1 s2 -> calls c -> cstate s2 ->
          (forall q : opaque_value,
             In q (parts (ccall_in c) x) ->
             creached (projT1 q) s2 (projT2 q)) ->
          gends_in (m_run MC _ (ccall_run c x) n s2) s3 ->
          cafter s1 s3.

    Scheme creached_mind := Minimality for creached Sort Prop
      with cstate_mind := Minimality for cstate Sort Prop
      with cafter_mind := Minimality for cafter Sort Prop.

    Combined Scheme creached_mutind
      from creached_mind, cstate_mind, cafter_mind.

    (* THE STATES OF THE SET: [ok] is "reached"; an opaque value is
       held at a state where, if the state is reached, the value is. *)
    Definition creached_states : cstates :=
      {| cok := cstate;
         cheld_base := fun o s v => cstate s -> creached o s v;
         cstays := cafter |}.

    (* EVERY CALL OF THE LIST KEEPS THE SET. *)
    Definition creached_call_keeps_statement : Prop :=
      forall (c : ccall) (x : El (ccall_in c)),
        calls c ->
        ccall_keeps creached_states (ccall_in c) (ccall_out c) x
          (ccall_run c x).

    Theorem creached_call_keeps : creached_call_keeps_statement.
    Proof.
      intros c x Hc n s Hok Hx. unfold gwp.
      assert (Hin :
                forall q : opaque_value,
                  In q (parts (ccall_in c) x) ->
                  creached (projT1 q) s (projT2 q)).
      { intros q Hq.
        exact (proj1 (held_c_parts _ _ _ _) Hx q Hq Hok). }
      assert (Hgrow :
                forall s' : m_state MC,
                  cafter s s' -> cgrows creached_states s s').
      { intros s' Ha c0 v Hv. apply held_c_parts. intros q Hq. cbn.
        intros _. apply (creached_later (projT1 q) s s' (projT2 q)).
        - exact (proj1 (held_c_parts _ _ _ _) Hv q Hq Hok).
        - exact Ha. }
      destruct (m_run MC _ (ccall_run c x) n s) as [r s' | e s' | ] eqn:E;
        [ | | exact I].
      - assert (Ha : cafter s s').
        { apply (cafter_step c x n s s s' (cafter_refl s) Hc Hok Hin).
          rewrite E. reflexivity. }
        split.
        { apply (cstate_step c x n s s' Hc Hok Hin). rewrite E.
          reflexivity. }
        split.
        { apply held_c_parts. intros q Hq. cbn. intros _.
          exact (creached_returns c x n s s' r q Hc Hok Hin E Hq). }
        split; [exact (Hgrow s' Ha) | exact Ha].
      - assert (Ha : cafter s s').
        { apply (cafter_step c x n s s s' (cafter_refl s) Hc Hok Hin).
          rewrite E. reflexivity. }
        split.
        { apply (cstate_step c x n s s' Hc Hok Hin). rewrite E.
          reflexivity. }
        split; [exact (Hgrow s' Ha) | exact Ha].
    Qed.

    (* THE TOOL FOR "IS NOT HELD". [I] is a property of the opaque
       values at a state, [J] of the states, [K] a relation of the
       states. *)
    Definition creached_invariant_statement : Prop :=
      forall (I : forall o : ocode, m_state MC -> El_oc o -> Prop)
        (J : m_state MC -> Prop)
        (K : m_state MC -> m_state MC -> Prop),
        (forall s : m_state MC, K s s) ->
        (forall s1 s2 s3 : m_state MC, K s1 s2 -> K s2 s3 -> K s1 s3) ->
        (forall (o : ocode) (s s' : m_state MC) (v : El_oc o),
           I o s v -> K s s' -> I o s' v) ->
        (forall s : m_state MC, start s -> J s) ->
        (forall (o : ocode) (s : m_state MC) (v : El_oc o),
           seed o s v -> I o s v) ->
        (forall (c : ccall) (x : El (ccall_in c)) (n : nat)
           (s : m_state MC),
           calls c -> J s -> held_c I (ccall_in c) s x ->
           match m_run MC _ (ccall_run c x) n s with
           | GReturned r s' =>
             J s' /\ K s s' /\ held_c I (ccall_out c) s' r
           | GRaised _ s' => J s' /\ K s s'
           | GOut_of_fuel => True
           end) ->
        (forall (o : ocode) (s : m_state MC) (v : El_oc o),
           creached o s v -> I o s v)
        /\ (forall s : m_state MC, cstate s -> J s)
        /\ (forall s s' : m_state MC, cafter s s' -> K s s').

    Theorem creached_invariant : creached_invariant_statement.
    Proof.
      intros I J K Krefl Ktrans Ilasts Jstart Iseed Hcalls.
      apply (creached_mutind I J K).
      - intros o s v Hseed. exact (Iseed o s v Hseed).
      - intros c x n s s' r p Hc _ HJ _ Hin E Hp.
        pose proof
          (Hcalls c x n s Hc HJ
             (proj2 (held_c_parts I (ccall_in c) s x) Hin)) as H.
        rewrite E in H. destruct H as (_ & _ & H).
        exact (proj1 (held_c_parts I (ccall_out c) s' r) H p Hp).
      - intros o s s' v _ Hv _ HK. exact (Ilasts o s s' v Hv HK).
      - intros s Hs. exact (Jstart s Hs).
      - intros c x n s s' Hc _ HJ _ Hin Hend.
        pose proof
          (Hcalls c x n s Hc HJ
             (proj2 (held_c_parts I (ccall_in c) s x) Hin)) as H.
        destruct (m_run MC _ (ccall_run c x) n s) as [r s1 | e s1 | ];
          cbn in Hend; [ | | destruct Hend]; subst s1; exact (proj1 H).
      - intro s. exact (Krefl s).
      - intros c x n s1 s2 s3 _ HK Hc _ HJ _ Hin Hend.
        pose proof
          (Hcalls c x n s2 Hc HJ
             (proj2 (held_c_parts I (ccall_in c) s2 x) Hin)) as H.
        destruct (m_run MC _ (ccall_run c x) n s2) as [r s | e s | ];
          cbn in Hend; [ | | destruct Hend]; subst s;
          apply (Ktrans s1 s2 s3 HK); destruct H as [_ H];
          first [exact (proj1 H) | exact H].
    Qed.

    (* A state after another is the same state, or the earlier one
       is reached. A law that says "a held value reads after as it
       read" needs it: at a state that is not reached every opaque
       value is held. *)
    Definition cafter_same_or_reached_statement : Prop :=
      forall s s' : m_state MC, cafter s s' -> s' = s \/ cstate s.

    Theorem cafter_same_or_reached : cafter_same_or_reached_statement.
    Proof.
      intros s s' H.
      induction H as [s | c x n s1 s2 s3 H12 IH Hc Hs2 Hin Hend].
      - left. reflexivity.
      - right. destruct IH as [-> | Hs1]; [exact Hs2 | exact Hs1].
    Qed.

    (* [cafter] is transitive. *)
    Definition cafter_trans_statement : Prop :=
      forall s1 s2 s3 : m_state MC,
        cafter s1 s2 -> cafter s2 s3 -> cafter s1 s3.

    Theorem cafter_trans : cafter_trans_statement.
    Proof.
      intros s1 s2 s3 H12 H23.
      induction H23 as [s | c x n sa sb sc Hab IH Hc Hsb Hin Hend].
      - exact H12.
      - exact (cafter_step c x n s1 sb sc (IH H12) Hc Hsb Hin Hend).
    Qed.

    (* The laws of [cstays] hold of the set reached. *)
    Definition creached_stays_laws_statement : Prop :=
      cstays_laws creached_states.

    Theorem creached_stays_laws : creached_stays_laws_statement.
    Proof.
      split.
      - exact cafter_refl.
      - exact cafter_trans.
    Qed.

  End Reached.

  (* ====================================================================== *)
  (* 4. The code of a type, found from the type                             *)
  (* ====================================================================== *)

  Class Coded (X : Type) : Type := {
    code_of : code;
    into : X -> El code_of
  }.

  #[local] Instance coded_unit : Coded unit :=
    {| code_of := c_unit; into := fun x => x |}.
  #[local] Instance coded_bool : Coded bool :=
    {| code_of := c_bool; into := fun x => x |}.
  #[local] Instance coded_Z : Coded Z :=
    {| code_of := c_Z; into := fun x => x |}.
  #[local] Instance coded_nat : Coded nat :=
    {| code_of := c_nat; into := fun x => x |}.
  #[local] Instance coded_string : Coded string :=
    {| code_of := c_string; into := fun x => x |}.
  #[local] Instance coded_exn : Coded exn :=
    {| code_of := c_exn; into := fun x => x |}.
  #[local] Instance coded_pair (A B : Type) (CA : Coded A) (CB : Coded B)
      : Coded (A * B) :=
    {| code_of := c_pair (@code_of A CA) (@code_of B CB);
       into := fun p => (into (fst p), into (snd p)) |}.
  #[local] Instance coded_list (A : Type) (CA : Coded A) : Coded (list A) :=
    {| code_of := c_list (@code_of A CA); into := map into |}.
  #[local] Instance coded_option (A : Type) (CA : Coded A)
      : Coded (option A) :=
    {| code_of := c_option (@code_of A CA); into := option_map into |}.

  (* ====================================================================== *)
  (* 5. The forms, written with the class                                   *)
  (* ====================================================================== *)

  (* THE FORMS OF A STATEMENT OVER A MACHINE, with the code of a value
     found from its type by the class: what is held ([gheld]), the claim
     asked from the states with [ok] that hold the input
     ([gif_returns_ok], and [gif_returns_okp] with a premise on the start
     state), the field that a call keeps ([gcall_keeps]) and a
     callback's contract ([gcallback_keeps]); a view of a table of the
     states and what a call does to it. Each finds the code of a value
     from its type by the class; the claims of the compiler take them
     at concrete types, and a proved statement may quantify over an
     instance ([held_laws_by_class_statement], below). *)

  Section Forms.

    Variable MC : machine.

    Definition gstates : Type := cstates MC.
    Definition gok (St : gstates) : m_state MC -> Prop := cok MC St.
    Definition gstays (St : gstates) : m_state MC -> m_state MC -> Prop :=
      cstays MC St.
    Definition ggrows (St : gstates) (s s' : m_state MC) : Prop :=
      cgrows MC St s s'.

    Definition gheld (St : gstates) {X : Type} {C : Coded X}
        (s : m_state MC) (v : X) : Prop :=
      cheld MC St (@code_of X C) s (into v).

    Definition gif_returns_ok (St : gstates) {X A : Type} {CX : Coded X}
        (x : X) (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> gheld St s x -> gwp MC m (Q s) (fun _ _ => True) n s.

    Definition gif_returns_okp (St : gstates) (P : m_state MC -> Prop)
        {X A : Type} {CX : Coded X} (x : X) (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> P s -> gheld St s x ->
        gwp MC m (Q s) (fun _ _ => True) n s.

    (* The payload of an exception raised: an exception is held at
       every state (its code is [c_exn]), so [gheld St s' e] is True. *)
    (* THE FORM OF A CALL AFTER ANOTHER, written with the class. *)
    Definition glater_ok (St : gstates) (s0 : m_state MC) {X A : Type}
        {CX : Coded X} (x : X) (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      gif_returns_okp St (fun s => gstays St s0 s) x m Q.

    (* The same, where [m] raises nothing: its exception branch is
       False. *)
    Definition glater_answers (St : gstates) (s0 : m_state MC)
        {X A : Type} {CX : Coded X} (x : X) (m : m_comp MC A)
        (Q : m_state MC -> A -> m_state MC -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> gstays St s0 s -> gheld St s x ->
        gwp MC m (Q s) (fun _ _ => False) n s.

    (* The same, where [m] answers at the same state what [P] says. *)
    Definition glater_same (St : gstates) (s0 : m_state MC) {X A : Type}
        {CX : Coded X} (x : X) (m : m_comp MC A) (P : A -> Prop) : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> gstays St s0 s -> gheld St s x ->
        gwp MC m (fun a s' => P a /\ s' = s) (fun _ _ => True) n s.

    (* The same, where [m] raises nothing and returns only [a]. *)
    Definition glater_answers_only (St : gstates) (s0 : m_state MC)
        {X A : Type} {CX : Coded X} (x : X) (m : m_comp MC A) (a : A)
        : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> gstays St s0 s -> gheld St s x ->
        match m_run MC A m n s with
        | GReturned a' _ => a' = a
        | GRaised _ _ => False
        | GOut_of_fuel => True
        end.

    (* THE REST, a premise on a function given (as [down_to_up]): from
       every state with [ok] after [s0] that holds what is handed on and
       where [handed] reads it, the rest ends in [Q s0]. A premise, asked
       of the caller; the readings of what is handed on are read at that
       state. *)
    Definition gdown_rest_ok (St : gstates) {D A R : Type} {CD : Coded D}
        {CA : Coded A} (handed : m_state MC -> D -> A -> Prop)
        (f : D -> A -> m_comp MC R)
        (Q : m_state MC -> R -> m_state MC -> Prop) (s0 : m_state MC)
        : Prop :=
      forall (s1 : m_state MC) (n : nat) (d : D) (a : A),
        gok St s1 -> gstays St s0 s1 -> gheld St s1 (d, a) -> handed s1 d a ->
        gwp MC (f d a) (Q s0) (fun _ _ => True) n s1.

    Definition gcall_keeps (St : gstates) {X A : Type} {CX : Coded X}
        {CA : Coded A} (x : X) (m : m_comp MC A) : Prop :=
      forall (n : nat) (s : m_state MC),
        gok St s -> gheld St s x ->
        gwp MC m
          (fun a s' =>
             gok St s' /\ gheld St s' a /\ ggrows St s s' /\ gstays St s s')
          (fun e s' =>
             gok St s' /\ gheld St s' e /\ ggrows St s s' /\ gstays St s s')
          n s.

    Definition gcallback_keeps (St : gstates) {F A B : Type} {CF : Coded F}
        {CA : Coded A} {CB : Coded B} (fr : F) (f : A -> m_comp MC B)
        : Prop :=
      forall (a : A) (n : nat) (s : m_state MC),
        gok St s -> gheld St s fr -> gheld St s a ->
        gwp MC (f a)
          (fun b s' =>
             gok St s' /\ gheld St s' b /\ ggrows St s s' /\ gstays St s s')
          (fun e s' =>
             gok St s' /\ gheld St s' e /\ ggrows St s s' /\ gstays St s s')
          n s.

    (* A VIEW OF A TABLE of the states of the machine. *)
    Record gtable_view (Id D : Type) : Type := {
      glookup : m_state MC -> Id -> option D
    }.

    Definition gtable_grows {Id D : Type} (t : gtable_view Id D)
        (s s' : m_state MC) : Prop :=
      forall (i : Id) (d : D),
        glookup _ _ t s i = Some d -> glookup _ _ t s' i = Some d.

    Definition gnew_at {Id D : Type} (t : gtable_view Id D)
        (s : m_state MC) (i : Id) : Prop :=
      glookup _ _ t s i = None.

    Definition gview_follows (St : gstates) {Id D : Type}
        (t : gtable_view Id D) : Prop :=
      forall s s' : m_state MC, gstays St s s' -> gtable_grows t s s'.

    Definition greads_at {Id D Mo : Type} (t : gtable_view Id D)
        (descr_reads : D -> Mo -> Prop) (s : m_state MC) (i : Id) (m : Mo)
        : Prop :=
      exists d : D, glookup _ _ t s i = Some d /\ descr_reads d m.

    (* An interning: the call keeps, and the identifier answered has the
       description [d] after, every entry before kept. *)
    Definition ginterns (St : gstates) {X Id D : Type} {CX : Coded X}
        {CI : Coded Id} (t : gtable_view Id D) (x : X) (m : m_comp MC Id)
        (d : D) : Prop :=
      gcall_keeps St x m /\
      gif_returns_ok St x m
        (fun s i s' => glookup _ _ t s' i = Some d /\ gtable_grows t s s').

    (* A creator: the same, and the identifier was new before. *)
    Definition gcreates_fresh (St : gstates) {X Id D : Type} {CX : Coded X}
        {CI : Coded Id} (t : gtable_view Id D) (x : X) (m : m_comp MC Id)
        (d : D) : Prop :=
      gcall_keeps St x m /\
      gif_returns_ok St x m
        (fun s i s' =>
           gnew_at t s i /\ glookup _ _ t s' i = Some d
           /\ gtable_grows t s s').

  End Forms.

  (* The laws of what is held in the form of the class: by computation.
     The instances here are arbitrary, so the statement is PROVED, not
     assumed: it shows that the laws keep their text. *)
  Definition held_laws_by_class_statement : Prop :=
    forall (MC : machine) (St : gstates MC) (s : m_state MC) (A B : Type)
      (CA : Coded A) (CB : Coded B),
      gheld MC St s tt
      /\ (forall b : bool, gheld MC St s b)
      /\ (forall (a : A) (b : B),
            gheld MC St s (a, b) <-> gheld MC St s a /\ gheld MC St s b)
      /\ (forall p : A * B,
            gheld MC St s p
            <-> gheld MC St s (fst p) /\ gheld MC St s (snd p))
      /\ gheld MC St s (@nil A)
      /\ (forall (a : A) (l : list A),
            gheld MC St s (a :: l) <-> gheld MC St s a /\ gheld MC St s l)
      /\ gheld MC St s (@None A)
      /\ (forall a : A, gheld MC St s (Some a) <-> gheld MC St s a).

  Theorem held_laws_by_class : held_laws_by_class_statement.
  Proof.
    intros MC St s A B CA CB.
    split; [exact I | ].
    split; [intro b; exact I | ].
    split; [intros a b; split; intro H; exact H | ].
    split; [intro p; split; intro H; exact H | ].
    split; [exact I | ].
    split; [intros a l; split; intro H; exact H | ].
    split; [exact I | ].
    intro a; split; intro H; exact H.
  Qed.

End Codes.

Arguments c_unit {O O1}.
Arguments c_bool {O O1}.
Arguments c_Z {O O1}.
Arguments c_nat {O O1}.
Arguments c_string {O O1}.
Arguments c_exn {O O1}.
Arguments c_pair {O O1} a b.
Arguments c_list {O O1} a.
Arguments c_option {O O1} a.
Arguments c_tuple3 {O O1} a b c.
Arguments c_tuple4 {O O1} a b c d.
Arguments c_tuple5 {O O1} a b c d e.
Arguments c_tuple6 {O O1} a b c d e f.
Arguments c_opaque {O O1} o.
Arguments c_opaque1 {O O1} o a.
Arguments El {O} El_o {O1} El_o1 c.
Arguments parts {O} El_o {O1} El_o1 c _.
Arguments held_c {O El_o O1 El_o1 S} base c s v.
Arguments held_c_parts {O El_o O1 El_o1 S} base c s v.
Arguments cok {O El_o O1 El_o1 MC} _ _.
Arguments cheld_base {O El_o O1 El_o1 MC} _ _ _ _.
Arguments cstays {O El_o O1 El_o1 MC} _ _ _.
Arguments cheld {O El_o O1 El_o1 MC} St c s v.
Arguments cgrows {O El_o O1 El_o1 MC} St s s'.
Arguments cstays_laws {O El_o O1 El_o1 MC} St.
Arguments cstays_refl {O El_o O1 El_o1 MC} St _ s.
Arguments cstays_trans {O El_o O1 El_o1 MC} St _ s1 s2 s3.
Arguments cif_returns_ok {O El_o O1 El_o1 MC} St ci x {A} m Q.
Arguments cif_returns_okp {O El_o O1 El_o1 MC} St P ci x {A} m Q.
Arguments clater_ok {O El_o O1 El_o1 MC} St s0 ci x {A} m Q.
Arguments ccall_keeps {O El_o O1 El_o1 MC} St ci co x m.
Arguments mk_ccall {O El_o O1 El_o1 MC} ccall_in ccall_out ccall_run.
Arguments ccall_in {O El_o O1 El_o1 MC} _.
Arguments ccall_out {O El_o O1 El_o1 MC} _.
Arguments ccall_run {O El_o O1 El_o1 MC} _ _.
Arguments creached {O El_o O1 El_o1 MC} calls start seed o s v.
Arguments cstate {O El_o O1 El_o1 MC} calls start seed s.
Arguments cafter {O El_o O1 El_o1 MC} calls start seed s s'.
Arguments creached_states {O El_o O1 El_o1 MC} calls start seed.
Arguments gstates {O El_o O1 El_o1} MC.
Arguments gok {O El_o O1 El_o1 MC} St s.
Arguments gstays {O El_o O1 El_o1 MC} St s s'.
Arguments ggrows {O El_o O1 El_o1 MC} St s s'.
Arguments gheld {O El_o O1 El_o1 MC} St {X C} s v.
Arguments gif_returns_ok {O El_o O1 El_o1 MC} St {X A CX} x m Q.
Arguments gif_returns_okp {O El_o O1 El_o1 MC} St P {X A CX} x m Q.
Arguments glater_ok {O El_o O1 El_o1 MC} St s0 {X A CX} x m Q.
Arguments glater_answers {O El_o O1 El_o1 MC} St s0 {X A CX} x m Q.
Arguments glater_same {O El_o O1 El_o1 MC} St s0 {X A CX} x m P.
Arguments glater_answers_only {O El_o O1 El_o1 MC} St s0 {X A CX} x m a.
Arguments gdown_rest_ok {O El_o O1 El_o1 MC} St {D A R CD CA} handed f Q s0.
Arguments gcall_keeps {O El_o O1 El_o1 MC} St {X A CX CA} x m.
Arguments gcallback_keeps {O El_o O1 El_o1 MC} St {F A B CF CA CB} fr f.
Arguments glookup {MC Id D} _ _ _.
Arguments gtable_grows {MC Id D} t s s'.
Arguments gnew_at {MC Id D} t s i.
Arguments gview_follows {O El_o O1 El_o1 MC} St {Id D} t.
Arguments greads_at {MC Id D Mo} t descr_reads s i m.
Arguments ginterns {O El_o O1 El_o1 MC} St {X Id D CX CI} t x m d.
Arguments gcreates_fresh {O El_o O1 El_o1 MC} St {X Id D CX CI} t x m d.

(* THE CODE OF A TYPE FROM ITS TEXT, over any names of opaque types: the
   unit, the literals, pairs, lists, options, and [El c] (whose code is
   [c]: so a type variable of a statement, written [El a] of a code [a],
   and an abstract type of a machine form, the [El] of a code that the
   form takes, have their code). Any other type is given to [leaf],
   which knows the opaque types of an instance, or fails. *)
Ltac code_struct O O1 leaf A :=
  lazymatch A with
  | unit => constr:(@c_unit O O1)
  | bool => constr:(@c_bool O O1)
  | Z => constr:(@c_Z O O1)
  | nat => constr:(@c_nat O O1)
  | string => constr:(@c_string O O1)
  | exn => constr:(@c_exn O O1)
  | prod ?X ?Y =>
    let a := code_struct O O1 leaf X in
    let b := code_struct O O1 leaf Y in constr:(@c_pair O O1 a b)
  | list ?X =>
    let a := code_struct O O1 leaf X in constr:(@c_list O O1 a)
  | option ?X =>
    let a := code_struct O O1 leaf X in constr:(@c_option O O1 a)
  | tuple3 ?X ?Y ?Z =>
    let a := code_struct O O1 leaf X in
    let b := code_struct O O1 leaf Y in
    let c := code_struct O O1 leaf Z in constr:(@c_tuple3 O O1 a b c)
  | tuple4 ?X ?Y ?Z ?W =>
    let a := code_struct O O1 leaf X in
    let b := code_struct O O1 leaf Y in
    let c := code_struct O O1 leaf Z in
    let d := code_struct O O1 leaf W in constr:(@c_tuple4 O O1 a b c d)
  | tuple5 ?X ?Y ?Z ?W ?U =>
    let a := code_struct O O1 leaf X in
    let b := code_struct O O1 leaf Y in
    let c := code_struct O O1 leaf Z in
    let d := code_struct O O1 leaf W in
    let e := code_struct O O1 leaf U in constr:(@c_tuple5 O O1 a b c d e)
  | tuple6 ?X ?Y ?Z ?W ?U ?V =>
    let a := code_struct O O1 leaf X in
    let b := code_struct O O1 leaf Y in
    let c := code_struct O O1 leaf Z in
    let d := code_struct O O1 leaf W in
    let e := code_struct O O1 leaf U in
    let f := code_struct O O1 leaf V in
    constr:(@c_tuple6 O O1 a b c d e f)
  | El _ _ ?c => c
  | _ => leaf A
  end.

Ltac no_leaf A := fail "no code".

(* The one rule of the class: the code found from the text, and the
   identity into it (by conversion). *)
#[global] Hint Extern 5 (Coded ?O ?Elo ?O1 ?Elo1 ?A) =>
  let c := code_struct O O1 no_leaf A in
  exact (@Build_Coded O Elo O1 Elo1 A c (fun x : A => x))
  : typeclass_instances.

Print Assumptions cheld_laws.
Print Assumptions creached_call_keeps.
Print Assumptions creached_invariant.
Print Assumptions held_laws_by_class.
Print Assumptions cafter_same_or_reached.
Print Assumptions cafter_trans.
Print Assumptions creached_stays_laws.
