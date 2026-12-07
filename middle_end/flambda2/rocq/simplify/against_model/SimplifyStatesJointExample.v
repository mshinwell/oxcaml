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


(* THE JOINT EXAMPLE OF THE STATES OVER CODES, at a toy machine whose
   calls write its state. A CLOSED EXAMPLE, NOT A RESULT ABOUT THE
   COMPILER: its calls, readings and codes are its own.

   THE TOY. A state is a table, a list of entries (a constant, the
   tagged immediate [n]; or a variable [x]). Its codes are its own: an
   identifier [jid] (an index in the table), a type [tty] (the type of
   the booleans, or the alias of an identifier), an accumulator
   [jdacc] that carries the type of one variable, an environment and a
   bound variable of one value each; and the unit, the literals, pairs,
   lists and options of SimplifyCodesSpec.v. Its list of calls
   ([jcalls]): the interning of a constant and of a variable (it
   answers the index of the entry where the table has it, and else ADDS
   it at the end and answers its index: it writes the state), the alias
   of an identifier, the empty accumulator, the accumulator with a
   type given, the type that an accumulator carries, the size of the
   table, and the elements of a set of numbers and of pairs.
   ITS STATES are the set reached by the list from the empty table, of
   SimplifyCodesSpec.v ([jstates]); what is held is defined by the
   codes: an identifier is held at a reached state where it is reached
   there. ITS READINGS read the table of the state: the reading of an
   identifier is the constant or the variable of its entry; that of the
   alias of an identifier is the model's alias of the reading of the
   identifier; the accumulator answers the type that it carries.

   WHAT IT SHOWS, ON THIS ONE MACHINE, ITS STATES AND ITS READINGS:
   (a) the interning of the constant 7 from the empty table, a state
       with [ok] that holds its input, answers the identifier 0, new
       before and read as the constant 7 after; the call is an
       interning in the form of the states, [ginterns] ([joint_maker]);
   (b) values answered after the maker by calls of the list carry the
       NEW identifier and are held: its alias, whose reading is the
       model's alias of the constant 7, and the accumulator that
       carries that alias and gives it as the type of the variable
       ([joint_reading_of_the_new]); before the maker the alias
       has no reading. Of the nine readings of a text: the alias that one
       gives of the new identifier carries it, another reads it in the
       table as the constant 7 (nothing before), the accumulator's
       carries its alias ([joint_texts_of_the_new]);
   (c) the premises of the states over a machine hold there, together:
       the group with its fifteen fields ([joint_state_laws]); its first
       five as their own group and two of them apart
       ([joint_readings_follow]); THE NINE READINGS OF A TEXT that give
       a value held, [gtext_held_laws] ([joint_text_held]); a reading
       that gives a value held and a reading that follows the states
       ([joint_reading_held], [joint_reading_follows]); the laws of
       what is held, by computation ([joint_held_laws]); the laws of
       [cstays] of the set ([joint_stays_laws]); every call of the list
       keeps the states ([joint_calls_keep]); a rest given, in the form
       [gdown_rest_ok] ([joint_rest]); a call that answers at the same
       state, [glater_same] ([joint_same]). That the type an
       accumulator carries is held, and the alias and the accumulator
       that two of the nine give, are proved from calls of the list
       that answer them;
   (d) this head;
   (i) the laws of what is held are on the same machine (in (c));
   (ii) what the maker makes is NOT held at the state before it ran:
       the identifier, its alias, the accumulator that carries it
       ([joint_new_not_held_before]); a closed proof by an invariant
       of the set reached ([joint_invariant]).
   A NEST IN THE FORM OF A CALL AFTER ANOTHER: from every state after
   the start, the interning of 7; from every state after its end, the
   size of the table is at least one ([joint_nest]). The same second
   call asked from every state after the start is FALSE, alone
   ([joint_unscoped_false]) and inside the first
   ([joint_unscoped_nest_false]): the empty table has size 0, so the
   nest needs its scoping. The form whose exception branch is False is
   used once ([joint_answers]).

   WHAT IT DOES NOT SHOW. These are the premises over a machine at a
   toy: not the premises of a unit of the compiler, nor their instances
   at Simplify's Rocq text; the toy has no text of its own, and its
   nine readings of a text are its own choice: four are the value
   itself or a type of the value (of an environment, a bound variable,
   a type, a pair), three are answers of calls of the list (the type an
   accumulator carries, an alias, an accumulator made), two read the
   table of the state into literals (a constant, the size). No law
   needs a text reading to be constant. The readings of an environment
   and of an accumulator are constant (the model's empty environment);
   no call of the list answers an environment, so none is held at a
   state reached. No call of the list raises: the branch of an
   exception is not exercised. Each code of the toy names one type.

   This file follows no file of the compiler. *)

From Stdlib Require Import List Arith ZArith PArith Lia.
From OxCamlFlambda2 Require FlambdaTermLanguage.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaTypingEnv.
From Simplify Require Import Port_monad.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyCodesSpec SimplifyMachineReadingsSpec SimplifyNameReadingsSpec
  SimplifyStateLawsMachineSpec SimplifyStateLawsMachineProofs
  SimplifyExprStateLawsSpec.
Import ListNotations.

#[local] Set Elimination Schemes.

(* ======================================================================== *)
(* 1. The machine and its codes                                             *)
(* ======================================================================== *)

Inductive centry : Type :=
| ECst (n : nat)
| EVar (x : nat).

Definition centry_eq_dec (a b : centry) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition jstate : Type := list centry.

Definition jmachine : machine :=
  {| m_state := jstate;
     m_comp := fun A => nat -> jstate -> gresult jstate A;
     m_run := fun A m n s => m n s |}.

Inductive jid : Type := Jid (i : nat).

Definition idx (v : jid) : nat := match v with Jid i => i end.

Inductive tty : Type :=
| TBool
| TAlias (v : jid).

Inductive jdacc : Type := JDacc (t : option tty).
Inductive jenv : Type := JEnv.
Inductive jbvar : Type := JBvar.

(* The names of the opaque types of the toy, and the type of each. *)
Inductive jo : Type := o_tid | o_tty | o_env | o_dacc | o_bvar.

Definition jEl (o : jo) : Type :=
  match o with
  | o_tid => jid
  | o_tty => tty
  | o_env => jenv
  | o_dacc => jdacc
  | o_bvar => jbvar
  end.

Definition jEl1 (e : Empty_set) : Type -> Type := match e with end.

Abbreviation jcode := (code jo Empty_set).
Abbreviation jocode := (ocode jo Empty_set).
Abbreviation jElq := (El_oc jo jEl Empty_set jEl1).

Definition c_tid : jcode := c_opaque o_tid.
Definition c_tty : jcode := c_opaque o_tty.
Definition c_env : jcode := c_opaque o_env.
Definition c_dacc : jcode := c_opaque o_dacc.
Definition c_bvar : jcode := c_opaque o_bvar.

(* The code of a type of the toy, from its text. *)
Ltac toy_leaf A :=
  lazymatch A with
  | jid => constr:(c_tid)
  | tty => constr:(c_tty)
  | jenv => constr:(c_env)
  | jdacc => constr:(c_dacc)
  | jbvar => constr:(c_bvar)
  end.

#[local] Hint Extern 0 (Coded jo jEl Empty_set jEl1 ?A) =>
  let c := code_struct jo Empty_set toy_leaf A in
  exact (@Build_Coded jo jEl Empty_set jEl1 A c (fun x : A => x))
  : typeclass_instances.

(* ======================================================================== *)
(* 2. The calls                                                             *)
(* ======================================================================== *)

Fixpoint find_index (e : centry) (l : list centry) : option nat :=
  match l with
  | [] => None
  | x :: l' =>
    if centry_eq_dec e x then Some 0 else option_map S (find_index e l')
  end.

(* THE MAKER: the index of the entry where the table has it; else the
   entry is added at the end. *)
Definition j_intern_entry (e : centry) : m_comp jmachine jid :=
  fun _ s =>
    match find_index e s with
    | Some i => GReturned (Jid i) s
    | None => GReturned (Jid (length s)) (s ++ [e])
    end.

Definition j_intern (n : nat) : m_comp jmachine jid := j_intern_entry (ECst n).
Definition j_intern_var (x : nat) : m_comp jmachine jid :=
  j_intern_entry (EVar x).

Definition j_alias (k : unit) (v : jid) : m_comp jmachine tty :=
  fun _ s => GReturned (TAlias v) s.

Definition j_empty_dacc (u : unit) : m_comp jmachine jdacc :=
  fun _ s => GReturned (JDacc None) s.

Definition j_set_type (p : jdacc * tty) : m_comp jmachine jdacc :=
  fun _ s => GReturned (JDacc (Some (snd p))) s.

Definition dacc_type (d : jdacc) : option tty := match d with JDacc t => t end.

Definition j_get_type (d : jdacc) : m_comp jmachine (option tty) :=
  fun _ s => GReturned (dacc_type d) s.

Definition j_size (u : unit) : m_comp jmachine nat :=
  fun _ s => GReturned (length s) s.

Definition j_elements (l : list Z) : m_comp jmachine (list Z) :=
  fun _ s => GReturned l s.

Definition j_pair_elements (l : list (Z * Z))
    : m_comp jmachine (list (Z * Z)) :=
  fun _ s => GReturned l s.

Abbreviation jcall := (ccall jo jEl Empty_set jEl1 jmachine).
Abbreviation jmk := (@mk_ccall jo jEl Empty_set jEl1 jmachine).

(* THE LIST. *)
Definition jcalls (c : jcall) : Prop :=
  c = jmk c_nat c_tid j_intern
  \/ c = jmk c_nat c_tid j_intern_var
  \/ c = jmk (c_pair c_unit c_tid) c_tty (fun p => j_alias (fst p) (snd p))
  \/ c = jmk c_unit c_dacc j_empty_dacc
  \/ c = jmk (c_pair c_dacc c_tty) c_dacc j_set_type
  \/ c = jmk c_dacc (c_option c_tty) j_get_type
  \/ c = jmk c_unit c_nat j_size
  \/ c = jmk (c_list c_Z) (c_list c_Z) j_elements
  \/ c = jmk (c_list (c_pair c_Z c_Z)) (c_list (c_pair c_Z c_Z))
           j_pair_elements.

(* THE STATES: the set reached by the list from the empty table. *)
Definition jstart (s : jstate) : Prop := s = [].
Definition jseed (o : jocode) (s : jstate)
    (v : jElq o) : Prop := False.

Definition jstates : cstates jo jEl Empty_set jEl1 jmachine :=
  creached_states jcalls jstart jseed.

(* ======================================================================== *)
(* 3. The readings and the views                                            *)
(* ======================================================================== *)

Definition mkvar (x : nat) : FlambdaIdentifiers.variable := Pos.of_succ_nat x.

Definition read_entry (e : centry) : FlambdaIdentifiers.simple :=
  match e with
  | ECst n => FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate (Z.of_nat n))
  | EVar x => FlambdaIdentifiers.Var (mkvar x)
  end.

Definition entry_alias (e : centry)
    : OxCamlFlambda2Types.FlambdaTypeGrammar.flambda_type :=
  OxCamlFlambda2Types.FlambdaTypeGrammar.alias_type_of
    (FlambdaIdentifiers.kind_of_const (FlambdaIdentifiers.Tagged_immediate 0))
    (read_entry e).

Definition tenv0 : OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.t :=
  OxCamlFlambda2Types.FlambdaTypingEnv.Typing_env.create.

Definition jreadings (s : jstate) : greadings jdacc jenv tty jid jbvar :=
  {| r_simple := fun v => option_map read_entry (nth_error s (idx v));
     r_type := fun t =>
       match t with
       | TBool => Some OxCamlFlambda2Types.FlambdaTypeGrammar.any_naked_bool
       | TAlias v => option_map entry_alias (nth_error s (idx v))
       end;
     r_env := fun _ tenv => tenv = tenv0;
     r_type_of_variable := fun d _ => dacc_type d;
     r_accumulator := fun _ tenv => tenv = tenv0 |}.

Definition jnum (s : jstate) : gnum_readings Z (list Z) (list (Z * Z)) :=
  {| n_value := fun z => z;
     n_fits := fun _ => True;
     n_contents := fun l => l;
     n_pair_contents := fun l => l |}.

Definition jtc : gtable_view jmachine jid nat :=
  Build_gtable_view jmachine jid nat
    (fun (s : jstate) (v : jid) =>
       match nth_error s (idx v) with
       | Some (ECst n) => Some n
       | _ => None
       end).

Definition jtn : gtable_view jmachine jid nat :=
  Build_gtable_view jmachine jid nat
    (fun (s : jstate) (v : jid) =>
       match nth_error s (idx v) with
       | Some (EVar x) => Some x
       | _ => None
       end).

Definition jcr (n : nat) (c : FlambdaIdentifiers.const) : Prop :=
  c = FlambdaIdentifiers.Tagged_immediate (Z.of_nat n).

Definition jnr (x : nat) (v : FlambdaIdentifiers.variable) : Prop := v = mkvar x.

(* ======================================================================== *)
(* 4. The invariant of the set reached                                      *)
(* ======================================================================== *)

Definition tty_ok (s : jstate) (t : tty) : Prop :=
  match t with
  | TBool => True
  | TAlias v => idx v < length s
  end.

Definition inv_I (q : jocode) (s : jstate)
    : jElq q -> Prop :=
  match q return jElq q -> Prop with
  | oc0 _ _ o =>
    match o return jEl o -> Prop with
    | o_tid => fun v => idx v < length s
    | o_tty => fun t => tty_ok s t
    | o_dacc => fun d =>
        match dacc_type d with Some t => tty_ok s t | None => True end
    | o_env => fun _ => True
    | o_bvar => fun _ => True
    end
  | oc1 _ _ e _ => match e with end
  end.

Definition inv_J (s : jstate) : Prop := NoDup s.

Definition inv_K (s s' : jstate) : Prop := exists r, s' = s ++ r.

Lemma find_index_some (e : centry) (l : list centry) (i : nat) :
  find_index e l = Some i -> nth_error l i = Some e.
Proof.
  revert i. induction l as [ | x l IH]; intros i H; cbn in H;
    [discriminate | ].
  destruct (centry_eq_dec e x) as [-> | _].
  - injection H as <-. reflexivity.
  - destruct (find_index e l) as [j | ] eqn:E; cbn in H; [ | discriminate].
    injection H as <-. exact (IH j eq_refl).
Qed.

Lemma find_index_none (e : centry) (l : list centry) :
  find_index e l = None -> ~ In e l.
Proof.
  induction l as [ | x l IH]; intros H Hin; [exact Hin | ]. cbn in H.
  destruct (centry_eq_dec e x) as [-> | Hne]; [discriminate | ].
  destruct (find_index e l) eqn:E; cbn in H; [discriminate | ].
  destruct Hin as [-> | Hin]; [exact (Hne eq_refl) | exact (IH eq_refl Hin)].
Qed.

Lemma nodup_snoc (l : list centry) (e : centry) :
  NoDup l -> ~ In e l -> NoDup (l ++ [e]).
Proof.
  induction l as [ | x l IH]; intros Hl He; cbn.
  - constructor; [intros [] | constructor].
  - inversion Hl as [ | x' l' Hx Hl' ]; subst. constructor.
    + intro H. apply in_app_or in H. destruct H as [H | [H | []]].
      * exact (Hx H).
      * subst. exact (He (or_introl eq_refl)).
    + apply IH; [exact Hl' | intro H; exact (He (or_intror H))].
Qed.

Lemma nth_app_keep {A : Type} (l r : list A) (n : nat) (a : A) :
  nth_error l n = Some a -> nth_error (l ++ r) n = Some a.
Proof.
  intro H. rewrite nth_error_app1; [exact H | ].
  apply nth_error_Some. rewrite H. discriminate.
Qed.

(* THE INVARIANT: every identifier reached is an index of the table,
   the table has no entry twice, and a later state's table extends the
   earlier one. *)
Lemma joint_invariant :
  (forall (q : jocode) (s : jstate) (v : jElq q),
     creached jcalls jstart jseed q s v -> inv_I q s v)
  /\ (forall s : jstate, cstate jcalls jstart jseed s -> inv_J s)
  /\ (forall s s' : jstate,
        cafter jcalls jstart jseed s s' -> inv_K s s').
Proof.
  apply (creached_invariant _ _ _ _ _ jcalls jstart jseed inv_I inv_J inv_K).
  - intro s. exists []. rewrite app_nil_r. reflexivity.
  - intros s1 s2 s3 [r1 ->] [r2 ->]. exists (r1 ++ r2).
    rewrite app_assoc. reflexivity.
  - intros [o | e a] s s' v Hv [r ->]; [ | destruct e].
    destruct o; cbn in *; try exact I.
    + rewrite length_app. lia.
    + destruct v as [ | w]; cbn in *; [exact I | rewrite length_app; lia].
    + destruct (dacc_type v) as [[ | w] | ]; cbn in *; try exact I.
      rewrite length_app. lia.
  - intros s ->. constructor.
  - intros q s v [].
  - intros c x n s Hc HJ Hx.
    destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
      cbn in *.
    + unfold j_intern, j_intern_entry.
      destruct (find_index (ECst x) s) as [i | ] eqn:E; cbn.
      * split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                  | ]].
        apply nth_error_Some. rewrite (find_index_some _ _ _ E). discriminate.
      * split; [exact (nodup_snoc s _ HJ (find_index_none _ _ E)) | ].
        split; [exists [ECst x]; reflexivity | ].
        rewrite length_app. cbn. lia.
    + unfold j_intern_var, j_intern_entry.
      destruct (find_index (EVar x) s) as [i | ] eqn:E; cbn.
      * split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                  | ]].
        apply nth_error_Some. rewrite (find_index_some _ _ _ E). discriminate.
      * split; [exact (nodup_snoc s _ HJ (find_index_none _ _ E)) | ].
        split; [exists [EVar x]; reflexivity | ].
        rewrite length_app. cbn. lia.
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact (proj2 Hx)]].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact I]].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact (proj2 Hx)]].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | ]].
      destruct x as [[t | ]]; cbn in *; [exact Hx | exact I].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact I]].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact Hx]].
    + split; [exact HJ | split; [exists []; rewrite app_nil_r; reflexivity
                                | exact Hx]].
Qed.

(* ======================================================================== *)
(* 5. What the invariant gives, in the forms of the class                   *)
(* ======================================================================== *)

Ltac in_jcalls := repeat (first [left; reflexivity | right]); reflexivity.

Lemma j_ok_start : gok jstates [].
Proof. exact (@cstate_start _ _ _ _ _ jcalls jstart jseed [] eq_refl). Qed.

Lemma j_ok_nodup (s : jstate) : gok jstates s -> NoDup s.
Proof. intro H. exact (proj1 (proj2 joint_invariant) s H). Qed.

Lemma j_stays_app (s s' : jstate) :
  gstays jstates s s' -> exists r, s' = s ++ r.
Proof. intro H. exact (proj2 (proj2 joint_invariant) s s' H). Qed.

Lemma j_same_or_ok (s s' : jstate) :
  gstays jstates s s' -> s' = s \/ gok jstates s.
Proof.
  intro H. exact (cafter_same_or_reached _ _ _ _ _ jcalls jstart jseed s s' H).
Qed.

Lemma j_held_tid (s : jstate) (v : jid) :
  gok jstates s -> gheld jstates s v -> idx v < length s.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_tid) s v (H Hs)).
Qed.

Lemma j_held_tty (s : jstate) (t : tty) :
  gok jstates s -> gheld jstates s t -> tty_ok s t.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_tty) s t (H Hs)).
Qed.

Lemma j_held_dacc (s : jstate) (d : jdacc) :
  gok jstates s -> gheld jstates s d ->
  match dacc_type d with Some t => tty_ok s t | None => True end.
Proof.
  intros Hs H. exact (proj1 joint_invariant (oc0 _ _ o_dacc) s d (H Hs)).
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

(* A call of the list that returns from a state with [ok] that holds
   its input: the state after has [ok] and holds the answer, and comes
   after. *)
Lemma j_returns_held (c : jcall) (x : El jEl jEl1 (ccall_in c)) (n : nat)
    (s s' : jstate) (r : El jEl jEl1 (ccall_out c)) :
  jcalls c -> gok jstates s -> cheld jstates (ccall_in c) s x ->
  m_run jmachine _ (ccall_run c x) n s = GReturned r s' ->
  gok jstates s' /\ cheld jstates (ccall_out c) s' r
  /\ gstays jstates s s'.
Proof.
  intros Hc Hok Hx E.
  pose proof
    (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed c x Hc n s
       Hok Hx) as H.
  unfold gwp in H. rewrite E in H. destruct H as (H1 & H2 & _ & H4).
  split; [exact H1 | split; [exact H2 | exact H4]].
Qed.

(* The type that a held accumulator carries is held: the list has the
   call that answers it. *)
Lemma j_dacc_type_held (s : jstate) (d : jdacc) :
  gheld jstates s d -> gheld jstates s (dacc_type d).
Proof.
  intro Hd. destruct d as [[t | ]]; [ | exact I]. intro Hs.
  apply (@creached_returns jo jEl Empty_set jEl1 jmachine jcalls jstart
           jseed (jmk c_dacc (c_option c_tty) j_get_type) (JDacc (Some t))
           0 s s (Some t) (existT jElq (oc0 _ _ o_tty) t)).
  - in_jcalls.
  - exact Hs.
  - intros q [Hq | []]. subst q. exact (Hd Hs).
  - reflexivity.
  - left. reflexivity.
Qed.

Lemma mkvar_inj (x y : nat) : mkvar x = mkvar y -> x = y.
Proof. apply SuccNat2Pos.inj. Qed.

(* ======================================================================== *)
(* 6. The laws of the states at the toy                                     *)
(* ======================================================================== *)

(* THE WHOLE GROUP OF LAWS OVER A MACHINE, its fifteen fields. *)
Definition joint_state_laws_statement : Prop :=
  gstate_laws jo jEl Empty_set jEl1 jmachine c_dacc c_env c_tty c_tid c_bvar
    c_Z (c_list c_Z) (c_list (c_pair c_Z c_Z)) c_unit jstates jreadings jnum
    jtc jcr jtn jnr j_alias j_elements j_pair_elements.

Theorem joint_state_laws : joint_state_laws_statement.
Proof.
  constructor.
  - intros s s' v Hst Hv. cbn.
    rewrite (j_idx_follows s s' (idx v) Hst
               (fun Hok => j_held_tid s v Hok Hv)).
    reflexivity.
  - intros s s' t Hst Ht. destruct t as [ | v]; [reflexivity | ]. cbn.
    rewrite (j_idx_follows s s' (idx v) Hst
               (fun Hok => j_held_tty s (TAlias v) Hok Ht)).
    reflexivity.
  - intros s s' te tenv _ _. split; intro H; exact H.
  - intros s s' dacc x _ _. reflexivity.
  - intros s dacc x ty _ Hh E.
    pose proof (j_dacc_type_held s dacc (proj1 Hh)) as H.
    change (dacc_type dacc = Some ty) in E. rewrite E in H. exact H.
  - intros s s' _. split; [intros i _; split; [reflexivity | tauto] | ].
    split; intros; reflexivity.
  - intros s s' dacc tenv _ _. split; intro H; exact H.
  - intros s v c _ _. unfold greads_at, jcr. cbn.
    destruct (nth_error s (idx v)) as [[n | x] | ]; cbn.
    + split.
      * intro H. injection H as <-. exists n. split; reflexivity.
      * intros [d [H ->]]. injection H as <-. reflexivity.
    + split; [discriminate | intros [d [H _]]; discriminate].
    + split; [discriminate | intros [d [H _]]; discriminate].
  - intros s s' Hst i d H. destruct (j_stays_app s s' Hst) as [r ->].
    cbn in *. destruct (nth_error s (idx i)) as [e | ] eqn:E;
      [ | discriminate].
    rewrite (nth_app_keep _ r _ _ E). exact H.
  - intros s s' Hst i d H. destruct (j_stays_app s s' Hst) as [r ->].
    cbn in *. destruct (nth_error s (idx i)) as [e | ] eqn:E;
      [ | discriminate].
    rewrite (nth_app_keep _ r _ _ E). exact H.
  - intros s v x _ _. unfold greads_at, jnr. cbn.
    destruct (nth_error s (idx v)) as [[n | y] | ]; cbn.
    + split; [discriminate | intros [d [H _]]; discriminate].
    + split.
      * intro H. injection H as <-. exists y. split; reflexivity.
      * intros [y' [H ->]]. injection H as <-. reflexivity.
    + split; [discriminate | intros [d [H _]]; discriminate].
  - intros s nums _ _. exists 0. reflexivity.
  - intros s ps _ _. exists 0. reflexivity.
  - intros s i1 i2 x Hok [y1 [H1 E1]] [y2 [H2 E2]]. cbn in *.
    unfold jnr in E1, E2. rewrite E1 in E2. apply mkvar_inj in E2.
    subst y2.
    destruct (nth_error s (idx i1)) as [[n | z1] | ] eqn:N1;
      try discriminate.
    destruct (nth_error s (idx i2)) as [[n | z2] | ] eqn:N2;
      try discriminate.
    injection H1 as ->. injection H2 as ->.
    destruct i1 as [k1], i2 as [k2]. f_equal. cbn in *.
    apply (proj1 (NoDup_nth_error s) (j_ok_nodup s Hok)).
    + apply nth_error_Some. rewrite N1. discriminate.
    + rewrite N1, N2. reflexivity.
  - intros k v n s _ _. unfold gwp. cbn. intros m ty_m H1 H2.
    destruct (nth_error s (idx v)) as [e | ]; cbn in *; [ | discriminate].
    injection H1 as <-. injection H2 as <-. destruct e; reflexivity.
Qed.

(* A READING GIVES A VALUE HELD: the type that an accumulator carries. *)
Definition joint_reading_held_statement : Prop :=
  creading_held jstates c_dacc (c_option c_tty) (fun _ d => dacc_type d).

Theorem joint_reading_held : joint_reading_held_statement.
Proof. intros s d _ Hd. exact (j_dacc_type_held s d Hd). Qed.

(* A READING FOLLOWS THE STATES: the reading of a type, which depends on
   the table of the state. *)
Definition joint_reading_follows_statement : Prop :=
  creading_follows jstates c_tty (fun s t => r_type (jreadings s) t).

Theorem joint_reading_follows : joint_reading_follows_statement.
Proof.
  intros s s' t Hst Ht.
  exact (@g_type_follows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           _ _ joint_state_laws s s' t Hst Ht).
Qed.

(* THE LAWS OF WHAT IS HELD, at the toy's states and types. *)
Definition joint_held_laws_statement : Prop :=
  forall s : jstate,
    gheld jstates s tt
    /\ (forall b : bool, gheld jstates s b)
    /\ (forall (v : jid) (t : tty),
          gheld jstates s (v, t) <-> gheld jstates s v /\ gheld jstates s t)
    /\ gheld jstates s (@nil jid)
    /\ (forall (v : jid) (l : list jid),
          gheld jstates s (v :: l)
          <-> gheld jstates s v /\ gheld jstates s l)
    /\ gheld jstates s (@None tty)
    /\ (forall t : tty, gheld jstates s (Some t) <-> gheld jstates s t)
    /\ (forall (a b : jcode) (x : El jEl jEl1 a) (y : El jEl jEl1 b),
          cheld jstates (c_pair a b) s (x, y)
          <-> cheld jstates a s x /\ cheld jstates b s y).

Theorem joint_held_laws : joint_held_laws_statement.
Proof.
  intro s.
  pose proof (cheld_laws _ _ _ _ jmachine jstates s)
    as (_ & _ & _ & _ & _ & H & _).
  split; [exact I | split; [intro b; exact I | ]].
  split; [intros v t; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intros v l; split; intro Hv; exact Hv | split; [exact I | ]].
  split; [intro t; split; intro Hv; exact Hv | exact H].
Qed.

(* THE LAWS OF [cstays] OF THE SET. *)
Definition joint_stays_laws_statement : Prop := cstays_laws jstates.

Theorem joint_stays_laws : joint_stays_laws_statement.
Proof. exact (creached_stays_laws _ _ _ _ jmachine jcalls jstart jseed). Qed.

(* EVERY CALL OF THE LIST KEEPS THE STATES. *)
Definition joint_calls_keep_statement : Prop :=
  forall (c : jcall) (x : El jEl jEl1 (ccall_in c)),
    jcalls c ->
    ccall_keeps jstates (ccall_in c) (ccall_out c) x (ccall_run c x).

Theorem joint_calls_keep : joint_calls_keep_statement.
Proof. exact (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed). Qed.

(* ======================================================================== *)
(* 7. The maker and the readings of what it makes                           *)
(* ======================================================================== *)

Definition s1 : jstate := [ECst 7].

(* (a) THE MAKER, from the empty table, a state with [ok] that holds
   its input: it answers the identifier 0, new before and read as the
   constant 7 after; it is an interning in the form of the states. *)
Definition joint_maker_statement : Prop :=
  gok jstates [] /\ gheld jstates [] 7
  /\ m_run jmachine _ (j_intern 7) 0 [] = GReturned (Jid 0) s1
  /\ gok jstates s1 /\ gheld jstates s1 (Jid 0) /\ gstays jstates [] s1
  /\ gnew_at jtc [] (Jid 0)
  /\ r_simple (jreadings []) (Jid 0) = None
  /\ r_simple (jreadings s1) (Jid 0)
     = Some (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 7))
  /\ greads_at jtc jcr s1 (Jid 0) (FlambdaIdentifiers.Tagged_immediate 7)
  /\ ginterns jstates jtc 7 (j_intern 7) 7.

Lemma j_intern_returns :
  gok jstates s1 /\ gheld jstates s1 (Jid 0) /\ gstays jstates [] s1.
Proof.
  exact (j_returns_held (jmk c_nat c_tid j_intern) 7 0 [] s1 (Jid 0)
           ltac:(in_jcalls) j_ok_start I eq_refl).
Qed.

Theorem joint_maker : joint_maker_statement.
Proof.
  destruct j_intern_returns as (Hok & Hh & Hst).
  split; [exact j_ok_start | split; [exact I | split; [reflexivity | ]]].
  split; [exact Hok | split; [exact Hh | split; [exact Hst | ]]].
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [exists 7; split; reflexivity | ].
  split.
  - intros n s Hs Hx. unfold gwp.
    pose proof
      (creached_call_keeps _ _ _ _ jmachine jcalls jstart jseed
         (jmk c_nat c_tid j_intern) 7 ltac:(in_jcalls) n s Hs Hx) as H.
    unfold gwp in H. cbn in H |- *.
    destruct (j_intern 7 n s) as [a s' | e s' | ];
      [exact H | | exact I].
    destruct H as (H1 & H2 & H3). split; [exact H1 | ].
    split; [exact I | split; [exact H2 | exact H3]].
  - intros n s _ _. unfold gwp. cbn. unfold j_intern, j_intern_entry.
    destruct (find_index (ECst 7) s) as [i | ] eqn:E; cbn.
    + split; [rewrite (find_index_some _ _ _ E); reflexivity | ].
      intros k d H. exact H.
    + split.
      * rewrite nth_error_app2; [ | lia]. rewrite Nat.sub_diag.
        reflexivity.
      * intros [k] d H. cbn in *.
        destruct (nth_error s k) as [e | ] eqn:N; [ | discriminate].
        rewrite (nth_app_keep _ [ECst 7] _ _ N). exact H.
Qed.

(* (b) THE READINGS OF THE NEW: after the maker, the alias of the new
   identifier, the empty accumulator and the accumulator that carries
   that alias are answered by calls of the list and held; the type of
   the variable is the alias, and the reading of the alias is the
   model's alias of the constant 7. Before the maker the alias has
   no reading. *)
Definition jalias0 : tty := TAlias (Jid 0).
Definition jdacc1 : jdacc := JDacc (Some jalias0).

Definition joint_reading_of_the_new_statement : Prop :=
  m_run jmachine _ (j_alias tt (Jid 0)) 0 s1 = GReturned jalias0 s1
  /\ m_run jmachine _ (j_empty_dacc tt) 0 s1 = GReturned (JDacc None) s1
  /\ m_run jmachine _ (j_set_type (JDacc None, jalias0)) 0 s1
     = GReturned jdacc1 s1
  /\ gheld jstates s1 jalias0 /\ gheld jstates s1 jdacc1
  /\ r_type_of_variable (jreadings s1) jdacc1 JBvar = Some jalias0
  /\ r_type (jreadings s1) jalias0 = Some (entry_alias (ECst 7))
  /\ OxCamlFlambda2Types.FlambdaTypeGrammar.get_alias_opt
       (entry_alias (ECst 7))
     = Some (FlambdaIdentifiers.Const (FlambdaIdentifiers.Tagged_immediate 7))
  /\ r_type (jreadings []) jalias0 = None.

Theorem joint_reading_of_the_new : joint_reading_of_the_new_statement.
Proof.
  destruct j_intern_returns as (Hok & Hh & _).
  destruct (j_returns_held
              (jmk (c_pair c_unit c_tid) c_tty
                 (fun p => j_alias (fst p) (snd p)))
              (tt, Jid 0) 0 s1 s1 jalias0 ltac:(in_jcalls) Hok
              (conj I Hh) eq_refl) as (_ & Ha & _).
  destruct (j_returns_held (jmk c_unit c_dacc j_empty_dacc) tt 0 s1 s1
              (JDacc None) ltac:(in_jcalls) Hok I eq_refl) as (_ & He & _).
  destruct (j_returns_held (jmk (c_pair c_dacc c_tty) c_dacc j_set_type)
              (JDacc None, jalias0) 0 s1 s1 jdacc1 ltac:(in_jcalls) Hok
              (conj He Ha) eq_refl) as (_ & Hd & _).
  split; [reflexivity | split; [reflexivity | split; [reflexivity | ]]].
  split; [exact Ha | split; [exact Hd | ]].
  split; [reflexivity | split; [reflexivity | split; reflexivity]].
Qed.

(* (ii) WHAT THE MAKER MAKES IS NOT HELD BEFORE IT RAN: neither the
   identifier, nor its alias, nor the accumulator that carries it, at
   the empty table. A closed proof, by the invariant. *)
Definition joint_new_not_held_before_statement : Prop :=
  ~ gheld jstates [] (Jid 0) /\ ~ gheld jstates [] jalias0
  /\ ~ gheld jstates [] jdacc1.

Theorem joint_new_not_held_before : joint_new_not_held_before_statement.
Proof.
  split; [ | split].
  - intro H. pose proof (j_held_tid [] (Jid 0) j_ok_start H) as L.
    cbn in L. lia.
  - intro H. pose proof (j_held_tty [] jalias0 j_ok_start H) as L.
    cbn in L. lia.
  - intro H. pose proof (j_held_dacc [] jdacc1 j_ok_start H) as L.
    cbn in L. lia.
Qed.

(* ======================================================================== *)
(* 8. A nest of a call after another                                        *)
(* ======================================================================== *)

(* THE NEST: from every state after the start, the interning of 7;
   from every state after the end of it, the size of the table is at
   least one. *)
Definition joint_nest_statement : Prop :=
  glater_ok jstates [] 7 (j_intern 7)
    (fun _ _ s1' =>
       glater_ok jstates s1' tt (j_size tt) (fun _ k _ => 1 <= k)).

Theorem joint_nest : joint_nest_statement.
Proof.
  intros n s _ _ _. unfold gwp. cbn. unfold j_intern, j_intern_entry.
  assert (L : forall s1' : jstate, 1 <= length s1' ->
            glater_ok jstates s1' tt (j_size tt) (fun _ k _ => 1 <= k)).
  { intros s1' H1 n' s2 _ Hst _. unfold gwp. cbn.
    destruct (j_stays_app s1' s2 Hst) as [r ->].
    rewrite length_app. lia. }
  destruct (find_index (ECst 7) s) as [i | ] eqn:E; cbn; apply L.
  - pose proof (find_index_some _ _ _ E) as N.
    destruct s; [discriminate | cbn; lia].
  - rewrite length_app. cbn. lia.
Qed.

(* THE SAME SECOND CALL, asked from every state after the start, is
   FALSE: the empty table has [ok] and size 0. *)
Definition joint_unscoped_false_statement : Prop :=
  ~ glater_ok jstates [] tt (j_size tt) (fun _ k _ => 1 <= k).

Theorem joint_unscoped_false : joint_unscoped_false_statement.
Proof.
  intro H.
  pose proof (H 0 [] j_ok_start (cafter_refl _ _ _ _ _ jcalls jstart jseed [])
                I) as L.
  unfold gwp in L. cbn in L. lia.
Qed.

(* THE FORM WHOSE EXCEPTION BRANCH IS FALSE: the size of the table
   raises nothing, and answers the length at the same state. *)
Definition joint_answers_statement : Prop :=
  glater_answers jstates [] tt (j_size tt)
    (fun s k s' => s' = s /\ k = length s).

Theorem joint_answers : joint_answers_statement.
Proof.
  intros n s _ _ _. unfold gwp. cbn. split; reflexivity.
Qed.

(* THE WHOLE NEST ASKED UNSCOPED IS FALSE: the second call asked from
   every state after the start, inside the first. *)
Definition joint_unscoped_nest_false_statement : Prop :=
  ~ glater_ok jstates [] 7 (j_intern 7)
      (fun _ _ _ =>
         glater_ok jstates [] tt (j_size tt) (fun _ k _ => 1 <= k)).

Theorem joint_unscoped_nest_false : joint_unscoped_nest_false_statement.
Proof.
  intro H.
  pose proof (H 0 [] j_ok_start (cafter_refl _ _ _ _ _ jcalls jstart jseed [])
                I) as L.
  unfold gwp in L. exact (joint_unscoped_false L).
Qed.

(* ======================================================================== *)
(* 9. The readings that follow, and the nine readings of a text            *)
(* ======================================================================== *)

(* The first five laws of the group as their own group, and two of them
   apart, at the toy. *)
Definition joint_readings_follow_statement : Prop :=
  greadings_follow jo jEl Empty_set jEl1 jmachine c_dacc c_env c_tty c_tid
    c_bvar jstates jreadings
  /\ gtype_env_follow jo jEl Empty_set jEl1 jmachine c_dacc c_env c_tty c_tid
       c_bvar jstates jreadings.

Theorem joint_readings_follow : joint_readings_follow_statement.
Proof.
  pose proof
    (gstate_laws_readings_follow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       _ _ _ _ joint_state_laws) as F.
  split; [exact F | ].
  exact (greadings_follow_type_env _ _ _ _ _ _ _ _ _ _ _ _ F).
Qed.

(* THE NINE READINGS OF A TEXT AT THE TOY: of an accumulator, the type
   it carries; of an environment, of a bound variable, itself; of an
   identifier, its alias, its constant in the table of the state, and
   the size of the table; of a type, itself as an option; of an
   accumulator and a type, the accumulator that carries the type; of
   an identifier and a type, the type. *)
Definition jt_da (_ : jstate) (d : jdacc) : option tty := dacc_type d.
Definition jt_de (_ : jstate) (e : jenv) : jenv := e.
Definition jt_cue (_ : jstate) (v : jid) : tty := TAlias v.
Definition jt_cu (s : jstate) (v : jid) : option nat := glookup jtc s v.
Definition jt_ocu (_ : jstate) (b : jbvar) : jbvar := b.
Definition jt_ua (_ : jstate) (t : tty) : option tty := Some t.
Definition jt_ue (_ : jstate) (p : jdacc * tty) : jdacc :=
  JDacc (Some (snd p)).
Definition jt_cs (_ : jstate) (p : jid * tty) : tty := snd p.
Definition jt_acr (s : jstate) (_ : jid) : list Z := [Z.of_nat (length s)].

Definition joint_text_held_statement : Prop :=
  gtext_held_laws jo jEl Empty_set jEl1 jmachine jstates
    c_dacc (c_option c_tty) c_env c_env c_tid c_tty c_tid (c_option c_nat)
    c_bvar c_bvar c_tty (c_option c_tty) (c_pair c_dacc c_tty) c_dacc
    (c_pair c_tid c_tty) c_tty c_tid (c_list c_Z)
    jt_da jt_de jt_cue jt_cu jt_ocu jt_ua jt_ue jt_cs jt_acr.

Theorem joint_text_held : joint_text_held_statement.
Proof.
  constructor.
  - intros s d _ Hd. exact (j_dacc_type_held s d Hd).
  - intros s e _ He. exact He.
  - intros s v Hok Hv.
    exact (proj1 (proj2
      (j_returns_held
         (jmk (c_pair c_unit c_tid) c_tty (fun p => j_alias (fst p) (snd p)))
         (tt, v) 0 s s (TAlias v) ltac:(in_jcalls) Hok (conj I Hv)
         eq_refl))).
  - intros s v _ _. unfold jt_cu. destruct (glookup jtc s v); exact I.
  - intros s b _ Hb. exact Hb.
  - intros s t _ Ht. exact Ht.
  - intros s p Hok Hp.
    exact (proj1 (proj2
      (j_returns_held (jmk (c_pair c_dacc c_tty) c_dacc j_set_type) p 0 s s
         (JDacc (Some (snd p))) ltac:(in_jcalls) Hok Hp eq_refl))).
  - intros s p _ Hp. exact (proj2 Hp).
  - intros s v _ _. split; exact I.
Qed.

(* (b) AT THE NINE: after the maker, the alias that the reading of an
   identifier gives of the new one carries it; the reading of the
   table gives it the constant 7, and nothing before; the reading of
   the accumulator made after carries its alias. *)
Definition joint_texts_of_the_new_statement : Prop :=
  jt_cue s1 (Jid 0) = TAlias (Jid 0)
  /\ gheld jstates s1 (jt_cue s1 (Jid 0))
  /\ jt_cu [] (Jid 0) = None /\ jt_cu s1 (Jid 0) = Some 7
  /\ jt_da s1 jdacc1 = Some (TAlias (Jid 0))
  /\ gheld jstates s1 (jt_da s1 jdacc1)
  /\ jt_acr [] (Jid 0) = [0%Z] /\ jt_acr s1 (Jid 0) = [1%Z].

Theorem joint_texts_of_the_new : joint_texts_of_the_new_statement.
Proof.
  destruct j_intern_returns as (Hok & Hh & _).
  destruct joint_reading_of_the_new as (_ & _ & _ & _ & Hd & _).
  split; [reflexivity | split; [ | ]].
  - pose proof joint_text_held as T. unfold joint_text_held_statement in T.
    destruct T as [_ _ Hcue _ _ _ _ _ _].
    exact (Hcue s1 (Jid 0) Hok Hh).
  - split; [reflexivity | split; [reflexivity | ]].
    split; [reflexivity | split; [ | split; reflexivity]].
    exact (j_dacc_type_held s1 jdacc1 Hd).
Qed.

(* ======================================================================== *)
(* 10. A rest given, and a call that answers at the same state              *)
(* ======================================================================== *)

(* THE REST, a premise on a function given, at the toy: from every
   state after the end of the maker that holds an identifier and a type
   handed on, the size of the table is at least one. (Asked from the
   start it holds too: a state that holds an identifier has an entry.) *)
Definition joint_rest_statement : Prop :=
  gdown_rest_ok jstates (fun _ (_ : jid) (_ : tty) => True)
    (fun (_ : jid) (_ : tty) => j_size tt) (fun _ k _ => 1 <= k) s1.

Theorem joint_rest : joint_rest_statement.
Proof.
  intros s n v t _ Hst _ _. unfold gwp. cbn.
  destruct (j_stays_app s1 s Hst) as [r ->].
  rewrite length_app. cbn. lia.
Qed.

(* THE FORM OF A CALL THAT ANSWERS AT THE SAME STATE: the size of the
   table, from every state after the end of the maker, is at least one
   and leaves the state. *)
Definition joint_same_statement : Prop :=
  glater_same jstates s1 tt (j_size tt) (fun k => 1 <= k).

Theorem joint_same : joint_same_statement.
Proof.
  intros n s _ Hst _. unfold gwp. cbn.
  destruct (j_stays_app s1 s Hst) as [r ->].
  split; [rewrite length_app; cbn; lia | reflexivity].
Qed.
