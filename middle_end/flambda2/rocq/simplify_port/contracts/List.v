(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*             Xavier Leroy, projet Cristal, INRIA Rocquencourt           *)
(*                                                                        *)
(*   Copyright 1996 Institut National de Recherche en Informatique et     *)
(*     en Automatique.                                                    *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* CR mshinwell: length_aux_text, length_text, iter_text and
   filter_map_text transcribe stdlib/list.ml (25-27,29,116-118,283-288);
   kept follows its filter_map recursion
   in pure Rocq. The remainder is port-written contracts, lemmas and comments.
   The transcription rule gives the donor's LGPL-2.1/linking-exception head,
   retained above. For this mixed file, are further separately scoped notices
   or credits for the port-written material required? *)

(* Definitions of this file follow lines of stdlib/list.ml (Git blob
   f99dc3f8e3b8374c6376efb1ca2031565b1d1a06).

   A NOTE OF ADAPTATION. ADAPTED ON 26 November 2026 from that file,
   which is the file stdlib/list.ml of this repository, and on 27
   November 2026 ([iter_text]). FIVE DEFINITIONS OF THIS FILE FOLLOW the
   thirteen lines that are not blank of its lines 25 to 29, 116 to 118
   and 283 to 288.
   - [length_aux_text] follows its lines 25 to 27 ([length_aux]);
   - [length_text] follows its line 29 ([length]);
   - [iter_text] follows its lines 116 to 118 ([iter]);
   - [filter_map_text] AND [kept] follow its lines 283 to 288
     ([filter_map]).
   The first four are those lines written in the port's monad, under
   names that are not the library's. [kept] is the pure variant: the same
   recursion as [filter_map] (the two cases of the list; the function
   applied to the first element; at [None] the rest; at [Some] the value
   before the rest), written as a function of Rocq.
   WRITTEN FOR THE PORT: the three contracts with their models, the lemmas
   with their proofs, and the comments.
   THE FILE LICENSE that the head of this file names is the file LICENSE
   at the root of this repository.
   WHERE THE FIVE DEFINITIONS ARE NOT THE LINES (the comment below says
   each in full):
   - THE INTEGERS are Rocq's [Z], which does not wrap, and not OCaml's
     [int];
   - THE RECURSION is on the list, which Rocq sees to end: no definition
     goes down on the fuel;
   - THE FUNCTION THAT IS GIVEN to [iter_text] and to [filter_map_text]
     is in the port's monad, and is run with the fuel that the text is
     run with; the one of [kept] is a function of Rocq;
   - THE ATTRIBUTE [@tail_mod_cons] of the library's [filter_map] is not
     kept, and nothing here is about the stack. *)

(* THE CONTRACTS OF THREE PARAMETERS OF decl/List.v: [List.length],
   [List.iter] and [List.filter_map]. Read contracts/README.md first. A
   file of the real build only: nothing of it is extracted. It has no
   axiom and no parameter.

   EACH CONTRACT SAYS: THE DECLARED FUNCTION RUNS AS A TEXT THAT THIS FILE
   GIVES: its runs have the results of the runs of the text. The text is
   the function of OCaml's standard library AS THIS TREE HAS IT
   (stdlib/list.ml), written in the kit's monad: the four definitions of
   the first part of this file (The text). The note above says which
   lines each follows, and that a fifth definition, [kept], follows
   lines of the same file.

   WHAT SUCH A CONTRACT IS: AN EQUALITY OF RUNS. For every type, every
   argument, every fuel and every state, the run of the declared function
   has the result that the run of the text has: the same end (returned,
   raised, out of fuel), with the same value or the same exception, and
   the same state after it. THAT IS WHAT CAN BE OBSERVED OF A RUN. IT IS
   NOT A STATEMENT OF HOW THE DECLARED FUNCTION IS IMPLEMENTED, AND NOT
   OF A TRACE OF ITS CALLS. The contract does not say how often, in which
   order or with which fuel the declared [iter] or [filter_map] calls the
   function that it is given: it does not rule out another way of
   calling it, where no result and no state shows the difference.

   WHAT THE TEXT DOES. This is said OF THE TEXT, and Rocq shows it by the
   definitions. Of the declared function the contract gives the results
   of it, and no more.
   - THE STATE. The text of [length] keeps it. The texts of [iter] and
     [filter_map] change it only by what their calls of the function
     that they are given do.
   - EXCEPTIONS. The text of [length] raises none. The texts of [iter]
     and [filter_map] raise what a call of that function raises, and
     nothing else.
   - THE CALLS of the function that the texts of [iter] and [filter_map]
     are given: one on each element, in the order of the list, none
     after a call that raises or is out of fuel, each with the fuel of
     the run.
   - THE FUEL. The three texts are recursions on the list, which Rocq
     sees to end: they go down on no fuel. The text of [length] is never
     out of fuel. The texts of [iter] and [filter_map] are out of fuel
     only if a call of their function is. THAT IS A CHOICE OF THE TEXT:
     a text that went down on the fuel would have other results, and
     would be another contract.
     (A declared function that is given a function could run it with
     another fuel: monad/real/Port_monad.v, at [M]. The contract rules
     that out only where a result of a run would show it.)
   A CONTRACT OF THIS FORM IS STRONGER THAN A CLAIM ON WHAT IS RETURNED.
   With the value it fixes the state after the call, the exception of a
   run that raises, and when a run is out of fuel. The two claims that
   against_model/ has of [length] and [filter_map] say what is returned,
   if the call returns; they follow from those two contracts (WHAT
   FOLLOWS, below). The contracts do not follow from them.

   WHAT A CONTRACT DOES NOT SAY, AND WHAT STAYS TRUSTED.
   - THE DECLARED FUNCTION STAYS A PARAMETER. decl/List.v declares it
     from the compiled interface of the standard library of the OCaml
     that built the compiler, and not from this tree's stdlib/
     (PROVENANCE.md, the last section). NOTHING SAYS THAT THE LIBRARY
     THAT A BUILD LINKS IS THIS TEXT. A contract is a definition of a
     proposition, and a theorem takes it as a premise: that it is true
     of OCaml's function is proved nowhere (contracts/README.md).
   - THE INTEGERS. The port reads OCaml's [int] as Rocq's [Z].
     monad/real/Port_monad.v says at [int]: OCaml's integers wrap at 63
     bits and Rocq's do not. So [len + 1] of the text is the addition of
     [Z], and the law of the length below is for a list of any length.
     IT IS NOT A LAW OF THE MACHINE'S INTEGERS: where OCaml's addition
     wraps, the text does not.
   - WHAT THE MONAD HAS NO WORD FOR (contracts/README.md, point 5). The
     library's [filter_map] has the attribute [@tail_mod_cons]; the text
     has not. Nothing here is about the stack, about memory or about
     time.
   - THAT THE TRANSCRIPTION IS THE LIBRARY'S TEXT. A reader compares the
     four definitions of the text with the lines; no tool does. ([kept]
     is not a part of what is trusted: it is a definition of Rocq that
     statements below name, and its reader reads it as it is.)
   - NOTHING OF ANOTHER FUNCTION OF [List], of the sets of the library
     ([Set.Make]) or of its arithmetic.

   ONE CONTRACT FOR EACH FUNCTION, and one model for each: the text
   itself. *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPort.decl Require List.
Import ListNotations.
Local Open Scope Z_scope.

(* THE NAMES. [decl.List.length] and [decl.List.filter_map] are the
   declared functions. [Datatypes.length], [In] and the notations of lists
   are Rocq's. *)

(* ------------------------------------------------------------------ *)
(* The text                                                           *)
(* ------------------------------------------------------------------ *)

(* stdlib/list.ml, lines 25 to 27: [length_aux]. The addition is the one
   of [Z] (the head of this file, THE INTEGERS). *)
Fixpoint length_aux_text {A : Type} (len : int) (l : list A) {struct l}
    : M int :=
  match l with
  | [] => ret len
  | _ :: l => length_aux_text (len + 1) l
  end.

(* stdlib/list.ml, line 29: [length]. *)
Definition length_text {A : Type} (l : list A) : M int :=
  length_aux_text 0 l.

(* stdlib/list.ml, lines 116 to 118: [iter]. The function that it is
   given is in the monad; OCaml's [f a; iter f l] is [f a ;; ...]. *)
Fixpoint iter_text {A : Type} (f : A -> M unit) (l : list A) {struct l}
    : M unit :=
  match l with
  | [] => ret tt
  | a :: l => f a ;; iter_text f l
  end.

(* stdlib/list.ml, lines 283 to 288: [filter_map]. The function that it
   is given is in the monad. It is called on the first element before the
   rest of the list is looked at, as the library's text calls it. *)
Fixpoint filter_map_text {A B : Type} (f : A -> M (option B)) (l : list A)
    {struct l} : M (list B) :=
  match l with
  | [] => ret []
  | x :: l =>
    let! tmp1 := f x in
    match tmp1 with
    | None => filter_map_text f l
    | Some v =>
      let! tmp2 := filter_map_text f l in
      ret (v :: tmp2)
    end
  end.

(* ------------------------------------------------------------------ *)
(* What the text does                                                 *)
(* ------------------------------------------------------------------ *)

(* The text of [length_aux]: with every fuel and from every state it
   returns [len] and the length of the list, and the state is as it
   was. *)
Lemma run_length_aux_text {A : Type} (l : list A) :
  forall (len : int) (n : nat) (s : ocaml_state),
    run (length_aux_text len l) n s
    = Returned (len + Z.of_nat (Datatypes.length l)) s.
Proof.
  induction l as [ | a l IH]; intros len n s; cbn [length_aux_text].
  - exact (f_equal (fun z : int => Returned z s) (eq_sym (Z.add_0_r len))).
  - rewrite IH. cbn [Datatypes.length].
    rewrite Nat2Z.inj_succ, <- Z.add_1_l, Z.add_assoc. reflexivity.
Qed.

(* The text of [length]: it returns the length of the list, and the state
   is as it was. *)
Theorem run_length_text {A : Type} (l : list A) (n : nat)
    (s : ocaml_state) :
  run (length_text l) n s = Returned (Z.of_nat (Datatypes.length l)) s.
Proof.
  unfold length_text. rewrite run_length_aux_text. reflexivity.
Qed.

(* What a function [g] of Rocq keeps of a list: for each element, in the
   order of the list, the value that [g] gives it, if it gives one. THE
   RECURSION IS THE ONE OF stdlib/list.ml, lines 283 to 288
   ([filter_map]), without the monad: the head of this file. *)
Fixpoint kept {A B : Type} (g : A -> option B) (l : list A) : list B :=
  match l with
  | [] => []
  | a :: l =>
    match g a with
    | None => kept g l
    | Some b => b :: kept g l
    end
  end.

(* A function that gives nothing keeps nothing. *)
Lemma kept_of_none {A B : Type} (l : list A) :
  kept (fun _ : A => @None B) l = [].
Proof. induction l as [ | a l IH]; [reflexivity | exact IH]. Qed.

(* The text of [filter_map], WITH A FUNCTION THAT, ON EACH ELEMENT OF THE
   LIST, RETURNS WHAT [g] GIVES AND KEEPS THE STATE, with every fuel and
   from every state: it returns what [g] keeps of the list, and the state
   is as it was. Nothing is said here of the text with another
   function. *)
Theorem run_filter_map_text {A B : Type} (f : A -> M (option B))
    (g : A -> option B) (l : list A) :
  (forall a : A,
     In a l ->
     forall (n : nat) (s : ocaml_state), run (f a) n s = Returned (g a) s) ->
  forall (n : nat) (s : ocaml_state),
    run (filter_map_text f l) n s = Returned (kept g l) s.
Proof.
  induction l as [ | a l IH]; intros Hf n s; cbn [filter_map_text kept].
  - apply run_ret.
  - rewrite run_bind, (Hf a (or_introl eq_refl) n s). cbv beta iota.
    pose proof (IH (fun a' Ha' => Hf a' (or_intror Ha')) n s) as IH'.
    destruct (g a) as [b | ].
    + rewrite run_bind, IH'. reflexivity.
    + exact IH'.
Qed.

(* The text of [iter], WITH AN INVARIANT over what is done of the list:
   if [I] holds of the empty part in the state before, and each call,
   on an element [a] that follows the part [pre], takes a state of which
   [I pre] holds to one of which [I (pre ++ [a])] holds if it returns,
   and to one of which [E] holds if it raises, then the text ends in a
   state of which [I l] holds if it returns, and of which [E] holds if
   it raises. At every fuel. *)
Theorem wp_iter_text {A : Type} (f : A -> M unit) (l : list A)
    (I : list A -> ocaml_state -> Prop) (E : exn -> ocaml_state -> Prop)
    (n : nat) :
  (forall (pre : list A) (a : A) (post : list A) (s : ocaml_state),
     l = pre ++ a :: post -> I pre s ->
     wp (f a) (fun _ s' => I (pre ++ [a]) s') E n s) ->
  forall s : ocaml_state, I [] s -> wp (iter_text f l) (fun _ => I l) E n s.
Proof.
  intros Hf. cut (forall (post pre : list A) (s : ocaml_state),
    l = pre ++ post -> I pre s ->
    wp (iter_text f post) (fun _ => I l) E n s).
  { intros Hcut s HI. exact (Hcut l [] s eq_refl HI). }
  induction post as [ | a post IH]; intros pre s Hl HI; cbn [iter_text].
  - rewrite app_nil_r in Hl. subst l. exact HI.
  - unfold seq. apply wp_bind.
    eapply wp_weaken; [exact (Hf pre a post s Hl HI) | | intros e s' H;
      exact H].
    intros u s' HI'. apply (IH (pre ++ [a]) s'); [ | exact HI'].
    rewrite <- app_assoc. exact Hl.
Qed.

(* ------------------------------------------------------------------ *)
(* The three contracts                                                *)
(* ------------------------------------------------------------------ *)

(* Of any function of the type of [List.length]: for every type, every
   list, every fuel and every state, its run has the result of the run of
   the text of [length]. *)
Definition runs_as_length_text
    (length : forall A : Type, list A -> M int) : Prop :=
  forall (A : Type) (l : list A) (n : nat) (s : ocaml_state),
    run (length A l) n s = run (length_text l) n s.

(* THE CONTRACT of [List.length]. *)
Definition length_is_its_text : Prop :=
  runs_as_length_text (@decl.List.length).

(* A model: the text. *)
Example length_is_its_text_has_a_model : runs_as_length_text (@length_text).
Proof. intros A l n s. reflexivity. Qed.

(* Of any function of the type of [List.iter]: for every type, every
   function, every list, every fuel and every state, its run has the
   result of the run of the text of [iter]. *)
Definition runs_as_iter_text
    (iter : forall A : Type, (A -> M unit) -> list A -> M unit) : Prop :=
  forall (A : Type) (f : A -> M unit) (l : list A) (n : nat)
    (s : ocaml_state),
    run (iter A f l) n s = run (iter_text f l) n s.

(* THE CONTRACT of [List.iter]. *)
Definition iter_is_its_text : Prop := runs_as_iter_text (@decl.List.iter).

(* A model: the text. *)
Example iter_is_its_text_has_a_model : runs_as_iter_text (@iter_text).
Proof. intros A f l n s. reflexivity. Qed.

(* Of any function of the type of [List.filter_map]: for every two
   types, every function, every list, every fuel and every state, its run
   has the result of the run of the text of [filter_map]. *)
Definition runs_as_filter_map_text
    (filter_map :
       forall A B : Type, (A -> M (option B)) -> list A -> M (list B))
    : Prop :=
  forall (A B : Type) (f : A -> M (option B)) (l : list A) (n : nat)
    (s : ocaml_state),
    run (filter_map A B f l) n s = run (filter_map_text f l) n s.

(* THE CONTRACT of [List.filter_map]. *)
Definition filter_map_is_its_text : Prop :=
  runs_as_filter_map_text (@decl.List.filter_map).

(* A model: the text. *)
Example filter_map_is_its_text_has_a_model :
  runs_as_filter_map_text (@filter_map_text).
Proof. intros A B f l n s. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* What follows                                                       *)
(* ------------------------------------------------------------------ *)

(* With the contract, [List.length] returns the length of the list, and
   the state is as it was: with every fuel and from every state. (The
   length is [Z.of_nat] of Rocq's: the head of this file, THE
   INTEGERS.) *)
Theorem length_returns_the_length :
  length_is_its_text ->
  forall (A : Type) (l : list A) (n : nat) (s : ocaml_state),
    run (decl.List.length l) n s
    = Returned (Z.of_nat (Datatypes.length l)) s.
Proof.
  intros Hlength A l n s. rewrite (Hlength A l n s). apply run_length_text.
Qed.

(* With the contract, [List.filter_map] with a function that, on each
   element of the list, returns what [g] gives and keeps the state,
   returns what [g] keeps of the list, and the state is as it was. *)
Theorem filter_map_returns_what_is_kept :
  filter_map_is_its_text ->
  forall (A B : Type) (f : A -> M (option B)) (g : A -> option B)
    (l : list A),
    (forall a : A,
       In a l ->
       forall (n : nat) (s : ocaml_state),
         run (f a) n s = Returned (g a) s) ->
    forall (n : nat) (s : ocaml_state),
      run (decl.List.filter_map f l) n s = Returned (kept g l) s.
Proof.
  intros Hfilter A B f g l Hf n s. rewrite (Hfilter A B f l n s).
  exact (run_filter_map_text f g l Hf n s).
Qed.

(* The case in which the function is [ret None] on each element: the
   empty list. *)
Theorem filter_map_of_ret_none :
  filter_map_is_its_text ->
  forall (A B : Type) (f : A -> M (option B)) (l : list A),
    (forall a : A, In a l -> f a = ret None) ->
    forall (n : nat) (s : ocaml_state),
      run (decl.List.filter_map f l) n s = Returned [] s.
Proof.
  intros Hfilter A B f l Hf n s.
  rewrite (filter_map_returns_what_is_kept Hfilter A B f (fun _ => None) l).
  - rewrite kept_of_none. reflexivity.
  - intros a Ha n' s'. rewrite (Hf a Ha). apply run_ret.
Qed.

(* With the contract, [List.iter] ends as its text does, with an
   invariant over what is done of the list ([wp_iter_text]). *)
Theorem wp_iter :
  iter_is_its_text ->
  forall (A : Type) (f : A -> M unit) (l : list A)
    (I : list A -> ocaml_state -> Prop) (E : exn -> ocaml_state -> Prop)
    (n : nat),
    (forall (pre : list A) (a : A) (post : list A) (s : ocaml_state),
       l = pre ++ a :: post -> I pre s ->
       wp (f a) (fun _ s' => I (pre ++ [a]) s') E n s) ->
    forall s : ocaml_state,
      I [] s -> wp (decl.List.iter f l) (fun _ => I l) E n s.
Proof.
  intros Hiter A f l I E n Hf s HI. unfold wp. rewrite (Hiter A f l n s).
  exact (wp_iter_text f l I E n Hf s HI).
Qed.
