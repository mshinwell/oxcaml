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

(* THE CONTRACTS OF THE KIT'S OWN PARAMETERS (monad/real/Port_monad.v). Read
   contracts/README.md first. A file of the real build only: nothing of it
   is extracted. It has no axiom and no parameter. It follows no file of the
   compiler.

   Today: the printing of a fatal error, and two laws of OCaml's
   references.

   THE LAWS OF REFERENCES ARE CLAIMS ABOUT OCaml'S [ref], [!] AND [:=],
   for which the kit has four parameters and no law (Kit_laws.v). NO
   MODEL IS GIVEN: the state is a parameter too. That the two can hold
   together: let the state be a heap of typed cells, a reference an
   address at its type, [mk_ref x] a new address that holds [x], [set r
   x] a write at the address of [r], [get r] a read that changes
   nothing; then a read after [mk_ref x] or after [set r x] returns [x].
   ROCQ DOES NOT CHECK THIS ARGUMENT. *)

From SimplifyPort Require Import Port_monad Kit_laws.
Local Open Scope string_scope.

(* ------------------------------------------------------------------ *)
(* The printing of a fatal error                                      *)
(* ------------------------------------------------------------------ *)

(* [Misc.fatal_error] and [Misc.fatal_errorf] print before they raise, and
   the printing runs the printers that the message is given for [%a]. A
   printer may raise an exception of its own: the fatal error then ends in
   THAT exception, and a handler for it would take it. So "this fatal error
   ends in a fatal error" is a statement about one message and its
   arguments. It is not stated of every message: the kit does not know which
   of the arguments are printers, and of some printers it would be false. *)

(* Of any function of the type of [print_fatal_message]: with this format
   and these arguments it returns, or ends in a fatal error. Nothing is
   said of the state after it, nor of a run that is out of fuel. *)
Definition prints_or_fatal_of (print : string -> fmt_args -> M unit)
    (format : string) (args : fmt_args) : Prop :=
  returns_or_fatal (print format args).

(* THE CONTRACT of one fatal error: of its format and its arguments. *)
Definition prints_or_fatal (format : string) (args : fmt_args) : Prop :=
  prints_or_fatal_of print_fatal_message format args.

(* THE CONTRACT of every [Misc.fatal_error msg]: the message is a string,
   and no printer of the port is run. *)
Definition fatal_error_prints : Prop :=
  forall message : string, prints_or_fatal "%s" (Fmt_cons message Fmt_nil).

(* A model: a printing that returns. *)
Example prints_or_fatal_has_a_model (format : string) (args : fmt_args) :
  prints_or_fatal_of (fun _ _ => ret tt) format args.
Proof. apply returns_or_fatal_ret. Qed.

(* WITH THE CONTRACT, THE FATAL ERROR ENDS IN A FATAL ERROR, or the run is
   out of fuel: whatever [Q] says of a value, since none is returned.
   Without the contract it never returns (Kit_laws.v), and no more.
   [fatal_errorfN] is [fatal_errorf_args] of its arguments: unfold it. *)
Theorem fatal_errorf_args_fatal_only {A : Type} (format : string)
    (args : fmt_args) (Q : A -> ocaml_state -> Prop) (n : nat)
    (s : ocaml_state) :
  prints_or_fatal format args ->
  wp (fatal_errorf_args format args) Q fatal_only n s.
Proof.
  intro Hprint. unfold fatal_errorf_args. apply wp_bind.
  apply wp_returns_or_fatal;
    [exact Hprint | intros u s' | intros s']; reflexivity.
Qed.

Theorem fatal_error_fatal_only {A : Type} (message : string)
    (Q : A -> ocaml_state -> Prop) (n : nat) (s : ocaml_state) :
  fatal_error_prints -> wp (fatal_error message) Q fatal_only n s.
Proof.
  intro Hprint. unfold fatal_error. apply wp_bind.
  apply wp_returns_or_fatal;
    [apply Hprint | intros u s' | intros s']; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* References                                                         *)
(* ------------------------------------------------------------------ *)

(* WHAT A READ SEES: in the state [s], a read of [r] returns [v] and
   keeps the state, at every fuel, 0 included. *)
Definition holds {A : Type} (r : ref A) (s : ocaml_state) (v : A) : Prop :=
  forall n : nat, run (get r) n s = Returned v s.

(* A RUN OF [m] KEEPS WHAT [r] HOLDS: from every state in which [r]
   holds a value, at every fuel, a run of [m] that returns or raises ends
   in a state in which [r] holds that value. Nothing is said of a run
   that is out of fuel. A PROPERTY OF WHAT IS HELD, NOT OF THE WRITES: a
   write of the value held, or a write undone before the end, is not
   excluded. *)
Definition keeps {A B : Type} (r : ref A) (m : M B) : Prop :=
  forall (v : A) (n : nat) (s : ocaml_state),
    holds r s v ->
    ends (run m n s) (fun _ s' => holds r s' v) (fun _ s' => holds r s' v).

(* [m] keeps what every reference holds. *)
Definition keeps_references {B : Type} (m : M B) : Prop :=
  forall (A : Type) (r : ref A), keeps r m.

(* THE CONTRACT of [mk_ref]: a reference that [mk_ref x] returns holds
   [x] in the state after it. Nothing is said of the other references,
   nor that it returns. Tested: a test outside this tree ran OCaml's
   [ref x] at seven types (int, bool, float, string, a record, a list, a
   function): two reads after it return [x] (the same value in memory),
   26 of 26. *)
Definition mk_ref_holds : Prop :=
  forall (A : Type) (x : A) (n : nat) (s : ocaml_state) (r : ref A)
    (s' : ocaml_state),
    run (mk_ref x) n s = Returned r s' -> holds r s' x.

(* THE CONTRACT of [set]: after [set r x], [r] holds [x]. Nothing is said
   of the other references, nor that it returns. Tested: the same test,
   [r := x] on a reference that held [y], each [y] and each [x] of the
   seven types: a read after it returns [x], 106 of 106; the control
   (that read is not [y], where [x] is not [y]) 78 of 78. *)
Definition set_holds : Prop :=
  forall (A : Type) (r : ref A) (x : A) (n : nat) (s : ocaml_state)
    (u : unit) (s' : ocaml_state),
    run (set r x) n s = Returned u s' -> holds r s' x.

(* What does not write a reference. *)
Lemma keeps_ret {A B : Type} (r : ref A) (b : B) : keeps r (ret b).
Proof. intros v n s H. exact H. Qed.

Lemma keeps_bind {A B C : Type} (r : ref A) (m : M B) (k : B -> M C) :
  keeps r m -> (forall b : B, keeps r (k b)) -> keeps r (bind m k).
Proof.
  intros Hm Hk v n s H. rewrite run_bind.
  specialize (Hm v n s H). destruct (run m n s) as [b s' | e s' | ];
    cbn in Hm |- *; [exact (Hk b v n s' Hm) | exact Hm | exact I].
Qed.

Lemma keeps_references_ret {B : Type} (b : B) : keeps_references (ret b).
Proof. intros A r. apply keeps_ret. Qed.

(* A read after a write returns what was written. *)
Theorem set_then_get :
  set_holds ->
  forall (A : Type) (r : ref A) (x : A) (n : nat) (s : ocaml_state),
    run (set r x ;; get r) n s = run (set r x ;; ret x) n s.
Proof.
  intros Hset A r x n s. unfold seq. rewrite !run_bind.
  destruct (run (set r x) n s) as [u s' | e s' | ] eqn:Hrun;
    [ | reflexivity | reflexivity].
  rewrite (Hset A r x n s u s' Hrun n). reflexivity.
Qed.

(* A read of a reference just made returns what it was made with. *)
Theorem mk_ref_then_get :
  mk_ref_holds ->
  forall (A : Type) (x : A) (n : nat) (s : ocaml_state),
    run (bind (mk_ref x) get) n s = run (bind (mk_ref x) (fun _ => ret x)) n s.
Proof.
  intros Hmk A x n s. rewrite !run_bind.
  destruct (run (mk_ref x) n s) as [r s' | e s' | ] eqn:Hrun;
    [ | reflexivity | reflexivity].
  rewrite (Hmk A x n s r s' Hrun n). reflexivity.
Qed.
