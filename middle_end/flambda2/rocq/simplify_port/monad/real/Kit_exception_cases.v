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

(* THE EXCEPTION CASES OF A MATCH, AS tools/portgen WRITES THEM, RUN AS
   OCAML RUNS THEM. A file of the real build only: the identity build never
   compiles it, and nothing of it is extracted. It has no axiom and no
   parameter: everything here is proved from the definitions of
   Port_monad.v. This file follows no file of the compiler.

   OCaml's [match e with exception E1 p -> h1 | exception E2 p -> h2 | a ->
   k] runs [e]; if it returns, the last case runs; if it raises, the first
   exception case that takes the exception runs, and an exception that no
   case takes goes on. The body of a case runs outside the match: what it
   raises is not caught by the cases beside it.

   A match with one exception case that names an exception is [match_exn]
   (GUIDE.md, section 2). For several exception cases, and for a case that
   catches every exception, the tool writes [e] under one handler for each
   case, that of the first case innermost; neither a handler nor the last
   case runs its body there: each answers a function that runs it, and the
   text calls that function after, outside every handler. The three lemmas
   say how such a text runs, for the three shapes that it has: two named
   exceptions; one case for every exception; a named exception, then a case
   for every other. Each right-hand side is OCaml's meaning as above. A
   text with more cases has more handlers of the same two kinds; no lemma
   here is about it.

   WHAT THEY DO NOT SAY: that the tool writes this form (the tool is not
   proved; its small cases run such texts against their sources, extracted
   and in this monad); anything of a run that is out of fuel but that it is
   out of fuel. *)

From SimplifyPort Require Import Port_monad.

Section Exception_cases.
Context {P1 P2 A B : Type} {C1 : Carried P1} {C2 : Carried P2}.
Variables (e : M A) (E1 : exception P1) (E2 : exception P2).
Variables (h1 : P1 -> M B) (h2 : P2 -> M B) (h : exn -> M B) (k : A -> M B).

(* [match e with exception E1 p -> h1 p | exception E2 p -> h2 p | a -> k a] *)
Definition two_named : M B :=
  let* next :=
    try_with
      (fun _ =>
       try_with
         (fun _ =>
          let* result := e in
          ret (fun _ => k result))
         E1 (fun p => ret (fun _ => h1 p)))
      E2 (fun p => ret (fun _ => h2 p))
  in
  next tt.

Lemma two_named_runs (n : nat) (s : ocaml_state) :
  run two_named n s =
  match run e n s with
  | Returned a s' => run (k a) n s'
  | Raised x s' =>
    match exn_match E1 x with
    | Some p => run (h1 p) n s'
    | None =>
      match exn_match E2 x with
      | Some p => run (h2 p) n s'
      | None => Raised x s'
      end
    end
  | Out_of_fuel => Out_of_fuel
  end.
Proof.
  unfold two_named, bind, try_with, ret. destruct e as [f]. simpl.
  destruct (f n s) as [a s'|x s'|]; simpl; try reflexivity.
  destruct (exn_match E1 x); simpl; try reflexivity.
  destruct (exn_match E2 x); simpl; reflexivity.
Qed.

(* [match e with exception x -> h x | a -> k a] *)
Definition one_any : M B :=
  let* next :=
    try_with_any
      (fun _ =>
       let* result := e in
       ret (fun _ => k result))
      (fun x => ret (fun _ => h x))
  in
  next tt.

Lemma one_any_runs (n : nat) (s : ocaml_state) :
  run one_any n s =
  match run e n s with
  | Returned a s' => run (k a) n s'
  | Raised x s' => run (h x) n s'
  | Out_of_fuel => Out_of_fuel
  end.
Proof.
  unfold one_any, bind, try_with_any, ret. destruct e as [f]. simpl.
  destruct (f n s) as [a s'|x s'|]; simpl; reflexivity.
Qed.

(* [match e with exception E1 p -> h1 p | exception x -> h x | a -> k a] *)
Definition named_then_any : M B :=
  let* next :=
    try_with_any
      (fun _ =>
       try_with
         (fun _ =>
          let* result := e in
          ret (fun _ => k result))
         E1 (fun p => ret (fun _ => h1 p)))
      (fun x => ret (fun _ => h x))
  in
  next tt.

Lemma named_then_any_runs (n : nat) (s : ocaml_state) :
  run named_then_any n s =
  match run e n s with
  | Returned a s' => run (k a) n s'
  | Raised x s' =>
    match exn_match E1 x with
    | Some p => run (h1 p) n s'
    | None => run (h x) n s'
    end
  | Out_of_fuel => Out_of_fuel
  end.
Proof.
  unfold named_then_any, bind, try_with_any, try_with, ret.
  destruct e as [f]. simpl.
  destruct (f n s) as [a s'|x s'|]; simpl; try reflexivity.
  destruct (exn_match E1 x); simpl; reflexivity.
Qed.

End Exception_cases.
