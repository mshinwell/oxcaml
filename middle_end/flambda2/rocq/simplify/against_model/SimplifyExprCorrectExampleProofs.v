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

(* CR mshinwell: lemmas of this file repeat executable parts of the
   toys of SimplifyExprCorrectExampleSpec.v, which are credited there
   (its CR and PROVENANCE.md).
   - The lemma [ix_let_tail] (lines 1411 to 1454 of this file)
     repeats an executable tail of the toy [ix_simplify_let0] (lines
     1115 to 1135 of that file). Its route is [simplify_let0] of
     Simplify_let_expr.v, which follows
     middle_end/flambda2/simplify/simplify_let_expr.ml (Git blob
     2db153a2d06ba050b13c9c703bbd7e5227664917; from line 377).
   - The statements of [ix_reb_let_cont] (lines 378 to 392),
     [ix_reb_let_cont_rec] (394 to 408) and [ix_reb_let_cont_inlined] (410 to
     425) write out the toy computations of the way up of a Let_cont, the
     handler before the body; and continuations in proofs repeat them,
     including the proof of [ix_mono_reb] (lines 1687 to 1718). The same
     source-derived continuations are also repeated in the proof of
     [ix_up_let_cont_alone] (lines 796 to 801 and 830 to 836 at e15bef56).
     Their route is [rebuild_let_cont], [prepare_to_rebuild_handlers] and
     [rebuild_continuation_handlers_loop] of Simplify_let_cont_expr.v, which
     follows middle_end/flambda2/simplify/simplify_let_cont_expr.ml (Git blob
     1e6776fc47b1065bac6f7441cda8d138509731a2; lines 961, 922 and 836 to
     920).
   - The statement of [ix_reb_let_static] (lines 427 to 438) names
     the helper of the static rebuilding, [ix_rebuild_let_static], in
     a continuation after the rebuilding of the body. The body of the
     helper is not written out there. The route of that chain is
     [rebuild_expr] of Simplify_expr.v, which follows
     middle_end/flambda2/simplify/simplify_expr.ml (Git blob
     fd2b14227bacd94a2b91d43ddef92e93f68c7b3a; lines 31 to 61), and
     [rebuild_let] of Simplify_let_expr.v (from line 40 of
     simplify_let_expr.ml).
   Those files of the compiler are under the compiler's licence. These
   parts are not exempt because the program copied is a toy inside a
   lemma. They are written for these proofs, and none is a
   transcription of that text as a function (PROVENANCE.md has the
   row). This file has the MIT header of an original file: are more
   credits owed? *)



(* THE PROOFS OF THE STATEMENTS OF SimplifyExprCorrectExampleSpec.v. In
   order: the runs of the calls of the machine; the covers; the eight
   cases of the way up, each from the way up at each smaller fuel; the
   toplevel from the way down at a fuel and the way up at each fuel;
   the eight cases of the way down, each from the way down at each
   smaller fuel and the way up at each fuel (a Let of a function uses
   the way up at the fuel of the run; a recursive Let_cont has a loop
   on the fuel of the run, proved by a recursion on that fuel); the
   conclusion by [gexpr_up_then_down]; that each call returns or
   raises at a counter that is not below, by a recursion of its own on
   the fuel; the like of the claims; the runs, each by computation.

   This file is the proofs of a proof-side toy, not a transcription of
   a compiler file as a whole. The statements that repeat
   source-derived parts of the toys are identified in the CR and
   PROVENANCE.md. *)

From Stdlib Require Import ZArith String List Lia.
Require Simplify.Port_monad.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaKind.
From OxCamlFlambda2Types Require FlambdaTypeGrammar FlambdaBindingTime
  FlambdaTypingEnv.
From SimplifyAgainstModel Require FlambdaModelCallsInstances.
From SimplifyAgainstModel Require Import SimplifyMachineSpec
  SimplifyExprInductionSpec SimplifyExprInductionProofs
  SimplifyExprCorrectExampleSpec.
Import ListNotations.

#[local] Abbreviation simple := FlambdaIdentifiers.simple.
#[local] Abbreviation variable := FlambdaIdentifiers.variable.
#[local] Abbreviation continuation := FlambdaIdentifiers.continuation.
#[local] Abbreviation fuel := Port_monad.fuel.
#[local] Abbreviation Out := Port_monad.Out.
#[local] Abbreviation More := Port_monad.More.

(* ======================================================================== *)
(* 1. The runs of the calls                                                 *)
(* ======================================================================== *)

Lemma ix_run_is (A : Type) (m : ix_comp A) (n c : nat) :
  m_run ix_machine A m n c = m n c.
Proof. reflexivity. Qed.

(* Induction on the fuel. *)
Lemma ix_fuel_ind (P : fuel -> Prop) :
  P Out -> (forall f : fuel, P f -> P (More f)) -> forall f : fuel, P f.
Proof.
  intros H0 HS. fix IH 1. intros f.
  destruct f as [| f]; [exact H0 | exact (HS f (IH f))].
Qed.

Lemma ix_bind_returned (A B : Type) (m : ix_comp A) (k : A -> ix_comp B)
    (n c : nat) (b : B) (c' : nat) :
  ix_bind m k n c = GReturned b c' ->
  exists (a : A) (c1 : nat),
    m n c = GReturned a c1 /\ k a n c1 = GReturned b c'.
Proof.
  unfold ix_bind. destruct (m n c) as [a c1 | e c1 |]; intros H;
    try discriminate H.
  exists a, c1. split; [reflexivity | exact H].
Qed.

Lemma ix_of_option_returned (A : Type) (o : option A) (n c : nat) (a : A)
    (c' : nat) :
  ix_of_option o n c = GReturned a c' -> o = Some a /\ c' = c.
Proof.
  destruct o as [x |]; unfold ix_of_option, ix_ret, ix_raise; intros H;
    [| discriminate H].
  injection H as Ha Hc. subst. split; reflexivity.
Qed.

Lemma ix_record_use_returned (dacc : ix_dacc) (k : continuation)
    (args : ix_use_args) (n c : nat) (p : ix_dacc * nat) (c' : nat) :
  ix_record_use dacc k args n c = GReturned p c' ->
  p
  = (Ix_da (ix_da_tenv dacc) ((k, c, args) :: ix_da_uses dacc)
       (ix_da_flow dacc),
     c)
  /\ c' = S c.
Proof.
  unfold ix_record_use, ix_bind, ix_fresh, ix_ret. intros H.
  injection H as Hp Hc. subst. split; reflexivity.
Qed.

Lemma ix_dacc_held_mono (c c' : nat) (dacc : ix_dacc) :
  c <= c' -> ix_dacc_held c dacc -> ix_dacc_held c' dacc.
Proof.
  intros Hc [H1 H2]. split.
  - refine (Forall_impl _ _ H1). intros u Hu.
    exact (Nat.lt_le_trans _ _ _ Hu Hc).
  - refine (Forall_impl _ _ H2). intros b Hb.
    exact (Nat.lt_le_trans _ _ _ Hb Hc).
Qed.

Lemma ix_terminator_held_mono (c c' : nat) (t : ix_terminator) :
  c <= c' -> ix_terminator_held c t -> ix_terminator_held c' t.
Proof.
  intros Hc H.
  destruct t as [ac id | scrutinee arms ids | message
                | callee args kr ke id1 id2].
  - exact (Nat.lt_le_trans _ _ _ H Hc).
  - unfold ix_terminator_held in *. refine (Forall_impl _ _ H).
    intros id Hid. exact (Nat.lt_le_trans _ _ _ Hid Hc).
  - exact I.
  - destruct H as [H1 H2].
    split; [exact (Nat.lt_le_trans _ _ _ H1 Hc)
           | exact (Nat.lt_le_trans _ _ _ H2 Hc)].
Qed.

(* A use with the counter as its rewrite id is held one above. *)
Lemma ix_held_use (c : nat) (dacc : ix_dacc) (k : continuation)
    (args : ix_use_args) :
  ix_dacc_held c dacc ->
  ix_dacc_held (S c)
    (Ix_da (ix_da_tenv dacc) ((k, c, args) :: ix_da_uses dacc)
       (ix_da_flow dacc)).
Proof.
  intros [H1 H2]. split; cbn [ix_da_uses ix_da_flow].
  - constructor; [exact (le_n (S c)) |].
    refine (Forall_impl _ _ H1). intros u Hu.
    exact (Nat.lt_le_trans _ _ _ Hu (le_S _ _ (le_n c))).
  - refine (Forall_impl _ _ H2). intros b Hb.
    exact (Nat.lt_le_trans _ _ _ Hb (le_S _ _ (le_n c))).
Qed.

(* A binding with the counter as its rewrite id is held one above. *)
Lemma ix_held_binding (c : nat) (d : ix_dacc) (x : variable) :
  ix_dacc_held c d ->
  ix_dacc_held (S c)
    (Ix_da (ix_da_tenv d) (ix_da_uses d) ((c, x) :: ix_da_flow d)).
Proof.
  intros [H1 H2]. split; cbn [ix_da_uses ix_da_flow].
  - refine (Forall_impl _ _ H1). intros u Hu.
    exact (Nat.lt_le_trans _ _ _ Hu (le_S _ _ (le_n c))).
  - constructor; [exact (le_n (S c)) |].
    refine (Forall_impl _ _ H2). intros b Hb.
    exact (Nat.lt_le_trans _ _ _ Hb (le_S _ _ (le_n c))).
Qed.

Lemma ix_record_arms_returned (arms : list (Z * ix_apply_cont)) :
  forall (dacc : ix_dacc) (n c : nat) (p : ix_dacc * list nat) (c' : nat),
    ix_record_arms dacc arms n c = GReturned p c' ->
    c <= c'
    /\ ix_da_tenv (fst p) = ix_da_tenv dacc
    /\ length (snd p) = length arms
    /\ (ix_dacc_held c dacc -> ix_dacc_held c' (fst p))
    /\ Forall (fun id : nat => id < c') (snd p).
Proof.
  induction arms as [| arm rest IH]; intros dacc n c p c' H.
  - cbn [ix_record_arms] in H. unfold ix_ret in H.
    injection H as Hp Hc. subst p. subst c'. cbn [fst snd length].
    split; [exact (le_n c) |]. split; [reflexivity |].
    split; [reflexivity |]. split; [intros Hh; exact Hh | constructor].
  - cbn [ix_record_arms] in H.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H) as (p1 & c1 & H1 & H2).
    destruct (ix_record_use_returned _ _ _ _ _ _ _ H1) as [Hp1 Hc1].
    subst p1 c1.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
    cbn [fst snd] in H3, H4. unfold ix_ret in H4.
    injection H4 as Hp Hc. subst p c'.
    destruct (IH _ _ _ _ _ H3) as (L1 & L2 & L3 & L4 & L5).
    cbn [fst snd length].
    split; [lia |]. split; [exact L2 |].
    split; [rewrite L3; reflexivity |]. split.
    + intros Hh. apply L4. exact (ix_held_use c dacc _ _ Hh).
    + constructor; [lia | exact L5].
Qed.

(* The way down at a fuel and a constructor, by conversion. *)
Lemma ix_simp_out (dacc : ix_dacc) (e : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp Out dacc e k) n c = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_simp_invalid (f : fuel) (dacc : ix_dacc) (message : string)
    (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp (More f) dacc (Ix_invalid message) k) n c
  = k dacc (Ix_se Ix_chain_end (Ix_term_invalid message)) n c.
Proof. reflexivity. Qed.

Lemma ix_simp_apply_cont (f : fuel) (dacc : ix_dacc) (ac : ix_apply_cont)
    (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp (More f) dacc (Ix_apply_cont ac) k) n c
  = ix_simplify_apply_cont dacc ac k n c.
Proof. reflexivity. Qed.

Lemma ix_simp_switch (f : fuel) (dacc : ix_dacc) (scrutinee : simple)
    (arms : list (Z * ix_apply_cont)) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp (More f) dacc (Ix_switch scrutinee arms) k) n c
  = ix_simplify_switch dacc scrutinee arms k n c.
Proof. reflexivity. Qed.

Lemma ix_simp_apply (f : fuel) (dacc : ix_dacc) (callee : simple)
    (args : list simple) (kr ke : continuation) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More f) dacc (Ix_apply callee args kr ke) k) n c
  = ix_simplify_apply (ix_simplify_expr f) (ix_rebuild_expr f) dacc callee
      args kr ke k n c.
Proof. reflexivity. Qed.

Lemma ix_simp_let_cont_rec (f : fuel) (dacc : ix_dacc)
    (handlers : list (continuation * variable * ix_expr)) (body : ix_expr)
    (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More f) dacc (Ix_let_cont_rec handlers body) k) n c
  = ix_simplify_let_cont_rec (ix_simplify_expr f) dacc handlers body k n c.
Proof. reflexivity. Qed.

Lemma ix_rec_loop_out
    (simplify :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (tenv : IXE.t) (handlers : list (continuation * variable * ix_expr))
    (k : ix_d2u) (se_body : ix_simplified) (done : list continuation)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc) (n c : nat) :
  ix_rec_loop simplify tenv handlers k se_body Out done simplified dacc n c
  = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_simp_let_cont (f : fuel) (dacc : ix_dacc) (k0 : continuation)
    (p : variable) (handler body : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More f) dacc (Ix_let_cont k0 p handler body) k) n c
  = ix_simplify_let_cont (ix_simplify_expr f) dacc k0 p handler body k n c.
Proof. reflexivity. Qed.

Lemma ix_simp_let_static (f : fuel) (dacc : ix_dacc)
    (sym : FlambdaIdentifiers.symbol) (fields : list simple) (body : ix_expr)
    (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More f) dacc (Ix_let_static sym fields body) k) n c
  = ix_simplify_let_static (ix_simplify_expr f) dacc sym fields body k n c.
Proof. reflexivity. Qed.

Lemma ix_simp_let_out (dacc : ix_dacc) (x : variable) (s : simple)
    (body : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp (More Out) dacc (Ix_let x s body) k) n c
  = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_simp_let_function_out (dacc : ix_dacc) (x : variable)
    (code body : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More Out) dacc (Ix_let_function x code body) k) n c
  = GOut_of_fuel.
Proof. reflexivity. Qed.

(* A Let two fuels above: the stamp of the opening is taken. *)
Lemma ix_simp_let (f : fuel) (dacc : ix_dacc) (x : variable) (s : simple)
    (body : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _ (ix_simp (More (More f)) dacc (Ix_let x s body) k) n c
  = ix_simplify_let0 (ix_simplify_expr f) (ix_simplify_function_body f) dacc
      (Ix_le x (Ix_named_simple s) body) k x body n (S c).
Proof. reflexivity. Qed.

Lemma ix_simp_let_function (f : fuel) (dacc : ix_dacc) (x : variable)
    (code body : ix_expr) (k : ix_d2u) (n c : nat) :
  m_run ix_machine _
    (ix_simp (More (More f)) dacc (Ix_let_function x code body) k) n c
  = ix_simplify_let0 (ix_simplify_expr f) (ix_simplify_function_body f) dacc
      (Ix_le x (Ix_named_function code) body) k x body n (S c).
Proof. reflexivity. Qed.

Lemma ix_sfb_out (dacc : ix_dacc) (code : ix_expr) (n c : nat) :
  ix_simplify_function_body Out dacc code n c = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_sfb_more (f : fuel) (dacc : ix_dacc) (code : ix_expr) (n c : nat) :
  ix_simplify_function_body (More f) dacc code n c
  = ix_simplify_toplevel f dacc code n c.
Proof. reflexivity. Qed.

(* The way up at a fuel and an item of the chain, by conversion. *)
Lemma ix_reb_out (se : ix_simplified) (uacc : ix_uacc) (k : ix_after)
    (n c : nat) :
  m_run ix_machine _ (ix_reb Out se uacc k) n c = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_reb_one (se : ix_simplified) (uacc : ix_uacc) (k : ix_after)
    (n c : nat) :
  m_run ix_machine _ (ix_reb (More Out) se uacc k) n c = GOut_of_fuel.
Proof. reflexivity. Qed.

Lemma ix_reb_terminator (f : fuel) (t : ix_terminator) (uacc : ix_uacc)
    (k : ix_after) (n c : nat) :
  m_run ix_machine _ (ix_reb (More (More f)) (Ix_se Ix_chain_end t) uacc k)
    n c
  = k (ix_rebuilt_terminator (ix_ua_uenv uacc) t)
      (ix_add_names uacc (ix_up_names (ix_ua_uenv uacc) t)) n c.
Proof. reflexivity. Qed.

(* The rest of the chain, at a fuel, is the way up one fuel above on
   the expression with that chain. *)
Lemma ix_reb_let (f : fuel) (x : variable) (b : ix_bound) (id : nat)
    (chain : ix_chain) (t : ix_terminator) (uacc : ix_uacc) (k : ix_after)
    (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f)) (Ix_se (Ix_chain_let x b id chain) t) uacc k) n c
  = m_run ix_machine _
      (ix_reb (More f) (Ix_se chain t) uacc
         (fun body uacc' => ix_rebuild_let x b body uacc' k))
      n c.
Proof. reflexivity. Qed.

Lemma ix_reb_no_handler (f : fuel) (k0 : continuation) (chain : ix_chain)
    (t : ix_terminator) (uacc : ix_uacc) (k : ix_after) (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f)) (Ix_se (Ix_chain_no_handler k0 chain) t) uacc k)
    n c
  = m_run ix_machine _ (ix_reb (More f) (Ix_se chain t) uacc k) n c.
Proof. reflexivity. Qed.

Lemma ix_reb_let_cont (f : fuel) (k0 : continuation) (p : variable)
    (handler : ix_simplified) (chain : ix_chain) (t : ix_terminator)
    (uacc : ix_uacc) (k : ix_after) (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f)) (Ix_se (Ix_chain_let_cont k0 p handler chain) t)
       uacc k)
    n c
  = m_run ix_machine _
      (ix_reb f handler uacc
         (fun handler' uacc1 =>
            ix_reb (More f) (Ix_se chain t) uacc1
              (fun body uacc2 =>
                 k (Ix_rebuilt_let_cont k0 p handler' body) uacc2)))
      n c.
Proof. reflexivity. Qed.

Lemma ix_reb_let_cont_rec (f : fuel)
    (handlers : list (continuation * variable * ix_simplified))
    (chain : ix_chain) (t : ix_terminator) (uacc : ix_uacc) (k : ix_after)
    (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f)) (Ix_se (Ix_chain_let_cont_rec handlers chain) t)
       uacc k)
    n c
  = ix_rebuild_handlers (ix_rebuild_expr f) handlers uacc
      (fun handlers' uacc1 =>
         ix_reb (More f) (Ix_se chain t) uacc1
           (fun body uacc2 =>
              k (Ix_rebuilt_let_cont_rec handlers' body) uacc2))
      n c.
Proof. reflexivity. Qed.

Lemma ix_reb_let_cont_inlined (f : fuel) (k0 : continuation) (p : variable)
    (handler : ix_simplified) (chain : ix_chain) (t : ix_terminator)
    (uacc : ix_uacc) (k : ix_after) (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f))
       (Ix_se (Ix_chain_let_cont_inlined k0 p handler chain) t) uacc k)
    n c
  = m_run ix_machine _
      (ix_reb f handler uacc
         (fun handler' uacc1 =>
            ix_reb (More f) (Ix_se chain t)
              (ix_enter_inlinable k0 p handler' uacc1)
              (fun body uacc2 =>
                 k body (ix_with_uenv (ix_ua_uenv uacc1) uacc2))))
      n c.
Proof. reflexivity. Qed.

Lemma ix_reb_let_static (f : fuel) (sym : FlambdaIdentifiers.symbol)
    (fields : list simple) (chain : ix_chain) (t : ix_terminator)
    (uacc : ix_uacc) (k : ix_after) (n c : nat) :
  m_run ix_machine _
    (ix_reb (More (More f)) (Ix_se (Ix_chain_let_static sym fields chain) t)
       uacc k)
    n c
  = m_run ix_machine _
      (ix_reb (More f) (Ix_se chain t) uacc
         (fun body uacc' => ix_rebuild_let_static sym fields body uacc' k))
      n c.
Proof. reflexivity. Qed.

(* The names of an expression, by its outermost item. *)
Lemma ix_names_let (x : variable) (b : ix_bound) (id : nat)
    (chain : ix_chain) (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_let x b id chain) t)
  = ix_se_names (Ix_se chain t) ++ ix_bound_names b.
Proof. reflexivity. Qed.

Lemma ix_names_let_cont (k0 : continuation) (p : variable)
    (handler : ix_simplified) (chain : ix_chain) (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_let_cont k0 p handler chain) t)
  = ix_se_names handler ++ ix_se_names (Ix_se chain t).
Proof. reflexivity. Qed.

Lemma ix_names_no_handler (k0 : continuation) (chain : ix_chain)
    (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_no_handler k0 chain) t)
  = ix_se_names (Ix_se chain t).
Proof. reflexivity. Qed.

Lemma ix_names_let_cont_rec
    (handlers : list (continuation * variable * ix_simplified))
    (chain : ix_chain) (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_let_cont_rec handlers chain) t)
  = ix_handlers_names handlers ++ ix_se_names (Ix_se chain t).
Proof. reflexivity. Qed.

Lemma ix_names_let_cont_inlined (k0 : continuation) (p : variable)
    (handler : ix_simplified) (chain : ix_chain) (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_let_cont_inlined k0 p handler chain) t)
  = ix_se_names handler ++ ix_se_names (Ix_se chain t).
Proof. reflexivity. Qed.

Lemma ix_names_let_static (sym : FlambdaIdentifiers.symbol) (fields : list simple)
    (chain : ix_chain) (t : ix_terminator) :
  ix_se_names (Ix_se (Ix_chain_let_static sym fields chain) t)
  = ix_se_names (Ix_se chain t) ++ ix_args_names fields.
Proof. reflexivity. Qed.

(* One of the handlers of a group, and a handler that is in it. *)
Lemma ix_among_in (A B : Type) (R : variable -> A -> B -> Prop)
    (handlers : list (continuation * variable * A)) (k : continuation)
    (p : variable) (b : B) :
  ix_among R handlers k p b ->
  exists a : A, In (k, p, a) handlers /\ R p a b.
Proof.
  induction handlers as [| [[k' p'] a] rest IH]; simpl; [intros [] |].
  intros [(Hk & Hp & HR) | H].
  - subst k' p'. exists a. split; [left; reflexivity | exact HR].
  - destruct (IH H) as (a0 & Hin & HR). exists a0.
    split; [right; exact Hin | exact HR].
Qed.

Lemma ix_in_among (A B : Type) (R : variable -> A -> B -> Prop)
    (handlers : list (continuation * variable * A)) (k : continuation)
    (p : variable) (a : A) (b : B) :
  In (k, p, a) handlers -> R p a b -> ix_among R handlers k p b.
Proof.
  induction handlers as [| [[k' p'] a'] rest IH]; simpl; [intros [] |].
  intros [Heq | Hin] HR.
  - injection Heq as Hk Hp Ha. subst k' p' a'. left.
    split; [reflexivity |]. split; [reflexivity | exact HR].
  - right. exact (IH Hin HR).
Qed.

(* ======================================================================== *)
(* 2. The covers                                                            *)
(* ======================================================================== *)

Theorem example_down_cases_cover : example_down_cases_cover_statement.
Proof. intros w c dacc e _. exists (ix_case_of w). reflexivity. Qed.

Theorem example_up_cases_cover : example_up_cases_cover_statement.
Proof. intros w c se uacc _. exists (ix_case_of (snd w)). reflexivity. Qed.

(* ======================================================================== *)
(* 3. The way up, from the way up at each smaller fuel                      *)
(* ======================================================================== *)

(* A continuation that stays, and the empty environment. *)
Lemma ix_stays_resolve (uenv : ix_uenv) (k : continuation) (id : nat) :
  ix_stays_cont uenv k -> ix_resolve uenv k id = k.
Proof.
  intros (H1 & _ & H3). unfold ix_resolve. rewrite (H3 id), H1. reflexivity.
Qed.

Lemma ix_stays_extra (uenv : ix_uenv) (k : continuation) :
  ix_stays_cont uenv k -> ix_exn_extra uenv k = [].
Proof. intros (_ & H2 & _). exact H2. Qed.

Lemma ix_resolve_arms_quiet (uenv : ix_uenv)
    (arms : list (Z * ix_apply_cont)) :
  Forall (ix_stays_cont uenv)
    (map (fun arm : Z * ix_apply_cont => ix_ac_k (snd arm)) arms) ->
  forall ids : list nat, ix_resolve_arms uenv arms ids = arms.
Proof.
  induction arms as [| [z [k0 args]] rest IH]; intros Hq ids.
  - destruct ids; reflexivity.
  - destruct ids as [| id ids]; [reflexivity |].
    cbn [ix_resolve_arms fst snd ix_ac_k ix_ac_args].
    cbn [map snd ix_ac_k] in Hq.
    rewrite (ix_stays_resolve uenv k0 id (Forall_inv Hq)).
    rewrite (IH (Forall_inv_tail Hq) ids). reflexivity.
Qed.

Lemma ix_quiet_empty (e : ix_expr) : ix_quiet ix_uenv_empty e.
Proof.
  apply Forall_forall. intros k _.
  split; [reflexivity |]. split; [reflexivity | intros id; reflexivity].
Qed.

(* The continuations of a handler of a group are among those of the
   group. *)
Lemma ix_quiet_handler (uenv : ix_uenv)
    (handlers : list (continuation * variable * ix_expr))
    (h : continuation * variable * ix_expr) :
  Forall (ix_stays_cont uenv)
    (flat_map
       (fun h0 : continuation * variable * ix_expr => ix_conts (snd h0))
       handlers) ->
  In h handlers -> ix_quiet uenv (snd h).
Proof.
  intros H Hin. apply Forall_forall. intros k Hk.
  rewrite Forall_forall in H. apply H. apply in_flat_map.
  exists h. split; [exact Hin | exact Hk].
Qed.

(* A handler entered for a continuation changes no shortcut, no extra
   argument and no specialised use. *)
Lemma ix_quiet_entered (k0 : continuation) (p : variable) (h : ix_rebuilt)
    (u : ix_uacc) (e : ix_expr) :
  ix_quiet (ix_ua_uenv u) e ->
  ix_quiet (ix_ua_uenv (ix_enter_inlinable k0 p h u)) e.
Proof.
  unfold ix_quiet. intros H. refine (Forall_impl _ _ H).
  intros k (H1 & H2 & H3). split; [exact H1 |]. split; [exact H2 | exact H3].
Qed.

Definition ix_up_below (f : fuel) : Prop :=
  forall f' : fuel,
    below f' f ->
    gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f').

Lemma ix_up_invalid_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 Ix_case_invalid) ix_pre2)
    ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  subst se.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_terminator in Hrun.
  exists c, (Ix_rebuilt_invalid message), (ix_add_names uacc []).
  split; [exact I |]. split; [exact (le_n c) |]. split; [| exact Hrun].
  split; [reflexivity |]. split; [reflexivity |]. split; reflexivity.
Qed.

Lemma ix_up_apply_cont_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays
    (gpre_at (ix_case2 Ix_case_apply_cont) ix_pre2) ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  destruct Hdata as (args & id & Hargs & Hse). subst se.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_terminator in Hrun.
  cbn [ix_rebuilt_terminator ix_ac_k ix_ac_args] in Hrun.
  rewrite (ix_stays_resolve _ _ id (Forall_inv Hq)) in Hrun.
  exists c,
    (ix_apply_cont_at (ix_ue_inlinable (ix_ua_uenv uacc)) (ix_ac_k ac) args
       (Ix_rebuilt_apply_cont (Ix_ac (ix_ac_k ac) args))),
    (ix_add_names uacc (ix_args_names args)).
  split; [exact I |]. split; [exact (le_n c) |]. split; [| exact Hrun].
  split; [exists args; split; [exact Hargs | reflexivity] |].
  split; [reflexivity |]. split; reflexivity.
Qed.

Lemma ix_up_switch_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 Ix_case_switch) ix_pre2)
    ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  destruct Hdata as (s' & ids & Hs & Hlen & Hse). subst se.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_terminator in Hrun. cbn [ix_rebuilt_terminator] in Hrun.
  rewrite (ix_resolve_arms_quiet _ arms Hq ids) in Hrun.
  exists c, (Ix_rebuilt_switch s' arms),
    (ix_add_names uacc (ix_simple_names s' ++ ix_arms_names arms)).
  split; [exact I |]. split; [exact (le_n c) |]. split; [| exact Hrun].
  split; [exists s'; split; [exact Hs | reflexivity] |].
  split; [reflexivity |]. split; reflexivity.
Qed.

Lemma ix_up_apply_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 Ix_case_apply) ix_pre2)
    ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  destruct Hdata as (callee' & args' & id1 & id2 & Hcallee & Hargs & Hse).
  subst se.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_terminator in Hrun.
  cbn [ix_rebuilt_terminator ix_up_names] in Hrun.
  pose proof (Forall_inv Hq) as Hkr.
  pose proof (Forall_inv (Forall_inv_tail Hq)) as Hke.
  rewrite (ix_stays_resolve _ _ id1 Hkr), (ix_stays_resolve _ _ id2 Hke),
    (ix_stays_extra _ _ Hke)
    in Hrun.
  exists c, (Ix_rebuilt_apply callee' args' kr ke []),
    (ix_add_names uacc
       (ix_simple_names callee' ++ ix_args_names args' ++ ix_args_names [])).
  split; [exact I |]. split; [exact (le_n c) |]. split; [| exact Hrun].
  split.
  - exists callee', args'. split; [exact Hcallee |].
    split; [exact Hargs | reflexivity].
  - split; [| split; reflexivity].
    cbn [ix_add_names ix_ua_names ix_args_names].
    cbn [flat_map]. rewrite app_nil_r. reflexivity.
Qed.

Lemma ix_up_let_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays (gpre_at (ix_case2 Ix_case_let) ix_pre2)
    ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  - (* a Let of a simple *)
    destruct Hdata as (s' & tenv' & id & se' & Hs & Ht & Hd & Hse). subst se.
    destruct se' as [chain t]. unfold ix_add_let in Hrun |- *.
    cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
    destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
    destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
    rewrite ix_reb_let in Hrun.
    assert (Hb : below (More f) (More (More f))) by apply Below_one.
    destruct
      (IH (More f) Hb (tenv', body) (Ix_se chain t) uacc
         (fun body' uacc' =>
            ix_rebuild_let x (Ix_bound_simple s') body' uacc' k)
         n c out c' I (conj Hd Hq) Hrun)
      as (c3 & re3 & uacc3 & _ & Hst & (R1 & R2 & R3) & Hk).
    exists c3, (Ix_rebuilt_let x s' re3),
      (ix_add_names uacc3 (ix_simple_names s')).
    split; [exact I |]. split; [exact Hst |]. split; [| exact Hk].
    split.
    + exists s', tenv', re3. split; [exact Hs |]. split; [exact Ht |].
      split; [exact R1 | reflexivity].
    + split; [| exact R3]. cbn [ix_add_names ix_ua_names].
      rewrite R2, ix_names_let. cbn [ix_bound_names]. symmetry.
      apply app_assoc.
  - (* a Let of a function *)
    destruct Hdata as (code' & id & se' & Hc & Hd & Hse). subst se.
    destruct se' as [chain t]. unfold ix_add_let in Hrun |- *.
    cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
    destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
    destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
    rewrite ix_reb_let in Hrun.
    assert (Hb : below (More f) (More (More f))) by apply Below_one.
    destruct
      (IH (More f) Hb (ix_add_unknown tenv x, body) (Ix_se chain t) uacc
         (fun body' uacc' =>
            ix_rebuild_let x (Ix_bound_function code') body' uacc' k)
         n c out c' I (conj Hd Hq) Hrun)
      as (c3 & re3 & uacc3 & _ & Hst & (R1 & R2 & R3) & Hk).
    exists c3, (Ix_rebuilt_let_function x code' re3), (ix_add_names uacc3 []).
    split; [exact I |]. split; [exact Hst |]. split; [| exact Hk].
    split.
    + exists code', re3. split; [exact Hc |]. split; [exact R1 | reflexivity].
    + split; [| exact R3]. cbn [ix_add_names ix_ua_names].
      rewrite R2, ix_names_let. cbn [ix_bound_names]. symmetry.
      apply app_assoc.
Qed.

Lemma ix_up_let_cont_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays
    (gpre_at (ix_case2 Ix_case_let_cont) ix_pre2) ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  apply Forall_app in Hq.
  destruct Hq as [Hqh Hqb].
  destruct Hdata
    as [(se_b & Hd & Hse)
       | [(j & tenv' & se_h & se_b & Hp & Hdh & Hdb & Hse)
         | (a & tenv' & se_h & se_b & Hp & Hdh & Hdb & Hse)]];
    subst se; destruct se_b as [chain t].
  - (* the handler was deleted *)
    unfold ix_add_no_handler in Hrun |- *.
    cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
    destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
    destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
    rewrite ix_reb_no_handler in Hrun.
    assert (Hb : below (More f) (More (More f))) by apply Below_one.
    destruct
      (IH (More f) Hb (tenv, body) (Ix_se chain t) uacc k n c out c' I
         (conj Hd Hqb) Hrun)
      as (c3 & re3 & uacc3 & _ & Hst & (R1 & R2 & R3) & Hk).
    exists c3, re3, uacc3.
    split; [exact I |]. split; [exact Hst |]. split; [| exact Hk].
    split; [left; exact R1 |].
    split; [rewrite ix_names_no_handler; exact R2 | exact R3].
  - (* the handler, then the body *)
    unfold ix_add_let_cont in Hrun |- *.
    cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
    destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
    destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
    rewrite ix_reb_let_cont in Hrun.
    assert (Hb : below f (More (More f))).
    { apply Below_more. apply Below_one. }
    destruct
      (IH f Hb (tenv', handler) se_h uacc
         (fun handler' uacc1 =>
            ix_reb (More f) (Ix_se chain t) uacc1
              (fun body' uacc2 =>
                 k (Ix_rebuilt_let_cont k0 p handler' body') uacc2))
         n c out c' I (conj Hdh Hqh) Hrun)
      as (c1 & h1 & u1 & _ & Hst1 & (R1 & R2 & R3 & F3) & Hk1).
    cbv beta in Hk1.
    assert (Hqb1 : ix_quiet (ix_ua_uenv u1) body).
    { unfold ix_quiet. rewrite R3. exact Hqb. }
    assert (Hb1 : below (More f) (More (More f))) by apply Below_one.
    destruct
      (IH (More f) Hb1 (tenv, body) (Ix_se chain t) u1
         (fun body' uacc2 => k (Ix_rebuilt_let_cont k0 p h1 body') uacc2)
         n c1 out c' I (conj Hdb Hqb1) Hk1)
      as (c2 & b2 & u2 & _ & Hst2 & (R4 & R5 & R6 & F6) & Hk2).
    rewrite R3 in R4.
    exists c2, (Ix_rebuilt_let_cont k0 p h1 b2), u2.
    split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
    split; [| exact Hk2].
    split.
    + right. left. exists j, tenv', h1, b2. split; [exact Hp |].
      split; [exact R1 |]. split; [exact R4 | reflexivity].
    + split; [| exact (conj (eq_trans R6 R3) (eq_trans F6 F3))].
      rewrite ix_names_let_cont, R5, R2. symmetry. apply app_assoc.
  - (* the handler, then the body with the handler entered *)
    unfold ix_add_let_cont_inlined in Hrun |- *.
    cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
    destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
    destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
    rewrite ix_reb_let_cont_inlined in Hrun.
    assert (Hb : below f (More (More f))).
    { apply Below_more. apply Below_one. }
    destruct
      (IH f Hb (tenv', handler) se_h uacc
         (fun handler' uacc1 =>
            ix_reb (More f) (Ix_se chain t)
              (ix_enter_inlinable k0 p handler' uacc1)
              (fun body' uacc2 =>
                 k body' (ix_with_uenv (ix_ua_uenv uacc1) uacc2)))
         n c out c' I (conj Hdh Hqh) Hrun)
      as (c1 & h1 & u1 & _ & Hst1 & (R1 & R2 & R3 & F3) & Hk1).
    cbv beta in Hk1.
    assert
      (Hqb1 : ix_quiet (ix_ua_uenv (ix_enter_inlinable k0 p h1 u1)) body).
    { apply ix_quiet_entered. unfold ix_quiet. rewrite R3. exact Hqb. }
    assert (Hb1 : below (More f) (More (More f))) by apply Below_one.
    destruct
      (IH (More f) Hb1 (tenv, body) (Ix_se chain t)
         (ix_enter_inlinable k0 p h1 u1)
         (fun body' uacc2 => k body' (ix_with_uenv (ix_ua_uenv u1) uacc2))
         n c1 out c' I (conj Hdb Hqb1) Hk1)
      as (c2 & b2 & u2 & _ & Hst2 & (R4 & R5 & R6 & F6) & Hk2).
    exists c2, b2, (ix_with_uenv (ix_ua_uenv u1) u2).
    split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
    split; [| exact Hk2].
    split.
    + right. right. exists a, tenv', h1. split; [exact Hp |].
      split; [exact R1 |]. rewrite <- R3. exact R4.
    + split; [| exact (conj R3 (eq_trans F6 F3))].
      cbn [ix_with_uenv ix_ua_names].
      rewrite ix_names_let_cont_inlined, R5.
      cbn [ix_enter_inlinable ix_ua_names]. rewrite R2. symmetry.
      apply app_assoc.
Qed.

(* The handlers of a group go up, each at the fuel. *)
Lemma ix_up_handlers (f : fuel) (tenv : IXE.t) (uenv : ix_uenv)
    (handlers : list (continuation * variable * ix_expr)) :
  gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f) ->
  (forall h : continuation * variable * ix_expr,
     In h handlers -> ix_quiet uenv (snd h)) ->
  forall (sh : list (continuation * variable * ix_simplified))
    (uacc : ix_uacc)
    (K :
       list (continuation * variable * ix_rebuilt) -> ix_uacc ->
       ix_comp (ix_rebuilt * ix_uacc))
    (n c : nat) (out : ix_rebuilt * ix_uacc) (c' : nat),
    ix_ua_uenv uacc = uenv ->
    Forall
      (fun entry : continuation * variable * ix_simplified =>
         ix_among
           (fun p handler se_handler =>
              ix_data (ix_add_unknown tenv p) handler se_handler)
           handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
      sh ->
    ix_rebuild_handlers (ix_rebuild_expr f) sh uacc K n c = GReturned out c' ->
    exists (c1 : nat) (rh : list (continuation * variable * ix_rebuilt))
      (u1 : ix_uacc),
      c <= c1
      /\ Forall
           (fun entry : continuation * variable * ix_rebuilt =>
              ix_among
                (fun p handler handler' =>
                   ix_rebuilds (ix_ue_inlinable uenv)
                     (ix_add_unknown tenv p) handler handler')
                handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
           rh
      /\ ix_ua_names u1 = ix_ua_names uacc ++ ix_handlers_names sh
      /\ ix_ua_uenv u1 = uenv
      /\ ix_ua_flow_result u1 = ix_ua_flow_result uacc
      /\ K rh u1 n c1 = GReturned out c'.
Proof.
  intros Hup Hqs sh.
  induction sh as [| [kp se_h] rest IH];
    intros uacc K n c out c' Hue Hall Hrun.
  - cbn [ix_rebuild_handlers] in Hrun. exists c, [], uacc.
    split; [exact (le_n c) |]. split; [constructor |].
    split; [cbn [ix_handlers_names]; rewrite app_nil_r; reflexivity |].
    split; [exact Hue |]. split; [reflexivity | exact Hrun].
  - cbn [ix_rebuild_handlers] in Hrun.
    pose proof (Forall_inv Hall) as Hhead.
    pose proof (Forall_inv_tail Hall) as Htail.
    cbv beta in Hhead. cbn [fst snd] in Hhead.
    destruct (ix_among_in _ _ _ _ _ _ _ Hhead) as (handler & Hin & Hdata).
    assert (Hqh : ix_quiet (ix_ua_uenv uacc) handler).
    { rewrite Hue. exact (Hqs _ Hin). }
    destruct
      (Hup (ix_add_unknown tenv (snd kp), handler) se_h uacc _ n c out c' I
         (conj Hdata Hqh) Hrun)
      as (c1 & re & u1 & _ & Hst1 & (R1 & R2 & R3 & F3) & Hk1).
    cbv beta in Hk1. rewrite ix_run_is in Hk1. rewrite Hue in R1.
    destruct (IH u1 _ n c1 out c' (eq_trans R3 Hue) Htail Hk1)
      as (c2 & rh & u2 & Hst2 & Hall2 & Hn2 & Hue2 & Hf2 & Hk2).
    exists c2, ((kp, re) :: rh), u2.
    split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
    split.
    + constructor; [| exact Hall2]. cbn [fst snd].
      exact
        (ix_in_among _ _ _ handlers (fst kp) (snd kp) handler re Hin R1).
    + assert (Hf : ix_ua_flow_result u2 = ix_ua_flow_result uacc)
        by exact (eq_trans Hf2 F3).
      split; [| split; [exact Hue2 | split; [exact Hf | exact Hk2]]].
      rewrite Hn2, R2. cbn [ix_handlers_names]. symmetry. apply app_assoc.
Qed.

Lemma ix_up_let_cont_rec_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays
    (gpre_at (ix_case2 Ix_case_let_cont_rec) ix_pre2) ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  apply Forall_app in Hq.
  destruct Hq as [Hqhs Hqb].
  destruct Hdata as (sh & se_b & Hdb & Hall & Hse). subst se.
  destruct se_b as [chain t]. unfold ix_add_let_cont_rec in Hrun |- *.
  cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_let_cont_rec in Hrun.
  assert (Hb : below f (More (More f))).
  { apply Below_more. apply Below_one. }
  destruct
    (ix_up_handlers f tenv (ix_ua_uenv uacc) handlers (IH f Hb)
       (fun h Hin => ix_quiet_handler _ handlers h Hqhs Hin) sh uacc _ n c
       out c' eq_refl Hall Hrun)
    as (c1 & rh & u1 & Hst1 & Hall1 & Hn1 & Hue1 & Hf1 & Hk1).
  cbv beta in Hk1.
  assert (Hqb1 : ix_quiet (ix_ua_uenv u1) body).
  { unfold ix_quiet. rewrite Hue1. exact Hqb. }
  assert (Hb1 : below (More f) (More (More f))) by apply Below_one.
  destruct
    (IH (More f) Hb1 (tenv, body) (Ix_se chain t) u1
       (fun body' uacc2 => k (Ix_rebuilt_let_cont_rec rh body') uacc2) n c1
       out c' I (conj Hdb Hqb1) Hk1)
    as (c2 & b2 & u2 & _ & Hst2 & (R3 & R4 & R5 & F5) & Hk2).
  rewrite Hue1 in R3.
  exists c2, (Ix_rebuilt_let_cont_rec rh b2), u2.
  split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
  split; [| exact Hk2].
  split.
  - exists rh, b2. split; [exact R3 |]. split; [exact Hall1 | reflexivity].
  - split; [| exact (conj (eq_trans R5 Hue1) (eq_trans F5 Hf1))].
    rewrite ix_names_let_cont_rec, R4, Hn1. symmetry. apply app_assoc.
Qed.

Lemma ix_up_let_static_alone (f : fuel) :
  ix_up_below f ->
  gcalled ix_machine ix_ok ix_stays
    (gpre_at (ix_case2 Ix_case_let_static) ix_pre2) ix_post2 (ix_reb f).
Proof.
  intros IH [tenv e] se uacc k n c out c' _ [Hcase [Hdata Hq]] Hrun.
  unfold ix_case2 in Hcase. cbn [snd] in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  all: cbn [fst snd ix_data] in Hdata; unfold ix_quiet in Hq;
    cbn [fst snd ix_conts] in Hq.
  destruct Hdata as (fields' & se' & Hf & Hd & Hse). subst se.
  destruct se' as [chain t]. unfold ix_add_let_static in Hrun |- *.
  cbn [ix_se_chain ix_se_terminator] in Hrun |- *.
  destruct f as [| f]; [rewrite ix_reb_out in Hrun; discriminate Hrun |].
  destruct f as [| f]; [rewrite ix_reb_one in Hrun; discriminate Hrun |].
  rewrite ix_reb_let_static in Hrun.
  assert (Hb : below (More f) (More (More f))) by apply Below_one.
  destruct
    (IH (More f) Hb (ix_add_symbol tenv sym, body) (Ix_se chain t) uacc
       (fun body' uacc' =>
          ix_rebuild_let_static sym fields' body' uacc' k)
       n c out c' I (conj Hd Hq) Hrun)
    as (c3 & re3 & uacc3 & _ & Hst & (R1 & R2 & R3) & Hk).
  exists c3, (Ix_rebuilt_let_static sym fields' re3),
    (ix_add_names uacc3 (ix_args_names fields')).
  split; [exact I |]. split; [exact Hst |]. split; [| exact Hk].
  split.
  - exists fields', re3. split; [exact Hf |].
    split; [exact R1 | reflexivity].
  - split; [| exact R3]. cbn [ix_add_names ix_ua_names].
    rewrite R2, ix_names_let_static. symmetry. apply app_assoc.
Qed.

(* The eight cases of the way up, as the premises of the induction. *)
Theorem example_let_up_correct : example_let_up_correct_statement.
Proof. exact ix_up_let_alone. Qed.

Theorem example_let_cont_up_correct : example_let_cont_up_correct_statement.
Proof. exact ix_up_let_cont_alone. Qed.

Theorem example_apply_cont_up_correct : example_apply_cont_up_correct_statement.
Proof. exact ix_up_apply_cont_alone. Qed.

Theorem example_switch_up_correct : example_switch_up_correct_statement.
Proof. exact ix_up_switch_alone. Qed.

Theorem example_invalid_up_correct : example_invalid_up_correct_statement.
Proof. exact ix_up_invalid_alone. Qed.

Theorem example_apply_up_correct : example_apply_up_correct_statement.
Proof. exact ix_up_apply_alone. Qed.

Theorem example_let_cont_recursive_up_correct : example_let_cont_recursive_up_correct_statement.
Proof. exact ix_up_let_cont_rec_alone. Qed.

Theorem example_let_static_up_correct : example_let_static_up_correct_statement.
Proof. exact ix_up_let_static_alone. Qed.

(* ======================================================================== *)
(* 4. The toplevel, from the way down at a fuel                             *)
(* ======================================================================== *)

Lemma ix_toplevel_at (f : fuel) :
  gcalled ix_machine ix_ok ix_stays ix_pre1 ix_post1 (ix_simp f) ->
  (forall f' : fuel,
     gcalled ix_machine ix_ok ix_stays ix_pre2 ix_post2 (ix_reb f')) ->
  forall (dacc : ix_dacc) (e : ix_expr) (n c : nat) (re : ix_rebuilt)
    (uacc : ix_uacc) (c' : nat),
    ix_dacc_held c dacc ->
    ix_simplify_toplevel f dacc e n c = GReturned (re, uacc) c' ->
    c <= c'
    /\ ix_rebuilds [] (ix_da_tenv dacc) e re
    /\ Forall (fun b : nat * variable => fst b < c')
         (ix_ua_flow_result uacc)
    /\ exists se : ix_simplified,
         ix_data (ix_da_tenv dacc) e se
         /\ ix_ua_names uacc = ix_se_names se.
Proof.
  intros Hdown Hup dacc e n c re uacc c' Hheld Hrun.
  unfold ix_simplify_toplevel, ix_simplify_toplevel_common in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (p & c1 & H1 & H2).
  destruct
    (Hdown e dacc e (fun dacc' se' => ix_ret (se', dacc')) n c p c1 I
       (conj eq_refl Hheld) H1)
    as (c2 & dacc1 & se & _ & Hst1 & (P1 & _ & (_ & Hfl) & _) & Hk1).
  change (GReturned (se, dacc1) c2 = GReturned p c1) in Hk1.
  injection Hk1 as Hp Hc. subst p. subst c1.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (fu & c3 & H3 & H4).
  unfold ix_get_fuel in H3. injection H3 as Hfu Hc3. subst fu. subst c3.
  cbn [fst snd] in H4.
  destruct
    (Hup (ix_fuel n) (ix_da_tenv dacc, e) se (ix_uacc_create dacc1)
       (fun re' uacc' => ix_ret (re', uacc')) n c2 (re, uacc) c' I
       (conj P1 (ix_quiet_empty e)) H4)
    as (c4 & re4 & uacc4 & _ & Hst2 & (R1 & R2 & _ & F2) & Hk2).
  change (GReturned (re4, uacc4) c4 = GReturned (re, uacc) c') in Hk2.
  injection Hk2 as Hre Hua Hc. subst re4. subst uacc4. subst c4.
  split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |]. split; [exact R1 |].
  split.
  - (* the result of the flow: the way up has kept the one that the
       toplevel put in, the bindings of the way down *)
    rewrite F2. cbn [ix_uacc_create ix_ua_flow_result].
    refine (Forall_impl _ _ Hfl). intros b Hb.
    exact (Nat.lt_le_trans _ _ _ Hb Hst2).
  - exists se. split; [exact P1 | exact R2].
Qed.

(* ======================================================================== *)
(* 5. The eight cases of the way down                                       *)
(* ======================================================================== *)

Theorem example_invalid_down_correct : example_invalid_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_invalid in Hrun.
  exists c, dacc, (Ix_se Ix_chain_end (Ix_term_invalid message)).
  split; [exact I |]. split; [exact (le_n c) |]. split; [| exact Hrun].
  split; [reflexivity |]. split; [reflexivity |].
  split; [exact Hheld | exact I].
Qed.

Theorem example_apply_cont_down_correct : example_apply_cont_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_apply_cont in Hrun. unfold ix_simplify_apply_cont in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
    as (args & c1 & H1 & H2).
  destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [Hargs Hc1]. subst c1.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
  destruct (ix_record_use_returned _ _ _ _ _ _ _ H3) as [Hq Hc2].
  subst q c2. cbn [fst snd] in H4.
  exists (S c),
    (Ix_da (ix_da_tenv dacc)
       ((ix_ac_k ac, c, Ix_use_simples args) :: ix_da_uses dacc)
       (ix_da_flow dacc)),
    (Ix_se Ix_chain_end (Ix_term_apply_cont (Ix_ac (ix_ac_k ac) args) c)).
  split; [exact I |]. split; [exact (le_S _ _ (le_n c)) |].
  split; [| exact H4].
  split; [exists args, c; split; [exact Hargs | reflexivity] |].
  split; [reflexivity |].
  split; [exact (ix_held_use c dacc _ _ Hheld) | exact (le_n (S c))].
Qed.

Theorem example_switch_down_correct : example_switch_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_switch in Hrun. unfold ix_simplify_switch in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (s' & c1 & H1 & H2).
  destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [Hs Hc1]. subst c1.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (q & c2 & H3 & H4).
  destruct (ix_record_arms_returned _ _ _ _ _ _ H3)
    as (L1 & L2 & L3 & L4 & L5).
  exists c2, (fst q), (Ix_se Ix_chain_end (Ix_term_switch s' arms (snd q))).
  split; [exact I |]. split; [exact L1 |]. split; [| exact H4].
  split;
    [exists s', (snd q); split; [exact Hs |];
     split; [exact L3 | reflexivity] |].
  split; [cbn [ix_env_after]; rewrite L2; reflexivity |].
  split; [exact (L4 Hheld) | exact L5].
Qed.

Theorem example_apply_down_correct : example_apply_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_apply in Hrun. unfold ix_simplify_apply in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
    as (callee' & c1 & H1 & H2).
  destruct (ix_of_option_returned _ _ _ _ _ _ H1) as [Hcallee Hc1].
  subst c1.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H2) as (args' & c2 & H3 & H4).
  destruct (ix_of_option_returned _ _ _ _ _ _ H3) as [Hargs Hc2]. subst c2.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H4) as (q1 & c3 & H5 & H6).
  destruct (ix_record_use_returned _ _ _ _ _ _ _ H5) as [Hq1 Hc3].
  subst q1 c3. cbn [fst snd] in H6.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H6) as (q2 & c4 & H7 & H8).
  destruct (ix_record_use_returned _ _ _ _ _ _ _ H7) as [Hq2 Hc4].
  subst q2 c4. cbn [fst snd] in H8.
  exists (S (S c)),
    (Ix_da (ix_da_tenv dacc)
       ((ke, S c, Ix_use_results)
        :: (kr, c, Ix_use_results) :: ix_da_uses dacc)
       (ix_da_flow dacc)),
    (Ix_se Ix_chain_end (Ix_term_apply callee' args' kr ke c (S c))).
  split; [exact I |]. split; [exact (le_S _ _ (le_S _ _ (le_n c))) |].
  split; [| exact H8].
  split;
    [exists callee', args', c, (S c); split; [exact Hcallee |];
     split; [exact Hargs | reflexivity] |].
  split; [reflexivity |]. split.
  - exact
      (ix_held_use (S c) _ ke Ix_use_results
         (ix_held_use c dacc kr Ix_use_results Hheld)).
  - split; [exact (le_S _ _ (le_n (S c))) | exact (le_n (S (S c)))].
Qed.

Theorem example_let_cont_down_correct : example_let_cont_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_let_cont in Hrun. unfold ix_simplify_let_cont in Hrun.
  assert (Hb : below f (More f)) by apply Below_one.
  pose proof (IHd f Hb) as Hdown.
  (* the body *)
  destruct
    (Hdown body dacc body _ n c out c' I (conj eq_refl Hheld) Hrun)
    as (c1 & dacc1 & se_b & _ & Hst1 & (D1 & E1 & H1 & T1) & Hk1).
  rewrite ix_run_is in Hk1.
  destruct (ix_uses_of k0 (ix_da_uses dacc1)) as [| use uses].
  - (* no use: the handler is deleted *)
    exists c1, (ix_with_tenv (ix_da_tenv dacc) dacc1),
      (ix_add_no_handler k0 se_b).
    split; [exact I |]. split; [exact Hst1 |]. split; [| exact Hk1].
    split; [left; exists se_b; split; [exact D1 | reflexivity] |].
    split; [reflexivity |]. split; [exact H1 | exact T1].
  - destruct (ix_one_use (use :: uses)) as [a |].
    + (* the one use: the handler is to be put at it *)
      destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hk1)
        as (tenv_h & c1' & H2 & H3).
      destruct (ix_of_option_returned _ _ _ _ _ _ H2) as [Hp Hc1].
      subst c1'.
      destruct
        (Hdown handler (ix_with_tenv tenv_h dacc1) handler _ n c1 out c' I
           (conj eq_refl H1) H3)
        as (c2 & dacc2 & se_h & _ & Hst2 & (D2 & E2 & H2' & T2) & Hk2).
      exists c2, (ix_with_tenv (ix_da_tenv dacc) dacc2),
        (ix_add_let_cont_inlined k0 p se_h se_b).
      split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
      split; [| exact Hk2].
      split.
      * right. right. exists a, tenv_h, se_h, se_b.
        split; [exact Hp |]. split; [exact D2 |].
        split; [exact D1 | reflexivity].
      * split; [reflexivity |].
        split; [exact H2' | exact (ix_terminator_held_mono _ _ _ Hst2 T1)].
    + (* the handler, in the environment of the join *)
      destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hk1)
        as (tenv_h & c1' & H2 & H3).
      destruct (ix_of_option_returned _ _ _ _ _ _ H2) as [Hp Hc1].
      subst c1'.
      destruct
        (Hdown handler (ix_with_tenv tenv_h dacc1) handler _ n c1 out c' I
           (conj eq_refl H1) H3)
        as (c2 & dacc2 & se_h & _ & Hst2 & (D2 & E2 & H2' & T2) & Hk2).
      exists c2, (ix_with_tenv (ix_da_tenv dacc) dacc2),
        (ix_add_let_cont k0 p se_h se_b).
      split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst2) |].
      split; [| exact Hk2].
      split.
      * right. left.
        exists (ix_join (ix_da_tenv dacc) (use :: uses)), tenv_h, se_h,
          se_b.
        split; [exact Hp |]. split; [exact D2 |].
        split; [exact D1 | reflexivity].
      * split; [reflexivity |].
        split; [exact H2' | exact (ix_terminator_held_mono _ _ _ Hst2 T1)].
Qed.

(* THE LOOP ON THE HANDLERS OF A GROUP, by a recursion on its fuel.
   What is kept at each turn: the rewrite ids of the accumulator are
   below the counter; each handler simplified so far has the data of a
   handler of the group, of its continuation and parameter, in the
   environment with the parameter unknown. *)
Lemma ix_rec_loop_returned (f : fuel) (tenv : IXE.t)
    (handlers : list (continuation * variable * ix_expr)) (k : ix_d2u)
    (se_body : ix_simplified) (n : nat) (out : ix_simplified * ix_dacc)
    (c' : nat) :
  gcalled ix_machine ix_ok ix_stays ix_pre1 ix_post1 (ix_simp f) ->
  forall (fu : fuel) (done : list continuation)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc) (c0 : nat),
    ix_dacc_held c0 dacc ->
    Forall
      (fun entry : continuation * variable * ix_simplified =>
         ix_among
           (fun p handler se_handler =>
              ix_data (ix_add_unknown tenv p) handler se_handler)
           handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
      simplified ->
    ix_rec_loop (ix_simplify_expr f) tenv handlers k se_body fu done
      simplified dacc n c0
    = GReturned out c' ->
    exists (c3 : nat) (dacc3 : ix_dacc)
      (sh : list (continuation * variable * ix_simplified)),
      c0 <= c3
      /\ ix_dacc_held c3 dacc3
      /\ Forall
           (fun entry : continuation * variable * ix_simplified =>
              ix_among
                (fun p handler se_handler =>
                   ix_data (ix_add_unknown tenv p) handler se_handler)
                handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
           sh
      /\ k (ix_with_tenv tenv dacc3) (ix_add_let_cont_rec sh se_body) n c3
         = GReturned out c'.
Proof.
  intros Hdown fu.
  induction fu as [| fu IH] using ix_fuel_ind;
    intros done simplified dacc c0 Hheld Hall Hrun.
  - rewrite ix_rec_loop_out in Hrun. discriminate Hrun.
  - cbn [ix_rec_loop] in Hrun.
    destruct (find (ix_handler_to_simplify done (ix_da_uses dacc)) handlers)
      as [h |] eqn:E.
    + apply find_some in E. destruct E as [Hin _].
      destruct
        (Hdown (snd h)
           (ix_with_tenv (ix_add_unknown tenv (snd (fst h))) dacc) (snd h) _
           n c0 out c' I (conj eq_refl Hheld) Hrun)
        as (c2 & dacc2 & se_h & _ & Hst2 & (D2 & _ & H2 & _) & Hk2).
      cbv beta in Hk2. rewrite ix_run_is in Hk2.
      assert
        (Hall2 :
           Forall
             (fun entry : continuation * variable * ix_simplified =>
                ix_among
                  (fun p handler se_handler =>
                     ix_data (ix_add_unknown tenv p) handler se_handler)
                  handlers (fst (fst entry)) (snd (fst entry)) (snd entry))
             ((fst h, se_h) :: simplified)).
      { constructor; [| exact Hall]. cbn [fst snd].
        apply
          (ix_in_among _ _ _ handlers (fst (fst h)) (snd (fst h)) (snd h)
             se_h);
          [| exact D2].
        destruct h as [[k0 p0] h0]. exact Hin. }
      destruct (IH _ _ _ c2 H2 Hall2 Hk2)
        as (c3 & dacc3 & sh & Hst3 & H3 & Hall3 & Hk3).
      exists c3, dacc3, sh.
      split; [exact (Nat.le_trans _ _ _ Hst2 Hst3) |]. split; [exact H3 |].
      split; [exact Hall3 | exact Hk3].
    + exists c0, dacc, (rev simplified).
      split; [exact (le_n c0) |]. split; [exact Hheld |].
      split; [apply Forall_rev; exact Hall | exact Hrun].
Qed.

Theorem example_let_cont_recursive_down_correct : example_let_cont_recursive_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_let_cont_rec in Hrun.
  unfold ix_simplify_let_cont_rec in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (fu & c0 & H0 & H1).
  unfold ix_get_fuel in H0. injection H0 as Hfu Hc0. subst fu. subst c0.
  assert (Hb : below f (More f)) by apply Below_one.
  pose proof (IHd f Hb) as Hdown.
  (* the body *)
  destruct (Hdown body dacc body _ n c out c' I (conj eq_refl Hheld) H1)
    as (c1 & dacc1 & se_b & _ & Hst1 & (D1 & E1 & H1' & T1) & Hk1).
  cbv beta in Hk1. rewrite ix_run_is in Hk1.
  (* the loop, on the fuel of the run *)
  destruct
    (ix_rec_loop_returned f (ix_da_tenv dacc) handlers k se_b n out c' Hdown
       (ix_fuel n) [] [] dacc1 c1 H1' (Forall_nil _) Hk1)
    as (c3 & dacc3 & sh & Hst3 & H3 & Hall3 & Hk3).
  exists c3, (ix_with_tenv (ix_da_tenv dacc) dacc3),
    (ix_add_let_cont_rec sh se_b).
  split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hst1 Hst3) |].
  split; [| exact Hk3].
  split;
    [exists sh, se_b; split; [exact D1 |];
     split; [exact Hall3 | reflexivity] |].
  split; [reflexivity |].
  split; [exact H3 | exact (ix_terminator_held_mono _ _ _ Hst3 T1)].
Qed.

Theorem example_let_static_down_correct : example_let_static_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
  rewrite ix_simp_let_static in Hrun.
  unfold ix_simplify_let_static in Hrun.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun)
    as (fields' & c0 & H0 & H1).
  destruct (ix_of_option_returned _ _ _ _ _ _ H0) as [Hf Hc0]. subst c0.
  assert (Hb : below f (More f)) by apply Below_one.
  pose proof (IHd f Hb) as Hdown.
  destruct
    (Hdown body (ix_with_tenv (ix_add_symbol (ix_da_tenv dacc) sym) dacc)
       body _ n c out c' I (conj eq_refl Hheld) H1)
    as (c1 & dacc1 & se_b & _ & Hst1 & (D1 & E1 & H1' & T1) & Hk1).
  rewrite ix_run_is in Hk1.
  exists c1, dacc1, (ix_add_let_static sym fields' se_b).
  split; [exact I |]. split; [exact Hst1 |]. split; [| exact Hk1].
  split;
    [exists fields', se_b; split; [exact Hf |];
     split; [exact D1 | reflexivity] |].
  split; [exact E1 |]. split; [exact H1' | exact T1].
Qed.

(* A Let after its defining expression: the rewrite id, the binding
   recorded, the body one way down, the simplified Let. *)
Lemma ix_let_tail (f : fuel) (x : variable) (b : ix_bound) (d : ix_dacc)
    (body : ix_expr) (k : ix_d2u) (n c0 : nat)
    (out : ix_simplified * ix_dacc) (c' : nat) :
  gcalled ix_machine ix_ok ix_stays ix_pre1 ix_post1 (ix_simp f) ->
  ix_dacc_held c0 d ->
  ix_bind ix_fresh
    (fun rewrite_id =>
       ix_bind
         (ix_map_flow_acc (ix_nr_dacc (Ix_nr d [(x, b)]))
            (fun flow =>
               ix_update_data_flow (Ix_nr d [(x, b)]) rewrite_id flow))
         (fun dacc =>
            ix_simplify_expr f dacc body
              (fun dacc body =>
                 ix_bind (ix_bindings_to_place (Ix_nr d [(x, b)]))
                   (fun bindings =>
                      ix_bind (ix_simplified_let bindings rewrite_id body)
                        (fun se => k dacc se)))))
    n c0
  = GReturned out c' ->
  exists (c3 : nat) (dacc3 : ix_dacc) (se3 : ix_simplified),
    c0 <= c3
    /\ ix_data (ix_da_tenv d) body se3
    /\ ix_env_after (ix_da_tenv d) body = Some (ix_da_tenv dacc3)
    /\ ix_dacc_held c3 dacc3
    /\ ix_terminator_held c3 (ix_se_terminator se3)
    /\ k dacc3 (ix_add_let x b c0 se3) n c3 = GReturned out c'.
Proof.
  intros Hdown Hheld Hrun.
  change
    (ix_simplify_expr f
       (Ix_da (ix_da_tenv d) (ix_da_uses d) ((c0, x) :: ix_da_flow d)) body
       (fun dacc body0 => k dacc (ix_add_let x b c0 body0)) n (S c0)
     = GReturned out c')
    in Hrun.
  destruct
    (Hdown body _ body _ n (S c0) out c' I
       (conj eq_refl (ix_held_binding c0 d x Hheld)) Hrun)
    as (c3 & dacc3 & se3 & _ & Hst & (D & E & H3 & T3) & Hk).
  exists c3, dacc3, se3.
  split; [exact (Nat.le_trans _ _ _ (le_S _ _ (le_n c0)) Hst) |].
  split; [exact D |]. split; [exact E |]. split; [exact H3 |].
  split; [exact T3 | exact Hk].
Qed.

Theorem example_let_down_correct : example_let_down_correct_statement.
Proof.
  intros f [IHd IHu] w dacc e k n c out c' _ [Hcase [Hw Hheld]] Hrun.
  subst w. unfold ix_case1 in Hcase.
  destruct e as [x s body | x code body | k0 p handler body | ac
                | scrutinee arms | message | callee args kr ke
                | handlers body | sym fields body];
    try (cbn in Hcase; discriminate Hcase).
  - (* a Let of a simple *)
    destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
    destruct f as [| f];
      [rewrite ix_simp_let_out in Hrun; discriminate Hrun |].
    rewrite ix_simp_let in Hrun. unfold ix_simplify_let0 in Hrun.
    cbn [ix_le_named] in Hrun.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (r & c1 & H1 & H2).
    unfold ix_simplify_named in H1.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H1) as (s' & c2 & H3 & H4).
    destruct (ix_of_option_returned _ _ _ _ _ _ H3) as [Hs Hc2]. subst c2.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H4)
      as (tenv' & c3 & H5 & H6).
    destruct (ix_of_option_returned _ _ _ _ _ _ H5) as [Ht Hc3]. subst c3.
    unfold ix_ret in H6. injection H6 as Hr Hc1. subst r. subst c1.
    assert (Hb : below f (More (More f))).
    { apply Below_more. apply Below_one. }
    pose proof (IHd f Hb) as Hdown.
    destruct
      (ix_let_tail f x (Ix_bound_simple s') (ix_with_tenv tenv' dacc) body k
         n (S c) out c' Hdown
         (ix_dacc_held_mono c (S c) dacc (le_S _ _ (le_n c)) Hheld) H2)
      as (c3 & dacc3 & se3 & Hst & D & E & H3' & T3 & Hk).
    exists c3, dacc3, (ix_add_let x (Ix_bound_simple s') (S c) se3).
    split; [exact I |].
    split; [exact (Nat.le_trans _ _ _ (le_S _ _ (le_n c)) Hst) |].
    split; [| exact Hk].
    split;
      [exists s', tenv', (S c), se3; split; [exact Hs |];
       split; [exact Ht |]; split; [exact D | reflexivity] |].
    split; [cbn [ix_env_after]; rewrite Ht; exact E |].
    split; [exact H3' | exact T3].
  - (* a Let of a function *)
    destruct f as [| f]; [rewrite ix_simp_out in Hrun; discriminate Hrun |].
    destruct f as [| f];
      [rewrite ix_simp_let_function_out in Hrun; discriminate Hrun |].
    rewrite ix_simp_let_function in Hrun. unfold ix_simplify_let0 in Hrun.
    cbn [ix_le_named] in Hrun.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ Hrun) as (r & c1 & H1 & H2).
    unfold ix_simplify_named in H1.
    destruct (ix_bind_returned _ _ _ _ _ _ _ _ H1) as (q & c2 & H3 & H4).
    unfold ix_ret in H4. injection H4 as Hr Hc1. subst r. subst c1.
    (* the body of the function: the toplevel, the way down one fuel
       below, the way up at the fuel of the run *)
    destruct f as [| f2]; [rewrite ix_sfb_out in H3; discriminate H3 |].
    rewrite ix_sfb_more in H3. destruct q as [code' uacc_code].
    assert (Hb2 : below f2 (More (More (More f2)))).
    { apply Below_more. apply Below_more. apply Below_one. }
    pose proof (IHd f2 Hb2) as Hdown2.
    destruct
      (ix_toplevel_at f2 Hdown2 IHu (Ix_da (ix_da_tenv dacc) [] []) code n
         (S c)
         code' uacc_code c2 (conj (Forall_nil _) (Forall_nil _)) H3)
      as (Hst0 & Rc & _).
    assert (Hb : below (More f2) (More (More (More f2)))).
    { apply Below_more. apply Below_one. }
    pose proof (IHd (More f2) Hb) as Hdown.
    assert (Hle : c <= c2).
    { exact (Nat.le_trans _ _ _ (le_S _ _ (le_n c)) Hst0). }
    destruct
      (ix_let_tail (More f2) x (Ix_bound_function code')
         (ix_with_tenv (ix_add_unknown (ix_da_tenv dacc) x) dacc) body k n c2
         out c' Hdown (ix_dacc_held_mono c c2 dacc Hle Hheld) H2)
      as (c3 & dacc3 & se3 & Hst & D & E & H3' & T3 & Hk).
    exists c3, dacc3, (ix_add_let x (Ix_bound_function code') c2 se3).
    split; [exact I |]. split; [exact (Nat.le_trans _ _ _ Hle Hst) |].
    split; [| exact Hk].
    split;
      [exists code', c2, se3; split; [exact Rc |];
       split; [exact D | reflexivity] |].
    split; [exact E |]. split; [exact H3' | exact T3].
Qed.

(* ======================================================================== *)
(* 6. The conclusion, by the theorem, and the toplevel                      *)
(* ======================================================================== *)

Theorem example_simplify_expr_correct : example_simplify_expr_correct_statement.
Proof.
  unfold example_simplify_expr_correct_statement, ix_both_at.
  refine
    (gexpr_up_then_down ix_machine ix_ok ix_stays ix_case _ _ _ _ _ _ _ _ _
       _ _ _ ix_simp ix_reb ix_pre1 ix_post1 ix_pre2 ix_post2 ix_case1
       ix_case2 example_down_cases_cover example_up_cases_cover _ _).
  - intros k. destruct k;
      [ exact example_let_up_correct
      | exact example_let_cont_up_correct
      | exact example_apply_cont_up_correct
      | exact example_switch_up_correct
      | exact example_invalid_up_correct
      | exact example_apply_up_correct
      | exact example_let_cont_recursive_up_correct
      | exact example_let_static_up_correct ].
  - intros k. destruct k;
      [ exact example_let_down_correct
      | exact example_let_cont_down_correct
      | exact example_apply_cont_down_correct
      | exact example_switch_down_correct
      | exact example_invalid_down_correct
      | exact example_apply_down_correct
      | exact example_let_cont_recursive_down_correct
      | exact example_let_static_down_correct ].
Qed.

Theorem example_rebuild_expr_correct : example_rebuild_expr_correct_statement.
Proof. intros f. destruct (example_simplify_expr_correct f) as [_ Hup]. exact
  Hup. Qed.

Theorem example_toplevel_correct : example_toplevel_correct_statement.
Proof.
  intros f dacc e n c re uacc c' Hheld Hrun.
  destruct (example_simplify_expr_correct f) as [Hdown _].
  exact (ix_toplevel_at f Hdown example_rebuild_expr_correct dacc e n c re uacc
    c' Hheld Hrun).
Qed.

(* ======================================================================== *)
(* 7. Each call returns or raises at a counter that is not below            *)
(* ======================================================================== *)

Definition ix_mono {A : Type} (m : ix_comp A) : Prop :=
  forall n c : nat,
    match m n c with
    | GReturned _ c' => c <= c'
    | GRaised _ c' => c <= c'
    | GOut_of_fuel => True
    end.

Lemma ix_mono_ret (A : Type) (a : A) : ix_mono (ix_ret a).
Proof. intros n c. exact (le_n c). Qed.

Lemma ix_mono_raise (A : Type) : ix_mono (@ix_raise A).
Proof. intros n c. exact (le_n c). Qed.

Lemma ix_mono_fresh : ix_mono ix_fresh.
Proof. intros n c. exact (le_S _ _ (le_n c)). Qed.

Lemma ix_mono_get_fuel : ix_mono ix_get_fuel.
Proof. intros n c. exact (le_n c). Qed.

Lemma ix_mono_of_option (A : Type) (o : option A) :
  ix_mono (ix_of_option o).
Proof. destruct o; [apply ix_mono_ret | apply ix_mono_raise]. Qed.

Lemma ix_mono_bind (A B : Type) (m : ix_comp A) (k : A -> ix_comp B) :
  ix_mono m -> (forall a : A, ix_mono (k a)) -> ix_mono (ix_bind m k).
Proof.
  intros Hm Hk n c. unfold ix_bind. generalize (Hm n c).
  destruct (m n c) as [a c1 | e c1 |]; intros H1; cbv beta iota.
  - generalize (Hk a n c1).
    destruct (k a n c1) as [b c2 | e c2 |]; intros H2;
      [exact (Nat.le_trans _ _ _ H1 H2) | exact (Nat.le_trans _ _ _ H1 H2)
      | exact I].
  - exact H1.
  - exact I.
Qed.

Lemma ix_mono_record_use (dacc : ix_dacc) (k : continuation)
    (args : ix_use_args) : ix_mono (ix_record_use dacc k args).
Proof.
  unfold ix_record_use.
  apply ix_mono_bind; [exact ix_mono_fresh | intros id; apply ix_mono_ret].
Qed.

Lemma ix_mono_record_arms (arms : list (Z * ix_apply_cont)) :
  forall dacc : ix_dacc, ix_mono (ix_record_arms dacc arms).
Proof.
  induction arms as [| arm rest IH]; intros dacc; cbn [ix_record_arms].
  - apply ix_mono_ret.
  - apply ix_mono_bind; [apply ix_mono_record_use |]. intros q.
    apply ix_mono_bind; [apply IH |]. intros q'. apply ix_mono_ret.
Qed.

(* The handlers of a group, given a function for an expression of the
   kind. *)
Lemma ix_mono_rebuild_handlers
    (rebuild :
       ix_simplified -> ix_uacc -> ix_after ->
       ix_comp (ix_rebuilt * ix_uacc)) :
  (forall (se : ix_simplified) (uacc : ix_uacc) (k : ix_after),
     (forall (re : ix_rebuilt) (u : ix_uacc), ix_mono (k re u)) ->
     ix_mono (rebuild se uacc k)) ->
  forall (sh : list (continuation * variable * ix_simplified))
    (uacc : ix_uacc)
    (K :
       list (continuation * variable * ix_rebuilt) -> ix_uacc ->
       ix_comp (ix_rebuilt * ix_uacc)),
    (forall (rh : list (continuation * variable * ix_rebuilt))
       (u : ix_uacc),
       ix_mono (K rh u)) ->
    ix_mono (ix_rebuild_handlers rebuild sh uacc K).
Proof.
  intros HR sh.
  induction sh as [| [kp se_h] rest IH]; intros uacc K HK;
    cbn [ix_rebuild_handlers].
  - exact (HK _ _).
  - apply HR. intros re u. apply IH. intros rh u'. exact (HK _ _).
Qed.

(* The way up, with a continuation of the kind. *)
Lemma ix_mono_reb :
  forall f : fuel,
    (forall (se : ix_simplified) (uacc : ix_uacc) (k : ix_after),
       (forall (re : ix_rebuilt) (u : ix_uacc), ix_mono (k re u)) ->
       ix_mono (ix_rebuild_expr f se uacc k))
    /\ (forall (t : ix_terminator) (chain : ix_chain) (uacc : ix_uacc)
          (k : ix_after),
          (forall (re : ix_rebuilt) (u : ix_uacc), ix_mono (k re u)) ->
          ix_mono (ix_rebuild_chain f t chain uacc k)).
Proof.
  induction f as [| f [IHe IHc]] using ix_fuel_ind.
  - split; intros; intros n c; exact I.
  - split.
    + intros se uacc k Hk.
      exact (IHc (ix_se_terminator se) (ix_se_chain se) uacc k Hk).
    + intros t chain uacc k Hk.
      destruct chain
        as [| x b id rest | k0 p handler rest | k0 rest | handlers rest
           | k0 p handler rest | sym fields rest].
      * exact (Hk _ _).
      * exact
          (IHc t rest uacc (fun body u => ix_rebuild_let x b body u k)
             (fun body u => Hk _ _)).
      * exact
          (IHe handler uacc
             (fun handler' u1 =>
                ix_rebuild_chain f t rest u1
                  (fun body u2 =>
                     k (Ix_rebuilt_let_cont k0 p handler' body) u2))
             (fun handler' u1 =>
                IHc t rest u1
                  (fun body u2 =>
                     k (Ix_rebuilt_let_cont k0 p handler' body) u2)
                  (fun body u2 => Hk _ _))).
      * exact (IHc t rest uacc k Hk).
      * exact
          (ix_mono_rebuild_handlers (ix_rebuild_expr f) IHe handlers uacc
             (fun handlers' u1 =>
                ix_rebuild_chain f t rest u1
                  (fun body u2 =>
                     k (Ix_rebuilt_let_cont_rec handlers' body) u2))
             (fun handlers' u1 =>
                IHc t rest u1
                  (fun body u2 =>
                     k (Ix_rebuilt_let_cont_rec handlers' body) u2)
                  (fun body u2 => Hk _ _))).
      * exact
          (IHe handler uacc
             (fun handler' u1 =>
                ix_rebuild_chain f t rest
                  (ix_enter_inlinable k0 p handler' u1)
                  (fun body u2 => k body (ix_with_uenv (ix_ua_uenv u1) u2)))
             (fun handler' u1 =>
                IHc t rest (ix_enter_inlinable k0 p handler' u1)
                  (fun body u2 => k body (ix_with_uenv (ix_ua_uenv u1) u2))
                  (fun body u2 => Hk _ _))).
      * exact
          (IHc t rest uacc
             (fun body u => ix_rebuild_let_static sym fields body u k)
             (fun body u => Hk _ _)).
Qed.

Lemma ix_mono_named (sfb : ix_function_body_simplifier) (dacc : ix_dacc)
    (x : variable) (named : ix_named) :
  (forall (d : ix_dacc) (code : ix_expr), ix_mono (sfb d code)) ->
  ix_mono (ix_simplify_named dacc x named sfb).
Proof.
  intros Hs. destruct named as [s | code]; unfold ix_simplify_named.
  - apply ix_mono_bind; [apply ix_mono_of_option |]. intros s'.
    apply ix_mono_bind; [apply ix_mono_of_option |]. intros tenv.
    apply ix_mono_ret.
  - apply ix_mono_bind; [apply Hs |]. intros q. apply ix_mono_ret.
Qed.

(* The run of [ix_map_flow_acc] with the function that records the
   bindings, by conversion. *)
Lemma ix_map_flow_acc_run (dacc : ix_dacc) (r : ix_named_result) (id : nat)
    (n c : nat) :
  ix_map_flow_acc dacc (fun flow => ix_update_data_flow r id flow) n c
  = GReturned
      (Ix_da (ix_da_tenv dacc) (ix_da_uses dacc)
         (map (fun b : variable * ix_bound => (id, fst b)) (ix_nr_bindings r)
          ++ ix_da_flow dacc))
      c.
Proof. reflexivity. Qed.

(* The loop on the handlers of a group, given a function for a term
   of the kind. *)
Lemma ix_mono_rec_loop
    (simplify :
       ix_dacc -> ix_expr -> ix_d2u -> ix_comp (ix_simplified * ix_dacc))
    (tenv : IXE.t) (handlers : list (continuation * variable * ix_expr))
    (k : ix_d2u) (se_body : ix_simplified) :
  (forall (dacc : ix_dacc) (e : ix_expr) (k0 : ix_d2u),
     (forall (d : ix_dacc) (se : ix_simplified), ix_mono (k0 d se)) ->
     ix_mono (simplify dacc e k0)) ->
  (forall (d : ix_dacc) (se : ix_simplified), ix_mono (k d se)) ->
  forall (fu : fuel) (done : list continuation)
    (simplified : list (continuation * variable * ix_simplified))
    (dacc : ix_dacc),
    ix_mono
      (ix_rec_loop simplify tenv handlers k se_body fu done simplified dacc).
Proof.
  intros HS Hk fu.
  induction fu as [| fu IH] using ix_fuel_ind; intros done simplified dacc.
  - intros n c. exact I.
  - cbn [ix_rec_loop].
    destruct (find (ix_handler_to_simplify done (ix_da_uses dacc)) handlers)
      as [h |].
    + apply HS. intros d se. apply IH.
    + apply Hk.
Qed.

(* The way down, the function for the bodies of functions, and a Let,
   with a continuation of the kind. *)
Lemma ix_mono_simp :
  forall f : fuel,
    (forall (dacc : ix_dacc) (e : ix_expr) (k : ix_d2u),
       (forall (d : ix_dacc) (se : ix_simplified), ix_mono (k d se)) ->
       ix_mono (ix_simplify_expr f dacc e k))
    /\ (forall (dacc : ix_dacc) (code : ix_expr),
          ix_mono (ix_simplify_function_body f dacc code))
    /\ (forall (dacc : ix_dacc) (le : ix_let) (k : ix_d2u),
          (forall (d : ix_dacc) (se : ix_simplified), ix_mono (k d se)) ->
          ix_mono (ix_simplify_let f dacc le k)).
Proof.
  induction f as [| f (IHe & IHf & IHl)] using ix_fuel_ind.
  - split; [| split]; intros; intros n c; exact I.
  - split; [| split].
    + intros dacc e k Hk.
      destruct e as [x s body | x code body | k0 p handler body | ac
                    | scrutinee arms | message | callee args kr ke
                    | handlers body | sym fields body].
      * exact (IHl dacc (Ix_le x (Ix_named_simple s) body) k Hk).
      * exact (IHl dacc (Ix_le x (Ix_named_function code) body) k Hk).
      * change
          (ix_mono
             (ix_simplify_let_cont (ix_simplify_expr f) dacc k0 p handler
                body k)).
        unfold ix_simplify_let_cont. apply IHe. intros d se. cbv beta.
        destruct (ix_uses_of k0 (ix_da_uses d)) as [| use uses];
          [apply Hk |].
        destruct (ix_one_use (use :: uses)) as [a |];
          (apply ix_mono_bind; [apply ix_mono_of_option |]; intros tenv;
           cbv beta; apply IHe; intros d2 se2; apply Hk).
      * change (ix_mono (ix_simplify_apply_cont dacc ac k)).
        unfold ix_simplify_apply_cont.
        apply ix_mono_bind; [apply ix_mono_of_option |]. intros args.
        apply ix_mono_bind; [apply ix_mono_record_use |]. intros q.
        apply Hk.
      * change (ix_mono (ix_simplify_switch dacc scrutinee arms k)).
        unfold ix_simplify_switch.
        apply ix_mono_bind; [apply ix_mono_of_option |]. intros s'.
        apply ix_mono_bind; [apply ix_mono_record_arms |]. intros q.
        apply Hk.
      * exact (Hk _ _).
      * change
          (ix_mono
             (ix_simplify_apply (ix_simplify_expr f) (ix_rebuild_expr f) dacc
                callee args kr ke k)).
        unfold ix_simplify_apply.
        apply ix_mono_bind; [apply ix_mono_of_option |]. intros callee'.
        apply ix_mono_bind; [apply ix_mono_of_option |]. intros args'.
        apply ix_mono_bind; [apply ix_mono_record_use |]. intros q1.
        apply ix_mono_bind; [apply ix_mono_record_use |]. intros q2.
        apply Hk.
      * change
          (ix_mono
             (ix_simplify_let_cont_rec (ix_simplify_expr f) dacc handlers
                body k)).
        unfold ix_simplify_let_cont_rec.
        apply ix_mono_bind; [exact ix_mono_get_fuel |]. intros fu.
        cbv beta. apply IHe. intros d se. cbv beta.
        apply
          (ix_mono_rec_loop (ix_simplify_expr f) (ix_da_tenv dacc) handlers k
             se IHe Hk).
      * change
          (ix_mono
             (ix_simplify_let_static (ix_simplify_expr f) dacc sym fields
                body k)).
        unfold ix_simplify_let_static.
        apply ix_mono_bind; [apply ix_mono_of_option |]. intros fields'.
        cbv beta. apply IHe. intros d se. apply Hk.
    + intros dacc code.
      change
        (ix_mono
           (ix_simplify_toplevel_common dacc
              (fun d k => ix_simplify_expr f d code k))).
      unfold ix_simplify_toplevel_common.
      apply ix_mono_bind.
      * cbv beta. apply IHe. intros d se. apply ix_mono_ret.
      * intros q. apply ix_mono_bind; [exact ix_mono_get_fuel |].
        intros fu. apply (proj1 (ix_mono_reb fu)). intros re u.
        apply ix_mono_ret.
    + intros dacc le k Hk.
      assert
        (H0 :
           ix_mono
             (ix_simplify_let0 (ix_simplify_expr f)
                (ix_simplify_function_body f) dacc le k (ix_le_var le)
                (ix_le_body le))).
      { unfold ix_simplify_let0.
        apply ix_mono_bind; [apply ix_mono_named; exact IHf |]. intros r.
        apply ix_mono_bind; [exact ix_mono_fresh |]. intros id.
        apply ix_mono_bind.
        - intros n c. rewrite ix_map_flow_acc_run. exact (le_n c).
        - intros d. cbv beta. apply IHe. intros d2 se2.
          apply ix_mono_bind; [apply ix_mono_ret |]. intros bs.
          apply ix_mono_bind; [apply ix_mono_ret |]. intros se.
          apply Hk. }
      intros n c. generalize (H0 n (S c)).
      change
        (ix_simplify_let (More f) dacc le k n c)
        with
        (ix_simplify_let0 (ix_simplify_expr f) (ix_simplify_function_body f)
           dacc le k (ix_le_var le) (ix_le_body le) n (S c)).
      destruct
        (ix_simplify_let0 (ix_simplify_expr f) (ix_simplify_function_body f)
           dacc le k (ix_le_var le) (ix_le_body le) n (S c))
        as [a c1 | e c1 |]; intros H1;
        [exact (Nat.le_trans _ _ _ (le_S _ _ (le_n c)) H1)
        | exact (Nat.le_trans _ _ _ (le_S _ _ (le_n c)) H1) | exact I].
Qed.

(* ======================================================================== *)
(* 8. The like of the six claims                                            *)
(* ======================================================================== *)

Lemma ix_grows_le (c c' : nat) : c <= c' -> ix_grows c c'.
Proof.
  intros H. split.
  - intros dacc Hd. exact (ix_dacc_held_mono c c' dacc H Hd).
  - intros id Hid. exact (Nat.lt_le_trans _ _ _ Hid H).
Qed.

Theorem example_let_run_claims_hold : example_let_run_claims_hold_statement.
Proof.
  unfold example_let_run_claims_hold_statement. constructor.
  - (* the opening, then the function *)
    intros A le f n c. reflexivity.
  - (* the opening keeps *)
    intros le n c _ _.
    exact
      (conj I
         (conj I
            (conj (ix_grows_le c (S c) (le_S _ _ (le_n c)))
               (le_S _ _ (le_n c))))).
  - (* [ix_simplify_named] keeps: by [ix_mono_simp] at the fuel *)
    intros dacc x named f n c _ Hheld.
    generalize
      (ix_mono_named (ix_simplify_function_body f) dacc x named
         (proj1 (proj2 (ix_mono_simp f))) n c).
    destruct (ix_simplify_named dacc x named (ix_simplify_function_body f) n c)
      as [r c1 | e c1 |] eqn:E; intros Hm.
    + split; [exact I |].
      split; [| split; [exact (ix_grows_le c c1 Hm) | exact Hm]].
      destruct named as [s | code]; unfold ix_simplify_named in E.
      * destruct (ix_bind_returned _ _ _ _ _ _ _ _ E)
          as (s' & c2 & H3 & H4).
        destruct (ix_bind_returned _ _ _ _ _ _ _ _ H4)
          as (tenv' & c3 & H5 & H6).
        unfold ix_ret in H6. injection H6 as Hr Hc. subst r.
        exact (ix_dacc_held_mono c c1 dacc Hm Hheld).
      * destruct (ix_bind_returned _ _ _ _ _ _ _ _ E) as (q & c2 & H3 & H4).
        unfold ix_ret in H4. injection H4 as Hr Hc. subst r.
        exact (ix_dacc_held_mono c c1 dacc Hm Hheld).
    + split; [exact I |]. split; [exact (ix_grows_le c c1 Hm) | exact Hm].
    + exact I.
  - (* [ix_map_flow_acc] keeps: the rewrite id is held *)
    intros dacc r id n c _ [[H1 H2] Hid]. rewrite ix_map_flow_acc_run.
    split; [exact I |].
    split; [| split; [exact (ix_grows_le c c (le_n c)) | exact (le_n c)]].
    split; cbn [ix_da_uses ix_da_flow]; [exact H1 |].
    apply Forall_app. split; [| exact H2].
    apply Forall_forall. intros b Hb. apply in_map_iff in Hb.
    destruct Hb as (b0 & Hb0 & _). subst b. exact Hid.
  - (* [ix_bindings_to_place] at the same state *)
    intros r n c bs c' H. unfold ix_bindings_to_place, ix_ret in H.
    injection H as Hb Hc. exact (eq_sym Hc).
  - (* [ix_simplified_let] at the same state *)
    intros bs id body n c se c' H. unfold ix_simplified_let, ix_ret in H.
    injection H as Hs Hc. exact (eq_sym Hc).
Qed.

Theorem example_simplify_named_out_of_fuel : example_simplify_named_out_of_fuel_statement.
Proof. intros dacc x code n c. reflexivity. Qed.

Theorem example_map_flow_acc_needs_rewrite_id : example_map_flow_acc_needs_rewrite_id_statement.
Proof.
  intros H.
  generalize
    (H (Ix_da IXI.call_env [] [])
       (Ix_nr (Ix_da IXI.call_env [] [])
          [(1%positive, Ix_bound_simple (FlambdaIdentifiers.Var 1%positive))])
       5 0 0 I (conj (Forall_nil _) (Forall_nil _))).
  rewrite ix_map_flow_acc_run. intros (_ & [_ Hf] & _).
  cbn [ix_da_flow ix_nr_bindings map app fst] in Hf.
  inversion Hf as [| b l Hlt Hrest]. exact (Nat.nlt_0_r _ Hlt).
Qed.

Theorem example_switch_preserves_states : example_switch_preserves_states_statement.
Proof.
  intros dacc scrutinee arms n c se dacc' c' _ Hheld Hrun.
  destruct (example_simplify_expr_correct (More Out)) as [Hdown _].
  destruct
    (Hdown (Ix_switch scrutinee arms) dacc (Ix_switch scrutinee arms)
       (fun d s => ix_ret (s, d)) n c (se, dacc') c' I
       (conj eq_refl Hheld) Hrun)
    as (c1 & d1 & se1 & _ & Hst & (_ & _ & Hh & Ht) & Hk).
  change (GReturned (se1, d1) c1 = GReturned (se, dacc') c') in Hk.
  injection Hk as Hse Hd Hc. subst se1. subst d1. subst c1.
  split; [exact I |]. split; [exact Hh |]. split; [exact Ht | exact Hst].
Qed.

Theorem example_record_use_adds_one_use : example_record_use_adds_one_use_statement.
Proof.
  intros dacc k args n c p c' H.
  destruct (ix_record_use_returned _ _ _ _ _ _ _ H) as [Hp Hc].
  subst p. subst c'. cbn [fst snd ix_da_tenv ix_da_uses ix_da_flow].
  split.
  - intros k' Hneq. unfold ix_uses_of. cbn [flat_map fst snd].
    assert (E : Pos.eqb k k' = false).
    { apply Pos.eqb_neq. intros E0. exact (Hneq (eq_sym E0)). }
    rewrite E. reflexivity.
  - split; [reflexivity |]. split; [reflexivity |]. split.
    + unfold ix_uses_of. cbn [flat_map fst snd]. rewrite Pos.eqb_refl.
      reflexivity.
    + split; reflexivity.
Qed.

Theorem example_map_flow_acc_keeps_uses : example_map_flow_acc_keeps_uses_statement.
Proof.
  intros dacc f n c dacc' c' H. unfold ix_map_flow_acc in H.
  destruct (ix_bind_returned _ _ _ _ _ _ _ _ H) as (flow & c1 & H1 & H2).
  unfold ix_ret in H2. injection H2 as Hd Hc. subst dacc'.
  split; reflexivity.
Qed.

Theorem example_apply_up_keeps_call : example_apply_up_keeps_call_statement.
Proof.
  intros uenv callee args k exn id_return id_exn Hk He.
  cbn [ix_rebuilt_terminator ix_up_names].
  rewrite (ix_stays_resolve _ _ id_return Hk),
    (ix_stays_resolve _ _ id_exn He), (ix_stays_extra _ _ He).
  split; reflexivity.
Qed.

(* ======================================================================== *)
(* 9. Runs                                                                  *)
(* ======================================================================== *)

Theorem example_run_let_returns : example_run_let_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_run_let_function_returns : example_run_let_function_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_run_let_cont_returns : example_run_let_cont_returns_statement.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem example_run_apply_cont_returns : example_run_apply_cont_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_run_switch_returns : example_run_switch_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_run_invalid_returns : example_run_invalid_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_run_apply_returns : example_run_apply_returns_statement.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem example_run_let_cont_recursive_returns : example_run_let_cont_recursive_returns_statement.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* What is rebuilt for a call has no extra argument and the two
   continuations of the call. *)
Theorem example_apply_up_exn_rewrite_changes_call : example_apply_up_exn_rewrite_changes_call_statement.
Proof.
  split; [vm_compute; reflexivity |].
  unfold ix_e_apply. cbn [ix_rebuilds].
  intros (callee' & args' & _ & _ & Hre).
  apply
    (f_equal
       (fun r : ix_rebuilt =>
          match r with
          | Ix_rebuilt_apply _ _ _ _ extra => extra
          | _ => []
          end))
    in Hre.
  discriminate Hre.
Qed.

Theorem example_apply_up_shortcut_changes_call : example_apply_up_shortcut_changes_call_statement.
Proof.
  split; [vm_compute; reflexivity |].
  unfold ix_e_apply. cbn [ix_rebuilds].
  intros (callee' & args' & _ & _ & Hre).
  apply
    (f_equal
       (fun r : ix_rebuilt =>
          match r with
          | Ix_rebuilt_apply _ _ k _ _ => k
          | _ => IXI.call_k
          end))
    in Hre.
  vm_compute in Hre. discriminate Hre.
Qed.

Theorem example_apply_up_specialised_changes_call : example_apply_up_specialised_changes_call_statement.
Proof.
  split; [vm_compute; reflexivity |].
  unfold ix_e_apply. cbn [ix_rebuilds].
  intros (callee' & args' & _ & _ & Hre).
  apply
    (f_equal
       (fun r : ix_rebuilt =>
          match r with
          | Ix_rebuilt_apply _ _ k _ _ => k
          | _ => IXI.call_k
          end))
    in Hre.
  vm_compute in Hre. discriminate Hre.
Qed.

Theorem example_apply_cont_up_puts_handler_at_use : example_apply_cont_up_puts_handler_at_use_statement.
Proof.
  intros uenv k p handler a id H. split; [| reflexivity].
  cbn [ix_rebuilt_terminator ix_ac_k ix_ac_args]. unfold ix_apply_cont_at.
  unfold ix_inlinable in H. rewrite H. reflexivity.
Qed.

(* The body of a rebuilt Let. *)
Definition ix_let_body (r : ix_rebuilt) : ix_rebuilt :=
  match r with
  | Ix_rebuilt_let _ _ body => body
  | _ => r
  end.

Theorem example_apply_cont_up_entered_handler_is_owed : example_apply_cont_up_entered_handler_is_owed_statement.
Proof.
  split; [vm_compute; reflexivity |].
  unfold ix_e_let_cont_let, ix_k. cbn [ix_rebuilds].
  intros [H | [H | H]].
  - (* the body alone: the use is rebuilt as an Apply_cont *)
    destruct H as (s' & tenv' & body' & _ & _ & (args & _ & Hb) & Hre).
    subst body'. apply (f_equal ix_let_body) in Hre. vm_compute in Hre.
    discriminate Hre.
  - (* the handler kept: a Let_cont *)
    destruct H as (j & tenv' & handler' & body' & _ & _ & _ & Hre).
    discriminate Hre.
  - (* the handler put at the use: it is rebuilt for the handler *)
    destruct H
      as (a & tenv' & handler' & _ & (args & _ & Hh)
          & (s' & tenv'' & body' & _ & _ & (args1 & Hc & Hb) & Hre)).
    cbn [ix_ac_args ix_canonicals] in Hc.
    destruct (ix_canonical tenv'' (FlambdaIdentifiers.Var ix_y)) as [c1 |];
      [| discriminate Hc].
    injection Hc as Hc. subst args1. subst body'.
    apply (f_equal ix_let_body) in Hre. vm_compute in Hre.
    apply (f_equal ix_let_body) in Hre. cbn [ix_let_body] in Hre.
    rewrite <- Hre in Hh. vm_compute in Hh. discriminate Hh.
Qed.

Theorem example_run_let_static_returns : example_run_let_static_returns_statement.
Proof. split; vm_compute; reflexivity. Qed.

Theorem example_run_all_forms_returns : example_run_all_forms_returns_statement.
Proof. vm_compute. reflexivity. Qed.

Theorem example_runs_do_not_return : example_runs_do_not_return_statement.
Proof. repeat split; vm_compute; reflexivity. Qed.
