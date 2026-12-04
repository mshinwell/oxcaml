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

(* THE PLACE OF A CALL IN THE LIST OF RECORD, FOUND FAST. Nothing here
   needs review: no statement of a unit is here. The declared calls of a
   module of decl/ are a disjunction of entries (SimplifyDeclCallsSpec.v);
   [in_list] of SimplifyListTactics.v finds an entry by trying each in
   turn, which takes some minutes in a module of two thousand entries.
   Here the entries of the modules that the arithmetic of the naked
   integers calls are written as a list, the same entries in the same
   order (each lemma [entries_..._some] checks that the disjunction is
   the list's, by computation), and [in_list_at] takes the entry at a
   place that is given: a lookup in the list. *)

From Stdlib Require Import List.
From SimplifyPort Require Import Port_monad Kit_laws.
From SimplifyPortAgainstModel Require Import SimplifyCodesSpec SimplifyCodesDecl
  SimplifyStatesSpec SimplifyReachedSpec SimplifyReachedProofs
  SimplifyDeclCallsSpec SimplifyTextValuesSpec SimplifyTextCallsSpec
  SimplifyListTactics.
Import ListNotations.

(* SOME ENTRY OF A LIST OF ENTRIES is true of the call: the disjunction
   the list of calls of a module is written as, entry by entry. *)
Fixpoint some_entry (c : call) (l : list (call -> Prop)) : Prop :=
  match l with
  | [] => False
  | P :: r =>
      match r with
      | [] => P c
      | _ :: _ => P c \/ some_entry c r
      end
  end.

Lemma some_entry_nth (c : call) (l : list (call -> Prop)) (n : nat)
    (P : call -> Prop) :
  nth_error l n = Some P -> P c -> some_entry c l.
Proof.
  revert n. induction l as [ | Q r IH ]; intros n Hn HP.
  - destruct n; discriminate.
  - destruct n as [ | n ].
    + cbn in Hn. injection Hn as <-. destruct r; cbn; [ exact HP | ].
      left; exact HP.
    + cbn in Hn. destruct r as [ | Q' r' ].
      * destruct n; discriminate.
      * cbn. right. exact (IH n Hn HP).
Qed.

Definition entries_calls_Number_adjuncts : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.T.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.singleton
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Set_.to_string
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Set_.get_singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.choose
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.is_empty (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.cardinal (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.bindings (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.min_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.max_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.choose
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.choose_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.of_list
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.keys (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_tagged_immediates.Num.Map.data (dEl
         A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.T.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.choose
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Set_.get_singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.choose
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.is_empty (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.cardinal (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.bindings (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.min_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.max_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.choose (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.choose_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.of_list (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.keys (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.data (dEl A)
            p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.inter_domain_is_non_empty
              (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_tagged_immediates.Num.Pair.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.cross_product
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.mod_ (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_immediate
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_naked_float32
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_float
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int16
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int32
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.to_naked_int64
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.and_ (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.unsigned_div
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.unsigned_mod
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_left
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_right
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.swap_byte_endianness
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_tagged_immediates.unboxed_prover
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_tagged_immediates.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.T.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.equal (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.print (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.choose_opt
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Set_.union_list
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Set_.get_singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Map.Set_.choose
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.is_empty
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.cardinal
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.bindings
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.min_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.max_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.choose (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.choose_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.of_list
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.keys (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_naked_immediates.Num.Map.data (dEl
         A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.T.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.choose
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Set_.get_singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.min_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.max_elt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.choose
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.of_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.is_empty (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.cardinal (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.bindings (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.min_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.max_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.choose (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.choose_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.of_list (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.keys (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.data (dEl A)
            p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.inter_domain_is_non_empty
              (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_naked_immediates.Num.Pair.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.cross_product
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_immediate
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_naked_float32
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.unsigned_div
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.unsigned_mod
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_left
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_right
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.swap_byte_endianness
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_naked_immediates.unboxed_prover
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_naked_immediates.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.disjoint (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.diff (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.find (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.mem (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.remove (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.min_binding (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.min_binding_opt
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.max_binding (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.max_binding_opt
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.choose_opt (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.split (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.find (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Map.get_singleton (dEl
         A) p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.mem (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.add (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Set_.get_singleton
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.singleton
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.Pair.Map.Set_.to_string
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.is_empty (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.cardinal (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.bindings (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.min_binding
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.max_binding
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.choose (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.choose_opt
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.of_list (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.keys (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_float32s.Num.Pair.Map.data (dEl A) p))
    );
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_float32s.Num.Pair.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.cross_product (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_float32s.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.this_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.these_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_float32s.box (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.disjoint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.remove (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.min_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.min_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.max_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.max_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.choose_opt (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.split (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.find (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.find_opt (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Map.get_singleton (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.union (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.inter (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.equal (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.split (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.print (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.min_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.max_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.Pair.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.is_empty (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.cardinal (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.bindings (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.choose (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_floats.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_floats.Num.Pair.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.cross_product (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_floats.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.this_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.these_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_floats.box (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.disjoint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.diff_shared (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.compare (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.mem (dEl A) (F p) (S p)))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.singleton (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.remove (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.min_binding (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.min_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.max_binding (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.max_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.choose_opt (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.split (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.find (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.find_opt (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Map.get_singleton (dEl A) p))
    );
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.Pair.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.is_empty (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.cardinal (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.bindings (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.find (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int8s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int8s.Num.Pair.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.cross_product (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.unsigned_div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.unsigned_mod (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.shift_left (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.shift_right (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int8s.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.swap_byte_endianness p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.neg p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.Num.compare_unsigned (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int8s.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.disjoint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.remove (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.min_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.min_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.max_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.max_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.choose_opt (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.split (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.find (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.find_opt (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Map.get_singleton (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.union (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.inter (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.equal (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.split (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.print (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.min_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.max_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.Pair.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.is_empty (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.cardinal (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.bindings (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.choose (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int16s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int16s.Num.Pair.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.cross_product (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.unsigned_div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.unsigned_mod (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.shift_left (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.shift_right (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.swap_byte_endianness p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int16s.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int16s.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.disjoint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.remove (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.min_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.min_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.max_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.max_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.choose_opt (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.split (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.find (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.find_opt (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Map.get_singleton (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.union (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.inter (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.equal (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.split (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.print (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.min_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.max_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.Pair.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.is_empty (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.cardinal (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.bindings (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.choose (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int32s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int32s.Num.Pair.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.cross_product (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.unsigned_div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.unsigned_mod (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.shift_left (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.shift_right (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.swap_byte_endianness p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int32s.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.this_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.these_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int32s.box (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.remove (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.disjoint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.subset (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Map.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.remove (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.cardinal (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.bindings (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.min_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.min_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.max_binding (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.max_binding_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.choose_opt (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.split (dEl A) (F p)
         (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.find (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.find_opt (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.of_list (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Map.get_singleton (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.union (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.inter (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.equal (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.split (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.print (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.min_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.max_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.Pair.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.is_empty (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.mem (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.cardinal (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.bindings (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.choose (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_int64s.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_int64s.Num.Pair.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.cross_product (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.unsigned_div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.unsigned_mod (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.shift_left (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.shift_right (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.swap_byte_endianness p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_int64s.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.this_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.these_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_int64s.box (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.T.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.hash p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.remove (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.subset (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.split (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.find (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Set_.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.min_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.max_elt_opt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Map.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.is_empty (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.mem (dEl A) (F p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.cardinal (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.bindings (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.min_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.max_binding (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.choose (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.choose_opt (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.find (dEl A) (F
         p) (S
         p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.of_list (dEl A) p))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.keys (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.data (dEl A) p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Map.get_singleton
         (dEl A)
         p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.T.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.T.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.hash p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.elements p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.min_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.min_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.max_elt p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.max_elt_opt
      p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.choose_opt p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.to_string p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Set_.union_list p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Set_.get_singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.is_empty
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.mem
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.add
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.singleton
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.remove
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.inter
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.disjoint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff_sharing
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.diff_shared
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.compare
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.equal
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.subset
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.cardinal
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.elements
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.min_elt
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.min_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.max_elt
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.max_elt_opt
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.choose_opt
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.split
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.find
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.Pair.Map.Set_.of_list
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.print
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.to_string
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.union_list
           p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.Pair.Map.Set_.get_singleton
           p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.is_empty
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.mem (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.add (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.singleton (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.remove (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.union_left_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.union_right_biased (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.cardinal
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.bindings
         (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.min_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.min_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.max_binding (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.max_binding_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.choose (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.choose_opt (dEl A)
            p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.split (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find_opt (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.find_or_null (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.of_list (dEl
         A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.keys (dEl A)
         p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D125.For_nativeints.Num.Pair.Map.data (dEl A)
         p)));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.subset_domain (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A B : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.diff_domains (dEl A) (dEl B)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.inter_domain_is_non_empty (dEl A)
            (F p)
            (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D125.For_nativeints.Num.Pair.Map.get_singleton (dEl A)
            p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.cross_product
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.minus_one p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.sub (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.mul (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.div (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.mod_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_const p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.to_immediate
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.to_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.to_naked_nativeint
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.and_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.or_ (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.xor (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.not_ p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.unsigned_div
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.unsigned_mod
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.shift_left (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.shift_right (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.shift_right_logical
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.swap_byte_endianness p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.Num.neg p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D125.For_nativeints.Num.compare_unsigned
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.unboxed_prover (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.this_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.these_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.term_unboxed p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.this_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.these_boxed (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D125.For_nativeints.box (F p) (S p)))
].

Lemma entries_calls_Number_adjuncts_some (c : call) :
  calls_Number_adjuncts c = some_entry c entries_calls_Number_adjuncts.
Proof. reflexivity. Qed.

Definition entries_calls_Downwards_acc : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.create (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.denv p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_denv (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.flow_acc p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_flow_acc (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.record_continuation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.record_continuation_use
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.delete_continuation_uses (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.get_typing_env_no_more_than_one_use
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.num_continuation_uses (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.all_continuations_used p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.continuation_uses_env p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_continuation_uses_env (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.demote_exn_handler (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.demoted_exn_handlers p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.code_age_relation p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_code_age_relation (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.typing_env p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_variable (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.no_lifted_constants p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.add_to_lifted_constant_accumulator
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.get_lifted_constants p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.get_and_clear_lifted_constants p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.clear_lifted_constants p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.set_lifted_constants (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.find_shareable_constant (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.consider_constant_for_sharing
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_shareable_constants (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.shareable_constants p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_use_of_value_slot (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.used_value_slots p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_used_value_slots (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_code_ids_to_remember (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.code_ids_to_remember p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_code_ids_to_remember (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_code_ids_to_never_delete (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.code_ids_to_never_delete p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_code_ids_to_never_delete (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_code_ids_never_simplified (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.code_ids_never_simplified p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_code_ids_never_simplified (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.are_rebuilding_terms p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.slot_offsets p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_slot_offsets (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.merge_debuginfo_rewrite
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.find_debuginfo_rewrite (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.are_lifting_conts p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.with_are_lifting_conts (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.get_and_clear_lifted_continuations p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.add_lifted_continuation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.get_continuation_lifting_budget p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.reset_continuation_lifting_budget p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.with_continuation_lifting_budget
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.decrease_continuation_lifting_budget
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.prepare_for_speculative_inlining p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.continuations_to_specialize p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.add_continuation_to_specialize (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D55.specialization_map p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D55.add_specialization
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)))
].

Lemma entries_calls_Downwards_acc_some (c : call) :
  calls_Downwards_acc c = some_entry c entries_calls_Downwards_acc.
Proof. reflexivity. Qed.

Definition entries_calls_Downwards_env : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.all_code p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.machine_width p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.resolver (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.propagating_float_consts p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.at_unit_toplevel p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_at_unit_toplevel_state (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.is_defined_at_toplevel (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_symbol_projection
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_symbol_projection (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.unit_toplevel_return_continuation p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.unit_toplevel_exn_continuation p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.unit_toplevel_alloc_region p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.increment_continuation_scope p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.bump_current_level_scope p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.get_continuation_scope p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.typing_env p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.define_continuations
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.define_variable (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.define_extra_variable
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.add_name (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.add_variable (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_equation_on_variable
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.mem_variable (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.add_symbol (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.define_symbol (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.mem_symbol (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_symbol (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_equation_on_symbol
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.define_name (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.define_name_if_undefined
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_equation_on_name
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.define_parameters (F (F p)) (S (F p)) (S
      p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_parameters
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_parameters_with_unknown_types
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.mark_parameters_as_toplevel (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.extend_typing_environment (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.with_typing_env (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.check_simple_is_bound (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.define_code (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.mem_code (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_code_exn (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_code_metadata_exn (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_inlined_debuginfo (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.merge_inlined_debuginfo_and_forward_inlined_attribute
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.add_inlined_debuginfo (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.round p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_inlining_state (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.get_inlining_state p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_cse
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_cse (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.find_comparison_result (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.cse p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.comparison_results p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.with_cse (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.set_do_not_rebuild_terms_and_disable_inlining
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_disable_inlining (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.disable_inlining p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.disable_partial_application_stub_generation
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.inlined_attribute_to_forward p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.enter_set_of_closures p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.enter_stub_function p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_rebuild_terms p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.are_rebuilding_terms p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.enter_closure
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.closure_info p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.inlining_arguments p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_inlining_arguments (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.enter_inlined_apply
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.generate_phantom_lets p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.inlining_history_tracker p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_inlining_history_tracker (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.relative_history p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.loopify_state p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_loopify_state (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.with_code_age_relation (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.defined_variables_by_scope p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.enter_continuation_handler (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.add_lifted_constant_state
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.variables_defined_in_current_continuation
      p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.cost_of_lifting_continuations_out_of_current_one
           p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.add_lifting_cost (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.must_inline p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.replay_history p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.with_replay_history (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D56.record_inlining_decision
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.with_join_analysis (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.join_analysis p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.specialization_cost p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.denv_for_lifted_continuation (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.has_seen_a_non_liftable_continuation p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.set_has_seen_a_non_liftable_continuation p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.is_cold p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D56.mark_as_cold p))
].

Lemma entries_calls_Downwards_env_some (c : call) :
  calls_Downwards_env c = some_entry c entries_calls_Downwards_env.
Proof. reflexivity. Qed.

Definition entries_calls_Simple : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.compare (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.is_empty p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.mem (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.add (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.union (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.diff (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.cardinal p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.choose p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.Set_.get_singleton p));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.is_empty (dEl A) p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.mem (dEl A) (F p) (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.add (dEl A) (F (F p)) (S (F p)) (S p)))
    );
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find (dEl A) (F p) (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find_opt (dEl A) (F p) (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.find_or_null (dEl A) (F p) (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D165.Map.keys (dEl A) p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.name p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.var p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.symbol p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.coercion p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.with_coercion (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.free_names p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.apply_coercion_exn (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.without_coercion p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.must_be_var p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.must_be_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.const_int p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.untagged_const_bool (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.untagged_const_true p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.untagged_const_false p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.const_zero p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.untagged_const_int p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.const_unit p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D165.const_int_of_kind
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.is_const p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.List.free_names p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.List.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.With_debuginfo.create (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.With_debuginfo.simple p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.With_debuginfo.dbg p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D165.With_debuginfo.free_names p))
].

Lemma entries_calls_Simple_some (c : call) :
  calls_Simple c = some_entry c entries_calls_Simple.
Proof. reflexivity. Qed.

Definition entries_calls_Flambda2_types : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.arity_of_list p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Code_age_relation.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Code_age_relation.get_older_version_of
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.has_equation
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_or_replace_equation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_is_int_relation
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.add_get_tag_relation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env_extension.disjoint_union
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.machine_width p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.closure_env p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.resolver (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.code_age_relation_resolver
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.current_scope p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.increment_scope p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_definition
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_definitions_of_params
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_symbol_definition
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_symbol_projection
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.find_symbol_projection
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_equation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_is_null_relation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_is_int_relation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_get_tag_relation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.mem (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.mem_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.find (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.find_params (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.add_env_extension (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_env_extension_with_extra_variables
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.get_canonical_simple_exn
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.type_simple_in_term_exn
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.get_alias_then_canonical_simple_exn
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.code_age_relation p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.with_code_age_relation
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.add_to_code_age_relation
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.free_names_transitive
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.bump_current_level_scope p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.stable_compare_simples
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.get_singleton p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.find_best p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.inter (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.Alias_set.singleton p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.Typing_env.aliases_of_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Typing_env.notify_test_observer (F p) (S
      p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_shape (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun p => @D65.Join_analysis.print (dEl A) (F p) (S p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          @D65.Join_analysis.simple_refined_at_join (dEl A)
            (F (F p))
            (S (F p))
            (S p))));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.cut_and_n_way_join
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Function_type.create (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Function_type.code_id p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Function_type.rec_info p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.Closures_entry.value_slot_types p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.make_suitable_for_environment
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.type_is_useful (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.bottom p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.unknown p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.unknown_with_subkind
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.any_tagged_bool p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.any_naked_bool p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_tagged_immediate p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_float32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_float (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_int32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_int64 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_nativeint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_vec128 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_vec256 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_vec512 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_boxed_mask (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_tagged_immediates p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_boxed_float32s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_boxed_floats (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_boxed_int32s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_boxed_int64s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_boxed_nativeints (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_immediate p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_float32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_float p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_int8 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_int16 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_int32 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_int64 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_nativeint p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_vec128 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_vec256 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_vec512 p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_naked_mask p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_rec_info p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_immediates p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_float32s p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_floats p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_int8s p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_int16s p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_int32s p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_int64s p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.these_naked_nativeints p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_float32_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_float_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_int32_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_int64_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_nativeint_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_vec128_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_vec256_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_vec512_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.boxed_mask_alias_to (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_float32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_float (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_int32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_int64 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_nativeint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_vec128 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_vec256 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_vec512 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.box_mask (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.tagged_immediate_alias_to p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.tag_immediate p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.immutable_block
           (F (F (F (F (F p)))))
           (S (F (F (F (F p)))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.immutable_block_with_size_at_least
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.mutable_block p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.variant
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.this_immutable_string p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.exactly_this_closure
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_these_function_slots
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_this_value_slot
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.closure_with_at_least_these_value_slots
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.array_of_length (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.mutable_array (F (F p)) (S (F p)) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.immutable_array
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.alias_type_of (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.kind p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.unknown_types_from_arity
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.is_unknown (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.is_unknown_maybe_null (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.is_alias_to_a_symbol p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_equals_tagged_immediates (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_equals_tagged_immediates (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_immediates (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_float32s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_floats (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_int8s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_int16s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_int32s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_int64s (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_naked_nativeints (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_variant_like (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_variant_like (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.prove_is_a_boxed_or_tagged_number
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_tagged_immediate (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_float32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_float (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_int32 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_int64 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_nativeint (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec128 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec256 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_vec512 (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_a_boxed_mask (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.prove_is_or_is_not_a_boxed_float
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_unique_tag_and_size (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.prove_unique_fully_constructed_immutable_heap_block
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_int (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_not_a_pointer (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_is_flat_float_array (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_is_non_empty_naked_number_array
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_immediates_array (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_is_immutable_array (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_is_immutable_array (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_single_closures_entry (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_single_closures_entry (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_code_ids (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_strings (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.prove_strings (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_tagging_of_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_float32_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_float_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_int32_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_int64_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_nativeint_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec128_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec256_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_vec512_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_boxed_mask_containing_simple
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_block_field_simple
           (F (F (F (F p))))
           (S (F (F (F p))))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_project_value_slot_simple
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.meet_project_function_slot_simple
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.meet_rec_info (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.prove_alloc_mode_of_boxed_number
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.prove_physical_equality
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D65.never_holds_locally_allocated_values
           (F p)
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D65.remove_outermost_alias (F p) (S p)))
].

Lemma entries_calls_Flambda2_types_some (c : call) :
  calls_Flambda2_types c = some_entry c entries_calls_Flambda2_types.
Proof. reflexivity. Qed.

Definition entries_calls_Flambda_kind : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Naked_number_kind.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.naked_number p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.is_value p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Mixed_block_shape.field_kinds p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Mixed_block_shape.value_prefix_size p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Mixed_block_shape.flat_suffix p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Mixed_block_shape.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Block_shape.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Block_shape.element_kind (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Standard_int.to_kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Standard_int.print_lowercase (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Boxable_number.unboxed_kind p));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         D71.With_subkind.create
           (F (F p))
           (S (F p))
           (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.anything p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.non_null_value_subkind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.has_useful_subkind_info p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.of_naked_number_kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.equal (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.With_subkind.print (F p) (S p)));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Flat_suffix_element.kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Standard_int_or_float.to_kind p));
  (fun c : call =>
     c = mk_call _ _ (fun p => D71.Standard_int_or_float.equal (F p) (S p)))
].

Lemma entries_calls_Flambda_kind_some (c : call) :
  calls_Flambda_kind c = some_entry c entries_calls_Flambda_kind.
Proof. reflexivity. Qed.

Definition entries_values_Flambda2_types : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.Code_age_relation.empty)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.Typing_env_extension.empty)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret
         (@D65.Join_analysis.Not_refined_at_join (dEl A)))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Join_analysis.Invariant_in_all_uses (dEl A)
            p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.Join_analysis.simple_refined_at_join_ (dEl A) =>
          ret (match r with
               | D65.Join_analysis.Invariant_in_all_uses x1 => Some x1
               | _ => None
               end))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Join_analysis.Variable_refined_at_these_uses (dEl A)
            p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.Join_analysis.simple_refined_at_join_ (dEl A) =>
          ret (match r with
               | D65.Join_analysis.Variable_refined_at_these_uses x1 => Some
                   x1
               | _ => None
               end))));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Join_analysis.Simples_at_join.At_normal_mode
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.Join_analysis.Simples_at_join.definition_at_use =>
         ret (match r with
              | D65.Join_analysis.Simples_at_join.At_normal_mode x1 => Some x1
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Everything_not_in
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_erase =>
         ret (match r with
              | D65.Everything_not_in x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.All_variables_except
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_erase =>
         ret (match r with
              | D65.All_variables_except x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_value)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_tagged_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_tagged_immediate_or_null)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D65.any_region)));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Known_result (dEl A)
            p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.meet_shortcut (dEl A) =>
          ret (match r with
               | D65.Known_result x1 => Some x1
               | _ => None
               end))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Need_meet (dEl A)))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Invalid (dEl A)))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun p =>
          ret (@D65.Proved (dEl A)
            p))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _
       (fun r : D65.proof_of_property (dEl A) =>
          ret (match r with
               | D65.Proved x1 => Some x1
               | _ => None
               end))));
  (fun c : call =>
     (exists (A : dcode),
     c = mk_call _ _ (fun _ : unit => ret (@D65.Unknown (dEl A)))));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (D65.Build_variant_like_proof
           (F p)
           (S p))));
  (fun c : call =>
     c = mk_call _ _ (fun r : D65.variant_like_proof => ret (D65.const_ctors
      r)));
  (fun c : call =>
     c = mk_call _ _ (fun r : D65.variant_like_proof => ret
      (D65.non_const_ctors_with_sizes r)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed
           (F (F p))
           (S (F p))
           (S p))));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.boxed_or_tagged_number =>
         ret (match r with
              | D65.Boxed x1 x2 x3 => Some (x1, x2, x3)
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D65.Tagged_immediate)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_block
           (F (F (F p)))
           (S (F (F p)))
           (S (F p))
           (S p))));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_block x1 x2 x3 x4 => Some (x1, x2, x3, x4)
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_float32
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_float32 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_float
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_float x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_int32
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_int32 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_int64
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_int64 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_nativeint
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_nativeint x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec128
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec128 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec256
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec256 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_vec512
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_vec512 x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Boxed_mask
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Boxed_mask x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_float32_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_float32_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_float_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_float_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int8_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int8_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int16_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int16_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int32_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int32_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_int64_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_int64_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_nativeint_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_nativeint_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec128_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec128_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec256_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec256_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_vec512_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_vec512_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_mask_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_mask_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Immutable_value_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Immutable_value_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Empty_array
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.to_lift =>
         ret (match r with
              | D65.Empty_array x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Lift
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.reification_result =>
         ret (match r with
              | D65.Lift x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D65.Simple
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D65.reification_result =>
         ret (match r with
              | D65.Simple x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D65.Cannot_reify)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D65.Invalid_)))
].

Lemma entries_values_Flambda2_types_some (c : call) :
  values_Flambda2_types c = some_entry c entries_values_Flambda2_types.
Proof. reflexivity. Qed.

Definition entries_values_Flambda_kind : list (call -> Prop) := [
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Naked_number_kind.Naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec128)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec256)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Naked_number_kind.Naked_vec512)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Naked_number_kind.Naked_mask)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Value)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D71.Naked_number
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D71.t =>
         ret (match r with
              | D71.Naked_number x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Region)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Rec_info)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.value)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec128)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec256)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_vec512)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.naked_mask)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.region)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.rec_info)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Scannable_block_shape.Value_only)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D71.Scannable_block_shape.Mixed_record
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D71.Scannable_block_shape.t =>
         ret (match r with
              | D71.Scannable_block_shape.Mixed_record x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D71.Block_shape.Scannable
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D71.Block_shape.t =>
         ret (match r with
              | D71.Block_shape.Scannable x1 => Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Block_shape.Float_record)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int.Tagged_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Standard_int.Naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Boxable_number.Naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec128)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec256)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_vec512)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (@D71.Boxable_number.Naked_mask)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Nullable.Nullable)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Nullable.Non_nullable)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Anything)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec128)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec256)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_vec512)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Boxed_mask)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Tagged_immediate)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D71.With_subkind.Non_null_value_subkind.Variant
           (F p)
           (S p))));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D71.With_subkind.Non_null_value_subkind.t =>
         ret (match r with
              | D71.With_subkind.Non_null_value_subkind.Variant x1 x2 => Some
                  (x1, x2)
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _
      (fun p =>
         ret (@D71.With_subkind.Non_null_value_subkind.Float_block
           p)));
  (fun c : call =>
     c = mk_call _ _
      (fun r : D71.With_subkind.Non_null_value_subkind.t =>
         ret (match r with
              | D71.With_subkind.Non_null_value_subkind.Float_block x1 =>
                  Some x1
              | _ => None
              end)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Float_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Immediate_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Value_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Generic_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_float32_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int8_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Untagged_int16_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_int32_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_int64_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_nativeint_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec128_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec256_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_vec512_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_mask_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.With_subkind.Non_null_value_subkind.Unboxed_product_array)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.any_value)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_nativeint)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec128)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec256)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_vec512)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.naked_mask)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.region)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret (D71.With_subkind.rec_info)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Tagged_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_immediate)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_float32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_float)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int8)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int16)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int32)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_int64)));
  (fun c : call =>
     c = mk_call _ _ (fun _ : unit => ret
      (@D71.Standard_int_or_float.Naked_nativeint)))
].

Lemma entries_values_Flambda_kind_some (c : call) :
  values_Flambda_kind c = some_entry c entries_values_Flambda_kind.
Proof. reflexivity. Qed.


(* THE PLACE OF A CALL IN THE LIST: in the part [P] of the declared
   calls (or values), at the place [n] of its entries. *)
Ltac in_part_at P eqP n :=
  repeat match goal with
         | |- P _ \/ _ => left
         | |- _ \/ _ => right
         end;
  rewrite eqP; eapply (some_entry_nth _ _ n);
  [ reflexivity | cbv beta; is_entry ].

Ltac in_list_at P eqP n :=
  unfold list_of_record; left; unfold decl_calls; in_part_at P eqP n.

Ltac in_values_at P eqP n :=
  unfold list_of_record; right; left; unfold decl_values;
  in_part_at P eqP n.
