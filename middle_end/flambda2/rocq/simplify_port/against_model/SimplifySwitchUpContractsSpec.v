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


(* THE CONTRACTS OF THE WAY UP OF A [Switch]: the claims about the
   compiler that the theorem about [rebuild_switch] of Simplify takes
   beyond the groups of the way up of an [Apply_cont]
   (SimplifyExprUpContractsSpec.v) and of SimplifySwitchContractsSpec.v,
   which it does not change. ONE READING more, of a set of
   [Apply_cont]s, and ONE NEW GROUP, [switches_up], of claims in the
   forms of those files: a declared function runs as its Rocq text
   ([runs_as_text], or [runs_related] where the two answers are of two
   types); a getter or a creator answers the parts that the readings
   give.

   A TEST OUTSIDE THIS TREE ran 22 of the 23 fields ([ac_trap_action]
   is true by its reading and not run), on its inputs, under one OCaml
   state, the extraction of the Rocq text trusted: none was false. What
   the runs do not see: an accumulator that does not rebuild terms (none
   was made); the flow result of an upwards accumulator (a placeholder);
   the inside of a function value (not compared); the wrappers of
   [EB.rewrite_switch_arm] (compared only by their free names and
   cost); more than 4 upwards environments for the fields other than
   [text_eb_rewrite_switch_arm]; the model's side of
   [switch_free_names]; and, of the fields of [List], the ORDER and the
   number of the calls of the function, of which they say nothing (in
   the runs that returned, one call for each element, from the first).
   THE PROOF DOES NOT NEED THAT ORDER: it uses only that each element of
   an answer is an answer of the function at its place, and of
   [List.for_all] that each element had the answer [true]. A test is
   not a proof; the line "Tested" of a field gives its count.

   A FIELD MENDED. [ac_set_add], as it stood from the commit "Flambda 2
   Rocq: Simplify: the way up of a Switch: one theorem", was FALSE of
   the compiler where the set holds a member that compares equal to the
   one added and differs from it only in a field of the debugging
   information that the comparison ignores (dinfo_scopes,
   dinfo_function_symbol): the set's [add] then keeps the member held,
   and the one added is not in the set that it answers. The field now
   says three things of that set: it keeps every member, adds none but
   the one given, and holds one with the parts of the one given. The
   theorems that took it, [rebuild_switch_up], [rebuild_switch_stay]
   and [rebuild_switch_kept], keep this premise as it was: the same
   group with this field mended; its other fields remain assumed. Their
   proofs read the [Apply_cont]s of the arms by their parts.

   A CONTRACT IS ASSUMED, NOT PROVED. Each field has one line of what
   it says and one line of evidence that begins ASSUMED. The lines of
   the OCaml original are under middle_end/flambda2/ of the tree, those
   of the Rocq text of Simplify under its folder.

   The lines of the compiler that it names as read are named, and none
   is taken.

   This file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Expr_builder.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Are_rebuilding_terms Branch_annotations Code_size Continuation Debuginfo
  Expr_builder Flambda Flambda_arity List Option Rebuilt_expr
  Removed_operations Simple Switch_arm Target_ocaml_int Upwards_acc.
From SimplifyPortAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifySwitchReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given and what is defined                                     *)
(* ======================================================================== *)

(* A set of [Apply_cont]s of the compiler, as the list of what it holds.
   A reading that does not list what the set holds can make the claims
   of [add] and [get_singleton] false. *)
Record switch_up_readings : Type := {
  set_elems :
    SimplifyPort.decl.Apply_cont_expr.Set_.t ->
    list SimplifyPort.decl.Apply_cont_expr.t
}.

(* A declared function and its text, whose answers are of two types
   that [rel] relates: where the declared function returns, its text
   returns on the same run, with the same fuel and state, the same
   state after, and an answer that [rel] relates. IT IS ONE WAY: it
   says nothing where the declared function raises or runs out of
   fuel, and it is not an equivalence of all outcomes. *)
Definition runs_related {A C : Type} (m : M A) (rel : A -> C -> Prop)
    (text : M C) : Prop :=
  forall (n : nat) (s : ocaml_state),
    match run m n s with
    | Returned a s' =>
      exists c : C, run text n s = Returned c s' /\ rel a c
    | _ => True
    end.

(* The answers of [EB.rewrite_switch_arm] of the declaration and of its
   text: the same constructor, with the same message or [Apply_cont];
   the wrappers are not read. *)
Definition switch_arm_result_rel
    (r : SimplifyPort.decl.Expr_builder.rewrite_switch_arm_result)
    (r_t : SimplifyPort.Expr_builder.rewrite_switch_arm_result) : Prop :=
  match r, r_t with
  | SimplifyPort.decl.Expr_builder.Invalid_ m,
    SimplifyPort.Expr_builder.Invalid__ m' => m = m'
  | SimplifyPort.decl.Expr_builder.Apply_cont_ a,
    SimplifyPort.Expr_builder.Apply_cont___ a' => a = a'
  | SimplifyPort.decl.Expr_builder.New_wrapper _,
    SimplifyPort.Expr_builder.New_wrapper_ _ => True
  | _, _ => False
  end.

(* [a] is an answer of [m]: a run of [m] returns it. *)
Definition answer_of {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state), run m n s = Returned a s'.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record switches_up (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings) : Prop := {
  (* [EB.rewrite_switch_arm] runs as its text. *)
  (* ASSUMED. Text: Expr_builder.v 1079 to 1093 (with 896 to 1068); the
     original: simplify/expr_builder.ml 748 to 757 (with 621 to 741).
     The wrappers are of two types and are not read.
     Tested outside this tree, one way: 8720 inputs hold, none against
     it (where the compiler did not return, in 5680, nothing is
     claimed); the wrappers are compared only by the free names and
     the cost of their handler. *)
  text_eb_rewrite_switch_arm :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (id : SimplifyPort.decl.Apply_cont_rewrite_id.t)
      (arity : SimplifyPort.decl.Flambda_arity.t_Unarized),
      runs_related
        (SimplifyPort.decl.Expr_builder.rewrite_switch_arm uacc ac id arity)
        switch_arm_result_rel
        (SimplifyPort.Expr_builder.rewrite_switch_arm uacc ac id arity);
  (* [EB.create_switch] runs as its text. *)
  (* ASSUMED. Text: Expr_builder.v 626 to 692; the original:
     simplify/expr_builder.ml 458 to 503.
     Tested outside this tree: 720 inputs, none against it. *)
  text_eb_create_switch :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (dbg : SimplifyPort.decl.Debuginfo.t)
      (scrutinee : SimplifyPort.decl.Simple.t)
      (arms : SimplifyPort.decl.Target_ocaml_int.Map.t
                SimplifyPort.decl.Switch_arm.t),
      runs_as_text
        (SimplifyPort.decl.Expr_builder.create_switch uacc dbg scrutinee arms)
        (fun p => p)
        (SimplifyPort.Expr_builder.create_switch uacc dbg scrutinee arms);
  (* [EB.bind_let_conts] with no new continuation answers the
     accumulator and the term given. *)
  (* ASSUMED. Read: simplify/expr_builder.ml 533 to 535 (a fold over
     the list; Expr_builder.v 736 to 744).
     Tested outside this tree: 45 inputs, none against it. *)
  eb_bind_let_conts_nil :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t)
      (body : SimplifyPort.decl.Rebuilt_expr.t),
      if_returns (SimplifyPort.decl.Expr_builder.bind_let_conts uacc body [])
        (fun p => p = (uacc, body));
  (* [UA.notify_added], [UA.notify_removed] and [UA.are_rebuilding_terms]
     run as their texts. *)
  (* ASSUMED. Text: env/Upwards_acc.v 299 to 308 and 152 to 154; the
     original: simplify/env/upwards_acc.ml 145 to 151 and 95.
     Tested outside this tree: [notify_added] and [notify_removed] 75
     inputs each, [are_rebuilding_terms] 15, none against them; every
     accumulator tried rebuilds terms. *)
  text_ua_notify_added :
    forall (cs : SimplifyPort.decl.Code_size.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.notify_added cs uacc)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.notify_added cs (ua_text X uacc));
  text_ua_notify_removed :
    forall (op : SimplifyPort.decl.Removed_operations.t)
      (uacc : SimplifyPort.decl.Upwards_acc.t),
      runs_as_text (SimplifyPort.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (SimplifyPort.env.Upwards_acc.notify_removed op (ua_text X uacc));
  text_ua_are_rebuilding_terms :
    forall uacc : SimplifyPort.decl.Upwards_acc.t,
      runs_as_text (SimplifyPort.decl.Upwards_acc.are_rebuilding_terms uacc)
        (fun a => a)
        (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc));
  (* [with_continuation] puts the continuation given in the place of the
     [Apply_cont]'s, its other parts kept. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (with_continuation).
     Tested outside this tree: 150 inputs, none against it. *)
  ac_with_continuation :
    forall (ac : SimplifyPort.decl.Apply_cont_expr.t)
      (k : SimplifyPort.decl.Continuation.t),
      if_returns
        (SimplifyPort.decl.Flambda.Import_.Apply_cont.with_continuation ac k)
        (fun ac' =>
           ac_parts X ac'
           = (k, snd (fst (ac_parts X ac)), snd (ac_parts X ac)));
  (* [trap_action] answers the trap action of the parts. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (trap_action).
     Not run outside this tree: true by the test's reading (the getter
     is the one that its reading uses). *)
  ac_trap_action :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.trap_action ac)
        (fun t => t = snd (ac_parts X ac));
  (* [is_goto] answers [true] only of an [Apply_cont] with no argument
     and no trap action. *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml (is_goto).
     Tested outside this tree: 50 inputs, none against it. *)
  ac_is_goto :
    forall ac : SimplifyPort.decl.Apply_cont_expr.t,
      if_returns (SimplifyPort.decl.Flambda.Apply_cont.is_goto ac)
        (fun b =>
           b = true ->
           snd (fst (ac_parts X ac)) = [] /\ snd (ac_parts X ac) = None);
  (* [Switch_arm.create] makes an arm of the [Apply_cont] given. *)
  (* ASSUMED. Read: terms/switch_arm.ml 35 to 37.
     Tested outside this tree: 50 inputs, none against it. *)
  switch_arm_create :
    forall (ann : SimplifyPort.decl.Branch_annotations.t)
      (ac : SimplifyPort.decl.Apply_cont_expr.t),
      if_returns (SimplifyPort.decl.Switch_arm.create ann ac)
        (fun arm => arm_action S arm = ac);
  (* [Option.is_some] answers whether there is a value. *)
  (* ASSUMED. Read: stdlib/option.ml (is_some).
     Tested outside this tree: 5 inputs, none against it. *)
  option_is_some :
    forall (A : Type) (o : option A),
      if_returns (SimplifyPort.decl.Option.is_some o)
        (fun b => b = match o with Some _ => true | None => false end);
  (* [Continuation.equal] answers whether the two are one. *)
  (* ASSUMED. Read: identifiers/int_ids.ml (a continuation is a number;
     equal is that of the numbers).
     Tested outside this tree: 36 inputs, none against it. *)
  continuation_equal :
    forall k k' : SimplifyPort.decl.Continuation.t,
      if_returns (SimplifyPort.decl.Continuation.equal k k')
        (fun b => b = true <-> k = k');
  (* The sets of [Apply_cont]s: [empty] holds none. [add] keeps every
     member, adds no member but the one given, and the set that it
     answers holds one with the parts of the one given ([ac_parts]: the
     continuation, the arguments, the trap action): the one given, or
     one that the set held already and that the compiler's [compare]
     answers 0 for, which may differ from it in the debugging
     information that [compare] ignores. Where [get_singleton] answers
     [Some a], every member that the set is read to hold is [a] (not
     that [a] is a member, nor that the set is not empty, nor that it
     has no duplicate). *)
  (* ASSUMED. Read: terms/apply_cont_expr.ml 31 and 89 to 100 (the sets
     of Container_types.Make; [compare]: the continuation, the
     arguments, the trap action, then Debuginfo.compare, which does not
     compare dinfo_scopes nor dinfo_function_symbol, lambda/debuginfo.ml
     243 to 263); algorithms/container_types.ml 268 to 313 (Make_set:
     the set of the stdlib's Set.Make; get_singleton 299 to 313);
     stdlib/set.ml 136 to 146 (add answers the set given where it holds
     a member that compares 0) and 186 to 189 and 433 (choose_opt).
     AS FIRST LANDED, [ac_set_add] said that the set answered holds the
     one given: false of the compiler where the set holds a member that
     compares 0 to it and differs in a field of the debugging
     information that [compare] ignores (add then keeps the member
     held), and its line of evidence cited lines 228 to 233 of
     container_types.ml, which are those of the maps.
     Tested outside this tree, as first stated: [empty] 1 input, [add]
     65, [get_singleton] 70, none against them; no input of [add] had a
     member that compares 0 to the one given and differs from it.
     Tested outside this tree, as mended (test 88, on the compiler
     only: there is no Rocq text of the set to run): 48 adds of an
     [Apply_cont] to a set that holds one that compares 0 to it and
     differs from it only in dinfo_function_symbol (24) or dinfo_scopes
     (24), and the 65 inputs above: the field holds on all 113; the
     field as first stated fails on the 48. *)
  ac_set_empty : set_elems SU SimplifyPort.decl.Apply_cont_expr.Set_.empty = [];
  ac_set_add :
    forall (a : SimplifyPort.decl.Apply_cont_expr.t)
      (s : SimplifyPort.decl.Apply_cont_expr.Set_.t),
      if_returns (SimplifyPort.decl.Apply_cont_expr.Set_.add a s)
        (fun s' =>
           (forall b, In b (set_elems SU s) -> In b (set_elems SU s'))
           /\ (forall b,
                 In b (set_elems SU s') -> b = a \/ In b (set_elems SU s))
           /\ exists a',
                In a' (set_elems SU s') /\ ac_parts X a' = ac_parts X a);
  ac_set_get_singleton :
    forall s : SimplifyPort.decl.Apply_cont_expr.Set_.t,
      if_returns (SimplifyPort.decl.Apply_cont_expr.Set_.get_singleton s)
        (fun o =>
           match o with
           | Some a => forall b, In b (set_elems SU s) -> b = a
           | None => True
           end);
  (* [Switch.create] makes a [Switch] of the scrutinee and the arms
     given. *)
  (* ASSUMED. Read: terms/switch_expr.ml (create).
     Tested outside this tree: 48 inputs, none against it. *)
  switch_create :
    forall (dbg : SimplifyPort.decl.Debuginfo.t)
      (scrutinee : SimplifyPort.decl.Simple.t)
      (arms : SimplifyPort.decl.Target_ocaml_int.Map.t
                SimplifyPort.decl.Switch_arm.t),
      if_returns (SimplifyPort.decl.Flambda.Import_.Switch.create dbg scrutinee
                    arms)
        (fun sw => switch_parts S sw = (scrutinee, arms));
  (* The free names of a [Switch] that reads read as those of the
     model's. *)
  (* ASSUMED. Read: terms/switch_expr.ml (free_names: the scrutinee and
     each arm's [Apply_cont]).
     Tested outside this tree: 48 inputs, none against it, on the
     compiler's side only (the reading of a simple and [names_read]
     are not used). *)
  switch_free_names :
    forall (sw : SimplifyPort.decl.Flambda.Switch.t)
      (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont)),
      switch_reads R X S sw s_m arms_m ->
      if_returns (SimplifyPort.decl.Flambda.Import_.Switch.free_names sw)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_expr
                (FlambdaModel.Switch s_m arms_m)));
  (* [RE.create_switch], where terms are rebuilt, makes the term of the
     [Switch] given. *)
  (* ASSUMED. Read: simplify/rebuilt_expr.ml (create_switch).
     Tested outside this tree: 96 inputs, none against it, all where
     terms are rebuilt. *)
  re_create_switch :
    forall (art : SimplifyPort.decl.Are_rebuilding_terms.t) (is_cold : bool)
      (sw : SimplifyPort.decl.Flambda.Switch.t) (s_m : FlambdaModel.simple)
      (arms_m : list (Z * FlambdaModel.apply_cont)),
      if_returns (SimplifyPort.decl.Are_rebuilding_terms.do_rebuild_terms art)
        (fun b => b = true) ->
      switch_reads R X S sw s_m arms_m ->
      if_returns (SimplifyPort.decl.Rebuilt_expr.create_switch art is_cold sw)
        (fun re => rebuilt_reads X re (FlambdaModel.Switch s_m arms_m))
  ;
  (* [List.map] calls the function on each element: each element of the
     answer is an answer of the function on the element at its place. *)
  (* ASSUMED. Read: stdlib/list.ml (map).
     Tested outside this tree: 42 inputs, none against it (it returned
     in 36; in 6 the function raised). *)
  list_map_answers :
    forall (A B : Type) (f : A -> M B) (l : list A),
      if_returns (SimplifyPort.decl.List.map f l)
        (fun l' => Forall2 (fun x y => answer_of (f x) y) l l');
  (* [List.map2] calls the function on the elements at each place: the
     answer has the length of the two lists, and each element of it is
     an answer of the function on the elements of the two lists at its
     place. *)
  (* ASSUMED. Read: stdlib/list.ml (map2).
     Tested outside this tree, the part on the lengths included: 245
     inputs, none against it (it returned in 36, each time with the
     length of both lists; in 209 the function raised or the lengths
     differ). *)
  list_map2_answers :
    forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B),
      if_returns (SimplifyPort.decl.List.map2 f l1 l2)
        (fun l' =>
           length l' = length l1 /\ length l' = length l2
           /\ forall (j : nat) (c : C),
                nth_error l' j = Some c ->
                exists (a : A) (b : B),
                  nth_error l1 j = Some a /\ nth_error l2 j = Some b
                  /\ answer_of (f a b) c);
  (* [List.compare_length_with] answers [0] only where the length is the
     number given. *)
  (* ASSUMED. Read: stdlib/list.ml (compare_length_with).
     Tested outside this tree: 98 inputs, none against it. *)
  list_compare_length_with :
    forall (A : Type) (l : list A) (n : Z),
      if_returns (SimplifyPort.decl.List.compare_length_with l n)
        (fun c => c = 0%Z -> Z.of_nat (length l) = n);
  (* [List.for_all] answers [true] only where the function has the answer
     [true] on each element. *)
  (* ASSUMED. Read: stdlib/list.ml (for_all).
     Tested outside this tree: 49 inputs, none against it. *)
  list_for_all :
    forall (A : Type) (p : A -> M bool) (l : list A),
      if_returns (SimplifyPort.decl.List.for_all p l)
        (fun b => b = true -> forall x, In x l -> answer_of (p x) true);
  (* [singleton] of a map from numbers has the one binding. *)
  (* ASSUMED. Read: stdlib/map.ml (singleton).
     Tested outside this tree: 30 inputs, none against it. *)
  ti_singleton :
    forall (A : Type) (i : SimplifyPort.decl.Target_ocaml_int.t) (a : A),
      if_returns (SimplifyPort.decl.Target_ocaml_int.Map.singleton i a)
        (fun m => ti_bindings S A m = [(i, a)])
}.
