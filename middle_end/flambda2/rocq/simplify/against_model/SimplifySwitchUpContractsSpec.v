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


(* This file holds the contracts of the way up of a [Switch]: the claims
   about the compiler that the theorems about [rebuild_switch]
   (Simplify_switch_expr.v) take beyond the groups of the way up of an
   [Apply_cont] (SimplifyExprUpContractsSpec.v) and those of
   SimplifySwitchContractsSpec.v. README.md explains the terms contract,
   reading, model, Rocq text of Simplify and [if_returns].

   The file defines one more reading, [switch_up_readings], of the sets of
   [Apply_cont]s, and one group of contracts, [switches_up]. The fields are
   unproved claims about the results of compiler operations and about how
   declared calls compare with their Rocq texts.

   Each field cites the lines that were read. Paths of the compiler are
   under middle_end/flambda2/ of the tree, except stdlib/ and lambda/,
   which are at its root; those of the Rocq text are under simplify/. The
   file follows no file of the compiler. *)

From Stdlib Require Import ZArith List.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Expr_builder.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Apply_cont_expr Apply_cont_rewrite_id
  Are_rebuilding_terms Branch_annotations Code_size Continuation Debuginfo
  Expr_builder Flambda Flambda_arity List Option Rebuilt_expr
  Removed_operations Simple Switch_arm Target_ocaml_int Upwards_acc.
From SimplifyAgainstModel Require Export SimplifyExprUpContractsSpec
  SimplifySwitchReadingsSpec.
Import ListNotations.

(* ======================================================================== *)
(* 1. What is given and what is defined                                     *)
(* ======================================================================== *)

(* A reading of a set of [Apply_cont]s of the compiler, as the list of
   its members. Under a reading that does not list the members of the set,
   the claims about [add] and [get_singleton] can be false. *)
Record switch_up_readings : Type := {
  set_elems :
    Simplify.decl.Apply_cont_expr.Set_.t ->
    list Simplify.decl.Apply_cont_expr.t
}.

(* [runs_related m rel text] holds when, at every fuel and state where
   [m] returns, [text] returns with the same state after and an answer
   that [rel] relates to that of [m]. It goes one way only. *)
Definition runs_related {A C : Type} (m : M A) (rel : A -> C -> Prop)
    (text : M C) : Prop :=
  forall (n : nat) (s : ocaml_state),
    match run m n s with
    | Returned a s' =>
      exists c : C, run text n s = Returned c s' /\ rel a c
    | _ => True
    end.

(* [switch_arm_result_rel] relates the answers of
   [Expr_builder.rewrite_switch_arm] of the declaration and of its text:
   the same constructor, with the same message or [Apply_cont]. Wrappers
   are not compared. *)
Definition switch_arm_result_rel
    (r : Simplify.decl.Expr_builder.rewrite_switch_arm_result)
    (r_t : Simplify.Expr_builder.rewrite_switch_arm_result) : Prop :=
  match r, r_t with
  | Simplify.decl.Expr_builder.Invalid_ m,
    Simplify.Expr_builder.Invalid__ m' => m = m'
  | Simplify.decl.Expr_builder.Apply_cont_ a,
    Simplify.Expr_builder.Apply_cont___ a' => a = a'
  | Simplify.decl.Expr_builder.New_wrapper _,
    Simplify.Expr_builder.New_wrapper_ _ => True
  | _, _ => False
  end.

(* [a] is an answer of [m]: some run of [m] returns it. *)
Definition answer_of {A : Type} (m : M A) (a : A) : Prop :=
  exists (n : nat) (s s' : ocaml_state), run m n s = Returned a s'.

(* ======================================================================== *)
(* 2. The group                                                             *)
(* ======================================================================== *)

Record switches_up (R : readings) (X : expr_readings) (S : switch_readings)
    (U : up_readings) (SU : switch_up_readings) : Prop := {
  (* If the declared [Expr_builder.rewrite_switch_arm] returns, its text
     returns at the same fuel from the same state, with the same final
     state and an answer related by [switch_arm_result_rel]. Text:
     Expr_builder.v 1079 to 1093 (with 896 to 1068); the original:
     simplify/expr_builder.ml 748 to 757 (with 621 to 741). *)
  text_eb_rewrite_switch_arm :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (ac : Simplify.decl.Apply_cont_expr.t)
      (id : Simplify.decl.Apply_cont_rewrite_id.t)
      (arity : Simplify.decl.Flambda_arity.t_Unarized),
      runs_related
        (Simplify.decl.Expr_builder.rewrite_switch_arm uacc ac id arity)
        switch_arm_result_rel
        (Simplify.Expr_builder.rewrite_switch_arm uacc ac id arity);
  (* [Expr_builder.create_switch] runs as its text. Text: Expr_builder.v
     626 to 692; the original: simplify/expr_builder.ml 458 to 503. *)
  text_eb_create_switch :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (dbg : Simplify.decl.Debuginfo.t)
      (scrutinee : Simplify.decl.Simple.t)
      (arms : Simplify.decl.Target_ocaml_int.Map.t
                Simplify.decl.Switch_arm.t),
      runs_as_text
        (Simplify.decl.Expr_builder.create_switch uacc dbg scrutinee arms)
        (fun p => p)
        (Simplify.Expr_builder.create_switch uacc dbg scrutinee arms);
  (* [Expr_builder.bind_let_conts] with no new continuation answers the
     accumulator and the term given. Read: simplify/expr_builder.ml 533 to
     535, a fold over the list (Expr_builder.v 736 to 744). *)
  eb_bind_let_conts_nil :
    forall (uacc : Simplify.decl.Upwards_acc.t)
      (body : Simplify.decl.Rebuilt_expr.t),
      if_returns (Simplify.decl.Expr_builder.bind_let_conts uacc body [])
        (fun p => p = (uacc, body));
  (* [Upwards_acc.notify_added], [Upwards_acc.notify_removed] and
     [Upwards_acc.are_rebuilding_terms] run as their texts. Text:
     env/Upwards_acc.v 299 to 308 and 152 to 154; the original:
     simplify/env/upwards_acc.ml 145 to 151 and 95. *)
  text_ua_notify_added :
    forall (cs : Simplify.decl.Code_size.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.notify_added cs uacc)
        (ua_text X)
        (Simplify.env.Upwards_acc.notify_added cs (ua_text X uacc));
  text_ua_notify_removed :
    forall (op : Simplify.decl.Removed_operations.t)
      (uacc : Simplify.decl.Upwards_acc.t),
      runs_as_text (Simplify.decl.Upwards_acc.notify_removed op uacc)
        (ua_text X)
        (Simplify.env.Upwards_acc.notify_removed op (ua_text X uacc));
  text_ua_are_rebuilding_terms :
    forall uacc : Simplify.decl.Upwards_acc.t,
      runs_as_text (Simplify.decl.Upwards_acc.are_rebuilding_terms uacc)
        (fun a => a)
        (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc));
  (* In [ac_parts], the parts of an [Apply_cont] that the readings give
     (continuation, arguments, trap action), the result of
     [with_continuation] has the given continuation and keeps the original
     arguments and trap action. Read: terms/apply_cont_expr.ml
     (with_continuation). *)
  ac_with_continuation :
    forall (ac : Simplify.decl.Apply_cont_expr.t)
      (k : Simplify.decl.Continuation.t),
      if_returns
        (Simplify.decl.Flambda.Import_.Apply_cont.with_continuation ac k)
        (fun ac' =>
           ac_parts X ac'
           = (k, snd (fst (ac_parts X ac)), snd (ac_parts X ac)));
  (* [trap_action] answers the trap action that [ac_parts] gives.
     Read: terms/apply_cont_expr.ml (trap_action). *)
  ac_trap_action :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      if_returns (Simplify.decl.Flambda.Apply_cont.trap_action ac)
        (fun t => t = snd (ac_parts X ac));
  (* [is_goto] answers [true] only of an [Apply_cont] with no argument
     and no trap action. Read: terms/apply_cont_expr.ml (is_goto). *)
  ac_is_goto :
    forall ac : Simplify.decl.Apply_cont_expr.t,
      if_returns (Simplify.decl.Flambda.Apply_cont.is_goto ac)
        (fun b =>
           b = true ->
           snd (fst (ac_parts X ac)) = [] /\ snd (ac_parts X ac) = None);
  (* [Switch_arm.create] makes an arm whose [Apply_cont] is the one
     given. Read: terms/switch_arm.ml 35 to 37. *)
  switch_arm_create :
    forall (ann : Simplify.decl.Branch_annotations.t)
      (ac : Simplify.decl.Apply_cont_expr.t),
      if_returns (Simplify.decl.Switch_arm.create ann ac)
        (fun arm => arm_action S arm = ac);
  (* [Option.is_some] answers whether there is a value. Read:
     stdlib/option.ml (is_some). *)
  option_is_some :
    forall (A : Type) (o : option A),
      if_returns (Simplify.decl.Option.is_some o)
        (fun b => b = match o with Some _ => true | None => false end);
  (* [Continuation.equal] answers [true] exactly when the two are equal.
     Read: identifiers/int_ids.ml (a continuation is a number, and equal
     is the equality of numbers). *)
  continuation_equal :
    forall k k' : Simplify.decl.Continuation.t,
      if_returns (Simplify.decl.Continuation.equal k k')
        (fun b => b = true <-> k = k');
  (* The sets of [Apply_cont]s, with the members that [set_elems] lists.
     [empty] has no member. [add] keeps every member, adds none but the
     one given, and answers a set with a member that has the parts of the
     one given ([ac_parts]). In the compiler, adding to a set that already
     holds a member equal under comparison keeps that member, even if it
     differs in debugging information that comparison ignores. Where
     [get_singleton] answers [Some a], every member listed is [a].
     Read: terms/apply_cont_expr.ml 31 and 89 to 100 (the sets of
     Container_types.Make; compare: the continuation, the arguments, the
     trap action, then Debuginfo.compare, which does not compare
     dinfo_scopes nor dinfo_function_symbol, lambda/debuginfo.ml 243 to
     263); algorithms/container_types.ml 268 to 313 (Make_set: the set of
     the stdlib's Set.Make; get_singleton 299 to 313); stdlib/set.ml 136
     to 146 (add answers the set given where it holds a member that
     compares 0) and 186 to 189 and 433 (choose_opt). *)
  ac_set_empty : set_elems SU Simplify.decl.Apply_cont_expr.Set_.empty = [];
  ac_set_add :
    forall (a : Simplify.decl.Apply_cont_expr.t)
      (s : Simplify.decl.Apply_cont_expr.Set_.t),
      if_returns (Simplify.decl.Apply_cont_expr.Set_.add a s)
        (fun s' =>
           (forall b, In b (set_elems SU s) -> In b (set_elems SU s'))
           /\ (forall b,
                 In b (set_elems SU s') -> b = a \/ In b (set_elems SU s))
           /\ exists a',
                In a' (set_elems SU s') /\ ac_parts X a' = ac_parts X a);
  ac_set_get_singleton :
    forall s : Simplify.decl.Apply_cont_expr.Set_.t,
      if_returns (Simplify.decl.Apply_cont_expr.Set_.get_singleton s)
        (fun o =>
           match o with
           | Some a => forall b, In b (set_elems SU s) -> b = a
           | None => True
           end);
  (* [Switch.create] makes a [Switch] of the scrutinee and the arms given
     ([switch_parts]). Read: terms/switch_expr.ml (create). *)
  switch_create :
    forall (dbg : Simplify.decl.Debuginfo.t)
      (scrutinee : Simplify.decl.Simple.t)
      (arms : Simplify.decl.Target_ocaml_int.Map.t
                Simplify.decl.Switch_arm.t),
      if_returns (Simplify.decl.Flambda.Import_.Switch.create dbg scrutinee
                    arms)
        (fun sw => switch_parts S sw = (scrutinee, arms));
  (* If [sw] has the reading [Switch s_m arms_m] of the model, its free
     names have as reading the free variables of that term ([names_read]).
     Read: terms/switch_expr.ml (free_names: the scrutinee and the
     [Apply_cont] of each arm). *)
  switch_free_names :
    forall (sw : Simplify.decl.Flambda.Switch.t)
      (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)),
      switch_reads R X S sw s_m arms_m ->
      if_returns (Simplify.decl.Flambda.Import_.Switch.free_names sw)
        (fun no =>
           names_read U no
             (FlambdaBindersSpec.free_variables_of_expr
                (FlambdaTermLanguage.Switch s_m arms_m)));
  (* Where terms are rebuilt (every answer of [do_rebuild_terms] is
     [true]), [Rebuilt_expr.create_switch] of a [Switch] with the reading
     [Switch s_m arms_m] answers a rebuilt term with that reading
     ([rebuilt_reads]). Read: simplify/rebuilt_expr.ml (create_switch). *)
  re_create_switch :
    forall (art : Simplify.decl.Are_rebuilding_terms.t) (is_cold : bool)
      (sw : Simplify.decl.Flambda.Switch.t) (s_m : FlambdaIdentifiers.simple)
      (arms_m : list (Z * FlambdaApplyContExpr.apply_cont)),
      if_returns (Simplify.decl.Are_rebuilding_terms.do_rebuild_terms art)
        (fun b => b = true) ->
      switch_reads R X S sw s_m arms_m ->
      if_returns (Simplify.decl.Rebuilt_expr.create_switch art is_cold sw)
        (fun re => rebuilt_reads X re (FlambdaTermLanguage.Switch s_m arms_m))
  ;
  (* Each element of the answer of [List.map] is an answer of the
     function on the element at its place ([answer_of]). Read:
     stdlib/list.ml (map). *)
  list_map_answers :
    forall (A B : Type) (f : A -> M B) (l : list A),
      if_returns (Simplify.decl.List.map f l)
        (fun l' => Forall2 (fun x y => answer_of (f x) y) l l');
  (* The answer of [List.map2] has the length of each of the two lists,
     and each of its elements is an answer of the function on the elements
     of the two lists at its place. Read: stdlib/list.ml (map2). *)
  list_map2_answers :
    forall (A B C : Type) (f : A -> B -> M C) (l1 : list A) (l2 : list B),
      if_returns (Simplify.decl.List.map2 f l1 l2)
        (fun l' =>
           length l' = length l1 /\ length l' = length l2
           /\ forall (j : nat) (c : C),
                nth_error l' j = Some c ->
                exists (a : A) (b : B),
                  nth_error l1 j = Some a /\ nth_error l2 j = Some b
                  /\ answer_of (f a b) c);
  (* [List.compare_length_with] answers [0] only where the length of the
     list is the number given. Read: stdlib/list.ml (compare_length_with). *)
  list_compare_length_with :
    forall (A : Type) (l : list A) (n : Z),
      if_returns (Simplify.decl.List.compare_length_with l n)
        (fun c => c = 0%Z -> Z.of_nat (length l) = n);
  (* [List.for_all] answers [true] only where the function has the answer
     [true] on each element. Read: stdlib/list.ml (for_all). *)
  list_for_all :
    forall (A : Type) (p : A -> M bool) (l : list A),
      if_returns (Simplify.decl.List.for_all p l)
        (fun b => b = true -> forall x, In x l -> answer_of (p x) true);
  (* [Target_ocaml_int.Map.singleton i a] has the one binding of [i] to
     [a] ([ti_bindings]). Read: stdlib/map.ml (singleton). *)
  ti_singleton :
    forall (A : Type) (i : Simplify.decl.Target_ocaml_int.t) (a : A),
      if_returns (Simplify.decl.Target_ocaml_int.Map.singleton i a)
        (fun m => ti_bindings S A m = [(i, a)])
}.
