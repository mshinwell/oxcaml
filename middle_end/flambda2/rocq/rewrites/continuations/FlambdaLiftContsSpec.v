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

(* Moving out of a handler the continuations it binds before its [Switch].

   This file is to be reviewed: [lift_handler_conts] and what it is
   made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the two statements. The
   validation applies the pass to each of the two terms that it
   compares, just before it makes the applications go to their arms
   (FlambdaForwardArmSpec.v); FlambdaValidateSpec.v says where.

   In the term on the left, an application of [k] that gives [p] a
   constant could go at once to the arm of that constant, but not where
   the arm applies [k'], which is not in scope there. The pass binds
   [k'] outside [k], as on the right; [k'] takes first the parameters of
   [k] that its handler may read. Simplify can join the environments at
   applications of [k] to compute its handler's environment
   (simplify/join_points.ml, [compute_handler_env]).

     let_cont k (p, q) =                 let_cont k' (q, x) = H in
       let_cont k' (x) = H in            let_cont k (p, q) =
       switch p                            switch p
         | 0 -> cont k' (a)                  | 0 -> cont k' (q, a)
         | 1 -> cont j (b)                   | 1 -> cont j (b)
     in body                             in body

   [lift_conts] and [lift_spine] say where the pass applies.
   [number_of_a_scrutinee] and [read_where_given] keep it from places
   where the validation would no longer find the two terms the same.
   [lift_handler_conts_equivalent_statement] says that the result is
   equivalent to the term under all environments, and
   [lift_handler_conts_equivariant_statement] that the pass commutes with
   renaming; FlambdaLiftContsScopeSpec.v states that it keeps scope. The
   README.md of middle_end/flambda2/rocq/ explains these terms. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaNormaliseSpec FlambdaUnusedContsSpec FlambdaGiveScrutineeSpec.
Import ListNotations.

(* ======================================================================== *)
(* The applications of a continuation given more arguments                  *)
(* ======================================================================== *)

(* What is stated of parameters once [n] more, of which nothing is
   stated, are put in front of them. Where nothing is stated of any
   it is still the empty list. *)
Definition subkinds_behind (n : nat) (sks : list param_subkind)
    : list param_subkind :=
  match sks with
  | [] => []
  | _ :: _ => repeat any_value n ++ sks
  end.

(* The [Apply_cont] [ac], with the variables [ps] put in front of its
   arguments if it applies [j]. *)
Definition give_to (j : continuation) (ps : list variable) (ac : apply_cont)
    : apply_cont :=
  if Pos.eqb (ac_continuation ac) j
  then
    {| ac_continuation := ac_continuation ac;
       ac_args := map Var ps ++ ac_args ac;
       ac_trap_action := ac_trap_action ac |}
  else ac.

(* [give_to] at every application of [j] in a term, outside the bodies
   of code. *)
Fixpoint give (j : continuation) (ps : list variable) (e : expr) {struct e}
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (give j ps body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (give j ps body)
  | Let_static bindings body => Let_static bindings (give j ps body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (give_in_handler j ps h) (give j ps body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, give_in_handler j ps h)) handlers)
      (give j ps body)
  | Apply_cont ac => Apply_cont (give_to j ps ac)
  | Switch scrutinee arms =>
    Switch scrutinee (map (fun '(n, ac) => (n, give_to j ps ac)) arms)
  | Apply _ | Invalid => e
  end
with give_in_handler (j : continuation) (ps : list variable)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (give j ps handler)
  end.

(* The trap action of the [Apply_cont], if any, does not name [j]; and
   if it applies [j], [ok] holds, which says that none of the variables
   that [j] is to be given has been bound since the binding of [j]. *)
Definition applies_only (j : continuation) (ok : bool) (ac : apply_cont)
    : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) j)
  | None => true
  end
  && (ok || negb (Pos.eqb (ac_continuation ac) j)).

(* Outside the bodies of code, every mention of [j] in a term is such
   an application, or, where
   [ps] is empty, a call that returns to [j]; no call raises to [j], and
   no [Let_cont] binds it again. *)
Fixpoint only_applied (j : continuation) (ps : list variable) (ok : bool)
    (e : expr) {struct e} : bool :=
  match e with
  | Let y _ _ body => only_applied j ps (ok && negb (among y ps)) body
  | Let_set_of_closures ys _ _ body =>
    only_applied j ps (ok && negb (existsb (fun y => among y ps) ys)) body
  | Let_static _ body => only_applied j ps ok body
  | Let_cont_non_recursive k h body =>
    negb (Pos.eqb k j)
    && handler_only_applied j ps ok h
    && only_applied j ps ok body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k, h) => negb (Pos.eqb k j) && handler_only_applied j ps ok h)
      handlers
    && only_applied j ps ok body
  | Apply ap =>
    match ps with
    | [] => true
    | _ :: _ => negb (Pos.eqb (ap_continuation ap) j)
    end
    && negb (Pos.eqb (ap_exn_continuation ap) j)
  | Apply_cont ac => applies_only j ok ac
  | Switch _ arms => forallb (fun '(_, ac) => applies_only j ok ac) arms
  | Invalid => true
  end
with handler_only_applied (j : continuation) (ps : list variable) (ok : bool)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params _ handler =>
    only_applied j ps
      (ok && negb (existsb (fun p => among p params) ps))
      handler
  end.

(* ======================================================================== *)
(* The continuations of a handler, moved out                                *)
(* ======================================================================== *)

(* The parameters among [params] that may be free in [e], each with its
   kind, in order. [var_free_b] may say that a variable is free when it
   is not, so a continuation may take a parameter it does not read. *)
Fixpoint read_params (params : list variable) (kinds : list flambda_kind)
    (e : expr) : list (variable * flambda_kind) :=
  match params, kinds with
  | p :: params, kind :: kinds =>
    if var_free_b p e
    then (p, kind) :: read_params params kinds e
    else read_params params kinds e
  | _, _ => []
  end.

(* [give] for each continuation in [moved], with the parameters that
   it takes; the continuation moved last is first in [moved]. *)
Definition give_all (moved : list (continuation * list variable)) (e : expr)
    : expr :=
  fold_right (fun '(j, ps) e => give j ps e) e moved.

(* For the handler of a continuation with parameters [params], bound
   around [body], the result pairs two things: the continuations that the
   handler binds on its way to a [Switch] on one of [params], each as it
   is once moved out, the first bound first; and the [Switch] that is
   left. Their applications, and
   those of [moved], are given their new parameters. [None] if the
   handler is not of that form or a test fails. *)
Fixpoint lift_spine (body : expr) (params : list variable)
    (kinds : list flambda_kind) (moved : list (continuation * list variable))
    (handler : expr) {struct handler}
    : option (list (continuation * continuation_handler) * expr) :=
  match handler with
  | Let_cont_non_recursive j (Handler q metadata h) rest =>
    let h := give_all moved h in
    let read := read_params params kinds h in
    let ps := map fst read in
    if negb (hm_is_exn_handler metadata)
       && distinct (params ++ q)
       && negb (cont_free_b j body)
       && negb (cont_free_b j h)
       && only_applied j ps true (give_all moved rest)
    then
      match lift_spine body params kinds ((j, ps) :: moved) rest with
      | Some (others, switch) =>
        Some
          ((j,
            Handler (ps ++ q)
              {| hm_params_kinds := map snd read ++ hm_params_kinds metadata;
                 hm_params_subkinds :=
                   subkinds_behind (length read) (hm_params_subkinds metadata);
                 hm_is_exn_handler := false |}
              h)
           :: others,
           switch)
      | None => None
      end
    else None
  | Switch (Var p) _ =>
    if among p params then Some ([], give_all moved handler) else None
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    None
  end.

(* [tested] gives the position, among [params], of the variable that a
   handler tests by a [Switch] once it has bound its continuations. *)
Fixpoint position (p : variable) (params : list variable) : option nat :=
  match params with
  | [] => None
  | p' :: params =>
    if Pos.eqb p p' then Some O else option_map S (position p params)
  end.

Fixpoint tested (params : list variable) (handler : expr) {struct handler}
    : option nat :=
  match handler with
  | Let_cont_non_recursive _ _ rest => tested params rest
  | Switch (Var p) _ => position p params
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    None
  end.

(* The trap action of the [Apply_cont], if any, does not name [k]; and
   if it applies [k], it gives a naked immediate at position [i]. *)
Definition gives_immediate (k : continuation) (i : nat) (ac : apply_cont)
    : bool :=
  match ac_trap_action ac with
  | Some action => negb (Pos.eqb (trap_action_handler action) k)
  | None => true
  end
  && (if Pos.eqb (ac_continuation ac) k
      then
        match nth_error (ac_args ac) i with
        | Some (Const (Naked_immediate _)) => true
        | _ => false
        end
      else true).

(* Outside the bodies of code, every mention of [k] in a term is such
   an application, and no [Let_cont] binds [k] again. *)
Fixpoint all_give_immediate (k : continuation) (i : nat) (e : expr)
    {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    all_give_immediate k i body
  | Let_cont_non_recursive k' h body =>
    negb (Pos.eqb k' k)
    && handler_all_give_immediate k i h
    && all_give_immediate k i body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(k', h) =>
         negb (Pos.eqb k' k) && handler_all_give_immediate k i h)
      handlers
    && all_give_immediate k i body
  | Apply ap =>
    negb (Pos.eqb (ap_continuation ap) k)
    && negb (Pos.eqb (ap_exn_continuation ap) k)
  | Apply_cont ac => gives_immediate k i ac
  | Switch _ arms => forallb (fun '(_, ac) => gives_immediate k i ac) arms
  | Invalid => true
  end
with handler_all_give_immediate (k : continuation) (i : nat)
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => all_give_immediate k i handler
  end.

(* ======================================================================== *)
(* Whether the tested parameter is a scrutinee under another name           *)
(* ======================================================================== *)

(* What is taken to be known where an application stands: pairs
   [(x, c)], read off the text alone, which take the variable [x] to be
   the number [c] there. A pair is added in the
   arm of number [c] of a [Switch] on [x] ([in_arm]), and in the handler
   of a continuation [k'] that only arms of number [c] of a [Switch] on
   [x] apply ([facts_in]), where the body of the [Let_cont] of [k']
   comes to that [Switch] through [Let]s, [Let_static]s and
   non-recursive [Let_cont]s that do not bind [k'] and whose handlers do
   not mention it ([tested_through], [arm_through]). A pair replaces
   none, so a variable may have pairs of several numbers. The pairs of a
   variable are dropped under a [Let] of it and in a handler that has it
   among its parameters ([forgetting]). So [x] need not be in scope in
   the handler of [k']. *)
Fixpoint tested_through (e : expr) : option variable :=
  match e with
  | Switch (Var x) _ => Some x
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body
  | Let_cont_non_recursive _ _ body =>
    tested_through body
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    None
  end.

Fixpoint arm_through (k' : continuation) (body : expr) {struct body}
    : option Z :=
  match body with
  | Switch _ arms =>
    match first_arm_of k' arms with
    | Some c => if only_arm k' c arms then Some c else None
    | None => None
    end
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    arm_through k' body
  | Let_cont_non_recursive k'' h body =>
    if Pos.eqb k'' k' || cont_free_in_handler_b k' h then None
    else arm_through k' body
  | Let_cont_recursive _ _ | Apply _ | Apply_cont _ | Invalid => None
  end.

Definition facts_in (k' : continuation) (body : expr)
    (known : list (variable * Z)) : list (variable * Z) :=
  match tested_through body, arm_through k' body with
  | Some x, Some c => (x, c) :: known
  | _, _ => known
  end.

Definition forgetting (ys : list variable) (known : list (variable * Z))
    : list (variable * Z) :=
  filter (fun '(y, _) => negb (among y ys)) known.

Definition in_arm (scrutinee : simple) (d : Z) (known : list (variable * Z))
    : list (variable * Z) :=
  match scrutinee with
  | Var x => (x, d) :: known
  | Symbol _ | Const _ => known
  end.

(* The variables of [cands] that stay candidates at an [Apply_cont]:
   all of them if it does not apply [k]; if it does, those that a pair
   of [known] says are the naked immediate that it gives at position
   [i], and none if it gives something else there. *)
Definition keep_known (k : continuation) (i : nat)
    (known : list (variable * Z)) (ac : apply_cont) (cands : list variable)
    : list variable :=
  if Pos.eqb (ac_continuation ac) k
  then
    match nth_error (ac_args ac) i with
    | Some (Const (Naked_immediate c)) =>
      filter
        (fun x => existsb (fun '(y, d) => Pos.eqb y x && Z.eqb d c) known)
        cands
    | _ => []
    end
  else cands.

(* The variables of [cands] that stay candidates at every application
   of [k] in a term, outside the bodies of code. *)
Fixpoint still_known (k : continuation) (i : nat)
    (known : list (variable * Z)) (e : expr) (cands : list variable)
    {struct e} : list variable :=
  match e with
  | Let y _ _ body => still_known k i (forgetting [y] known) body cands
  | Let_set_of_closures ys _ _ body =>
    still_known k i (forgetting ys known) body cands
  | Let_static _ body => still_known k i known body cands
  | Let_cont_non_recursive k' h body =>
    still_known k i known body
      (handler_still_known k i (facts_in k' body known) h cands)
  | Let_cont_recursive handlers body =>
    still_known k i known body
      (fold_right
         (fun '(_, h) cands => handler_still_known k i known h cands)
         cands handlers)
  | Apply_cont ac => keep_known k i known ac cands
  | Switch scrutinee arms =>
    fold_right
      (fun '(d, ac) cands =>
         keep_known k i (in_arm scrutinee d known) ac cands)
      cands arms
  | Apply _ | Invalid => cands
  end
with handler_still_known (k : continuation) (i : nat)
    (known : list (variable * Z)) (h : continuation_handler)
    (cands : list variable) {struct h} : list variable :=
  match h with
  | Handler params _ handler =>
    still_known k i (forgetting params known) handler cands
  end.

(* The variables that a term tests by a [Switch], outside the bodies
   of code. *)
Fixpoint scrutinees (e : expr) {struct e} : list variable :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    scrutinees body
  | Let_cont_non_recursive _ h body =>
    handler_scrutinees h ++ scrutinees body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_scrutinees h) handlers
    ++ scrutinees body
  | Switch (Var x) _ => [x]
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_scrutinees (h : continuation_handler) {struct h}
    : list variable :=
  match h with
  | Handler _ _ handler => scrutinees handler
  end.

(* Whether one of the variables that [body] tests is taken to be known,
   at every application of [k] in [body], to be the number that the
   application gives at position [i] ([still_known]). Simplify makes such
   a tested parameter where the source tests one value twice.
   [give_scrutinees], which the validation applies after this pass, makes
   it the scrutinee again; lifting first could let the next pass, which
   makes the applications go to their arms, bypass the second test in
   the term after only. *)
(* CR-someday mshinwell: [number_of_a_scrutinee] also holds where both
   terms have such a tested parameter, as for the result of a map over an
   option. [lift_conts] then moves nothing. *)
Definition number_of_a_scrutinee (k : continuation) (i : nat) (body : expr)
    : bool :=
  match still_known k i [] body (scrutinees body) with
  | [] => false
  | _ :: _ => true
  end.

(* ======================================================================== *)
(* Whether an application gives variables only where its arm reads them     *)
(* ======================================================================== *)

(* [args] and [params] are paired in order until either list ends. For
   each pair whose argument is a variable, the parameter of the pair is
   among the arguments of [target]. *)
Fixpoint only_read_given (params : list variable) (args : list simple)
    (target : apply_cont) : bool :=
  match params, args with
  | p :: params, a :: args =>
    match a with
    | Var _ =>
      existsb
        (fun b =>
           match b with
           | Var y => Pos.eqb y p
           | Symbol _ | Const _ => false
           end)
        (ac_args target)
    | Symbol _ | Const _ => true
    end
    && only_read_given params args target
  | _, _ => true
  end.

(* If the [Apply_cont] applies [k], whose parameters are [params],
   gives a naked immediate at position [i], and [arms] has an arm of
   that number, then it gives a variable only for a parameter that the
   arm names ([only_read_given]). Every other [Apply_cont] passes. *)
Definition gives_what_is_read (k : continuation) (i : nat)
    (params : list variable) (arms : list (Z * apply_cont))
    (ac : apply_cont) : bool :=
  if Pos.eqb (ac_continuation ac) k
  then
    match nth_error (ac_args ac) i with
    | Some (Const (Naked_immediate n)) =>
      match find_arm n arms with
      | Some target => only_read_given params (ac_args ac) target
      | None => true
      end
    | _ => true
    end
  else true.

(* [gives_what_is_read] of every [Apply_cont] of a term, outside the
   bodies of code. *)
Fixpoint all_give_read (k : continuation) (i : nat)
    (params : list variable) (arms : list (Z * apply_cont)) (e : expr)
    {struct e} : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    all_give_read k i params arms body
  | Let_cont_non_recursive _ h body =>
    handler_all_give_read k i params arms h
    && all_give_read k i params arms body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_all_give_read k i params arms h) handlers
    && all_give_read k i params arms body
  | Apply_cont ac => gives_what_is_read k i params arms ac
  | Switch _ arms' =>
    forallb (fun '(_, ac) => gives_what_is_read k i params arms ac) arms'
  | Apply _ | Invalid => true
  end
with handler_all_give_read (k : continuation) (i : nat)
    (params : list variable) (arms : list (Z * apply_cont))
    (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler _ _ handler => all_give_read k i params arms handler
  end.

(* [all_give_read] where the arms are those of [switch], the [Switch]
   left of the handler of [k] once its continuations are moved out. So
   an application that then goes to its arm leaves no variable unread:
   the [Let] of a variable left unread may be one that only the term
   before can lose ([remove_unused_lets] and [named_defined],
   FlambdaNormaliseSpec.v). *)
Definition read_where_given (k : continuation) (i : nat)
    (params : list variable) (switch body : expr) : bool :=
  match switch with
  | Switch _ arms => all_give_read k i params arms body
  | Let _ _ _ _ | Let_set_of_closures _ _ _ _ | Let_static _ _
  | Let_cont_non_recursive _ _ _ | Let_cont_recursive _ _ | Apply _
  | Apply_cont _ | Invalid =>
    true
  end.

(* ======================================================================== *)
(* The [Let_cont] with the continuations of its handler moved out           *)
(* ======================================================================== *)

(* The continuations moved, bound around a term, the first outermost. *)
Definition bind_lifted (lifted : list (continuation * continuation_handler))
    (e : expr) : expr :=
  fold_right (fun '(j, hj) e => Let_cont_non_recursive j hj e) e lifted.

(* [Let_cont_non_recursive k h body] with the continuations that [h]
   binds on its way to its [Switch] moved out, if there is at least one
   and every test passes. *)
Definition lift_conts (k : continuation) (h : continuation_handler)
    (body : expr) : option expr :=
  match h with
  | Handler params metadata handler =>
    match tested params handler with
    | Some i =>
      if negb (hm_is_exn_handler metadata)
         && distinct params
         && Nat.eqb (length (hm_params_kinds metadata)) (length params)
         && all_give_immediate k i body
         && negb (number_of_a_scrutinee k i body)
      then
        match
          lift_spine body params (hm_params_kinds metadata) [] handler
        with
        | Some (j :: others, switch) =>
          if read_where_given k i params switch body
          then
            Some
              (bind_lifted (j :: others)
                 (Let_cont_non_recursive k (Handler params metadata switch)
                    body))
          else None
        | Some ([], _) | None => None
        end
      else None
    | None => None
    end
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The pass: [lift_conts] at every non-recursive [Let_cont] of a term,
   after its handler and its body. The handlers of recursive
   continuations and the bodies of code are left to
   [rewrite_rec_handlers] and [rewrite_code]. *)
Fixpoint lift_handler_conts (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (lift_handler_conts body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (lift_handler_conts body)
  | Let_static bindings body => Let_static bindings (lift_handler_conts body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let h := Handler params metadata (lift_handler_conts handler) in
    let body := lift_handler_conts body in
    match lift_conts k h body with
    | Some lifted => lifted
    | None => Let_cont_non_recursive k h body
    end
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (lift_handler_conts body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition lift_handler_conts_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (lift_handler_conts e).

Definition lift_handler_conts_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    lift_handler_conts (rename_expr r e)
    = rename_expr r (lift_handler_conts e).
