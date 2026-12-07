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


(* CR mshinwell: this file writes out no text of the compiler, but its
   head and the comments of its claims say what four functions of the
   compiler do, as claims of these proofs: the case [Static_consts] of
   [Simplify_named.simplify_named] (simplify/simplify_named.ml, lines
   190 to 225: the group is lifted, no binding is returned), the branch
   of [rebuild_let] that places constants
   (simplify/simplify_let_expr.ml, lines 323 to 346),
   [Expr_builder.place_lifted_constants] (simplify/expr_builder.ml,
   lines 436 to 456) and [keep_lifted_constant_only_if_used] (the
   second file, lines 19 to 38). PROVENANCE.md has the row. This
   file has the MIT header of an original file: are more credits
   owed? *)

(* This file states the case of a [Let_static] that binds no code in the
   induction over a term, against the model's rules for a [Let_static]
   (FlambdaModelLetStaticSpec.v, FlambdaModelLetStaticBindingsSpec.v). It
   gives the class of terms covered, the arms that the choice takes at
   [Let_static], the data of the case, the contracts of the way up, the walk
   of [rebuild_let] ([let_static_rebuild_statement]) and the rebuilding in
   the model ([let_static_class_rebuilt_statement]), proved in
   SimplifyLetStaticCaseProofs.v. README.md explains the terms the induction
   over a term, the choice, the ways down and up, walk, reading and contract.

   A group of the class ([let_static_class]) binds one symbol to one
   constant. Claim (1), on the way down, is that [simplify_named] lifts the
   group with each field as given or replaced by a [Simple] that has the same
   value ([group_rebuilt_as]), and gives no binding to place
   ([group_lifted]). Claim (2) is that the environment of the body follows
   the group given ([env_follows_group]). On the way up, the arm asks that
   the fold of [keep_lifted_constant_only_if_used] keep the group, and the
   contract [place_one_group] assumes that placing the lifted constants
   makes one [Let] of those bindings around the body.

   The fields of [let_static_up_claims] are unproved claims. The file writes
   out no text of the compiler. Its claims describe [simplify_named] at
   [Static_consts], the branch of [rebuild_let] that places constants,
   [place_lifted_constants] and [keep_lifted_constant_only_if_used], at the
   lines of the compiler that the CR above cites. *)

From Stdlib Require Import ZArith List.
From Simplify Require Import Port_monad Kit_laws.
Require Simplify.Simplify_expr Simplify.Simplify_let_expr.
Require Simplify.env.Upwards_acc.
From Simplify.decl Require Bound_pattern Bound_static Closure_info
  Downwards_acc Downwards_env Expr_builder Flambda Lifted_constant_state
  Or_invalid Rebuilt_expr Removed_operations Simplified_expr
  Simplified_named Simplify_named Simplify_named_result Upwards_acc.
From OxCamlFlambda2 Require FlambdaTermLanguage FlambdaBindersSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetKeepsSpec.
From SimplifyAgainstModel Require Import SimplifyExprCorrectBaseSpec
  SimplifyLetDownSpec SimplifyLetClausesSpec SimplifyLetRebuildSpec.
From SimplifyAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetStaticSpec FlambdaModelLetStaticBindingsSpec.
Import ListNotations.

Module SNRd := Simplify.decl.Simplify_named_result.
Module DAd := Simplify.decl.Downwards_acc.
Module DEd := Simplify.decl.Downwards_env.
Module UAd := Simplify.decl.Upwards_acc.
Module LCSs := Simplify.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. The class, and the readings of statics                                *)
(* ======================================================================== *)

(* The class covered: one symbol bound to one constant that is a block, a
   boxed number, an immutable string or an immutable array of values. *)
(* CR-someday mshinwell: Only this class of [Let_static] is covered. A group
   of several bindings, or one that binds code, a closure or another kind of
   constant, is left out; [the_covered] (SimplifyExprCorrectSpec.v) excludes
   it. *)
Definition let_static_class (bs : list FlambdaTermLanguage.static_binding)
    : Prop :=
  exists (sym : FlambdaIdentifiers.symbol) (const : FlambdaTermLanguage.static_const),
    bs = [FlambdaTermLanguage.Bind_symbol sym const]
    /\ match const with
       | FlambdaTermLanguage.Static_const_block _ _
       | FlambdaTermLanguage.Static_const_boxed_number _
       | FlambdaTermLanguage.Static_const_immutable_string _
       | FlambdaTermLanguage.Static_const_immutable_value_array _ => True
       | _ => False
       end.

(* A group of the class binds no code, as the model's rules require. *)
Definition let_static_class_no_code_statement : Prop :=
  forall bs : list FlambdaTermLanguage.static_binding,
    let_static_class bs ->
    FlambdaModelLetStaticSpec.bindings_bind_no_code bs = true.

(* The relation of claim (1) between the group given [bs] and the group
   [bs'] that Simplify lifts: the same bindings, one for one, with each
   [Simple] of each constant replaced by one that has its value from every
   start under [tenv] at [good] ([simple_as], FlambdaModelExitsSpec.v), such
   as the [Simple] itself or its canonical element. *)
Definition group_rebuilt_as (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs bs' : list FlambdaTermLanguage.static_binding) : Prop :=
  Forall2
    (FlambdaModelLetStaticBindingsSpec.static_binding_replaced
       (FlambdaModelExitsSpec.simple_as good tenv))
    bs bs'.

(* A group so rebuilt from a group of the class is of the class. *)
Definition group_rebuilt_class_statement : Prop :=
  forall (good : good_type) (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs bs' : list FlambdaTermLanguage.static_binding),
    let_static_class bs -> group_rebuilt_as good tenv bs bs' ->
    let_static_class bs'.

(* The readings of statics at a state are a parameter, like the other
   readings. [group_of] interprets the pattern and the group of a [Let] as a
   list of the model's bindings, and [lcs_of] a set of lifted constants; each
   may give none. [lcs_of] is meant to give the bindings of the [Let_static]
   that placing the set would make, in their order. *)
Record static_readings : Type := {
  group_of :
    Simplify.decl.Bound_static.t ->
    Simplify.decl.Flambda.Static_const_group.t ->
    option (list FlambdaTermLanguage.static_binding);
  lcs_of :
    Simplify.decl.Lifted_constant_state.t ->
    option (list FlambdaTermLanguage.static_binding)
}.

(* Claim (2): the environment [tenv'] of the body follows the group [bs]
   ([let_static_starts]) at [good] within every list of outer places that
   [tenv] knows: pairs of an environment and variables by which
   [within_all] restricts [good] ([outers_known]). [let_starts_all] is the
   same for a [Let]. *)
Definition env_follows_group (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaTermLanguage.static_binding)
    (tenv' : FlambdaTypingEnv.Typing_env.t) : Prop :=
  forall outers : list (FlambdaTypingEnv.Typing_env.t
                        * FlambdaSemanticsStateSpec.env),
    FlambdaModelExitsSpec.outers_known tenv outers ->
    FlambdaModelLetStaticSpec.let_static_starts
      (FlambdaModelExitsSpec.within_all good outers)
      (FlambdaModelExitsSpec.within_all good outers) tenv bs tenv'.

(* ======================================================================== *)
(* 2. The arm of [reads_clause]                                             *)
(* ======================================================================== *)

(* The arm of [reads_clause] at a [Let_static]. [bs] is of the class;
   [Expr.descr] answers a [Let] whose opening gives the pattern [Static] of
   [bst] and a body, and whose defining expression is [Static_consts] of a
   group. At each state with [ok] after the call of [Let.defining_expr], the
   pattern and the group have the reading [bs], and the body has the reading
   [b] by [A]. The opening does not rename symbols, so the arm takes no
   variant of the term. *)
Definition let_static_reads_arm (St : states)
    (Gs : ocaml_state -> static_readings) (A : reads_type)
    (s : ocaml_state) (expr : Simplify.decl.Flambda.Expr.t)
    (bs : list FlambdaTermLanguage.static_binding) (b : FlambdaTermLanguage.expr)
    : Prop :=
  let_static_class bs
  /\ descr_then St s expr (fun dsc s1 =>
       exists le : Simplify.decl.Flambda.Let.t,
         dsc = Simplify.decl.Flambda.Let le
         /\ later_ok St s1 le (open_let le) (fun _ opened s2 =>
              exists bst : Simplify.decl.Bound_static.t,
                fst opened = Simplify.decl.Bound_pattern.Static bst
                /\ later_ok St s2 le
                     (Simplify.decl.Flambda.Let.defining_expr le)
                     (fun _ named s3 =>
                        exists
                          g : Simplify.decl.Flambda.Static_const_group.t,
                          named = Simplify.decl.Flambda.Static_consts g
                          /\ from_on St s3 (fun s4 =>
                               group_of (Gs s4) bst g = Some bs
                               /\ A s4 (snd opened) b)))).

(* ======================================================================== *)
(* 3. The arm of [asks_clause]: the way down                                *)
(* ======================================================================== *)

(* Claim (1) on the way down, of a result [r] of [simplify_named] returned
   at the state [s5], where each call is constrained only if it returns: [r]
   has no binding to place; for each return of [SNRd.dacc] there is one
   [bs'] to which [bs] is rebuilt ([group_rebuilt_as] at [good] and [tenv])
   such that, at each state with [ok] after that return, the lifted
   constants of the accumulator have the reading [bs']; and that
   accumulator is not in a closure. *)
Definition group_lifted (St : states)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaTermLanguage.static_binding)
    (r : Simplify.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  if_returns (SNRd.bindings_to_place r) (fun l => l = [])
  /\ later_ok St s5 r (SNRd.dacc r) (fun _ dacc1 s6 =>
       (exists bs' : list FlambdaTermLanguage.static_binding,
          group_rebuilt_as good tenv bs bs'
          /\ from_on St s6 (fun s7 =>
               if_returns (DAd.get_lifted_constants dacc1)
                 (fun l => lcs_of (Gs s7) l = Some bs')))
       (* CR-someday mshinwell: This conjunct leaves out a [Let_static] inside
          a closure. *)
       /\ if_returns (bind (DAd.denv dacc1) DEd.closure_info)
            (fun ci =>
               if_returns
                 (Simplify.decl.Closure_info.in_or_out_of_closure ci)
                 (fun c =>
                    c = Simplify.decl.Closure_info.Not_in_a_closure_))).

(* What [let_static_asks_arm] asks after a result [r] of [simplify_named]:
   claim (1); then, after the calls that put back the lifted constants
   [prior] set aside and map the record of the data flow by any function,
   the accumulator [dacc3] that goes to the body is at the toplevel of the
   unit. There is one [tenv'] at which claim (2) holds, with
   [typing_env_kept] and [terms_kept] from [tenv], such that at each state
   with [ok] after the calls that make [dacc3], [tenv'] is a reading of
   [dacc3] ([accumulator_reads]), [dacc3] keeps the uses of each
   continuation that [dacc] has at [s], and the body asks [A]. A [Let_cont]
   in the body reads these lifted constants at its join
   (simplify/simplify_let_expr.ml, lines 415 to 425). *)
Definition let_static_after_result (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (bs : list FlambdaTermLanguage.static_binding)
    (body : Simplify.decl.Flambda.Expr.t) (b : FlambdaTermLanguage.expr)
    (prior : Simplify.decl.Lifted_constant_state.t)
    (r : Simplify.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  group_lifted St Gs good tenv bs r s5
  /\ later_ok St s5 r (SNRd.dacc r) (fun _ dacc1 s6 =>
       later_ok St s6 (dacc1, prior)
         (DAd.add_to_lifted_constant_accumulator None dacc1 prior)
         (fun _ dacc2 s7 =>
            forall
              g : Simplify.decl.Flow.Acc.t ->
                  M Simplify.decl.Flow.Acc.t,
              later_ok St s7 dacc2 (DAd.map_flow_acc dacc2 g)
                (fun _ dacc3 s8 =>
                   (* CR-someday mshinwell: This conjunct leaves out a
                      [Let_static] below the toplevel of the unit, where the
                      compiler stops with a fatal error
                      (simplify/simplify_named.ml, lines 190 to 198). *)
                   if_returns (bind (DAd.denv dacc3) DEd.at_unit_toplevel)
                     (fun t => t = true)
                   /\ exists tenv' : FlambdaTypingEnv.Typing_env.t,
                     FlambdaMeetKeepsSpec.typing_env_kept tenv tenv'
                     /\ terms_kept tenv tenv'
                     /\ env_follows_group good tenv bs tenv'
                     /\ from_on St s8 (fun s9 =>
                          accumulator_reads (Rs s9) dacc3 tenv'
                          /\ (forall
                                (k : Simplify.decl.Continuation.t)
                                (u : uses_type),
                                the_uses_of Rs Xs s dacc k u ->
                                the_uses_of Rs Xs s9 dacc3 k u)
                          /\ A s9 dacc3 tenv' metadata_of body b)))).

(* The arm of [asks_clause] at a [Let_static]. For what [Expr.descr]
   answers and every opening with the pattern [Static], from the state after
   [DAd.get_and_clear_lifted_constants] and [Let.defining_expr], where the
   declared [simplify_named] returns, given [simplify_function_body] at
   every fuel, its answer is [Simplified] of a result [r], and
   [let_static_after_result] holds of [r]. *)
Definition let_static_asks_arm (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       Simplify.decl.Continuation.t -> FlambdaTermLanguage.handler_metadata)
    (expr : Simplify.decl.Flambda.Expr.t)
    (bs : list FlambdaTermLanguage.static_binding) (b : FlambdaTermLanguage.expr)
    : Prop :=
  descr_then St s expr (fun dsc s1 =>
    forall le : Simplify.decl.Flambda.Let.t,
      dsc = Simplify.decl.Flambda.Let le ->
      later_ok St s1 le (open_let le) (fun _ opened s2 =>
        forall bst : Simplify.decl.Bound_static.t,
          fst opened = Simplify.decl.Bound_pattern.Static bst ->
          later_ok St s2 dacc (DAd.get_and_clear_lifted_constants dacc)
            (fun _ cleared s3 =>
               later_ok St s3 le
                 (Simplify.decl.Flambda.Let.defining_expr le)
                 (fun _ named s4 =>
                    forall f : fuel,
                      later_ok St s4 (fst cleared, fst opened, named)
                        (Simplify.decl.Simplify_named.simplify_named
                           (fst cleared) (fst opened) named
                           (Simplify.Simplify_expr.simplify_function_body
                              f))
                        (fun _ answer s5 =>
                           match answer with
                           | Simplify.decl.Simplified_named.Simplified
                               (Simplify.decl.Or_invalid.Ok r, _) =>
                             let_static_after_result St Rs Xs Gs good A s
                               dacc tenv metadata_of bs (snd opened) b
                               (snd cleared) r s5
                           | _ => False
                           end))))).

(* The data of a [Let_static] at a state [s], the field [let_static_data] of
   [in_work]. The group [bs] is of the class, so that the data alone show
   that [the_covered] admits the term. The simplified [Let] has no binding
   to place, lifted constants with the reading of a group to which [bs] is
   rebuilt, the mark of the toplevel and no closure. The simplified body is
   held at [s] and has the data [inner] under an environment at which claim
   (2) holds. *)
Definition let_static_data_at (St : states) (s : ocaml_state)
    (X : expr_readings) (G : static_readings) (good : good_type)
    (inner : inner_data) (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaTermLanguage.static_binding)
    (se : Simplify.decl.Simplified_expr.t) : Prop :=
  let_static_class bs
  /\ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : Simplify.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (tenv' : FlambdaTypingEnv.Typing_env.t)
       (bs' : list FlambdaTermLanguage.static_binding),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ held St s se_body
       /\ SE.bindings_to_place sde = []
       /\ lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs'
       /\ group_rebuilt_as good tenv bs bs'
       /\ SE.at_unit_toplevel sde = true
       /\ if_returns
            (Simplify.decl.Closure_info.in_or_out_of_closure
               (SE.closure_info sde))
            (fun c => c = Simplify.decl.Closure_info.Not_in_a_closure_)
       /\ env_follows_group good tenv bs tenv'
       /\ inner tenv' se_body.

(* ======================================================================== *)
(* 4. The arm of [asks_up_clause]: the way up                               *)
(* ======================================================================== *)

(* The arm of [asks_up_clause] at a [Let_static], for the simplified
   expression [se] of [Let_static bs b] and the state [s] and accumulator
   [uacc] at which its rebuilding starts. The fold of
   [keep_lifted_constant_only_if_used] keeps the group at every accumulator
   whose text has the flow result of [uacc]. Terms are rebuilt, and the
   body asks [A] at every environment at which claim (2) holds. *)
Definition let_static_asks_up_arm (X : expr_readings) (G : static_readings)
    (I : inline_readings) (good : good_type) (A : asks_up_type)
    (s : ocaml_state) (uacc : Simplify.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : Simplify.decl.Simplified_expr.t)
    (bs : list FlambdaTermLanguage.static_binding) (b : FlambdaTermLanguage.expr) : Prop :=
  forall (sde : SE.simplified_defining_expr)
    (rest : SE.simplified_lets_and_let_conts_)
    (terminator : SE.simplified_terminator_)
    (removed : Simplify.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se = (SE.Simplified_let sde rest, terminator, removed, is_cold)
    ->
    (* CR-someday mshinwell: This conjunct shuts out a [Let_static] that the
       compiler drops as unused. The model has no rule for it: the static
       environment of an exit would differ. *)
    (forall (bs' : list FlambdaTermLanguage.static_binding)
       (u : Simplify.decl.Upwards_acc.t),
       lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs' ->
       Simplify.env.Upwards_acc.flow_result (ua_text X u)
       = Simplify.env.Upwards_acc.flow_result (ua_text X uacc) ->
       if_returns
         (LCSs.fold (SE.lifted_constants_from_defining_expr sde) LCSs.empty
            (Simplify.Simplify_let_expr.keep_lifted_constant_only_if_used
               u))
         (fun l => lcs_of G l = Some bs'))
    (* CR-someday mshinwell: This conjunct leaves out runs in which Simplify
       does not rebuild terms. *)
    /\ if_returns
         (Simplify.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
         (art_rebuilds I)
    /\ (forall (se_body : Simplify.decl.Simplified_expr.t)
          (tenv' : FlambdaTypingEnv.Typing_env.t),
          se_parts X se_body = (rest, terminator, removed, is_cold) ->
          env_follows_group good tenv bs tenv' ->
          A s uacc tenv' se_body b).

(* ======================================================================== *)
(* 5. The claims of the way up                                              *)
(* ======================================================================== *)

(* The contracts of the way up, at the record of states [St]. *)
Record let_static_up_claims (St : states) (X : expr_readings)
    (U : up_readings) (G : static_readings) : Prop := {
  (* The fold of [keep_lifted_constant_only_if_used], given its first
     argument, over a set of lifted constants keeps the states. The
     compiler's code: simplify/lifting/lifted_constant_state.ml (fold) and
     simplify/simplify_let_expr.ml lines 19 to 38, which read the constant
     and the accumulator and add to the set. *)
  fold_keep_keeps :
    forall (lcs : LCSs.t) (uacc : Simplify.decl.Upwards_acc.t),
      call_keeps St (lcs, uacc)
        (LCSs.fold lcs LCSs.empty
           (Simplify.Simplify_let_expr.keep_lifted_constant_only_if_used
              uacc));
  (* A set of lifted constants whose reading is a group of the class is not
     empty. The compiler's code: simplify/lifting/lifted_constant_state.ml
     (is_empty). *)
  is_empty_group :
    forall (lcs : LCSs.t) (bs : list FlambdaTermLanguage.static_binding),
      lcs_of G lcs = Some bs -> let_static_class bs ->
      if_returns (LCSs.is_empty lcs) (fun b => b = false);
  (* From a state with [ok] that holds [uacc], where [acc_text_ok] holds of
     [uacc], a return of [UAd.get_and_clear_lifted_constants] is at the same
     state, with an accumulator of the same text and the empty set. The
     compiler's code:
     simplify/env/upwards_acc.ml, which reads the field and sets it to the
     empty set. *)
  get_and_clear_none :
    forall (uacc : Simplify.decl.Upwards_acc.t) (n : nat)
      (s : ocaml_state)
      (r : Simplify.decl.Upwards_acc.t * LCSs.t) (s' : ocaml_state),
      SimplifyStatesSpec.ok St s -> held St s uacc ->
      acc_text_ok X uacc ->
      run (UAd.get_and_clear_lifted_constants uacc) n s = Returned r s' ->
      s' = s /\ ua_text X (fst r) = ua_text X uacc /\ snd r = LCSs.empty;
  (* Claim (1) on the way up, for [place_lifted_constants] with no constants
     of the body and a set whose reading is a group [bs] of the class, from a
     state with [ok] that holds [uacc] and the body. Where it returns, [put]
     on the body returns at the same fuel, at a state with [ok] after the
     start and before the end, and if the term that [put] answers has the
     reading [e], the placed term has the reading [Let_static bs e]. The
     names of the accumulator are those that [put]
     leaves and the free variables of [bs]; the upwards environment, the
     creation accumulator, the flow result and [acc_text_ok] are kept. The
     compiler's code: simplify/expr_builder.ml lines 436 to 456, and
     [create_let_symbols], lines 315 to 435. *)
  (* CR-someday mshinwell: [place_one_group] has no alternative conclusion
     describing regrouped, reordered, moved or shared constants. *)
  place_one_group :
    forall (uacc : Simplify.decl.Upwards_acc.t) (lcs : LCSs.t)
      (bs : list FlambdaTermLanguage.static_binding)
      (put : Simplify.decl.Upwards_acc.t ->
             Simplify.decl.Rebuilt_expr.t ->
             M (Simplify.decl.Rebuilt_expr.t
                * Simplify.decl.Upwards_acc.t))
      (body : Simplify.decl.Rebuilt_expr.t) (n : nat) (s : ocaml_state)
      (out : Simplify.decl.Rebuilt_expr.t
             * Simplify.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok St s -> held St s (uacc, body) ->
      lcs_of G lcs = Some bs -> let_static_class bs ->
      run
        (Simplify.decl.Expr_builder.place_lifted_constants uacc lcs
           LCSs.empty put body)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (body1 : Simplify.decl.Rebuilt_expr.t)
        (uacc1 : Simplify.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok St s1 /\ SimplifyStatesSpec.stays St s s1
        /\ run (put uacc body) n s = Returned (body1, uacc1) s1
        /\ SimplifyStatesSpec.ok St s'
        /\ SimplifyStatesSpec.stays St s1 s'
        /\ held St s' out
        /\ (forall e : FlambdaTermLanguage.expr,
              rebuilt_reads X body1 e ->
              rebuilt_reads X (fst out) (FlambdaTermLanguage.Let_static bs e))
        /\ (forall y : FlambdaIdentifiers.variable,
              In y (acc_names X U (snd out))
              <-> In y (acc_names X U uacc1)
                  \/ In y (flat_map FlambdaBindersSpec.free_variables_of_binding
                            bs))
        /\ ue_of X (snd out) = ue_of X uacc1
        /\ Simplify.env.Upwards_acc.creation_dacc (ua_text X (snd out))
           = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc1)
        /\ Simplify.env.Upwards_acc.flow_result (ua_text X (snd out))
           = Simplify.env.Upwards_acc.flow_result (ua_text X uacc1)
        /\ (acc_text_ok X uacc1 -> acc_text_ok X (snd out))
}.

(* ======================================================================== *)
(* 6. The walk of the way up                                                *)
(* ======================================================================== *)

(* The walk of [rebuild_let] at a [Let_static] of the class, from the
   contracts of the walk of [rebuild_let] (SimplifyLetRebuildSpec.v) and
   those of this file. It assumes that the simplified [Let] has no binding
   to place, lifted constants with the reading [bs] that the fold of
   [keep_lifted_constant_only_if_used] keeps, the mark of the toplevel and
   no closure, and that the text of [uacc] has no lifted constant. Where
   [rebuild_let] returns [out] at [s'], [out] and [s'] are what
   [after_rebuild] returns at the same fuel of the run, from a state with
   [ok] after [s], on a term with the reading [Let_static bs e_b], where
   [e_b] is the reading of the rebuilt body. The accumulator that it is
   given has the names of [uacc] and the free variables of [bs], and keeps
   the upwards environment, the creation accumulator, the flow result and
   [acc_text_ok]. *)
Definition let_static_rebuild_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (G : static_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    let_static_up_claims (record_states starts) X U G ->
    forall (sde : SE.simplified_defining_expr)
      (bs : list FlambdaTermLanguage.static_binding)
      (re_b : Simplify.decl.Rebuilt_expr.t) (e_b : FlambdaTermLanguage.expr)
      (uacc : Simplify.decl.Upwards_acc.t)
      (after_rebuild : Simplify.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : Simplify.decl.Rebuilt_expr.t
             * Simplify.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      let_static_class bs ->
      SE.bindings_to_place sde = [] ->
      lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs ->
      SE.at_unit_toplevel sde = true ->
      if_returns
        (Simplify.decl.Closure_info.in_or_out_of_closure
           (SE.closure_info sde))
        (fun c => c = Simplify.decl.Closure_info.Not_in_a_closure_) ->
      if_returns
        (LCSs.fold (SE.lifted_constants_from_defining_expr sde) LCSs.empty
           (Simplify.Simplify_let_expr.keep_lifted_constant_only_if_used
              uacc))
        (fun l => lcs_of G l = Some bs) ->
      acc_text_ok X uacc ->
      rebuilt_reads X re_b e_b ->
      run
        (Simplify.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : Simplify.decl.Rebuilt_expr.t)
        (uacc' : Simplify.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok (record_states starts) s1
        /\ SimplifyStatesSpec.stays (record_states starts) s s1
        /\ held (record_states starts) s1 (re, uacc')
        /\ ue_of X uacc' = ue_of X uacc
        /\ Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc')
           = Simplify.env.Upwards_acc.creation_dacc (ua_text X uacc)
        /\ Simplify.env.Upwards_acc.flow_result (ua_text X uacc')
           = Simplify.env.Upwards_acc.flow_result (ua_text X uacc)
        /\ acc_text_ok X uacc'
        /\ rebuilt_reads X re (FlambdaTermLanguage.Let_static bs e_b)
        /\ (forall y : FlambdaIdentifiers.variable,
              In y (acc_names X U uacc')
              <-> In y (acc_names X U uacc)
                  \/ In y (flat_map FlambdaBindersSpec.free_variables_of_binding
                            bs))
        /\ run (after_rebuild re uacc') n s1 = Returned out s'.

(* ======================================================================== *)
(* 7. The rebuilding of the model                                           *)
(* ======================================================================== *)

(* What the way up of the case makes of the walk, in the model: a
   [Let_static] of the class whose group [bs] is rebuilt to [bs']
   ([group_rebuilt_as]), where claim (2) holds of the environment of the
   body and the body is rebuilt under it, is rebuilt to the [Let_static] of
   [bs'] and the rebuilt body. It follows from
   [let_static_bindings_rebuilt_statement] and
   [static_bindings_as_replaced_statement], at the empty list of outer
   places of claim (2). *)
Definition let_static_class_rebuilt_statement : Prop :=
  forall (good : good_type) (tenv tenv' : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers)
    (bs bs' : list FlambdaTermLanguage.static_binding)
    (body body' : FlambdaTermLanguage.expr),
    let_static_class bs -> group_rebuilt_as good tenv bs bs' ->
    env_follows_group good tenv bs tenv' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv' after body body' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaTermLanguage.Let_static bs body) (FlambdaTermLanguage.Let_static bs' body').
