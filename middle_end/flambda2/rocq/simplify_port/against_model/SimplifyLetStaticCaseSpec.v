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

(* THE CASE OF A [Let] OF STATIC CONSTANTS IN THE INDUCTION OVER A TERM,
   AGAINST THE MODEL'S RULES FOR A [Let_static] THAT BINDS NO CODE:
   FlambdaModelLetStaticSpec.v ([let_static_starts],
   [let_static_exits_shown]; [let_static_rebuilt], a congruence for the
   SAME group) and
   FlambdaModelLetStaticBindingsSpec.v ([let_static_bindings_rebuilt],
   the group rebuilt to one that gives the same static environment;
   [static_bindings_as_replaced]), both of the writer of the model's way
   up. The clauses
   that the one choice of the induction is to take at the constructor
   [Let_static], the two named claims that the application of the rule
   owes, the claims on the calls of the way up, and the walk of the way
   up, and the rebuilding of the model that the way up of the case
   makes of them. Definitions and statements only; the proofs
   ([let_static_rebuild], [let_static_class_rebuilt] and two lemmas)
   are in SimplifyLetStaticCaseProofs.v.

   THE CLASSES COVERED ([let_static_class], [group_rebuilt_as]): a
   [Let_static] that binds ONE symbol to ONE CONSTANT that is no code
   and no closure (a block, a boxed number, a string, an array of
   values), KEPT at its place, the constant (i) as given, or (ii) with
   fields replaced, each by a [Simple] that has its value from every
   start that the judgement counts (the field itself, or the canonical
   element that the environment answers for it; [simple_as]). The
   count by a run of the compiler (standard library | the tree's tests,
   default flags) of the [Let_static]s that bind no code: each binds
   one symbol (2467 | 2026); (i) kept at its place, the constant as
   given, 2310 | 363, all closed (a closed constant is never changed);
   (ii) changed, still one [Let_static] of the symbol at its place, 76 |
   894, all with a variable among the fields given (each variable
   replaced by a symbol or a constant 64 | 217; a variable still there
   12 | 677). That a field written has the value of the field is claim
   (1) below.

   OUTSIDE: (iii) a [Let_static] dropped as unused: 81 | 675; no rule
   (the static environment of an exit would differ), shut out on the
   way up; (iv) a group regrouped, put in another order or another
   place, or shared (none counted); (v) a group that binds code or a
   closure; a [Let_static] not at the toplevel of the unit (the
   compiler stops) or in a closure. The rules license none of (iii) to
   (v).

   THE TWO NAMED CLAIMS THAT THE APPLICATION OF THE RULE OWES:
   - (1) THE GROUP, REBUILT TO ONE OF THE SAME VALUES, in order,
     grouping and place. On the way down, [group_lifted]: the declared
     [simplify_named] answers a result with no binding to place whose
     accumulator has, as its lifted constants, a set that reads as a
     list of bindings that [group_rebuilt_as] relates to the group
     given (the same symbols, in the same order, the same kinds of
     constant, each field the field or one of its value), at the
     toplevel and not in a closure. On the way up, the claim
     [place_one_group] of [let_static_up_claims]: placing that set
     makes one [Let] of those bindings around the body, and nothing
     else. The tester can ask both (a count asks the whole of the way up;
     that a field written is the field or its canonical element is
     asked of the environment where the [Let] is simplified);
   - (2) THE ENVIRONMENT FOLLOWS THE GROUP, [env_follows_group]: the
     environment that the accumulator handed to the body reads as is one
     at which [let_static_starts] holds, AT THE PROPERTY THAT THE
     INDUCTION CARRIES ([good], with every list of outer places kept),
     not only at the property that every valuation has (the rule's own
     [let_static_starts_typed]), OF THE GROUP GIVEN (the compiler's
     environment is made from the group rebuilt; the model's
     [let_static_starts_as] turns the one into the other under
     [static_bindings_as]). It is asked in the arm of the way down
     and given by the way down to the data; what the tester can ask of
     it is that the environment of the body binds the symbol with the
     type of its constant.

   THE PATH DOWN (the text of [simplify_let0], Simplify_let_expr.v).
   [Expr.descr] answers a [Let]; the opening gives the pattern [Static]
   and the body; the defining expression is [Static_consts] of a group
   that reads as the model's bindings ([let_static_reads_arm]). The
   lifted constants are set aside; [simplify_named] answers as (1); the
   constants set aside are put back, the data flow is recorded, and the
   accumulator that goes to the body reads as an environment as (2); the
   body asks [A] there ([let_static_asks_arm]). The simplified [Let] has
   no binding, the group as its lifted constants, the mark of the
   toplevel and the simplified body ([let_static_data_at]). The exits
   of the body are those of the [Let_static]
   ([let_static_exits_shown]).

   THE PATH UP ([rebuild_let], its branch that places constants). The
   body is rebuilt first. At [rebuild_let]: not in a closure, the fold
   of [keep_lifted_constant_only_if_used] keeps the group (a symbol of
   it is among the names required: (iii) is shut out here); there are
   constants to place and the unit is at its toplevel, so the
   constants of the body (none: [acc_text_ok]) are taken out of the
   accumulator and [EB.place_lifted_constants] places the group around
   the body, around which [put_bindings_around_body] has put no binding
   ([let_static_asks_up_arm], [let_static_up_claims]). The term rebuilt
   reads as [Let_static bs e_b] where the rebuilt body reads as [e_b]
   ([let_static_rebuild_statement]); the model's [let_static_rebuilt]
   then gives the rebuilding from that of the body.

   WHAT THE INDUCTION AND THE LANDED FORMS MUST GAIN FOR THE CASE (not
   in this file; of their writers): [in_seven] of the induction admits
   seven constructors, so the induction gains [Let_static] and two
   premises ([down_case .. is_let_static], [up_case .. is_let_static]);
   [term_data] (SimplifyExprFormsSpec.v) is False at [Let_static], so
   [in_work] gains a field of the data of a [Let_static]
   ([let_static_data_at]) and [term_data] its arm; the one choice takes
   the three arms here at [Let_static], [let_static_class] in
   [the_covered], and the readings of statics ([static_readings]) as an
   argument. A RISK TO CHECK: the body is simplified with the group
   among the lifted constants of the accumulator; a [Let_cont] in the
   body reads them at its join (simplify_let_expr.ml, lines 415 to 425),
   and its landed cases may ask that there are none.

   THE CLAIMS OF THE WAY UP ([let_static_up_claims]), each ASSUMED, NOT
   PROVED, one line each in the compiler's terms:
   - [fold_keep_keeps]: the fold of [keep_lifted_constant_only_if_used]
     over the lifted constants keeps the states;
   - [is_empty_group]: a set of lifted constants that reads as a group
     of the class is not empty;
   - [get_and_clear_none]: [UA.get_and_clear_lifted_constants] of an
     accumulator with no lifted constants answers it and the empty set;
   - [place_one_group]: claim (1) on the way up (above).
   What [put_bindings_around_body] does with no binding is walked
   through its text, by the claims of the walk of [rebuild_let]
   (SimplifyLetRebuildSpec.v) and the landed [inline_texts] and
   [inline_terms].

   This file follows no file of the compiler but in what its claims say
   (the CR above). *)

From Stdlib Require Import ZArith List.
From SimplifyPort Require Import Port_monad Kit_laws.
Require SimplifyPort.Simplify_expr SimplifyPort.Simplify_let_expr.
Require SimplifyPort.env.Upwards_acc.
From SimplifyPort.decl Require Bound_pattern Bound_static Closure_info
  Downwards_acc Downwards_env Expr_builder Flambda Lifted_constant_state
  Or_invalid Rebuilt_expr Removed_operations Simplified_expr
  Simplified_named Simplify_named Simplify_named_result Upwards_acc.
From OxCamlFlambda2 Require FlambdaModel FlambdaBindersSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require FlambdaTypingEnv FlambdaMeetKeepsSpec.
From SimplifyPortAgainstModel Require Import SimplifyExprCorrectBaseSpec
  SimplifyLetDownSpec SimplifyLetClausesSpec SimplifyLetRebuildSpec.
From SimplifyPortAgainstModel Require FlambdaModelExitsSpec
  FlambdaModelLetStaticSpec FlambdaModelLetStaticBindingsSpec.
Import ListNotations.

Module SNRd := SimplifyPort.decl.Simplify_named_result.
Module DAd := SimplifyPort.decl.Downwards_acc.
Module DEd := SimplifyPort.decl.Downwards_env.
Module UAd := SimplifyPort.decl.Upwards_acc.
Module LCSs := SimplifyPort.decl.Lifted_constant_state.

(* ======================================================================== *)
(* 1. The class, and the readings of statics                                *)
(* ======================================================================== *)

(* THE CLASSES: ONE SYMBOL BOUND TO ONE CONSTANT that is no code and no
   closure. *)
Definition let_static_class (bs : list FlambdaModel.static_binding)
    : Prop :=
  exists (sym : FlambdaModel.symbol) (const : FlambdaModel.static_const),
    bs = [FlambdaModel.Bind_symbol sym const]
    /\ match const with
       | FlambdaModel.Static_const_block _ _
       | FlambdaModel.Static_const_boxed_number _
       | FlambdaModel.Static_const_immutable_string _
       | FlambdaModel.Static_const_immutable_value_array _ => True
       | _ => False
       end.

(* Such a group binds no code: the premise of the model's rules. *)
Definition let_static_class_no_code_statement : Prop :=
  forall bs : list FlambdaModel.static_binding,
    let_static_class bs ->
    FlambdaModelLetStaticSpec.bindings_bind_no_code bs = true.

(* CLAIM (1), THE GROUP REBUILT TO ONE OF THE SAME VALUES: [bs'] has
   the bindings of [bs], one for one, each [Simple] of each constant
   replaced by one that has its value from every start under [tenv] at
   [good] (FlambdaModelLetStaticBindingsSpec.v; [simple_as] of
   FlambdaModelExitsSpec.v: the [Simple] itself, or its canonical
   element). Class (i) is [bs' = bs]. *)
Definition group_rebuilt_as (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs bs' : list FlambdaModel.static_binding) : Prop :=
  Forall2
    (FlambdaModelLetStaticBindingsSpec.static_binding_replaced
       (FlambdaModelExitsSpec.simple_as good tenv))
    bs bs'.

(* A group rebuilt so is of the classes where the group given is. *)
Definition group_rebuilt_class_statement : Prop :=
  forall (good : good_type) (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs bs' : list FlambdaModel.static_binding),
    let_static_class bs -> group_rebuilt_as good tenv bs bs' ->
    let_static_class bs'.

(* THE READINGS OF STATICS, AT A STATE (new; as the other readings, an
   argument): the pattern and the group of a [Let] given read as the
   model's bindings, in their order; a set of lifted constants reads as
   the bindings of the one [Let_static] that placing it would make, in
   their order. *)
Record static_readings : Type := {
  group_of :
    SimplifyPort.decl.Bound_static.t ->
    SimplifyPort.decl.Flambda.Static_const_group.t ->
    option (list FlambdaModel.static_binding);
  lcs_of :
    SimplifyPort.decl.Lifted_constant_state.t ->
    option (list FlambdaModel.static_binding)
}.

(* CLAIM (2), THE ENVIRONMENT FOLLOWS THE GROUP: [let_static_starts] at
   the property [good] that the induction carries, with every list of
   outer places kept (the like of [let_starts_all]). *)
Definition env_follows_group (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaModel.static_binding)
    (tenv' : FlambdaTypingEnv.Typing_env.t) : Prop :=
  forall outers : list (FlambdaTypingEnv.Typing_env.t
                        * FlambdaSemanticsSpec.env),
    FlambdaModelExitsSpec.outers_known tenv outers ->
    FlambdaModelLetStaticSpec.let_static_starts
      (FlambdaModelExitsSpec.within_all good outers)
      (FlambdaModelExitsSpec.within_all good outers) tenv bs tenv'.

(* ======================================================================== *)
(* 2. The arm of [reads_clause]                                             *)
(* ======================================================================== *)

(* [Expr.descr] answers a [Let]; its opening gives the pattern [Static]
   of [bst] and a body; its defining expression is [Static_consts] of a
   group; at each state with [ok] that the state after
   [Let.defining_expr] stays to, the pattern and the group read as [bs],
   of the class, and the body reads as [b] ([A]). The opening does not
   rename symbols: no variant is taken. *)
Definition let_static_reads_arm (St : states)
    (Gs : ocaml_state -> static_readings) (A : reads_type)
    (s : ocaml_state) (expr : SimplifyPort.decl.Flambda.Expr.t)
    (bs : list FlambdaModel.static_binding) (b : FlambdaModel.expr)
    : Prop :=
  let_static_class bs
  /\ descr_then St s expr (fun dsc s1 =>
       exists le : SimplifyPort.decl.Flambda.Let.t,
         dsc = SimplifyPort.decl.Flambda.Let le
         /\ later_ok St s1 le (open_let le) (fun _ opened s2 =>
              exists bst : SimplifyPort.decl.Bound_static.t,
                fst opened = SimplifyPort.decl.Bound_pattern.Static bst
                /\ later_ok St s2 le
                     (SimplifyPort.decl.Flambda.Let.defining_expr le)
                     (fun _ named s3 =>
                        exists
                          g : SimplifyPort.decl.Flambda.Static_const_group.t,
                          named = SimplifyPort.decl.Flambda.Static_consts g
                          /\ from_on St s3 (fun s4 =>
                               group_of (Gs s4) bst g = Some bs
                               /\ A s4 (snd opened) b)))).

(* ======================================================================== *)
(* 3. The arm of [asks_clause]: the way down                                *)
(* ======================================================================== *)

(* CLAIM (1) ON THE WAY DOWN, THE GROUP LIFTED: of a result [r] of
   [simplify_named], from the state [s5] at which it returned: no
   binding to place; [SNR.dacc] answers an accumulator whose lifted
   constants read, at each state with [ok] that the state after
   [SNR.dacc] stays to, as one [bs'] to which [bs] is
   rebuilt ([group_rebuilt_as] at [good] and [tenv]), whose closure
   information is of no closure. *)
Definition group_lifted (St : states)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaModel.static_binding)
    (r : SimplifyPort.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  if_returns (SNRd.bindings_to_place r) (fun l => l = [])
  /\ later_ok St s5 r (SNRd.dacc r) (fun _ dacc1 s6 =>
       (exists bs' : list FlambdaModel.static_binding,
          group_rebuilt_as good tenv bs bs'
          /\ from_on St s6 (fun s7 =>
               if_returns (DAd.get_lifted_constants dacc1)
                 (fun l => lcs_of (Gs s7) l = Some bs')))
       /\ if_returns (bind (DAd.denv dacc1) DEd.closure_info)
            (fun ci =>
               if_returns
                 (SimplifyPort.decl.Closure_info.in_or_out_of_closure ci)
                 (fun c =>
                    c = SimplifyPort.decl.Closure_info.Not_in_a_closure_))).

(* AFTER A RESULT [r] OF [simplify_named]: claim (1); [SNR.dacc]
   answers [dacc1]; the lifted constants set aside are put back; the
   record of the data flow is mapped, WITH EVERY FUNCTION; the
   accumulator [dacc3] that goes to the body is at the toplevel of the
   unit (claim (1)) and: for ONE environment
   [tenv'] that keeps [tenv], with what may occur in terms, at which
   claim (2) holds, at each state with [ok] that the state after the
   calls that make it stays to, it reads as [tenv'], its uses
   of each continuation are those of [dacc] at [s], and the body asks
   what [A] says. *)
Definition let_static_after_result (St : states)
    (Rs : ocaml_state -> readings) (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (bs : list FlambdaModel.static_binding)
    (body : SimplifyPort.decl.Flambda.Expr.t) (b : FlambdaModel.expr)
    (prior : SimplifyPort.decl.Lifted_constant_state.t)
    (r : SimplifyPort.decl.Simplify_named_result.t) (s5 : ocaml_state)
    : Prop :=
  group_lifted St Gs good tenv bs r s5
  /\ later_ok St s5 r (SNRd.dacc r) (fun _ dacc1 s6 =>
       later_ok St s6 (dacc1, prior)
         (DAd.add_to_lifted_constant_accumulator None dacc1 prior)
         (fun _ dacc2 s7 =>
            forall
              g : SimplifyPort.decl.Flow.Acc.t ->
                  M SimplifyPort.decl.Flow.Acc.t,
              later_ok St s7 dacc2 (DAd.map_flow_acc dacc2 g)
                (fun _ dacc3 s8 =>
                   if_returns (bind (DAd.denv dacc3) DEd.at_unit_toplevel)
                     (fun t => t = true)
                   /\ exists tenv' : FlambdaTypingEnv.Typing_env.t,
                     FlambdaMeetKeepsSpec.typing_env_kept tenv tenv'
                     /\ terms_kept tenv tenv'
                     /\ env_follows_group good tenv bs tenv'
                     /\ from_on St s8 (fun s9 =>
                          accumulator_reads (Rs s9) dacc3 tenv'
                          /\ (forall
                                (k : SimplifyPort.decl.Continuation.t)
                                (u : uses_type),
                                the_uses_of Rs Xs s dacc k u ->
                                the_uses_of Rs Xs s9 dacc3 k u)
                          /\ A s9 dacc3 tenv' metadata_of body b)))).

(* THE ARM OF A [Let_static] OF [asks_clause]: for what [Expr.descr]
   answers and every opening with the pattern [Static]: from the state
   after [DA.get_and_clear_lifted_constants] and [Let.defining_expr],
   what the declared [simplify_named] answers, with the function for
   the bodies of functions of the text at every fuel, is a result, and
   after it [let_static_after_result]. *)
Definition let_static_asks_arm (St : states) (Rs : ocaml_state -> readings)
    (Xs : ocaml_state -> expr_readings)
    (Gs : ocaml_state -> static_readings) (good : good_type)
    (A : asks_type) (s : ocaml_state) (dacc : DA.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (metadata_of :
       SimplifyPort.decl.Continuation.t -> FlambdaModel.handler_metadata)
    (expr : SimplifyPort.decl.Flambda.Expr.t)
    (bs : list FlambdaModel.static_binding) (b : FlambdaModel.expr)
    : Prop :=
  descr_then St s expr (fun dsc s1 =>
    forall le : SimplifyPort.decl.Flambda.Let.t,
      dsc = SimplifyPort.decl.Flambda.Let le ->
      later_ok St s1 le (open_let le) (fun _ opened s2 =>
        forall bst : SimplifyPort.decl.Bound_static.t,
          fst opened = SimplifyPort.decl.Bound_pattern.Static bst ->
          later_ok St s2 dacc (DAd.get_and_clear_lifted_constants dacc)
            (fun _ cleared s3 =>
               later_ok St s3 le
                 (SimplifyPort.decl.Flambda.Let.defining_expr le)
                 (fun _ named s4 =>
                    forall f : fuel,
                      later_ok St s4 (fst cleared, fst opened, named)
                        (SimplifyPort.decl.Simplify_named.simplify_named
                           (fst cleared) (fst opened) named
                           (SimplifyPort.Simplify_expr.simplify_function_body
                              f))
                        (fun _ answer s5 =>
                           match answer with
                           | SimplifyPort.decl.Simplified_named.Simplified
                               (SimplifyPort.decl.Or_invalid.Ok r, _) =>
                             let_static_after_result St Rs Xs Gs good A s
                               dacc tenv metadata_of bs (snd opened) b
                               (snd cleared) r s5
                           | _ => False
                           end))))).

(* THE DATA OF A [Let_static] AT A STATE [s] (the field [let_static_data]
   of [in_work]): the group given is of the classes (so a case that
   rebuilds a term inside has, from its data, that [the_covered] admits
   it); the simplified [Let] has no binding, lifted constants
   that read as a group to which [bs] is rebuilt, the mark of the
   toplevel, no closure; the simplified body is held
   at [s] and has the data of the body under an environment at which
   claim (2) holds. *)
Definition let_static_data_at (St : states) (s : ocaml_state)
    (X : expr_readings) (G : static_readings) (good : good_type)
    (inner : inner_data) (tenv : FlambdaTypingEnv.Typing_env.t)
    (bs : list FlambdaModel.static_binding)
    (se : SimplifyPort.decl.Simplified_expr.t) : Prop :=
  let_static_class bs
  /\ exists (sde : SE.simplified_defining_expr)
       (rest : SE.simplified_lets_and_let_conts_)
       (terminator : SE.simplified_terminator_)
       (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool)
       (se_body : SE.t) (tenv' : FlambdaTypingEnv.Typing_env.t)
       (bs' : list FlambdaModel.static_binding),
       se_parts X se
       = (SE.Simplified_let sde rest, terminator, removed, is_cold)
       /\ se_parts X se_body = (rest, terminator, removed, is_cold)
       /\ held St s se_body
       /\ SE.bindings_to_place sde = []
       /\ lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs'
       /\ group_rebuilt_as good tenv bs bs'
       /\ SE.at_unit_toplevel sde = true
       /\ if_returns
            (SimplifyPort.decl.Closure_info.in_or_out_of_closure
               (SE.closure_info sde))
            (fun c => c = SimplifyPort.decl.Closure_info.Not_in_a_closure_)
       /\ env_follows_group good tenv bs tenv'
       /\ inner tenv' se_body.

(* ======================================================================== *)
(* 4. The arm of [asks_up_clause]: the way up                               *)
(* ======================================================================== *)

(* THE ARM OF A [Let_static] OF [asks_up_clause], of the simplified
   expression [se] of [Let_static bs b], at the state [s] and the
   accumulator [uacc] at which its rebuilding starts: the fold of
   [keep_lifted_constant_only_if_used] keeps the group at every
   accumulator whose text has the flow result of [uacc] (the test reads
   the names required and the code reachable, fields of that result; it
   is made at the accumulator that the body is rebuilt to, which keeps
   the flow result) (CLASS (iii), THE DROPPED [Let_static], IS SHUT
   OUT); terms are rebuilt; and
   the body asks [A] at every environment at which claim (2) holds. *)
Definition let_static_asks_up_arm (X : expr_readings) (G : static_readings)
    (I : inline_readings) (good : good_type) (A : asks_up_type)
    (s : ocaml_state) (uacc : SimplifyPort.decl.Upwards_acc.t)
    (tenv : FlambdaTypingEnv.Typing_env.t)
    (se : SimplifyPort.decl.Simplified_expr.t)
    (bs : list FlambdaModel.static_binding) (b : FlambdaModel.expr) : Prop :=
  forall (sde : SE.simplified_defining_expr)
    (rest : SE.simplified_lets_and_let_conts_)
    (terminator : SE.simplified_terminator_)
    (removed : SimplifyPort.decl.Removed_operations.t) (is_cold : bool),
    se_parts X se = (SE.Simplified_let sde rest, terminator, removed, is_cold)
    ->
    (forall (bs' : list FlambdaModel.static_binding)
       (u : SimplifyPort.decl.Upwards_acc.t),
       lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs' ->
       SimplifyPort.env.Upwards_acc.flow_result (ua_text X u)
       = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc) ->
       if_returns
         (LCSs.fold (SE.lifted_constants_from_defining_expr sde) LCSs.empty
            (SimplifyPort.Simplify_let_expr.keep_lifted_constant_only_if_used
               u))
         (fun l => lcs_of G l = Some bs'))
    /\ if_returns
         (SimplifyPort.env.Upwards_acc.are_rebuilding_terms (ua_text X uacc))
         (art_rebuilds I)
    /\ (forall (se_body : SimplifyPort.decl.Simplified_expr.t)
          (tenv' : FlambdaTypingEnv.Typing_env.t),
          se_parts X se_body = (rest, terminator, removed, is_cold) ->
          env_follows_group good tenv bs tenv' ->
          A s uacc tenv' se_body b).

(* ======================================================================== *)
(* 5. The claims of the way up                                              *)
(* ======================================================================== *)

Record let_static_up_claims (St : states) (X : expr_readings)
    (U : up_readings) (G : static_readings) : Prop := {
  (* The fold of [keep_lifted_constant_only_if_used], given its first
     argument, over a set of lifted constants keeps the states. *)
  (* ASSUMED. Read: simplify/lifting/lifted_constant_state.ml (fold) and
     simplify/simplify_let_expr.ml 19 to 38 (reads of the constant and
     of the accumulator, and [LCS.add]). An entry of the list of record
     would give it. Not tested. *)
  fold_keep_keeps :
    forall (lcs : LCSs.t) (uacc : SimplifyPort.decl.Upwards_acc.t),
      call_keeps St (lcs, uacc)
        (LCSs.fold lcs LCSs.empty
           (SimplifyPort.Simplify_let_expr.keep_lifted_constant_only_if_used
              uacc));
  (* A set of lifted constants that reads as a group of the class is not
     empty. *)
  (* ASSUMED. Read: simplify/lifting/lifted_constant_state.ml
     (is_empty). Not tested. *)
  is_empty_group :
    forall (lcs : LCSs.t) (bs : list FlambdaModel.static_binding),
      lcs_of G lcs = Some bs -> let_static_class bs ->
      if_returns (LCSs.is_empty lcs) (fun b => b = false);
  (* [UA.get_and_clear_lifted_constants] of an accumulator whose text has
     no lifted constant answers, at the same state, an accumulator of the
     same text and the empty set. *)
  (* ASSUMED. Read: simplify/env/upwards_acc.ml (a field read and set to
     the empty set). Not tested. *)
  get_and_clear_none :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t) (n : nat)
      (s : ocaml_state)
      (r : SimplifyPort.decl.Upwards_acc.t * LCSs.t) (s' : ocaml_state),
      SimplifyStatesSpec.ok St s -> held St s uacc ->
      acc_text_ok X uacc ->
      run (UAd.get_and_clear_lifted_constants uacc) n s = Returned r s' ->
      s' = s /\ ua_text X (fst r) = ua_text X uacc /\ snd r = LCSs.empty;
  (* CLAIM (1) ON THE WAY UP, THE SAME GROUP PLACED:
     [EB.place_lifted_constants], with no constants of the body and a set
     that reads as a group of the class, runs [put] on the body given,
     then places the group as ONE [Let] of the same bindings around what
     [put] answers, and nothing else. The term reads as [Let_static bs e]
     where what [put] answers reads as [e]; the names of the accumulator
     are those that [put] leaves and the variables of the constant; the
     upwards environment, the creation accumulator, the flow result and
     [acc_text_ok] are kept. *)
  (* ASSUMED. Read: simplify/expr_builder.ml 436 to 456 and
     [create_let_symbols], 315 to 435 (no symbol projection: no other
     [Let]). Tested in part (counted on the stdlib and the tests: one
     [Let_static] of the symbol at its place, the constant as given, no
     other grouping or order, no other [Let] placed at that place). *)
  place_one_group :
    forall (uacc : SimplifyPort.decl.Upwards_acc.t) (lcs : LCSs.t)
      (bs : list FlambdaModel.static_binding)
      (put : SimplifyPort.decl.Upwards_acc.t ->
             SimplifyPort.decl.Rebuilt_expr.t ->
             M (SimplifyPort.decl.Rebuilt_expr.t
                * SimplifyPort.decl.Upwards_acc.t))
      (body : SimplifyPort.decl.Rebuilt_expr.t) (n : nat) (s : ocaml_state)
      (out : SimplifyPort.decl.Rebuilt_expr.t
             * SimplifyPort.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok St s -> held St s (uacc, body) ->
      lcs_of G lcs = Some bs -> let_static_class bs ->
      run
        (SimplifyPort.decl.Expr_builder.place_lifted_constants uacc lcs
           LCSs.empty put body)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (body1 : SimplifyPort.decl.Rebuilt_expr.t)
        (uacc1 : SimplifyPort.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok St s1 /\ SimplifyStatesSpec.stays St s s1
        /\ run (put uacc body) n s = Returned (body1, uacc1) s1
        /\ SimplifyStatesSpec.ok St s'
        /\ SimplifyStatesSpec.stays St s1 s'
        /\ held St s' out
        /\ (forall e : FlambdaModel.expr,
              rebuilt_reads X body1 e ->
              rebuilt_reads X (fst out) (FlambdaModel.Let_static bs e))
        /\ (forall y : FlambdaModel.variable,
              In y (acc_names X U (snd out))
              <-> In y (acc_names X U uacc1)
                  \/ In y (flat_map FlambdaBindersSpec.free_variables_of_binding
                            bs))
        /\ ue_of X (snd out) = ue_of X uacc1
        /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X (snd out))
           = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc1)
        /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X (snd out))
           = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc1)
        /\ (acc_text_ok X uacc1 -> acc_text_ok X (snd out))
}.

(* ======================================================================== *)
(* 6. The walk of the way up                                                *)
(* ======================================================================== *)

(* THE WALK OF [rebuild_let] AT A [Let_static] OF THE CLASS: from the
   claims of the walk of [rebuild_let] (SimplifyLetRebuildSpec.v) and
   those of this file, where the simplified [Let] has no binding, lifted
   constants that read as [bs] and that the fold of
   [keep_lifted_constant_only_if_used] keeps, the mark of the toplevel,
   and no closure, at an accumulator whose text has no
   lifted constant: where the run of [rebuild_let] RETURNS [out] at
   [s'], [out] and [s'] are what a run of [after_rebuild] returns, at
   the same fuel of the run, from a state with [ok] that the state at
   which [rebuild_let] is called stays to (that state or one after it),
   on a term that reads as [Let_static bs e_b], where the rebuilt body
   reads as [e_b], with the names of the accumulator given and the
   variables of the group, and its upwards environment, creation
   accumulator, flow result and [acc_text_ok]. The statement does not
   say that [rebuild_let] called [after_rebuild], nor how often. *)
Definition let_static_rebuild_statement : Prop :=
  forall (starts : run_start -> Prop) (R : readings) (X : expr_readings)
    (U : up_readings) (I : inline_readings) (G : static_readings),
    let_rebuild_claims R X U I -> inline_texts X -> inline_terms R X U I ->
    let_static_up_claims (record_states starts) X U G ->
    forall (sde : SE.simplified_defining_expr)
      (bs : list FlambdaModel.static_binding)
      (re_b : SimplifyPort.decl.Rebuilt_expr.t) (e_b : FlambdaModel.expr)
      (uacc : SimplifyPort.decl.Upwards_acc.t)
      (after_rebuild : SimplifyPort.decl.Simplify_common.after_rebuild)
      (n : nat) (s : ocaml_state)
      (out : SimplifyPort.decl.Rebuilt_expr.t
             * SimplifyPort.decl.Upwards_acc.t)
      (s' : ocaml_state),
      SimplifyStatesSpec.ok (record_states starts) s ->
      held (record_states starts) s (sde, re_b, uacc) ->
      let_static_class bs ->
      SE.bindings_to_place sde = [] ->
      lcs_of G (SE.lifted_constants_from_defining_expr sde) = Some bs ->
      SE.at_unit_toplevel sde = true ->
      if_returns
        (SimplifyPort.decl.Closure_info.in_or_out_of_closure
           (SE.closure_info sde))
        (fun c => c = SimplifyPort.decl.Closure_info.Not_in_a_closure_) ->
      if_returns
        (LCSs.fold (SE.lifted_constants_from_defining_expr sde) LCSs.empty
           (SimplifyPort.Simplify_let_expr.keep_lifted_constant_only_if_used
              uacc))
        (fun l => lcs_of G l = Some bs) ->
      acc_text_ok X uacc ->
      rebuilt_reads X re_b e_b ->
      run
        (SimplifyPort.decl.Simplify_let_expr.rebuild_let (sde, re_b) uacc
           after_rebuild)
        n s
      = Returned out s' ->
      exists (s1 : ocaml_state) (re : SimplifyPort.decl.Rebuilt_expr.t)
        (uacc' : SimplifyPort.decl.Upwards_acc.t),
        SimplifyStatesSpec.ok (record_states starts) s1
        /\ SimplifyStatesSpec.stays (record_states starts) s s1
        /\ held (record_states starts) s1 (re, uacc')
        /\ ue_of X uacc' = ue_of X uacc
        /\ SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc')
           = SimplifyPort.env.Upwards_acc.creation_dacc (ua_text X uacc)
        /\ SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc')
           = SimplifyPort.env.Upwards_acc.flow_result (ua_text X uacc)
        /\ acc_text_ok X uacc'
        /\ rebuilt_reads X re (FlambdaModel.Let_static bs e_b)
        /\ (forall y : FlambdaModel.variable,
              In y (acc_names X U uacc')
              <-> In y (acc_names X U uacc)
                  \/ In y (flat_map FlambdaBindersSpec.free_variables_of_binding
                            bs))
        /\ run (after_rebuild re uacc') n s1 = Returned out s'.

(* ======================================================================== *)
(* 7. The rebuilding of the model                                           *)
(* ======================================================================== *)

(* WHAT THE WAY UP OF THE CASE MAKES OF THE WALK: a [Let_static] of the
   classes whose group is rebuilt so ([group_rebuilt_as]), where claim
   (2) holds of the environment of the body and the body is rebuilt
   under it, is rebuilt, its group rebuilt and its body rebuilt. By the
   model's [let_static_bindings_rebuilt] (with
   [static_bindings_as_replaced]), at the list of no outer place of
   claim (2). *)
Definition let_static_class_rebuilt_statement : Prop :=
  forall (good : good_type) (tenv tenv' : FlambdaTypingEnv.Typing_env.t)
    (after : FlambdaModelExitsSpec.answers)
    (bs bs' : list FlambdaModel.static_binding)
    (body body' : FlambdaModel.expr),
    let_static_class bs -> group_rebuilt_as good tenv bs bs' ->
    env_follows_group good tenv bs tenv' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv' after body body' ->
    FlambdaModelExitsSpec.rebuilt_under good tenv after
      (FlambdaModel.Let_static bs body) (FlambdaModel.Let_static bs' body').
