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


(* When the body of other code, inlined, refines a direct call: code
   that is the same as the code called up to bound names once the
   older versions that the two state are forgotten, and code whose
   body refines the body of the code called.

   This file is to be reviewed: the statements. It has no definition.

   In [refines source target] and [expr_refines source target]
   (FlambdaSemanticsSpec.v) the target refines the source. In every
   refinement here the source is the direct call and the target is the
   code inlined.

   FlambdaInlineFreshSpec.inlined_at fresh c r ap is the body of the
   code [c] inlined at the call [ap]: [my_closure] and the parameters
   of [c] are exchanged for the variables [fresh]; the renaming [r] is
   applied to the body; a [Let] binds the variable for each parameter
   to its argument; and, where the call has a callee, a [Let] around
   those binds the variable for [my_closure] to the callee. No
   [Let_cont] is made. FlambdaInlineFreshSpec.inlinable_at_fresh ap c r
   has the premises of inlining that are not about the fresh
   variables; among them, [r] moves no variable and takes the return
   continuation of [c] to the continuation of the call and the
   exception continuation of [c] to that of the call. The variables
   [fresh] are right for [c] at [ap] where there is one for
   [my_closure] and one for each parameter, they are different from
   one another, and none is [my_closure], a parameter of [c] or free in
   an argument of the call. A variable of [fresh] may be bound inside
   the body. FlambdaInlineFreshSpec.inline_at_state_statement is the
   statement of the tree for the code that the static environment
   binds at the code id of the call.

   What is stated, in this order.
   - Where [rho] moves no variable, [inlined_at] of the code renamed
     by [rho], with [r], is [inlined_at] of the code with [r] after
     [rho]; and [inlinable_at_fresh] holds of the code renamed by
     [rho] and [r] exactly when it holds of the code and [r] after
     [rho].
   - FlambdaAlphaFreshSpec.alpha_code asks of two pieces of code equal
     metadata and bodies that, opened at fresh binders, are the same
     up to bound names; FlambdaCompareSpec.code_eqb is a test of two
     pieces of code. FlambdaBindersSpec.code_is_closed and
     FlambdaBindersSpec.code_binders_distinct are the two conditions
     on code of a well-formed term. Of two pieces of code of which
     both conditions hold, [alpha_code] says that the two are the same
     up to bound names; without the conditions it may relate code
     whose return and exception continuations are two names to code
     in which they are one name. Where [c] is closed, [alpha_code]
     relates [c] to [c] renamed. Where both conditions hold of two
     pieces of code, the test answers [true] of the two exactly when
     [alpha_code] relates them. [alpha_code] asks equal metadata, and
     the metadata of code holds the older version that the code states;
     where [alpha_code] relates two pieces of code, it relates the two
     with the older versions forgotten in each and in the code inside
     each (FlambdaForgetVersionsSpec.forget_versions_code).
   - Where the static environment binds the code id of the direct call
     [ap] to [c]; both conditions hold of [c]; the binders of [c']
     repeat no name; [alpha_code] relates [c] and [c'] with their older
     versions forgotten; [inlinable_at_fresh ap c' r] holds; and
     [fresh] is right for [c'] at [ap]: [inlined_at fresh c' r ap]
     refines the call, from the state of the call. Under the same
     premises on the two pieces of code, on [r] and on [fresh], and
     with no premise on a static environment: the term that binds the
     code id to [c] around [inlined_at fresh c' r ap] refines the term
     that binds it to [c] around the call, under all environments.
   - Where the static environment binds the code id of the direct call
     [ap] to [c]; [c'] has the parameters, [my_closure] and the two
     continuations of [c], and its metadata gives the parameters the
     kinds that the metadata of [c] gives them
     (FlambdaModel.code_params_kinds); the body of [c'] refines the
     body of [c] under all environments; [inlinable_at_fresh ap c r]
     holds; and [fresh] is right for [c] at [ap]:
     [inlined_at fresh c' r ap] refines the call, from the state of the
     call. Where, in the place of that premise on the bodies, the body
     of [c'] refines the body of [c] modulo a comparison [E] of exits,
     and the heap of the state of the call binds every location that
     the state holds: [inlined_at fresh c' r ap] refines the call
     modulo [E]. Nothing is asked of [E].
   The proofs are in FlambdaInlineOtherCodeProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaSemanticsSpec FlambdaBindersSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaApplySpec
  FlambdaFreshQuantifierSpec FlambdaFreshBindersSpec FlambdaAlphaFreshSpec
  FlambdaCompareSpec FlambdaLocationsMachineSpec FlambdaRefinesModuloSpec
  FlambdaForgetVersionsSpec FlambdaInlineFreshSpec.
Import ListNotations.

(* ======================================================================== *)
(* The code renamed first                                                   *)
(* ======================================================================== *)

(* Where [rho] moves no variable, to inline the code renamed by [rho],
   with [r], gives the term that to inline the code, with [r] after
   [rho], gives. [rho] may rename any continuation of the code and of
   its body. *)
Definition inlined_at_renamed_code_statement : Prop :=
  ∀ (fresh : list variable) (c : code) (r rho : renaming) (ap : apply_expr),
    (∀ x : variable, rename_variable rho x = x) ->
    inlined_at fresh (rename_code rho c) r ap
    = inlined_at fresh c (compose_renaming r rho) ap.

(* Where [rho] moves no variable, [inlinable_at_fresh] holds of the
   code renamed by [rho] and [r] exactly when it holds of the code and
   [r] after [rho]. *)
Definition inlinable_at_fresh_renamed_code_statement : Prop :=
  ∀ (ap : apply_expr) (c : code) (r rho : renaming),
    (∀ x : variable, rename_variable rho x = x) ->
    (inlinable_at_fresh ap (rename_code rho c) r
     <-> inlinable_at_fresh ap c (compose_renaming r rho)).

(* ======================================================================== *)
(* Code that is the same up to bound names                                  *)
(* ======================================================================== *)

(* Where [c] is closed, [alpha_code] relates [c] to [c] renamed. *)
Definition alpha_code_renamed_statement : Prop :=
  ∀ (r : renaming) (c : code),
    code_is_closed c = true -> alpha_code c (rename_code r c).

(* Where two pieces of code are closed and [code_binders_distinct]
   holds of each, the test [code_eqb] answers [true] of the two
   exactly when [alpha_code] relates them. *)
Definition code_eqb_iff_alpha_code_statement : Prop :=
  ∀ c c' : code,
    code_is_closed c = true ->
    code_is_closed c' = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    (code_eqb c c' = true <-> alpha_code c c').

(* Where [alpha_code] relates two pieces of code, it relates the two
   with the older version forgotten in each and in every piece of code
   inside each. The statement has no premise that code is closed. *)
Definition alpha_code_forget_versions_statement : Prop :=
  ∀ c c' : code,
    alpha_code c c' ->
    alpha_code (forget_versions_code c) (forget_versions_code c').

(* Where the static environment binds the code id of the direct call
   [ap] to [c]; [c] is closed; [code_binders_distinct] holds of [c]
   and of [c']; [alpha_code] relates [c] and [c'] with their older
   versions forgotten; [inlinable_at_fresh ap c' r] holds, which has
   that [c'] is closed; and [fresh] has one variable for [my_closure]
   and one for each parameter of [c'], different from one another,
   none of them [my_closure] or a parameter of [c'] or free in an
   argument of the call: [c'] inlined at [fresh] refines the call,
   from the state of the call. *)
Definition inline_at_alpha_code_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c c' : code) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_is_closed c = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    alpha_code (forget_versions_code c) (forget_versions_code c') ->
    inlinable_at_fresh ap c' r ->
    length fresh = length (code_variables c') ->
    distinct_outside
      (code_variables c' ++ free_variables_of_simples (ap_args ap)) fresh ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).

(* Under the same premises on [c], [c'], [r] and [fresh], and with no
   premise on a static environment: where [ap] is a direct call of the
   code id [called], the term that binds [called] to [c] around [c']
   inlined at [fresh] refines the term that binds [called] to [c]
   around the call, under all environments. *)
Definition inline_at_alpha_code_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (c c' : code) (r : renaming)
    (fresh : list variable),
    ap_call_kind ap = Direct called ->
    code_is_closed c = true ->
    code_binders_distinct c = true ->
    code_binders_distinct c' = true ->
    alpha_code (forget_versions_code c) (forget_versions_code c') ->
    inlinable_at_fresh ap c' r ->
    length fresh = length (code_variables c') ->
    distinct_outside
      (code_variables c' ++ free_variables_of_simples (ap_args ap)) fresh ->
    expr_refines (Let_static [Bind_code called c] (Apply ap))
      (Let_static [Bind_code called c] (inlined_at fresh c' r ap)).

(* ======================================================================== *)
(* Code whose body refines the body of the code called                      *)
(* ======================================================================== *)

(* Where the static environment binds the code id of the direct call
   [ap] to the code [c] of the body [body]; the code [c'] has the
   parameters, [my_closure] and the two continuations of [c], metadata
   that gives the parameters the kinds that the metadata of [c] gives
   them, and the body [body']; [body'] refines [body] under all
   environments; [inlinable_at_fresh ap c r]
   holds; and [fresh] has one variable for [my_closure] and one for
   each parameter of [c], different from one another, none of them
   [my_closure] or a parameter of [c] or free in an argument of the
   call: [c'] inlined at [fresh] refines the call, from the state of
   the call. The premise on the bodies is of every environment; the
   examples of a unit whose new code is the code given up to bound
   names take [inline_at_alpha_code_state_statement]. *)
Definition inline_at_refined_body_state_statement : Prop :=
  ∀ (ap : apply_expr) (called : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata metadata' : code_metadata) (body body' : expr) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    let c := Code params my_closure ret exn metadata body in
    let c' := Code params my_closure ret exn metadata' body' in
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_params_kinds c' = code_params_kinds c ->
    expr_refines body body' ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    refines (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).

(* Where [E] is any comparison of exits; the static environment binds
   the code id of the direct call [ap] to [c]; [c'] has the
   parameters, [my_closure] and the two continuations of [c], metadata
   that gives the parameters the kinds that the metadata of [c] gives
   them, and the body [body']; [body'] refines the body of [c] modulo
   [E], from every state whose heap binds every location that the
   state holds; [inlinable_at_fresh ap c r] holds; [fresh] is as in
   the statement before; and the heap of the state of the call binds
   every location that the state holds: [c'] inlined at [fresh]
   refines the call modulo [E]. *)
Definition inline_at_refined_body_modulo_state_statement : Prop :=
  ∀ (E : exit_comparison) (ap : apply_expr) (called : code_id)
    (params : list variable) (my_closure : variable) (ret exn : continuation)
    (metadata metadata' : code_metadata) (body body' : expr) (r : renaming)
    (fresh : list variable) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    let c := Code params my_closure ret exn metadata body in
    let c' := Code params my_closure ret exn metadata' body' in
    ap_call_kind ap = Direct called ->
    lookup called (static_code statics) = Some c ->
    code_params_kinds c' = code_params_kinds c ->
    expr_refines_modulo E body body' ->
    inlinable_at_fresh ap c r ->
    length fresh = length (code_variables c) ->
    distinct_outside
      (code_variables c ++ free_variables_of_simples (ap_args ap)) fresh ->
    state_locations_bound (State (Apply ap) vars conts statics hp rd) ->
    refines_modulo E (State (Apply ap) vars conts statics hp rd)
      (State (inlined_at fresh c' r ap) vars conts statics hp rd).
