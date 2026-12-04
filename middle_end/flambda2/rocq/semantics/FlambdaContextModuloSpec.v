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

(* A context keeps the refinement and the equivalence modulo a comparison
   of exits.

   This file is to be reviewed: [handler_refines_modulo_from],
   [code_refines_modulo_from], and the statements.

   A context is a term with one hole, and [plug] puts an expression in
   the hole (FlambdaContextSpec.v). A context keeps a relation when, for
   every two expressions that are related, the context with the one in
   its hole and the context with the other are related. This file states
   that for the refinement of FlambdaRefinesModuloSpec.v at a comparison
   that is reflexive and transitive, and for the equivalence at a
   comparison that is symmetric too. Where the hole is in the body of
   code or in a handler of a recursive [Let_cont], a premise is that the
   two expressions agree on FlambdaEvalSpec.binds_statics. In this
   order, the file has:
   - two definitions: a handler, and the body of code, refines another
     from the states of the form in which it starts;
   - three statements: in a [Let_cont] of either sort and in a
     [Let_static], such a handler or body of code may replace the other,
     under the premises of FlambdaContextWhereSpec.v;
   - the two statements of a context, and three more for the relations
     of FlambdaRefinesModuloRenamingSpec.v and the refinement of
     FlambdaUpToLocationsSpec.v, each with the premise named above.
   The proofs are in FlambdaContextModuloProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaContextSpec FlambdaContextWhereSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaUpToLocationsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* Refinement from the states in which an expression starts                 *)
(* ======================================================================== *)

(* This is FlambdaContextWhereSpec.handler_refines_from with the
   refinement modulo [E]. Take a handler with the parameters [params],
   whose metadata gives them the kinds [kinds], and which is defined
   under the variables [def_vars]. The definition speaks of every state
   in which the variables are [def_vars] with the parameters bound to
   values of those kinds. The continuations, the static environment, the
   heap and the read record of the state are any. In every such state,
   [inv] holds of the state with [source] exactly when it holds of the
   state with [target]. Where it holds of the state with [source], the
   state with [target] refines that state modulo [E]. *)
Definition handler_refines_modulo_from (E : exit_comparison)
    (inv : state -> Prop) (params : list variable)
    (kinds : list flambda_kind) (def_vars : env) (source target : expr)
    : Prop :=
  ∀ (vs : list value) (handler_vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    map kind_of_value vs = kinds ->
    bind_params params vs def_vars = Some handler_vars ->
    (inv (State source handler_vars conts statics hp rd)
     <-> inv (State target handler_vars conts statics hp rd))
    ∧ (inv (State source handler_vars conts statics hp rd) ->
       refines_modulo E (State source handler_vars conts statics hp rd)
         (State target handler_vars conts statics hp rd)).

(* This is FlambdaContextWhereSpec.code_refines_from with the refinement
   modulo [E]. The definition speaks of every state of the form in which
   the body of code starts at a call. The parameters are bound to values
   of the kinds of the arity of the code, with each unboxed product
   replaced by its components ([unarize]). [callee] is any value of kind
   [Value]; where the metadata says that [my_closure] is used,
   [my_closure] is bound to it. The two continuations of the code are
   the only continuations bound, each to any continuation value. The
   static environment, the heap and the read record are any. In every
   such state, [inv] holds of the state with [source] exactly when it
   holds of the state with [target]. Where it holds of the state with
   [source], the state with [target] refines that state modulo [E]. *)
Definition code_refines_modulo_from (E : exit_comparison)
    (inv : state -> Prop) (params : list variable) (my_closure : variable)
    (ret exn : continuation) (metadata : code_metadata)
    (source target : expr) : Prop :=
  ∀ (vs : list value) (callee : value) (callee_vars : env)
    (return_to exn_to : cont_value) (statics : static_env) (hp : heap)
    (rd : read_record),
    bind_params params vs
      (my_closure_bound (cm_is_my_closure_used metadata) my_closure callee)
    = Some callee_vars ->
    map kind_of_value vs = unarize (cm_params_arity metadata) ->
    kind_of_value callee = Value ->
    (inv
       (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
          rd)
     <-> inv
           (State target callee_vars [(ret, return_to); (exn, exn_to)]
              statics hp rd))
    ∧ (inv
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
       ->
       refines_modulo E
         (State source callee_vars [(ret, return_to); (exn, exn_to)] statics hp
            rd)
         (State target callee_vars [(ret, return_to); (exn, exn_to)]
            statics hp rd)).

(* ======================================================================== *)
(* A handler, or the body of code, replaced by one that refines it          *)
(* ======================================================================== *)

(* The handler of a [Let_cont] that is not recursive may be replaced by
   one that refines it modulo [E] from the states in which it starts
   ([handler_refines_modulo_from], at the kinds that the metadata gives
   and the variables of the state). The premises are that [E] is
   reflexive and transitive, that a step keeps [inv], and that [inv]
   holds of the two whole states. Then the state with the new handler
   refines the state with the old handler modulo [E]. *)
Definition let_cont_handler_refines_modulo_from_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' body : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    comparison_reflexive E ->
    comparison_transitive E ->
    kept_by_step inv ->
    inv
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_cont_non_recursive k (Handler params metadata handler') body)
         vars conts statics hp rd) ->
    handler_refines_modulo_from E inv params (hm_params_kinds metadata) vars
      handler handler' ->
    refines_modulo E
      (State
         (Let_cont_non_recursive k (Handler params metadata handler) body)
         vars conts statics hp rd)
      (State
         (Let_cont_non_recursive k (Handler params metadata handler') body)
         vars conts statics hp rd).

(* One handler of a recursive [Let_cont] may be replaced in the same
   way. The premises are those of the statement above, and that the two
   handlers agree on FlambdaEvalSpec.binds_statics: whether an
   expression has, outside code, a [Let_static] that binds something. *)
Definition let_cont_recursive_handler_refines_modulo_from_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop)
    (before : list (continuation * continuation_handler)) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler handler' : expr)
    (after : list (continuation * continuation_handler)) (body : expr)
    (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    comparison_reflexive E ->
    comparison_transitive E ->
    kept_by_step inv ->
    inv
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler) :: after) body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler') :: after) body)
         vars conts statics hp rd) ->
    binds_statics handler = binds_statics handler' ->
    handler_refines_modulo_from E inv params (hm_params_kinds metadata) vars
      handler handler' ->
    refines_modulo E
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler) :: after) body)
         vars conts statics hp rd)
      (State
         (Let_cont_recursive
            (before ++ (k, Handler params metadata handler') :: after) body)
         vars conts statics hp rd).

(* The body of code that a [Let_static] binds may be replaced by one
   that refines it modulo [E] from the states in which it starts
   ([code_refines_modulo_from]). The premises are that [E] is reflexive
   and transitive, that a step keeps [inv], that [inv] holds of the two
   whole states, and that the two bodies agree on [binds_statics]. Then
   the state with the new body refines the state with the old body
   modulo [E]. *)
Definition let_static_code_refines_modulo_from_statement : Prop :=
  ∀ (E : exit_comparison) (inv : state -> Prop)
    (before : list static_binding) (id : code_id) (params : list variable)
    (my_closure : variable) (ret exn : continuation)
    (metadata : code_metadata) (code_body code_body' : expr)
    (after : list static_binding) (body : expr) (vars : env)
    (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    comparison_reflexive E ->
    comparison_transitive E ->
    kept_by_step inv ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd) ->
    inv
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd) ->
    binds_statics code_body = binds_statics code_body' ->
    code_refines_modulo_from E inv params my_closure ret exn metadata
      code_body code_body' ->
    refines_modulo E
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body)
             :: after)
            body)
         vars conts statics hp rd)
      (State
         (Let_static
            (before
             ++ Bind_code id
                  (Code params my_closure ret exn metadata code_body')
             :: after)
            body)
         vars conts statics hp rd).

(* ======================================================================== *)
(* A context keeps the relations                                            *)
(* ======================================================================== *)

(* This is FlambdaContextSpec.plug_refines_statement for the refinement
   modulo [E]. Take a comparison [E] that is reflexive and transitive,
   and a target expression that refines a source expression modulo [E].
   Then the context with the target in its hole refines the context with
   the source in its hole modulo [E]. Where the hole is in the body of
   code or in a handler of a recursive [Let_cont]
   (FlambdaContextSpec.hole_runs_many_times), a premise is that the two
   expressions agree on [binds_statics]. *)
Definition plug_refines_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (c : context) (source target : expr),
    comparison_reflexive E ->
    comparison_transitive E ->
    (hole_runs_many_times c = true ->
     binds_statics source = binds_statics target) ->
    expr_refines_modulo E source target ->
    expr_refines_modulo E (plug c source) (plug c target).

(* This is FlambdaContextSpec.plug_equivalent_statement for the
   equivalence modulo [E]. Take a comparison [E] that is reflexive,
   symmetric and transitive, and two expressions that are equivalent
   modulo [E]. Then the context with the one in its hole and the context
   with the other in its hole are equivalent modulo [E]. The premise
   about [binds_statics] is that of the statement above. *)
Definition plug_equivalent_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (c : context) (e e' : expr),
    comparison_reflexive E ->
    comparison_symmetric E ->
    comparison_transitive E ->
    (hole_runs_many_times c = true -> binds_statics e = binds_statics e') ->
    expr_equivalent_modulo E e e' ->
    expr_equivalent_modulo E (plug c e) (plug c e').

(* ======================================================================== *)
(* Modulo a renaming of locations, and up to locations                      *)
(* ======================================================================== *)

(* A context keeps the refinement modulo a renaming of locations, and
   the equivalence modulo a renaming of locations
   (FlambdaRefinesModuloRenamingSpec.v). Each of the two statements has
   the premise about [binds_statics] of
   [plug_refines_modulo_statement]. *)
Definition plug_refines_modulo_renaming_statement : Prop :=
  ∀ (c : context) (source target : expr),
    (hole_runs_many_times c = true ->
     binds_statics source = binds_statics target) ->
    expr_refines_modulo_renaming source target ->
    expr_refines_modulo_renaming (plug c source) (plug c target).

Definition plug_equivalent_modulo_renaming_statement : Prop :=
  ∀ (c : context) (e e' : expr),
    (hole_runs_many_times c = true -> binds_statics e = binds_statics e') ->
    expr_equivalent_modulo_renaming e e' ->
    expr_equivalent_modulo_renaming (plug c e) (plug c e').

(* A context keeps the refinement up to locations
   (FlambdaUpToLocationsSpec.expr_refines_up_to_locations), with the
   same premise about [binds_statics]. *)
Definition plug_refines_up_to_locations_statement : Prop :=
  ∀ (c : context) (source target : expr),
    (hole_runs_many_times c = true ->
     binds_statics source = binds_statics target) ->
    expr_refines_up_to_locations source target ->
    expr_refines_up_to_locations (plug c source) (plug c target).
