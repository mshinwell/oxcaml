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

(* Contexts preserve refinement and equivalence modulo an exit comparison.

   A context is a term with one hole, which [plug] fills. A comparison of
   exits [E] relates the values and the heaps of two exits; the relations
   modulo [E] compare by [E] two exits through the same continuation
   ([worlds_modulo]). Plugging two related expressions into the same
   context preserves refinement when [E] is reflexive and transitive, and
   equivalence when [E] is symmetric as well. This applies in particular to
   both relations modulo a renaming of locations and to refinement up to
   locations. Where the hole is in the body of code or in a handler of a
   recursive [Let_cont], the expressions must agree on whether they
   contain, outside code, a [Let_static] that binds something
   ([binds_statics]). Three more statements replace a handler of a
   [Let_cont], or the body of code that a [Let_static] binds, by one that
   refines it modulo [E] from the states in which it starts.

   The README.md of middle_end/flambda2/rocq/ explains the terms refinement
   and equivalent. The proofs are in FlambdaContextModuloProofs.v. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaBindersSpec.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaValueSpec
  FlambdaSemanticsSpec FlambdaContextSpec FlambdaContextWhereSpec
  FlambdaLocationsMachineSpec FlambdaExitWorldSpec FlambdaUpToLocationsSpec
  FlambdaRefinesModuloRenamingSpec FlambdaRefinesModuloSpec.
Import ListNotations.

(* ======================================================================== *)
(* Refinement from the states in which an expression starts                 *)
(* ======================================================================== *)

(* [handler_refines_from] modulo [E]. With [params] bound in [def_vars] to
   values of the kinds [kinds], the two handler states agree on [inv]; where
   it holds, the target refines the source modulo [E]. *)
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

(* [code_refines_from] modulo [E]. At a call, [my_closure] is bound to the
   callee if it is used, then the parameters to values of the flattened
   kinds of the arity ([unarize]); the two states agree on [inv], and where
   it holds, the target refines the source modulo [E]. *)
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

(* For a non-recursive [Let_cont], refinement modulo [E] at handler entry
   gives refinement of the whole state under the invariant [inv]. *)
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

(* The same holds for one handler of a recursive [Let_cont]. *)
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

(* The body of code that a [Let_static] binds may be replaced by one that
   refines it modulo [E] at code entry, as [code_refines_modulo_from]
   specifies. *)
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

(* A context preserves refinement modulo [E]. [hole_runs_many_times] says
   whether the hole is in the body of code or in a handler of a recursive
   [Let_cont]. *)
Definition plug_refines_modulo_statement : Prop :=
  ∀ (E : exit_comparison) (c : context) (source target : expr),
    comparison_reflexive E ->
    comparison_transitive E ->
    (hole_runs_many_times c = true ->
     binds_statics source = binds_statics target) ->
    expr_refines_modulo E source target ->
    expr_refines_modulo E (plug c source) (plug c target).

(* With symmetry as well, a context preserves equivalence modulo [E]. *)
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

(* The next two statements are the same for a renaming of locations. *)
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

(* A context also preserves refinement up to locations. *)
Definition plug_refines_up_to_locations_statement : Prop :=
  ∀ (c : context) (source target : expr),
    (hole_runs_many_times c = true ->
     binds_statics source = binds_statics target) ->
    expr_refines_up_to_locations source target ->
    expr_refines_up_to_locations (plug c source) (plug c target).
