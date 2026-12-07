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

(* In the code of a closure that is a symbol, [my_closure] is the symbol.

   This file is to be reviewed: [bind_my_closures], against what Simplify
   does (below); [only_closure_of], the check; and the statements.

   Simplify gives [my_closure], in the code of a set of closures that it
   simplifies, the alias type of the name bound to the closure
   (simplify/simplify_set_of_closures.ml, [dacc_inside_function]). Where
   the set is static or has just been lifted (FlambdaLiftSpec.v), that name
   is a symbol, which then replaces every use of [my_closure]. The new code
   ids do not show that the code runs for that closure only: across the sets
   that Simplify simplifies together, the map records at most one new code
   id for each old one (simplify/simplify_set_of_closures_context.ml,
   [compute_old_to_new_code_ids_all_sets]).

   [bind_my_closures known e] puts [Let my_closure = Symbol s in body] at
   the head of the code of each code id that [known] maps to a symbol [s],
   unless [my_closure] is a parameter of the code or the code says that it
   is not used. Other passes follow the alias and remove the [Let]
   (FlambdaAliasesSpec.follow_aliases, FlambdaNormaliseSpec.remove_unused_lets).

   It is right only if the closure called is the symbol whenever that code
   runs. A code id may be the code of several closures, so this is no
   rewrite under all environments. In a unit run on its own that passes
   [only_closure_of id s e], every call whose callee is a closure of the
   code [id] has the callee [s] ([only_closure_sound_statement]). The code
   ids and symbols of [known] are not trusted. FlambdaLiftSpec.v applies
   the rewrite in [lift_unit] and states that its result refines the unit.
   The README.md of middle_end/flambda2/rocq/ explains the terms used here.
   The proofs are in FlambdaMyClosureProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNominalSpec.
Import ListNotations.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* In each piece of code of [e], at any depth, binds [my_closure] to the
   symbol that [known] gives the code id, if it gives one, the code says
   that [my_closure] is used, and no parameter of the code is [my_closure]. *)
Fixpoint bind_my_closures (known : list (code_id * symbol)) (e : expr)
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (bind_my_closures known body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (bind_my_closures known body)
  | Let_static bindings body =>
    Let_static (map (bind_my_closures_in_binding known) bindings)
      (bind_my_closures known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (bind_my_closures_in_handler known h)
      (bind_my_closures known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, bind_my_closures_in_handler known h)) handlers)
      (bind_my_closures known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with bind_my_closures_in_handler (known : list (code_id * symbol))
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (bind_my_closures known handler)
  end
with bind_my_closures_in_binding (known : list (code_id * symbol))
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (bind_my_closure known id c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with bind_my_closure (known : list (code_id * symbol)) (id : code_id)
    (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    let body := bind_my_closures known body in
    match lookup id known with
    | Some s =>
      if among my_closure params || negb (cm_is_my_closure_used metadata)
      then Code params my_closure ret exn metadata body
      else
        Code params my_closure ret exn metadata
          (Let my_closure Value (Simple (Symbol s)) body)
    | None => Code params my_closure ret exn metadata body
    end
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* The defining expression makes no closure of a set that has the code
   [id]. *)
Definition named_makes_no_closure_of (id : code_id) (d : named) : bool :=
  match d with
  | Set_of_closures code _ => negb (Pos.eqb code id)
  | Closure_of_set _ function_decls _ =>
    negb (among id (map snd function_decls))
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    true
  end.

(* If the constant is a closure whose code is [id], the symbol [sym] bound
   to it is [s]. The code of a closure of a set is that of its slot. *)
Definition static_closure_of_is (id : code_id) (s sym : symbol)
    (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures code _ =>
    negb (Pos.eqb code id) || Pos.eqb sym s
  | Static_const_closure_of_set slot _ function_decls _ =>
    match lookup slot function_decls with
    | Some code => negb (Pos.eqb code id) || Pos.eqb sym s
    | None => true
    end
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    true
  end.

(* Every closure of the code [id] that the expression makes, including the
   closures made in its code and handlers, is the static one bound to [s]. *)
Fixpoint only_closure_of (id : code_id) (s : symbol) (e : expr) : bool :=
  match e with
  | Let _ _ d body =>
    named_makes_no_closure_of id d && only_closure_of id s body
  | Let_set_of_closures _ function_decls _ body =>
    negb (among id (map snd function_decls)) && only_closure_of id s body
  | Let_static bindings body =>
    forallb (binding_only_closure_of id s) bindings
    && only_closure_of id s body
  | Let_cont_non_recursive _ h body =>
    handler_only_closure_of id s h && only_closure_of id s body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_only_closure_of id s h) handlers
    && only_closure_of id s body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_only_closure_of (id : code_id) (s : symbol)
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => only_closure_of id s handler
  end
with binding_only_closure_of (id : code_id) (s : symbol)
    (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_only_closure_of id s c
  | Bind_deleted_code _ => true
  | Bind_symbol sym const => static_closure_of_is id s sym const
  end
with code_only_closure_of (id : code_id) (s : symbol) (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => only_closure_of id s body
  end.

(* Each code id of [known] passes [only_closure_of] with its symbol. *)
Definition only_closures_of (known : list (code_id * symbol)) (e : expr)
    : bool :=
  forallb (fun '(id, s) => only_closure_of id s e) known.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* In a unit run on its own that passes [only_closure_of id s e], if a state
   of the run is at a call whose callee is a closure of the code [id], the
   callee is the symbol [s]. *)
Definition only_closure_sound_statement : Prop :=
  ∀ (id : code_id) (s : symbol) (e : expr) (n : nat) (st : state)
    (ap : apply_expr) (callee : value)
    (value_slots : list (value_slot * value)),
    only_closure_of id s e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step st ->
    state_expr st = Apply ap ->
    eval_callee (state_vars st) ap = Some callee ->
    closure_of (state_statics st) callee = Some (id, value_slots) ->
    callee = Value_symbol s.

(* The rewrite makes no closure: a term passes [only_closure_of] before
   the rewrite if and only if it passes it after. *)
Definition bind_my_closures_only_closure_statement : Prop :=
  ∀ (known : list (code_id * symbol)) (id : code_id) (s : symbol)
    (e : expr),
    only_closure_of id s (bind_my_closures known e) = only_closure_of id s e.

(* The rewrite and the check commute with renaming. *)
Definition bind_my_closures_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : list (code_id * symbol)) (e : expr),
    rename_expr r (bind_my_closures known e)
    = bind_my_closures known (rename_expr r e).

Definition only_closure_of_equivariant_statement : Prop :=
  ∀ (r : renaming) (id : code_id) (s : symbol) (e : expr),
    only_closure_of id s (rename_expr r e) = only_closure_of id s e.
