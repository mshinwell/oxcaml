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


(* The symbols and the code ids of a term.

   A renaming of symbols and code ids
   (FlambdaStaticNamesSpec.static_renaming) acts on a term by
   FlambdaStaticNamesSpec.relabel_expr. This file lists what the
   action moves in a term.
   - [symbols_of_expr e]: each simple of [e] that is a symbol, each
     symbol of the closures of a static set, and each symbol that a
     static binding binds.
   - [code_ids_of_expr e]: the code id of each closure of one code
     ([Set_of_closures]) and of each function declaration of a set;
     the code ids that a call names; each code id that a static
     binding binds or declares deleted; and the older version that the
     metadata of code states, where it states one.
   Each list is in the order of the term, and goes into the handlers
   and into the bodies of code. A symbol or a code id is listed once
   for each place where the term has it.

   What is stated, in this order.
   - Two renamings that move each symbol and each code id of a term
     alike relabel the term alike. So a renaming that fixes each of
     them leaves the term as it is. Two renamings that move each
     symbol and each code id of code alike relabel the code alike, and
     two that move each of a static constant alike relabel the
     constant alike.
   - Two renamings that relabel a term alike move each symbol and each
     code id of the term alike.
   - The symbols and the code ids of a term relabelled are those of
     the term, relabelled, in the same order.
   - The action of a renaming of variables and continuations
     (FlambdaNominalSpec.rename_expr) leaves the two lists of a term
     as they are.
   - Where the symbols and the code ids that the renaming must fix
     are those of a term, a second term is a static variant of the
     term (FlambdaStaticNamesVariantSpec.static_variant) exactly when
     the two are the same up to bound variables and continuations
     (FlambdaAlphaSpec.alpha_equivalent).
   The proofs are in FlambdaExprStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaNominalSpec FlambdaAlphaSpec FlambdaStaticNamesSpec
  FlambdaStaticNamesVariantSpec.
Import ListNotations.

(* ======================================================================== *)
(* The parts of a term                                                      *)
(* ======================================================================== *)

(* The simples of a list that are symbols, in order. *)
Definition symbols_of_simples (args : list simple) : list symbol :=
  flat_map
    (fun s =>
       match s with
       | Symbol sym => [sym]
       | Var _ | Const _ => []
       end)
    args.

(* The simples that the value slots of a set hold and that are
   symbols. *)
Definition symbols_of_slot_simples (value_slots : list (value_slot * simple))
    : list symbol :=
  symbols_of_simples (map snd value_slots).

(* A defining expression: its simples that are symbols; and the code
   id of a closure of one code ([Set_of_closures]), or the code id of
   each function declaration of a set ([Closure_of_set]). *)
Definition symbols_of_named (defining_expr : named) : list symbol :=
  match defining_expr with
  | Simple s => symbols_of_simples [s]
  | Prim _ args => symbols_of_simples args
  | Set_of_closures _ value_slots => symbols_of_slot_simples value_slots
  | Closure_of_set _ _ value_slots => symbols_of_slot_simples value_slots
  | Project_value_slot _ closure => symbols_of_simples [closure]
  | Project_value_slot_from _ _ closure => symbols_of_simples [closure]
  | Project_function_slot _ _ closure => symbols_of_simples [closure]
  end.

Definition code_ids_of_named (defining_expr : named) : list code_id :=
  match defining_expr with
  | Set_of_closures code _ => [code]
  | Closure_of_set _ function_decls _ => map snd function_decls
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ => []
  end.

(* A static constant: the symbols of the closures of a static set,
   then its simples that are symbols; and the code id of a closure of
   one code ([Static_const_set_of_closures]), or the code id of each
   function declaration of a set ([Static_const_closure_of_set]). *)
Definition symbols_of_static_const (const : static_const) : list symbol :=
  match const with
  | Static_const_set_of_closures _ value_slots =>
    symbols_of_slot_simples value_slots
  | Static_const_closure_of_set _ closure_symbols _ value_slots =>
    map snd closure_symbols ++ symbols_of_slot_simples value_slots
  | Static_const_block _ fields => symbols_of_simples fields
  | Static_const_boxed_number contents => symbols_of_simples [contents]
  | Static_const_immutable_string _ => []
  | Static_const_immutable_value_array elements => symbols_of_simples elements
  end.

Definition code_ids_of_static_const (const : static_const) : list code_id :=
  match const with
  | Static_const_set_of_closures code _ => [code]
  | Static_const_closure_of_set _ _ function_decls _ => map snd function_decls
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _ | Static_const_immutable_value_array _ =>
    []
  end.

(* A call: its callee, where it has one that is a symbol; then its
   arguments that are symbols; then the simples that are symbols among
   the extra arguments of its exception continuation. And the code
   ids that its kind names. *)
Definition symbols_of_apply (ap : apply_expr) : list symbol :=
  symbols_of_simples
    match ap_callee ap with
    | Some callee => [callee]
    | None => []
    end
  ++ symbols_of_simples (ap_args ap)
  ++ symbols_of_simples (map fst (ap_exn_extra_args ap)).

Definition code_ids_of_apply (ap : apply_expr) : list code_id :=
  match ap_call_kind ap with
  | Direct code => [code]
  | Indirect_unknown_arity | Indirect_known_arity None => []
  | Indirect_known_arity (Some code_ids) => code_ids
  end.

(* An application of a continuation: its arguments that are
   symbols. *)
Definition symbols_of_apply_cont (ac : apply_cont) : list symbol :=
  symbols_of_simples (ac_args ac).

(* ======================================================================== *)
(* The symbols and the code ids of a term                                   *)
(* ======================================================================== *)

(* The symbols of a term, of a handler, of a static binding and of
   code. A binding of a symbol has the symbol that it binds, then the
   symbols of its constant. *)
Fixpoint symbols_of_expr (e : expr) : list symbol :=
  match e with
  | Let _ _ defining_expr body =>
    symbols_of_named defining_expr ++ symbols_of_expr body
  | Let_set_of_closures _ _ value_slots body =>
    symbols_of_slot_simples value_slots ++ symbols_of_expr body
  | Let_static bindings body =>
    flat_map symbols_of_static_binding bindings ++ symbols_of_expr body
  | Let_cont_non_recursive _ h body =>
    symbols_of_handler h ++ symbols_of_expr body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => symbols_of_handler h) handlers
    ++ symbols_of_expr body
  | Apply ap => symbols_of_apply ap
  | Apply_cont ac => symbols_of_apply_cont ac
  | Switch scrutinee arms =>
    symbols_of_simples [scrutinee]
    ++ flat_map (fun arm => symbols_of_apply_cont (snd arm)) arms
  | Invalid => []
  end
with symbols_of_handler (h : continuation_handler) : list symbol :=
  match h with
  | Handler _ _ handler => symbols_of_expr handler
  end
with symbols_of_static_binding (binding : static_binding) : list symbol :=
  match binding with
  | Bind_code _ c => symbols_of_code c
  | Bind_deleted_code _ => []
  | Bind_symbol s const => s :: symbols_of_static_const const
  end
with symbols_of_code (c : code) : list symbol :=
  match c with
  | Code _ _ _ _ _ body => symbols_of_expr body
  end.

(* The code ids of a term, of a handler, of a static binding and of
   code. A binding of code has the code id that it binds, then the
   code ids of the code; a declaration of deleted code has its code
   id. Code has the older version that its metadata states, where it
   states one, then the code ids of its body. *)
Fixpoint code_ids_of_expr (e : expr) : list code_id :=
  match e with
  | Let _ _ defining_expr body =>
    code_ids_of_named defining_expr ++ code_ids_of_expr body
  | Let_set_of_closures _ function_decls _ body =>
    map snd function_decls ++ code_ids_of_expr body
  | Let_static bindings body =>
    flat_map code_ids_of_static_binding bindings ++ code_ids_of_expr body
  | Let_cont_non_recursive _ h body =>
    code_ids_of_handler h ++ code_ids_of_expr body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => code_ids_of_handler h) handlers
    ++ code_ids_of_expr body
  | Apply ap => code_ids_of_apply ap
  | Apply_cont _ | Switch _ _ | Invalid => []
  end
with code_ids_of_handler (h : continuation_handler) : list code_id :=
  match h with
  | Handler _ _ handler => code_ids_of_expr handler
  end
with code_ids_of_static_binding (binding : static_binding) : list code_id :=
  match binding with
  | Bind_code id c => id :: code_ids_of_code c
  | Bind_deleted_code id => [id]
  | Bind_symbol _ const => code_ids_of_static_const const
  end
with code_ids_of_code (c : code) : list code_id :=
  match c with
  | Code _ _ _ _ metadata body =>
    match cm_newer_version_of metadata with
    | Some older => [older]
    | None => []
    end
    ++ code_ids_of_expr body
  end.

(* ======================================================================== *)
(* The symbols and the code ids of a term are a support                     *)
(* ======================================================================== *)

(* Two renamings that move each symbol and each code id of a term
   alike relabel the term alike. *)
Definition relabel_expr_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (e : expr),
    (∀ s : symbol,
      s ∈ symbols_of_expr e -> relabel_symbol r s = relabel_symbol r' s) ->
    (∀ id : code_id,
      id ∈ code_ids_of_expr e -> relabel_code_id r id = relabel_code_id r' id)
    ->
    relabel_expr r e = relabel_expr r' e.

(* So a renaming that fixes each symbol and each code id of a term
   leaves the term as it is. *)
Definition relabel_expr_fixes_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    (∀ s : symbol, s ∈ symbols_of_expr e -> relabel_symbol r s = s) ->
    (∀ id : code_id, id ∈ code_ids_of_expr e -> relabel_code_id r id = id) ->
    relabel_expr r e = e.

(* Two renamings that move each symbol and each code id of code alike
   relabel the code alike. *)
Definition relabel_code_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (c : code),
    (∀ s : symbol,
      s ∈ symbols_of_code c -> relabel_symbol r s = relabel_symbol r' s) ->
    (∀ id : code_id,
      id ∈ code_ids_of_code c -> relabel_code_id r id = relabel_code_id r' id)
    ->
    relabel_code r c = relabel_code r' c.

(* Two renamings that move each symbol and each code id of a static
   constant alike relabel the constant alike. *)
Definition relabel_static_const_extensional_statement : Prop :=
  ∀ (r r' : static_renaming) (const : static_const),
    (∀ s : symbol,
      s ∈ symbols_of_static_const const ->
      relabel_symbol r s = relabel_symbol r' s) ->
    (∀ id : code_id,
      id ∈ code_ids_of_static_const const ->
      relabel_code_id r id = relabel_code_id r' id) ->
    relabel_static_const r const = relabel_static_const r' const.

(* Two renamings that relabel a term alike move each symbol and each
   code id of the term alike. *)
Definition relabel_expr_alike_statement : Prop :=
  ∀ (r r' : static_renaming) (e : expr),
    relabel_expr r e = relabel_expr r' e ->
    (∀ s : symbol,
      s ∈ symbols_of_expr e -> relabel_symbol r s = relabel_symbol r' s)
    ∧ (∀ id : code_id,
        id ∈ code_ids_of_expr e ->
        relabel_code_id r id = relabel_code_id r' id).

(* ======================================================================== *)
(* What the two actions do to the lists                                     *)
(* ======================================================================== *)

(* The symbols of a term relabelled are the symbols of the term,
   relabelled, in the same order. *)
Definition symbols_of_relabel_expr_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    symbols_of_expr (relabel_expr r e)
    = map (relabel_symbol r) (symbols_of_expr e).

(* The code ids of a term relabelled are the code ids of the term,
   relabelled, in the same order. *)
Definition code_ids_of_relabel_expr_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    code_ids_of_expr (relabel_expr r e)
    = map (relabel_code_id r) (code_ids_of_expr e).

(* The list of the symbols of a term renamed by a renaming of
   variables and continuations is the list of the symbols of the
   term. *)
Definition symbols_of_rename_expr_statement : Prop :=
  ∀ (rho : renaming) (e : expr),
    symbols_of_expr (rename_expr rho e) = symbols_of_expr e.

(* The list of the code ids of a term renamed by a renaming of
   variables and continuations is the list of the code ids of the
   term. *)
Definition code_ids_of_rename_expr_statement : Prop :=
  ∀ (rho : renaming) (e : expr),
    code_ids_of_expr (rename_expr rho e) = code_ids_of_expr e.

(* ======================================================================== *)
(* A static variant at the names of the term                                *)
(* ======================================================================== *)

(* Where the symbols and the code ids that the renaming must fix are
   those of a term [e], [e'] is a static variant of [e] exactly when
   [alpha_equivalent] relates [e] and [e']: the two are the same up to
   bound variables and continuations. *)
Definition static_variant_own_names_statement : Prop :=
  ∀ e e' : expr,
    static_variant (symbols_of_expr e) (code_ids_of_expr e) e e'
    <-> alpha_equivalent e e'.
