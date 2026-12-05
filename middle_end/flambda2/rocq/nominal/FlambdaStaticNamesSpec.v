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

(* The action of a renaming of symbols and of code ids, on terms and on
   what a run holds.

   This file is to be reviewed: [static_renaming] and the functions
   [relabel_...], against the fields of terms, values, states, results
   of a step, behaviours and the worlds of exits; and the statements.
   Each occurrence of a symbol or of a code id takes the permutation of
   its sort, the names that a static binding binds and the keys of the
   static environment among them. Every other field is kept, and so is
   the order of every list.

   A [Let_static] adds a binding of a symbol or of code to the static
   environment. The binding outlasts the term that makes it, and the
   values of an exit can hold the name. So the action is on states and
   on exits as well as on terms, as the action of the locations is
   (FlambdaLocationsSpec.v). A renaming is two permutations
   (FlambdaNominalSpec.permutation), one of symbols and one of code
   ids. It moves no variable, no continuation, no location, no value
   slot and no function slot.

   The statements are the laws of the action: the identity, the
   composition and the inverse; that it commutes with the renaming of
   variables and continuations (FlambdaNominalSpec.rename_expr,
   FlambdaEquivarianceSpec.rename_state) and with the action of the
   locations (FlambdaLocationsSpec.permute_state); what it keeps of a
   term and of a value; and that a lookup in a renamed static
   environment is the lookup renamed. Two have a premise. Two terms
   that are the same up to bound names stay so where one renaming is
   applied to both. A renaming that fixes each symbol that a unit
   imports fixes the static environment of the imports.
   The proofs are in FlambdaStaticNamesProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaHeapSpec FlambdaStateSpec FlambdaSemanticsSpec
  FlambdaBindersSpec FlambdaImportsSpec FlambdaExitWorldSpec
  FlambdaNominalSpec FlambdaNameAbstractionSpec FlambdaAlphaSpec
  FlambdaEquivarianceSpec FlambdaLocationsSpec.
Import ListNotations.

(* ======================================================================== *)
(* Renamings of symbols and code ids                                        *)
(* ======================================================================== *)

(* A permutation of symbols and a permutation of code ids. *)
Record static_renaming : Type := Static_renaming {
  symbol_permutation : permutation;
  code_id_permutation : permutation
}.

Definition identity_static_renaming : static_renaming :=
  Static_renaming [] [].

(* [second] after [first]. *)
Definition compose_static_renaming (second first : static_renaming)
    : static_renaming :=
  Static_renaming (symbol_permutation second ++ symbol_permutation first)
    (code_id_permutation second ++ code_id_permutation first).

Definition inverse_static_renaming (r : static_renaming) : static_renaming :=
  Static_renaming (rev (symbol_permutation r)) (rev (code_id_permutation r)).

Definition relabel_symbol (r : static_renaming) (s : symbol) : symbol :=
  permute (symbol_permutation r) s.

Definition relabel_code_id (r : static_renaming) (id : code_id)
    : code_id :=
  permute (code_id_permutation r) id.

Arguments relabel_symbol : simpl never.
Arguments relabel_code_id : simpl never.

(* ======================================================================== *)
(* The action on terms                                                      *)
(* ======================================================================== *)

Definition relabel_simple (r : static_renaming) (s : simple) : simple :=
  match s with
  | Var x => Var x
  | Symbol sym => Symbol (relabel_symbol r sym)
  | Const c => Const c
  end.

(* The function declarations of a set: the code id of each. *)
Definition relabel_function_decls (r : static_renaming)
    (function_decls : list (function_slot * code_id))
    : list (function_slot * code_id) :=
  map (fun decl => (fst decl, relabel_code_id r (snd decl)))
    function_decls.

(* The value slots of a set: the simple that each holds. The value
   slots themselves, and the function slots, are not moved. *)
Definition relabel_slot_simples (r : static_renaming)
    (value_slots : list (value_slot * simple)) : list (value_slot * simple) :=
  map (fun slot => (fst slot, relabel_simple r (snd slot))) value_slots.

Definition relabel_named (r : static_renaming) (defining_expr : named)
    : named :=
  match defining_expr with
  | Simple s => Simple (relabel_simple r s)
  | Prim p args => Prim p (map (relabel_simple r) args)
  | Set_of_closures code value_slots =>
    Set_of_closures (relabel_code_id r code)
      (relabel_slot_simples r value_slots)
  | Closure_of_set slot function_decls value_slots =>
    Closure_of_set slot (relabel_function_decls r function_decls)
      (relabel_slot_simples r value_slots)
  | Project_value_slot slot closure =>
    Project_value_slot slot (relabel_simple r closure)
  | Project_value_slot_from project_from slot closure =>
    Project_value_slot_from project_from slot (relabel_simple r closure)
  | Project_function_slot move_from move_to closure =>
    Project_function_slot move_from move_to (relabel_simple r closure)
  end.

(* A static constant: its code ids, the symbols of the closures of a
   static set, and its simples. *)
Definition relabel_static_const (r : static_renaming)
    (const : static_const) : static_const :=
  match const with
  | Static_const_set_of_closures code value_slots =>
    Static_const_set_of_closures (relabel_code_id r code)
      (relabel_slot_simples r value_slots)
  | Static_const_closure_of_set slot closure_symbols function_decls
      value_slots =>
    Static_const_closure_of_set slot
      (map (fun entry => (fst entry, relabel_symbol r (snd entry)))
         closure_symbols)
      (relabel_function_decls r function_decls)
      (relabel_slot_simples r value_slots)
  | Static_const_block tag fields =>
    Static_const_block tag (map (relabel_simple r) fields)
  | Static_const_boxed_number contents =>
    Static_const_boxed_number (relabel_simple r contents)
  | Static_const_immutable_string bytes => Static_const_immutable_string bytes
  | Static_const_immutable_value_array elements =>
    Static_const_immutable_value_array
      (map (relabel_simple r) elements)
  end.

(* The kind of a call: the code that it names. *)
Definition relabel_call_kind (r : static_renaming) (kind : call_kind)
    : call_kind :=
  match kind with
  | Direct code => Direct (relabel_code_id r code)
  | Indirect_unknown_arity => Indirect_unknown_arity
  | Indirect_known_arity code_ids =>
    Indirect_known_arity (option_map (map (relabel_code_id r)) code_ids)
  end.

Definition relabel_apply (r : static_renaming) (ap : apply_expr)
    : apply_expr :=
  Apply_expr (option_map (relabel_simple r) (ap_callee ap))
    (relabel_call_kind r (ap_call_kind ap))
    (map (relabel_simple r) (ap_args ap)) (ap_continuation ap)
    (ap_exn_continuation ap)
    (map (fun arg => (relabel_simple r (fst arg), snd arg))
       (ap_exn_extra_args ap))
    (ap_args_arity ap) (ap_return_arity ap).

Definition relabel_apply_cont (r : static_renaming) (ac : apply_cont)
    : apply_cont :=
  Apply_cont_expr (ac_continuation ac)
    (map (relabel_simple r) (ac_args ac)) (ac_trap_action ac).

(* The metadata of code: the older version that the code states. *)
Definition relabel_code_metadata (r : static_renaming) (m : code_metadata)
    : code_metadata :=
  {| cm_params_arity := cm_params_arity m;
     cm_params_subkinds := cm_params_subkinds m;
     cm_result_arity := cm_result_arity m;
     cm_result_subkinds := cm_result_subkinds m;
     cm_is_tupled := cm_is_tupled m;
     cm_is_stub := cm_is_stub m;
     cm_newer_version_of :=
       option_map (relabel_code_id r) (cm_newer_version_of m);
     cm_is_my_closure_used := cm_is_my_closure_used m |}.

(* A term, at every depth: in handlers and in the bodies of code. The
   names that a static binding binds are moved as their uses are. *)
Fixpoint relabel_expr (r : static_renaming) (e : expr) : expr :=
  match e with
  | Let x kind defining_expr body =>
    Let x kind (relabel_named r defining_expr)
      (relabel_expr r body)
  | Let_set_of_closures bound_vars function_decls value_slots body =>
    Let_set_of_closures bound_vars (relabel_function_decls r function_decls)
      (relabel_slot_simples r value_slots) (relabel_expr r body)
  | Let_static bindings body =>
    Let_static (map (relabel_static_binding r) bindings)
      (relabel_expr r body)
  | Let_cont_non_recursive k handler body =>
    Let_cont_non_recursive k (relabel_handler r handler)
      (relabel_expr r body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, relabel_handler r h)) handlers)
      (relabel_expr r body)
  | Apply ap => Apply (relabel_apply r ap)
  | Apply_cont ac => Apply_cont (relabel_apply_cont r ac)
  | Switch scrutinee arms =>
    Switch (relabel_simple r scrutinee)
      (map (fun arm => (fst arm, relabel_apply_cont r (snd arm))) arms)
  | Invalid => Invalid
  end
with relabel_handler (r : static_renaming) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (relabel_expr r handler)
  end
with relabel_static_binding (r : static_renaming) (binding : static_binding)
    : static_binding :=
  match binding with
  | Bind_code id c =>
    Bind_code (relabel_code_id r id) (relabel_code r c)
  | Bind_deleted_code id => Bind_deleted_code (relabel_code_id r id)
  | Bind_symbol s const =>
    Bind_symbol (relabel_symbol r s)
      (relabel_static_const r const)
  end
with relabel_code (r : static_renaming) (c : code) : code :=
  match c with
  | Code params my_closure return_continuation exn_continuation metadata
      body =>
    Code params my_closure return_continuation exn_continuation
      (relabel_code_metadata r metadata) (relabel_expr r body)
  end.

(* ======================================================================== *)
(* The action on what a run holds                                           *)
(* ======================================================================== *)

(* A value: a symbol, the code ids of a closure, and the values that a
   value holds. The action leaves a constant and a location
   unchanged. *)
Fixpoint relabel_value (r : static_renaming) (v : value) : value :=
  match v with
  | Value_const c => Value_const c
  | Value_closure code slots =>
    Value_closure (relabel_code_id r code)
      (map (fun slot => (fst slot, relabel_value r (snd slot))) slots)
  | Value_closure_of_set slot decls slots =>
    Value_closure_of_set slot (relabel_function_decls r decls)
      (map (fun slot => (fst slot, relabel_value r (snd slot))) slots)
  | Value_symbol s => Value_symbol (relabel_symbol r s)
  | Value_block tag fields =>
    Value_block tag (map (relabel_value r) fields)
  | Value_immutable_array elements =>
    Value_immutable_array (map (relabel_value r) elements)
  | Value_boxed_number c => Value_boxed_number c
  | Value_location l => Value_location l
  | Value_partial_application callee args args_arity =>
    Value_partial_application (relabel_value r callee)
      (map (relabel_value r) args) args_arity
  end.

(* What a symbol is bound to. What an imported symbol is bound to
   records the class of the import only, and holds no name. *)
Definition relabel_static_value (r : static_renaming)
    (a : statically_allocated_value) : statically_allocated_value :=
  match a with
  | Static_closure code slots =>
    Static_closure (relabel_code_id r code)
      (map (fun slot => (fst slot, relabel_value r (snd slot))) slots)
  | Static_closure_of_set slot closure_symbols decls slots =>
    Static_closure_of_set slot
      (map (fun entry => (fst entry, relabel_symbol r (snd entry)))
         closure_symbols)
      (relabel_function_decls r decls)
      (map (fun slot => (fst slot, relabel_value r (snd slot))) slots)
  | Static_block tag fields =>
    Static_block tag (map (relabel_value r) fields)
  | Static_boxed_number contents =>
    Static_boxed_number (relabel_value r contents)
  | Static_string bytes => Static_string bytes
  | Static_immutable_array elements =>
    Static_immutable_array (map (relabel_value r) elements)
  | Static_imported c => Static_imported c
  end.

(* The static environment: the keys of its two lists, the code, and what
   each symbol is bound to. The action keeps the order of the two
   lists. *)
Definition relabel_static_env (r : static_renaming)
    (statics : static_env) : static_env :=
  Static_env
    (map (fun entry =>
            (relabel_code_id r (fst entry),
             relabel_code r (snd entry)))
       (static_code statics))
    (map (fun entry =>
            (relabel_symbol r (fst entry),
             relabel_static_value r (snd entry)))
       (static_values statics)).

Definition relabel_cell (r : static_renaming) (c : cell) : cell :=
  match c with
  | Cell_block mut tag fields =>
    Cell_block mut tag (map (relabel_value r) fields)
  | Cell_array kind elements =>
    Cell_array kind (map (relabel_value r) elements)
  end.

(* A heap: the values of its cells. Its keys are locations. *)
Definition relabel_heap (r : static_renaming) (h : heap) : heap :=
  map_values (relabel_cell r) h.

Definition relabel_env (r : static_renaming) (vars : env) : env :=
  map_values (relabel_value r) vars.

(* What a continuation stands for: the handlers, the environments and
   the values that it holds. *)
Fixpoint relabel_cont_value (r : static_renaming) (c : cont_value)
    : cont_value :=
  match c with
  | Closure h vars conts recursive =>
    Closure (relabel_handler r h) (relabel_env r vars)
      (map
         (fun binding =>
            (fst binding, relabel_cont_value r (snd binding)))
         conts)
      (map (fun '(k, h) => (k, relabel_handler r h)) recursive)
  | Outer k => Outer k
  | Extra_args c extra =>
    Extra_args (relabel_cont_value r c)
      (map (relabel_value r) extra)
  | Over_application remaining remaining_arity return_arity return_to exn_to =>
    Over_application (map (relabel_value r) remaining) remaining_arity
      return_arity (relabel_cont_value r return_to)
      (relabel_cont_value r exn_to)
  | Return_at kinds return_to =>
    Return_at kinds (relabel_cont_value r return_to)
  end.

Definition relabel_cont_env (r : static_renaming) (conts : cont_env)
    : cont_env :=
  map (fun binding => (fst binding, relabel_cont_value r (snd binding)))
    conts.

(* A state: every part but the read record. Each entry of the read
   record is a location with a field number or the whole of a cell, and
   holds no symbol and no code id. *)
Definition relabel_state (r : static_renaming) (s : state) : state :=
  State (relabel_expr r (state_expr s))
    (relabel_env r (state_vars s))
    (relabel_cont_env r (state_conts s))
    (relabel_static_env r (state_statics s))
    (relabel_heap r (state_heap s)) (state_reads s).

(* What a step comes to, a behaviour, and the world of an exit. For
   [Step], the action is on the next state. For [Exit] and [Exits], it
   is on the values and the heap. For a world, it is on the values, the
   heap and the static environment. It keeps the continuation of an
   exit, and the read record where there is one. *)
Definition relabel_step_result (r : static_renaming) (result : step_result)
    : step_result :=
  match result with
  | Step s => Step (relabel_state r s)
  | Exit k vs hp rd =>
    Exit k (map (relabel_value r) vs) (relabel_heap r hp) rd
  | Undefined => Undefined
  end.

Definition relabel_behaviour (r : static_renaming) (b : behaviour)
    : behaviour :=
  match b with
  | Exits k vs hp =>
    Exits k (map (relabel_value r) vs) (relabel_heap r hp)
  | Goes_wrong => Goes_wrong
  | Diverges => Diverges
  end.

Definition relabel_exit_world (r : static_renaming) (w : exit_world)
    : exit_world :=
  Exit_world (exit_cont w) (map (relabel_value r) (exit_values w))
    (relabel_static_env r (exit_statics w))
    (relabel_heap r (exit_heap w)) (exit_reads w).

(* ======================================================================== *)
(* The action is that of a group                                            *)
(* ======================================================================== *)

Definition relabel_expr_identity_statement : Prop :=
  ∀ e : expr, relabel_expr identity_static_renaming e = e.

Definition relabel_expr_compose_statement : Prop :=
  ∀ (second first : static_renaming) (e : expr),
    relabel_expr (compose_static_renaming second first) e
    = relabel_expr second (relabel_expr first e).

Definition relabel_expr_inverse_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    relabel_expr (inverse_static_renaming r) (relabel_expr r e)
    = e
    ∧ relabel_expr r (relabel_expr (inverse_static_renaming r) e)
      = e.

Definition relabel_state_identity_statement : Prop :=
  ∀ s : state, relabel_state identity_static_renaming s = s.

Definition relabel_state_compose_statement : Prop :=
  ∀ (second first : static_renaming) (s : state),
    relabel_state (compose_static_renaming second first) s
    = relabel_state second (relabel_state first s).

Definition relabel_state_inverse_statement : Prop :=
  ∀ (r : static_renaming) (s : state),
    relabel_state (inverse_static_renaming r) (relabel_state r s)
    = s
    ∧ relabel_state r
        (relabel_state (inverse_static_renaming r) s)
      = s.

(* A renaming and its inverse cancel on a symbol and on a code id, in
   either order. *)
Definition relabel_names_inverse_statement : Prop :=
  ∀ (r : static_renaming) (name : positive),
    relabel_symbol (inverse_static_renaming r)
      (relabel_symbol r name)
    = name
    ∧ relabel_symbol r
        (relabel_symbol (inverse_static_renaming r) name)
      = name
    ∧ relabel_code_id (inverse_static_renaming r)
        (relabel_code_id r name)
      = name
    ∧ relabel_code_id r
        (relabel_code_id (inverse_static_renaming r) name)
      = name.

(* ======================================================================== *)
(* The action commutes with the other two                                   *)
(* ======================================================================== *)

(* A renaming of variables and continuations and a renaming of symbols
   and code ids may be applied to a term in either order. *)
Definition relabel_rename_expr_statement : Prop :=
  ∀ (r : static_renaming) (rho : renaming) (e : expr),
    relabel_expr r (rename_expr rho e)
    = rename_expr rho (relabel_expr r e).

(* On a state, a renaming of variables and continuations and a renaming
   of symbols and code ids give the same state in either order. *)
Definition relabel_rename_state_statement : Prop :=
  ∀ (r : static_renaming) (rho : renaming) (s : state),
    relabel_state r (rename_state rho s)
    = rename_state rho (relabel_state r s).

(* A permutation of locations and a renaming of symbols and code ids
   may be applied to a state in either order. *)
Definition relabel_permute_state_statement : Prop :=
  ∀ (r : static_renaming) (p : permutation) (s : state),
    relabel_state r (permute_state p s)
    = permute_state p (relabel_state r s).

(* ======================================================================== *)
(* What the action keeps                                                    *)
(* ======================================================================== *)

(* The kind of a value. *)
Definition kind_of_relabel_value_statement : Prop :=
  ∀ (r : static_renaming) (v : value),
    kind_of_value (relabel_value r v) = kind_of_value v.

(* The action keeps the lists of the free variables and of the free
   continuations of a term. It keeps the answers of
   FlambdaBindersSpec.code_closed and of
   FlambdaBindersSpec.binders_distinct, true or false. *)
Definition relabel_free_names_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    free_variables_of_expr (relabel_expr r e) = free_variables_of_expr e
    ∧ free_continuations_of_expr (relabel_expr r e)
      = free_continuations_of_expr e.

Definition relabel_code_closed_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    code_closed (relabel_expr r e) = code_closed e.

Definition relabel_binders_distinct_statement : Prop :=
  ∀ (r : static_renaming) (e : expr),
    binders_distinct (relabel_expr r e) = binders_distinct e.

(* Two terms that are the same up to bound names stay so where one
   renaming of symbols and code ids is applied to both. *)
Definition relabel_alpha_equivalent_statement : Prop :=
  ∀ (r : static_renaming) (e e' : expr),
    alpha_equivalent e e' ->
    alpha_equivalent (relabel_expr r e) (relabel_expr r e').

(* ======================================================================== *)
(* Reading through the action                                               *)
(* ======================================================================== *)

(* Where a symbol has no entry in a static environment, the symbol
   renamed has none in the static environment renamed; where it has
   one, the lookup of the symbol renamed gives what the symbol is bound
   to, renamed. The same holds of a code id and its code. *)
Definition lookup_relabel_statics_statement : Prop :=
  ∀ (r : static_renaming) (statics : static_env) (s : symbol) (id : code_id),
    lookup (relabel_symbol r s)
      (static_values (relabel_static_env r statics))
    = option_map (relabel_static_value r)
        (lookup s (static_values statics))
    ∧ lookup (relabel_code_id r id)
        (static_code (relabel_static_env r statics))
      = option_map (relabel_code r) (lookup id (static_code statics)).

(* For a variable and for a location, the key is the same: a lookup in
   the environment renamed, or in the heap renamed, gives the value or
   the cell renamed, or none where the lookup gives none. *)
Definition lookup_relabel_env_statement : Prop :=
  ∀ (r : static_renaming) (vars : env) (x : variable),
    lookup x (relabel_env r vars)
    = option_map (relabel_value r) (lookup x vars).

Definition lookup_relabel_heap_statement : Prop :=
  ∀ (r : static_renaming) (h : heap) (l : location),
    lookup l (relabel_heap r h)
    = option_map (relabel_cell r) (lookup l h).

(* ======================================================================== *)
(* The imports                                                              *)
(* ======================================================================== *)

(* Where a renaming fixes each symbol that a unit imports, it fixes the
   static environment of the imports: that environment binds no code,
   and what it binds a symbol to holds no name. *)
Definition relabel_imports_statics_statement : Prop :=
  ∀ (r : static_renaming) (imports : list (symbol * import_class)),
    (∀ s : symbol, s ∈ map fst imports -> relabel_symbol r s = s) ->
    relabel_static_env r (imports_statics imports)
    = imports_statics imports.
