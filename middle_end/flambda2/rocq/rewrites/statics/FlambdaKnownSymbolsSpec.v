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

(* This file defines folding at the symbols that a unit binds.

   This file is to be reviewed: [known_bindings], [fold_known] and what
   they are made of, against what Simplify does (below); [bound_as], the
   check; [fold_known_unit], which is extracted and run by the validation
   of middle_end/flambda2/tests/semantics/; and the statements.

   What Simplify does. A symbol has, to the end of the unit and in code,
   a type that says what it is bound to (simplify/simplify_static_const.ml,
   simplify/lifting/). So a projection or a load from it gives what the
   type says (simplify/simplify_unary_primitive.ml,
   [simplify_project_function_slot], [simplify_project_value_slot],
   [simplify_immutable_block_load]), and Simplify can make a call direct
   when it knows the closure and has the metadata of its code
   (simplify/simplify_apply_expr.ml, [simplify_function_call],
   [simplify_direct_function_call]).

   [known_bindings] collects the bindings, outside code, of symbols to
   constants with no variable in them that have a value. [known_sets]
   records closures without their value slots, and blocks with a
   placeholder for each field that is a variable. Throughout the unit,
   [fold_known] folds the primitives and projections that may be folded
   and whose evaluation (FlambdaSemanticsLetSpec.eval_named) gives a constant or
   a
   symbol, and makes direct the indirect calls of known closures. It skips
   [Opaque_identity] and the heap and region primitives
   (FlambdaNormaliseSpec.prim_may_fold), and the load of bytes from a
   string (Simplify_binary_primitive.simplify_string_or_bigstring_load).

   The folding is right where each such symbol is bound to its constant or
   to nothing, as every operation on a symbol bound to nothing is undefined
   (decision D8). [bound_as] checks that every binding of such a symbol in
   the unit agrees with what is known. The folded unit then refines the
   unit run on its own, but need not be equivalent to it: an undefined call of
   known arity may become a defined direct call. The README.md of
   middle_end/flambda2/rocq/ explains the terms refinement and run on its
   own. The proofs are in FlambdaKnownSymbolsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaNormaliseSpec FlambdaUnusedStaticsSpec FlambdaImportsSpec
  FlambdaObserversSpec FlambdaKnownAritySpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* A symbol or a constant. *)
Definition closed_simple (s : simple) : bool :=
  match s with
  | Symbol _ | Const _ => true
  | Var _ => false
  end.

(* A static constant with no variable in it. *)
Definition closed_static_const (const : static_const) : bool :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    forallb (fun slot => closed_simple (snd slot)) value_slots
  | Static_const_block _ fields => forallb closed_simple fields
  | Static_const_immutable_value_array elements =>
    forallb closed_simple elements
  | Static_const_boxed_number contents => closed_simple contents
  | Static_const_immutable_string _ => true
  end.

(* The symbol of a binding to a constant with no variable in it, with the
   constant, if the constant has a value. *)
Definition known_of_binding (binding : static_binding)
    : list (symbol * static_const) :=
  match binding with
  | Bind_symbol s const =>
    if closed_static_const const
    then
      match eval_static_const [] const with
      | Some _ => [(s, const)]
      | None => []
      end
    else []
  | Bind_code _ _ | Bind_deleted_code _ => []
  end.

(* The symbols that the expression binds, outside code, to such constants,
   with the constants. *)
Fixpoint known_bindings (e : expr) : list (symbol * static_const) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => known_bindings body
  | Let_static bindings body =>
    flat_map known_of_binding bindings ++ known_bindings body
  | Let_cont_non_recursive _ h body =>
    known_bindings_of_handler h ++ known_bindings body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => known_bindings_of_handler h) handlers
    ++ known_bindings body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with known_bindings_of_handler (h : continuation_handler)
    : list (symbol * static_const) :=
  match h with
  | Handler _ _ handler => known_bindings handler
  end.

(* What each such symbol is bound to: the value of its constant, which
   needs no environment. [known_statics] binds no code. *)
Definition known_value (binding : symbol * static_const)
    : list (symbol * statically_allocated_value) :=
  match eval_static_const [] (snd binding) with
  | Some allocated => [(fst binding, allocated)]
  | None => []
  end.

Definition known_statics (known : list (symbol * static_const))
    : static_env :=
  Static_env [] (flat_map known_value known).

(* The constant that stands for a field that is a variable, in what is
   known of a static block. It is not of kind [Value], so a load from a
   block of values has no value at such a field
   (FlambdaPrimitiveSpec.eval_block_load), and nothing is folded to it. *)
Definition unknown_field : const := Naked_immediate 0.

(* What is known of a closure of a static set whatever its value slots
   hold: the same closure with no value slot, which has a value if its
   function slot is one of the set. Of a static block: the same block with
   [unknown_field] for each field that is a variable. *)
Definition set_of_binding (binding : static_binding)
    : list (symbol * static_const) :=
  match binding with
  | Bind_symbol s (Static_const_set_of_closures code _) =>
    [(s, Static_const_set_of_closures code [])]
  | Bind_symbol s (Static_const_closure_of_set slot symbols decls _) =>
    let set := Static_const_closure_of_set slot symbols decls [] in
    match eval_static_const [] set with
    | Some _ => [(s, set)]
    | None => []
    end
  | Bind_symbol s (Static_const_block tag fields) =>
    [(s,
      Static_const_block tag
        (map
           (fun field =>
              if closed_simple field then field else Const unknown_field)
           fields))]
  | Bind_symbol _ _ | Bind_code _ _ | Bind_deleted_code _ => []
  end.

(* The symbols that the expression binds, outside code, to closures of
   static sets and to static blocks, with what [set_of_binding] knows of
   them. *)
Fixpoint known_sets (e : expr) : list (symbol * static_const) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => known_sets body
  | Let_static bindings body =>
    flat_map set_of_binding bindings ++ known_sets body
  | Let_cont_non_recursive _ h body =>
    known_sets_of_handler h ++ known_sets body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => known_sets_of_handler h) handlers
    ++ known_sets body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with known_sets_of_handler (h : continuation_handler)
    : list (symbol * static_const) :=
  match h with
  | Handler _ _ handler => known_sets handler
  end.

(* Two closures at one function slot of one static set, whatever their
   value slots hold, or, for a set of one function with no name for its
   slot, two closures of one code. Two blocks of one tag and as many
   fields, where the second has each field of the first that is not
   [unknown_field]. *)
Definition same_set (allocated allocated' : statically_allocated_value)
    : Prop :=
  match allocated, allocated' with
  | Static_closure code _, Static_closure code' _ => code' = code
  | Static_closure_of_set slot symbols decls _,
    Static_closure_of_set slot' symbols' decls' _ =>
    slot' = slot ∧ symbols' = symbols ∧ decls' = decls
  | Static_block tag fields, Static_block tag' fields' =>
    tag' = tag
    ∧ Forall2
        (fun known actual =>
           known = Value_const unknown_field ∨ actual = known)
        fields fields'
  | _, _ => False
  end.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* A constant, or a symbol that [statics] binds. *)
Definition simple_known (statics : static_env) (s : simple) : bool :=
  match s with
  | Const _ => true
  | Symbol sym => is_some (lookup sym (static_values statics))
  | Var _ => false
  end.

(* The load of bytes from a string, which Simplify does not compute
   even where the string and the index are known. *)
Definition reads_string (p : prim) : bool :=
  match p with
  | Binary (String_or_bigstring_load _) => true
  | Unary _ | Binary _ | Variadic _ | Heap _ | Region_primitive _ => false
  end.

(* A primitive that may be folded, or a projection, whose arguments are
   all constants or symbols that [statics] binds. *)
Definition named_known (statics : static_env) (d : named) : bool :=
  match d with
  | Prim p args =>
    prim_may_fold p && negb (reads_string p)
    && forallb (simple_known statics) args
  | Project_value_slot _ closure | Project_value_slot_from _ _ closure
  | Project_function_slot _ _ closure =>
    simple_known statics closure
  | Simple _ | Set_of_closures _ _ | Closure_of_set _ _ _ => false
  end.

(* The defining expression, or its value under [statics] if all its
   arguments are known and the value is a constant or a symbol. *)
Definition fold_known_named (statics : static_env) (d : named) : named :=
  if named_known statics d
  then
    match eval_named statics [] d with
    | Some (Value_const c) => Simple (Const c)
    | Some (Value_symbol s) => Simple (Symbol s)
    | _ => d
    end
  else d.

(* The projection of a function slot from a symbol, replaced by the symbol
   that it gives under [sets]. Its evaluation reads the function slot, the
   functions and the symbols of the set, and no value slot. *)
Definition fold_function_slot (sets : static_env) (d : named) : named :=
  match d with
  | Project_function_slot _ _ (Symbol _) =>
    match eval_named sets [] d with
    | Some (Value_symbol s) => Simple (Symbol s)
    | _ => d
    end
  | _ => d
  end.

(* A load of a field from a symbol, unless the load is marked [Mutable],
   replaced by the constant or the symbol that it gives under [sets]. A
   load marked [Mutable] is left alone, as Simplify leaves one whose
   argument is not a constant (FlambdaBlockLoadSpec.v). *)
Definition fold_block_load (sets : static_env) (d : named) : named :=
  match d with
  | Prim (Unary (Block_load _ (Immutable | Immutable_unique) _)) [Symbol _] =>
    match eval_named sets [] d with
    | Some (Value_const c) => Simple (Const c)
    | Some (Value_symbol s) => Simple (Symbol s)
    | _ => d
    end
  | _ => d
  end.

(* An indirect call of a symbol that [sets] binds to a closure, made a
   direct call of the code of that closure, whatever its list of code ids.
   A call of known arity whose list does not have the code is undefined in
   the model (decision D59). Simplify makes the call [Invalid] when
   [Code_age_relation.meet_set] gives bottom; the meet keeps a code id
   whose relation to the other set is not known. *)
Definition fold_known_apply (sets : static_env) (ap : apply_expr)
    : apply_expr :=
  match ap_call_kind ap, ap_callee ap with
  | Indirect_unknown_arity, Some (Symbol s)
  | Indirect_known_arity _, Some (Symbol s) =>
    match closure_of sets (Value_symbol s) with
    | Some (code, _) =>
      Apply_expr (ap_callee ap) (Direct code) (ap_args ap)
        (ap_continuation ap) (ap_exn_continuation ap) (ap_exn_extra_args ap)
        (ap_args_arity ap) (ap_return_arity ap)
    | None => ap
    end
  | Indirect_unknown_arity, (Some (Var _ | Const _) | None)
  | Indirect_known_arity _, (Some (Var _ | Const _) | None)
  | Direct _, _ =>
    ap
  end.

(* Every [Let] of the expression, in handlers and code too, with its
   defining expression folded by what [statics] binds and then, if it is
   still a projection of a function slot or a load of a field, by what
   [sets] binds; and every call with its kind folded by what [sets] binds. *)
(* CR-someday mshinwell: [fold_known] does not use the information from
   [known_sets] to fold [Is_int] or [Get_tag] on a static block with a
   variable field. *)
Fixpoint fold_known (statics sets : static_env) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind
      (fold_block_load sets
         (fold_function_slot sets (fold_known_named statics d)))
      (fold_known statics sets body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (fold_known statics sets body)
  | Let_static bindings body =>
    Let_static (map (fold_known_binding statics sets) bindings)
      (fold_known statics sets body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (fold_known_handler statics sets h)
      (fold_known statics sets body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, fold_known_handler statics sets h)) handlers)
      (fold_known statics sets body)
  | Apply ap => Apply (fold_known_apply sets ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with fold_known_handler (statics sets : static_env)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (fold_known statics sets handler)
  end
with fold_known_binding (statics sets : static_env)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (fold_known_code statics sets c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with fold_known_code (statics sets : static_env) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (fold_known statics sets body)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* If [known] gives the symbol a constant, the binding binds it to that
   constant, which has no variable in it. If [sets] gives it something,
   [set_of_binding] of the binding gives the same: a closure at that slot
   of that set, or a block that is equal to it once each field that is a
   variable is replaced by [unknown_field]. *)
Definition binding_bound_as (known sets : list (symbol * static_const))
    (binding : static_binding) : bool :=
  match binding with
  | Bind_symbol s const =>
    match lookup s known with
    | Some expected =>
      closed_static_const const
      && if static_const_eq_dec const expected then true else false
    | None => true
    end
    && match lookup s sets with
       | Some expected =>
         match set_of_binding binding with
         | [(_, set)] =>
           if static_const_eq_dec set expected then true else false
         | _ => false
         end
       | None => true
       end
  | Bind_code _ _ | Bind_deleted_code _ => true
  end.

(* Every static binding of the expression, in handlers and code too,
   passes [binding_bound_as]. *)
Fixpoint bound_as (known sets : list (symbol * static_const)) (e : expr)
    : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => bound_as known sets body
  | Let_static bindings body =>
    forallb (binding_bound_as known sets) bindings
    && forallb (code_of_binding_bound_as known sets) bindings
    && bound_as known sets body
  | Let_cont_non_recursive _ h body =>
    handler_bound_as known sets h && bound_as known sets body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_bound_as known sets h) handlers
    && bound_as known sets body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_bound_as (known sets : list (symbol * static_const))
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => bound_as known sets handler
  end
with code_of_binding_bound_as (known sets : list (symbol * static_const))
    (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_bound_as known sets c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_bound_as (known sets : list (symbol * static_const)) (c : code)
    : bool :=
  match c with
  | Code _ _ _ _ _ body => bound_as known sets body
  end.

(* The unit folded by [fold_known] at what it binds its symbols to, if
   [bound_as] holds of it. *)
Definition fold_known_unit (e : expr) : option expr :=
  let known := known_bindings e in
  let sets := known_sets e in
  if bound_as known sets e
  then Some (fold_known (known_statics known) (known_statics sets) e)
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [fold_known_unit] gives refines the unit, run on its own. *)
Definition fold_known_unit_program_refines_statement : Prop :=
  ∀ e e' : expr, fold_known_unit e = Some e' -> program_refines e e'.

(* The same for a unit run from its imports, if the unit binds no name
   that the imports bind. Folding can use a binding before it runs, where
   an imported symbol of that name would still have its imported value. *)
Definition fold_known_unit_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e e' : expr),
    fold_known_unit e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] here, and in the
       statement below that shares it, excludes a unit that binds a symbol
       that its imports bind, even where its run never reaches that
       binding. *)
    static_names_free_in (imports_statics imports) e = true ->
    unit_refines imports e e'.

(* The same for the unit followed by observers: run with a continuation
   environment of observers (FlambdaObserversSpec.observers) and from the
   static environment of the imports, the folded unit refines the unit.
   With no continuation this is the statement above. *)
Definition fold_known_unit_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (conts : cont_env)
    (e e' : expr),
    fold_known_unit e = Some e' ->
    static_names_free_in (imports_statics imports) e = true ->
    (* CR-someday mshinwell: [observers] excludes every continuation that
       is not an observer. *)
    observers [] conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State e' [] conts (imports_statics imports) empty_heap no_reads).

(* In any static environment that binds each symbol of [statics] to the
   same thing or to nothing, a defining expression that has a value has
   that value once folded. *)
Definition fold_known_named_sound_statement : Prop :=
  ∀ (statics run_statics : static_env) (vars : env) (d : named) (v : value),
    (∀ (s : symbol) (allocated allocated' : statically_allocated_value),
      lookup s (static_values statics) = Some allocated ->
      lookup s (static_values run_statics) = Some allocated' ->
      allocated' = allocated) ->
    eval_named run_statics vars d = Some v ->
    eval_named run_statics vars (fold_known_named statics d) = Some v.

(* [fold_function_slot] keeps the value, in any static environment where,
   for each symbol bound in both, [same_set] holds of its entry in [sets]
   followed by its entry in that environment. *)
Definition fold_function_slot_sound_statement : Prop :=
  ∀ (sets run_statics : static_env) (vars : env) (d : named) (v : value),
    (∀ (s : symbol) (allocated allocated' : statically_allocated_value),
      lookup s (static_values sets) = Some allocated ->
      lookup s (static_values run_statics) = Some allocated' ->
      same_set allocated allocated') ->
    eval_named run_statics vars d = Some v ->
    eval_named run_statics vars (fold_function_slot sets d) = Some v.

(* The same for [fold_block_load], in any such static environment. *)
Definition fold_block_load_sound_statement : Prop :=
  ∀ (sets run_statics : static_env) (vars : env) (d : named) (v : value),
    (∀ (s : symbol) (allocated allocated' : statically_allocated_value),
      lookup s (static_values sets) = Some allocated ->
      lookup s (static_values run_statics) = Some allocated' ->
      same_set allocated allocated') ->
    eval_named run_statics vars d = Some v ->
    eval_named run_statics vars (fold_block_load sets d) = Some v.

(* A call that has a step is folded to a call that has that step, in
   any such static environment. *)
Definition fold_known_apply_sound_statement : Prop :=
  ∀ (sets run_statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (conts : cont_env)
    (ap : apply_expr),
    (∀ (s : symbol) (allocated allocated' : statically_allocated_value),
      lookup s (static_values sets) = Some allocated ->
      lookup s (static_values run_statics) = Some allocated' ->
      same_set allocated allocated') ->
    step (State (Apply ap) vars conts run_statics hp rd) <> Undefined ->
    step (State (Apply (fold_known_apply sets ap)) vars conts run_statics hp rd)
    = step (State (Apply ap) vars conts run_statics hp rd).

(* A call that is not of known arity is folded to a call that steps as
   it does, including where it has no step. *)
Definition fold_known_apply_unknown_arity_statement : Prop :=
  ∀ (sets run_statics : static_env) (hp : heap) (rd : read_record) (vars : env)
    (conts : cont_env)
    (ap : apply_expr),
    (∀ (s : symbol) (allocated allocated' : statically_allocated_value),
      lookup s (static_values sets) = Some allocated ->
      lookup s (static_values run_statics) = Some allocated' ->
      same_set allocated allocated') ->
    (∀ code_ids : option (list code_id),
      ap_call_kind ap <> Indirect_known_arity code_ids) ->
    step (State (Apply (fold_known_apply sets ap)) vars conts run_statics hp rd)
    = step (State (Apply ap) vars conts run_statics hp rd).

(* The rewrite commutes with renaming, which renames no symbol: what is
   known is the same, a folded defining expression has no variable in it,
   and whether a call is folded depends on its kind, its callee and the
   closure found in [sets], and its arguments are left as they are. *)
Definition fold_known_equivariant_statement : Prop :=
  ∀ (r : renaming) (statics sets : static_env) (e : expr),
    rename_expr r (fold_known statics sets e)
    = fold_known statics sets (rename_expr r e).

(* ======================================================================== *)
(* An example                                                               *)
(* ======================================================================== *)

(* A call of known arity that the rewrite gives a step. The unit
   [call_constant] (FlambdaKnownAritySpec.v) calls the code of
   [constant_code_id], which has no parameter and returns 1, through the
   symbol of its closure, of known arity and with no group of arguments.
   It goes wrong, since a call of known arity needs at least one group of
   arguments to be defined
   (FlambdaKnownAritySpec.known_arity_no_group_statement). The
   folded unit makes the direct call and exits with the value 1. *)
Definition fold_known_apply_defines_statement : Prop :=
  fold_known_unit (call_constant (Indirect_known_arity None))
  = Some (call_constant (Direct constant_code_id))
  ∧ behaves
      (State (call_constant (Indirect_known_arity None)) [] []
         empty_static_env empty_heap no_reads)
      Goes_wrong
  ∧ behaves
      (State (call_constant (Direct constant_code_id)) [] []
         empty_static_env empty_heap no_reads)
      (Exits 1%positive [Value_const (Tagged_immediate 1)] empty_heap).
