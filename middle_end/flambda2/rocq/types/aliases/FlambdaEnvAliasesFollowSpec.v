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

(* Following aliases through a term: a normalisation that is an equivalence.

   This file is to be reviewed: what is known where a subterm is
   ([Known.t]) and the functions that keep it ([Known.add_equal],
   [Known.forget], [Known.bind], [Known.under_let],
   [Known.under_let_static]); [follow_aliases] and what it is made of;
   what it is for a static environment and an environment of the
   machine to agree with what is known ([known_respected]); and the
   statements.

   [follow_aliases] replaces each [Simple] that it visits by the canonical
   element of its class of equal simples, as Simplify does
   (simplify/simplify_simple.ml), and uses what is known of the closures
   that variables and symbols are bound to. It works with the aliases of
   FlambdaEnvAliases.v (after middle_end/flambda2/types/env/aliases.ml).
   The validation of middle_end/flambda2/tests/semantics/ runs it,
   extracted, before a round of normalisations ([knowing_round],
   FlambdaValidateKnowingSpec.v). Simplify learns what a closure is from
   the type of a variable; here the closures known are two lists of their
   own.

   In the model a binder may bind a variable that is already in scope, as
   in the terms that the validation's own rewrites, such as inlining, make.
   So a binder first forgets what was known of its variable
   ([Known.forget]). The compiler does not bind a variable twice.

   The result is equivalent to the term in every static environment and
   environment that agree with what is known; from nothing known, it is
   equivalent under all environments ([follow_aliases_equivalent_statement]),
   so it may be applied to the term before and to the term after. It
   commutes with renaming, with no premise
   ([rename_follow_aliases_statement]). The README.md of
   middle_end/flambda2/rocq/ explains the terms used here. The proofs are
   in FlambdaEnvAliasesFollowProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaWellFormedSpec
  FlambdaNominalSpec FlambdaNormaliseSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar FlambdaBindingTime
  FlambdaEnvAliases FlambdaEnvAliasesSpec FlambdaEnvAliasesRenamingSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known where a subterm is                                         *)
(* ======================================================================== *)

Module Known.

(* The closure that a variable is known to be: [Of_code] for one with no
   function slot named, [Of_set] for the closure at [slot] of a set; each
   with the [Simple]s of its value slots. *)
Inductive closure : Type :=
  | Of_code (code : code_id) (value_slots : list (value_slot * simple))
  | Of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * simple)).

Definition closure_value_slots (c : closure) : list (value_slot * simple) :=
  match c with
  | Of_code _ value_slots | Of_set _ _ value_slots => value_slots
  end.

(* The code that a call of the closure runs: that of the function slot
   it is at. *)
Definition closure_code (c : closure) : option code_id :=
  match c with
  | Of_code code _ => Some code
  | Of_set slot function_decls _ => lookup slot function_decls
  end.

(* The function slot that the closure is at. *)
Definition closure_slot (c : closure) : function_slot :=
  match c with
  | Of_code _ _ => unnamed_function_slot
  | Of_set slot _ _ => slot
  end.

(* The closure that a symbol is known to be bound to: the closure, and
   the symbols that its set names for its function slots (none for a
   closure with no function slot named). *)
Record static_closure : Type := make_static_closure {
  as_closure : closure;
  closure_symbols : list (function_slot * symbol)
}.

(* What is known. [binding_times] has the variables bound on the way to
   the subterm, each with the time of its last binding, by which
   [Aliases.add] chooses the canonical element. *)
Record t : Type := make {
  aliases : Aliases.t;
  binding_times : Keyed.finite_map name (unit * Binding_time.With_name_mode.t);
  next_binding_time : Binding_time.t;
  closures : list (variable * closure);
  static_closures : list (symbol * static_closure)
}.

Definition empty : t :=
  make Aliases.empty [] Binding_time.earliest_var [] [].

(* The binding time of a name that [binding_times] does not have: that of
   symbols for a symbol, and for a variable, which the term does not bind,
   that of other compilation units, earlier than any the term binds. *)
Definition binding_time_resolver (n : name) : Binding_time.With_name_mode.t :=
  match n with
  | Name_var _ => Binding_time.With_name_mode.imported_variables
  | Name_symbol _ => Binding_time.With_name_mode.symbols
  end.

(* The canonical element of the class of a simple. Name modes are not
   read: every name that the aliases answer is taken to be usable in a term
   ([Aliases.get_canonical_ignoring_name_mode]). *)
Definition canonical_simple (known : t) (s : simple) : simple :=
  canonical_element_of (aliases known) s.

(* Two simples are found to be equal: [Aliases.add] makes their classes
   one. Where it has no answer (a fatal error in the compiler) or answers
   bottom, the aliases stay as they are. *)
Definition add_equal
    (binding_times
      : Keyed.finite_map name (unit * Binding_time.With_name_mode.t))
    (aliases : Aliases.t) (e e' : simple) : Aliases.t :=
  let canonical_element1 := canonical_element_of aliases e in
  let canonical_element2 := canonical_element_of aliases e' in
  if simple_equal canonical_element1 canonical_element2
  then aliases
  else
    match
      Aliases.add binding_time_resolver binding_times aliases
        canonical_element1 canonical_element2
    with
    | Some (Or_bottom.Ok result) => Aliases.add_result_t result
    | Some Or_bottom.Bottom | None => aliases
    end.

(* The aliases without [x], made again from their names that are not
   canonical, but [x]; a name whose canonical element is [x] becomes an
   alias of the first such name. The compiler has no such function. *)
Definition forget_in_aliases
    (binding_times
      : Keyed.finite_map name (unit * Binding_time.With_name_mode.t))
    (aliases : Aliases.t) (x : variable) : Aliases.t :=
  if negb (among x (aliases_free_variables aliases))
  then aliases
  else
    let demoted_to_x n :=
      simple_equal (Aliases.get_canonical_ignoring_name_mode aliases n)
        (Var x)
    in
    let demoted :=
      filter (fun n => negb (name_eqb n (Name_var x)))
        (Keyed.domain name_eqb (Aliases.canonical_elements aliases))
    in
    let in_place_of_x := find demoted_to_x demoted in
    List.fold_left
      (fun rebuilt n =>
         if demoted_to_x n
         then
           match in_place_of_x with
           | Some n' =>
             add_equal binding_times rebuilt (simple_of_name n)
               (simple_of_name n')
           | None => rebuilt
           end
         else
           add_equal binding_times rebuilt (simple_of_name n)
             (Aliases.get_canonical_ignoring_name_mode aliases n))
      demoted Aliases.empty.

(* What is known that is not about [x]: the aliases without [x], and the
   closures known, less those recorded for [x] or with a value slot that
   holds [x]. *)
Definition forget (known : t) (x : variable) : t :=
  make (forget_in_aliases (binding_times known) (aliases known) x)
    (binding_times known) (next_binding_time known)
    (filter
       (fun entry =>
          negb (Pos.eqb x (fst entry))
          && negb (var_in_value_slots x (closure_value_slots (snd entry))))
       (closures known))
    (filter
       (fun entry =>
          negb
            (var_in_value_slots x
               (closure_value_slots (as_closure (snd entry)))))
       (static_closures known)).

(* [x] is bound: nothing is known of it but when it was bound. *)
Definition bind (known : t) (x : variable) : t :=
  let known := forget known x in
  make (aliases known)
    ((Name_var x,
      (tt,
       Binding_time.With_name_mode.create (next_binding_time known)
         Name_mode.normal))
     :: binding_times known)
    (Binding_time.succ (next_binding_time known)) (closures known)
    (static_closures known).

(* The parameters of a handler are bound, in their order. *)
Definition bind_all (known : t) (xs : list variable) : t :=
  List.fold_left bind xs known.

Definition with_aliases (known : t) (aliases : Aliases.t) : t :=
  make aliases (binding_times known) (next_binding_time known)
    (closures known) (static_closures known).

Definition add_closure (known : t) (x : variable) (c : closure) : t :=
  make (aliases known) (binding_times known) (next_binding_time known)
    ((x, c) :: closures known) (static_closures known).

(* The closure that a simple is known to be: the one recorded for a
   variable, or the one that a symbol is known to be bound to. *)
Definition find_closure (known : t) (s : simple) : option closure :=
  match s with
  | Var x => lookup x (closures known)
  | Symbol sym => option_map as_closure (lookup sym (static_closures known))
  | Const _ => None
  end.

(* What is known in the body of a [Let] of [x] to [d]. [x] is bound, and
   then is an alias of [d] if [d] is a [Simple], or the closure that [d]
   makes. If [d] projects a function slot from a variable known to be the
   closure of a set at the slot that [d] moves from, [x] is the closure of
   that set at the other slot: [FlambdaClosureTermsSpec.let_closures]
   binds the first closure of a set and projects the others from it.
   Nothing is recorded where [d] names [x], which there is the variable
   bound before. *)
Definition under_let (known : t) (x : variable) (d : named) : t :=
  let known := bind known x in
  match d with
  | Simple s =>
    if var_in_simple x s
    then known
    else
      with_aliases known
        (add_equal (binding_times known) (aliases known) (Var x) s)
  | Set_of_closures code value_slots =>
    if var_in_value_slots x value_slots
    then known
    else add_closure known x (Of_code code value_slots)
  | Closure_of_set slot function_decls value_slots =>
    if var_in_value_slots x value_slots
    then known
    else add_closure known x (Of_set slot function_decls value_slots)
  | Project_function_slot move_from move_to closure =>
    match closure with
    | Var y =>
      match lookup y (closures known) with
      | Some (Of_set slot function_decls value_slots) =>
        if Pos.eqb slot move_from
        then add_closure known x (Of_set move_to function_decls value_slots)
        else known
      | Some (Of_code _ _) | None => known
      end
    | Symbol _ | Const _ => known
    end
  | Prim _ _ | Project_value_slot _ _ | Project_value_slot_from _ _ _ =>
    known
  end.

(* The closure that a static binding binds its symbol to, if it binds a
   symbol to a closure. *)
Definition static_closure_of_binding (binding : static_binding)
    : option (symbol * static_closure) :=
  match binding with
  | Bind_symbol s (Static_const_set_of_closures code value_slots) =>
    Some (s, make_static_closure (Of_code code value_slots) [])
  | Bind_symbol s
      (Static_const_closure_of_set slot closure_symbols function_decls
         value_slots) =>
    Some
      (s,
       make_static_closure (Of_set slot function_decls value_slots)
         closure_symbols)
  | Bind_symbol _
      (Static_const_block _ _ | Static_const_boxed_number _
      | Static_const_immutable_string _
      | Static_const_immutable_value_array _)
  | Bind_code _ _ | Bind_deleted_code _ =>
    None
  end.

(* What is known in the body of a [Let_static]: each symbol that the
   group binds to a closure is bound to that closure. Unlike in Simplify, a
   symbol is known only there and in the handlers defined there. *)
Definition under_let_static (known : t) (bindings : list static_binding)
    : t :=
  make (aliases known) (binding_times known) (next_binding_time known)
    (closures known)
    (flat_map
       (fun binding =>
          match static_closure_of_binding binding with
          | Some entry => [entry]
          | None => []
          end)
       bindings
     ++ static_closures known).

End Known.

(* ======================================================================== *)
(* Following aliases                                                        *)
(* ======================================================================== *)

Definition canonical_value_slots (known : Known.t)
    (slots : list (value_slot * simple)) : list (value_slot * simple) :=
  map (fun slot => (fst slot, Known.canonical_simple known (snd slot))) slots.

(* The projection of a value slot from a known closure is what the slot
   holds. *)
Definition canonical_project (known : Known.t) (slot : value_slot)
    (closure : simple) : named :=
  match Known.find_closure known closure with
  | Some c =>
    match lookup slot (Known.closure_value_slots c) with
    | Some contents => Simple contents
    | None => Project_value_slot slot closure
    end
  | None => Project_value_slot slot closure
  end.

(* The same where the projection names the function slot of the closure
   it projects from: only if the closure is known to be at that slot. *)
Definition canonical_project_from (known : Known.t)
    (project_from : function_slot) (slot : value_slot) (closure : simple)
    : named :=
  match Known.find_closure known closure with
  | Some c =>
    if Pos.eqb (Known.closure_slot c) project_from
    then
      match lookup slot (Known.closure_value_slots c) with
      | Some contents => Simple contents
      | None => Project_value_slot_from project_from slot closure
      end
    else Project_value_slot_from project_from slot closure
  | None => Project_value_slot_from project_from slot closure
  end.

(* The projection of a function slot from a symbol known to be bound to
   the closure of a static set, at the slot that the projection names: the
   symbol that the set names for the other slot, if the set has that slot.
   A projection from a variable is left as it is, unlike in Simplify. *)
Definition canonical_project_function_slot (known : Known.t)
    (move_from move_to : function_slot) (closure : simple) : named :=
  match closure with
  | Symbol s =>
    match lookup s (Known.static_closures known) with
    | Some c =>
      match Known.as_closure c with
      | Known.Of_set slot function_decls _ =>
        if Pos.eqb slot move_from && is_bound move_to function_decls
        then
          match lookup move_to (Known.closure_symbols c) with
          | Some s' => Simple (Symbol s')
          | None => Project_function_slot move_from move_to closure
          end
        else Project_function_slot move_from move_to closure
      | Known.Of_code _ _ => Project_function_slot move_from move_to closure
      end
    | None => Project_function_slot move_from move_to closure
    end
  | Var _ | Const _ => Project_function_slot move_from move_to closure
  end.

Definition canonical_named (known : Known.t) (d : named) : named :=
  match d with
  | Simple s => Simple (Known.canonical_simple known s)
  | Prim p args => Prim p (map (Known.canonical_simple known) args)
  | Set_of_closures code slots =>
    Set_of_closures code (canonical_value_slots known slots)
  | Closure_of_set slot decls slots =>
    Closure_of_set slot decls (canonical_value_slots known slots)
  | Project_value_slot slot closure =>
    canonical_project known slot (Known.canonical_simple known closure)
  | Project_value_slot_from project_from slot closure =>
    canonical_project_from known project_from slot
      (Known.canonical_simple known closure)
  | Project_function_slot move_from move_to closure =>
    canonical_project_function_slot known move_from move_to
      (Known.canonical_simple known closure)
  end.

Definition canonical_static_const (known : Known.t) (const : static_const)
    : static_const :=
  match const with
  | Static_const_set_of_closures code slots =>
    Static_const_set_of_closures code (canonical_value_slots known slots)
  | Static_const_closure_of_set slot symbols decls slots =>
    Static_const_closure_of_set slot symbols decls
      (canonical_value_slots known slots)
  | Static_const_block tag fields =>
    Static_const_block tag (map (Known.canonical_simple known) fields)
  | Static_const_boxed_number contents =>
    Static_const_boxed_number (Known.canonical_simple known contents)
  | Static_const_immutable_string bytes => Static_const_immutable_string bytes
  | Static_const_immutable_value_array elements =>
    Static_const_immutable_value_array
      (map (Known.canonical_simple known) elements)
  end.

Definition canonical_static_binding (known : Known.t)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id c
  | Bind_deleted_code id => Bind_deleted_code id
  | Bind_symbol s const => Bind_symbol s (canonical_static_const known const)
  end.

Definition canonical_apply_cont (known : Known.t) (ac : apply_cont)
    : apply_cont :=
  Apply_cont_expr (ac_continuation ac)
    (map (Known.canonical_simple known) (ac_args ac)) (ac_trap_action ac).

(* An indirect call of unknown arity becomes direct if the code of its
   callee is known. A call of known arity keeps its kind: it is undefined
   where the code of the callee does not have as many parameters as the
   call has groups of arguments
   (FlambdaKnownAritySpec.known_arity_other_arity_statement), and nothing
   known here shows that it behaves as the direct call. *)
Definition canonical_call_kind (known : Known.t) (callee : simple)
    (kind : call_kind) : call_kind :=
  match kind with
  | Indirect_unknown_arity =>
    match Known.find_closure known callee with
    | Some c =>
      match Known.closure_code c with
      | Some code => Direct code
      | None => Indirect_unknown_arity
      end
    | None => Indirect_unknown_arity
    end
  | Direct _ | Indirect_known_arity _ => kind
  end.

(* A call with no callee keeps its kind. *)
Definition canonical_apply (known : Known.t) (ap : apply_expr) : apply_expr :=
  let callee := option_map (Known.canonical_simple known) (ap_callee ap) in
  Apply_expr callee
    match callee with
    | Some callee => canonical_call_kind known callee (ap_call_kind ap)
    | None => ap_call_kind ap
    end
    (map (Known.canonical_simple known) (ap_args ap)) (ap_continuation ap)
    (ap_exn_continuation ap)
    (map (fun arg => (Known.canonical_simple known (fst arg), snd arg))
       (ap_exn_extra_args ap))
    (ap_args_arity ap) (ap_return_arity ap).

(* A [Let] stays where it is, to be removed if it is then unused
   (FlambdaNormaliseSpec.v). The pass visits the handlers of non-recursive
   continuations, but not code, the handlers of recursive continuations,
   or a [Let_set_of_closures] and its body. *)
Fixpoint follow_aliases (known : Known.t) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    let d' := canonical_named known d in
    Let x kind d' (follow_aliases (Known.under_let known x d') body)
  | Let_set_of_closures _ _ _ _ => e
  | Let_static bindings body =>
    let bindings' := map (canonical_static_binding known) bindings in
    Let_static bindings'
      (follow_aliases (Known.under_let_static known bindings') body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (follow_aliases_in_handler known h)
      (follow_aliases known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (follow_aliases known body)
  | Apply ap => Apply (canonical_apply known ap)
  | Apply_cont ac => Apply_cont (canonical_apply_cont known ac)
  | Switch scrutinee arms =>
    Switch (Known.canonical_simple known scrutinee)
      (map (fun arm => (fst arm, canonical_apply_cont known (snd arm))) arms)
  | Invalid => Invalid
  end
with follow_aliases_in_handler (known : Known.t) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (follow_aliases (Known.bind_all known params) handler)
  end.

(* ======================================================================== *)
(* What is known, and the environments of the machine                       *)
(* ======================================================================== *)

(* The value of a closure whose value slots have the values
   [slot_values]. *)
Definition closure_value (c : Known.closure)
    (slot_values : list (value_slot * value)) : value :=
  match c with
  | Known.Of_code code _ => Value_closure code slot_values
  | Known.Of_set slot function_decls _ =>
    Value_closure_of_set slot function_decls slot_values
  end.

(* The variable [x] is the closure [c]: [c] has code, so a closure of a
   set is at a function slot of the set (FlambdaValueSpec.closure_in_set),
   and [x] is [c] with the values of the [Simple]s of its value slots. *)
Definition closure_respected (vars : env) (x : variable) (c : Known.closure)
    : Prop :=
  Known.closure_code c <> None
  ∧ ∃ slot_values : list (value_slot * value),
      eval_value_slots vars (Known.closure_value_slots c) = Some slot_values
      ∧ lookup x vars = Some (closure_value c slot_values).

(* What a symbol is bound to when it is bound to the closure [c] whose
   value slots have the values [slot_values]. *)
Definition static_closure_value (c : Known.static_closure)
    (slot_values : list (value_slot * value)) : statically_allocated_value :=
  match Known.as_closure c with
  | Known.Of_code code _ => Static_closure code slot_values
  | Known.Of_set slot function_decls _ =>
    Static_closure_of_set slot (Known.closure_symbols c) function_decls
      slot_values
  end.

(* The symbol [s] is bound to the closure [c]: the static environment
   binds it to that closure, with the values that the [Simple]s of the
   value slots have; and the closure has code, as for a variable. *)
Definition static_closure_respected (statics : static_env) (vars : env)
    (s : symbol) (c : Known.static_closure) : Prop :=
  Known.closure_code (Known.as_closure c) <> None
  ∧ ∃ slot_values : list (value_slot * value),
      eval_value_slots vars (Known.closure_value_slots (Known.as_closure c))
      = Some slot_values
      ∧ lookup s (static_values statics)
        = Some (static_closure_value c slot_values).

(* A static environment and an environment agree with what is known: the
   environment respects the aliases ([aliases_respected]), and each closure
   recorded is what its variable is, or what its symbol is bound to. *)
Definition known_respected (known : Known.t) (statics : static_env)
    (vars : env) : Prop :=
  aliases_respected (Known.aliases known) vars
  ∧ (∀ (x : variable) (c : Known.closure),
      (x, c) ∈ Known.closures known -> closure_respected vars x c)
  ∧ ∀ (s : symbol) (c : Known.static_closure),
      (s, c) ∈ Known.static_closures known ->
      static_closure_respected statics vars s c.

Definition empty_known_respected_statement : Prop :=
  ∀ (statics : static_env) (vars : env),
    known_respected Known.empty statics vars.

(* What is known stays true when the static environment binds more. The
   machine leaves an existing symbol binding unchanged
   (FlambdaSemanticsLetSpec.eval_static_bindings). *)
Definition known_respected_extend_statement : Prop :=
  ∀ (known : Known.t) (statics statics' : static_env) (vars : env),
    known_respected known statics vars ->
    statics_extend statics statics' ->
    known_respected known statics' vars.

(* The canonical element of a [Simple] has its value. *)
Definition canonical_simple_respected_statement : Prop :=
  ∀ (known : Known.t) (statics : static_env) (vars : env) (s : simple),
    known_respected known statics vars ->
    eval_simple vars (Known.canonical_simple known s) = eval_simple vars s.

(* What is left after a variable is forgotten holds whatever value the
   variable is then bound to. *)
Definition forget_respected_statement : Prop :=
  ∀ (known : Known.t) (statics : static_env) (vars : env) (x : variable)
    (v : value),
    known_respected known statics vars ->
    known_respected (Known.forget known x) statics ((x, v) :: vars).

Definition bind_respected_statement : Prop :=
  ∀ (known : Known.t) (statics : static_env) (vars : env) (x : variable)
    (v : value),
    known_respected known statics vars ->
    known_respected (Known.bind known x) statics ((x, v) :: vars).

(* Forgetting [x] keeps every equality between two simples other than
   [x], where the aliases are consistent ([aliases_consistent]), as
   [Known.bind] and [Known.under_let] keep them (the next two statements). *)
Definition forget_aliased_statement : Prop :=
  ∀ (binding_times
      : Keyed.finite_map name (unit * Binding_time.With_name_mode.t))
    (aliases : Aliases.t) (x : variable) (e e' : simple),
    aliases_consistent aliases ->
    aliased aliases e e' ->
    e <> Var x ->
    e' <> Var x ->
    aliased (Known.forget_in_aliases binding_times aliases x) e e'.

(* Binding a variable, and going under a [Let], keep the aliases
   consistent. *)
Definition bind_consistent_statement : Prop :=
  ∀ (known : Known.t) (x : variable),
    aliases_consistent (Known.aliases known) ->
    aliases_consistent (Known.aliases (Known.bind known x)).

Definition under_let_consistent_statement : Prop :=
  ∀ (known : Known.t) (x : variable) (d : named),
    aliases_consistent (Known.aliases known) ->
    aliases_consistent (Known.aliases (Known.under_let known x d)).

(* Under a [Let]: the environment in which the body runs agrees with
   what is known there. *)
Definition under_let_respected_statement : Prop :=
  ∀ (known : Known.t) (statics : static_env) (vars : env) (x : variable)
    (d : named) (v : value),
    known_respected known statics vars ->
    eval_named statics vars d = Some v ->
    known_respected (Known.under_let known x d) statics ((x, v) :: vars).

(* Under a [Let_static]: the static environment that the group makes
   and the environment agree with what is known in the body. *)
Definition under_let_static_respected_statement : Prop :=
  ∀ (known : Known.t) (statics extended : static_env) (vars : env)
    (bindings : list static_binding),
    known_respected known statics vars ->
    eval_static_bindings vars bindings statics = Some extended ->
    known_respected (Known.under_let_static known bindings) extended vars.

(* ======================================================================== *)
(* The result is equivalent to the term                                     *)
(* ======================================================================== *)

(* In every static environment and environment that agree with what is
   known, the result is equivalent to the term. *)
Definition follow_aliases_respected_statement : Prop :=
  ∀ (known : Known.t) (e : expr) (vars : env) (conts : cont_env)
    (statics : static_env) (hp : heap) (rd : read_record),
    known_respected known statics vars ->
    equivalent (State e vars conts statics hp rd)
      (State (follow_aliases known e) vars conts statics hp rd).

(* From nothing known, the result is equivalent to the term under all
   environments. *)
Definition follow_aliases_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (follow_aliases Known.empty e).

(* ======================================================================== *)
(* Renaming                                                                 *)
(* ======================================================================== *)

(* What is known, renamed ([rename_known]): every variable is renamed, in
   the aliases, the binding times and the closures, those of symbols
   included.
   Symbols are not renamed, and a variable keeps its binding time. *)
Definition rename_closure (r : renaming) (c : Known.closure) : Known.closure :=
  match c with
  | Known.Of_code code value_slots =>
    Known.Of_code code (map_values (rename_simple r) value_slots)
  | Known.Of_set slot function_decls value_slots =>
    Known.Of_set slot function_decls
      (map_values (rename_simple r) value_slots)
  end.

Definition rename_static_closure (r : renaming) (c : Known.static_closure)
    : Known.static_closure :=
  Known.make_static_closure (rename_closure r (Known.as_closure c))
    (Known.closure_symbols c).

Definition rename_known (r : renaming) (known : Known.t) : Known.t :=
  Known.make (rename_aliases r (Known.aliases known))
    (rename_binding_times r (Known.binding_times known))
    (Known.next_binding_time known)
    (map
       (fun entry =>
          (rename_variable r (fst entry), rename_closure r (snd entry)))
       (Known.closures known))
    (map_values (rename_static_closure r) (Known.static_closures known)).

(* The functions commute with renaming, with no premise: they compare
   names only for equality, and order them by binding time, which a
   renaming does not change. *)
Definition rename_bind_statement : Prop :=
  ∀ (r : renaming) (known : Known.t) (x : variable),
    Known.bind (rename_known r known) (rename_variable r x)
    = rename_known r (Known.bind known x).

Definition rename_under_let_statement : Prop :=
  ∀ (r : renaming) (known : Known.t) (x : variable) (d : named),
    Known.under_let (rename_known r known) (rename_variable r x)
      (rename_named r d)
    = rename_known r (Known.under_let known x d).

Definition rename_under_let_static_statement : Prop :=
  ∀ (r : renaming) (known : Known.t) (bindings : list static_binding),
    Known.under_let_static (rename_known r known)
      (map (rename_static_binding r) bindings)
    = rename_known r (Known.under_let_static known bindings).

(* The bound names of the term need not be distinct, since a binder
   forgets. *)
Definition rename_follow_aliases_statement : Prop :=
  ∀ (r : renaming) (known : Known.t) (e : expr),
    follow_aliases (rename_known r known) (rename_expr r e)
    = rename_expr r (follow_aliases known e).

(* From nothing known, as the validation applies it. *)
Definition rename_follow_aliases_empty_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    follow_aliases Known.empty (rename_expr r e)
    = rename_expr r (follow_aliases Known.empty e).
