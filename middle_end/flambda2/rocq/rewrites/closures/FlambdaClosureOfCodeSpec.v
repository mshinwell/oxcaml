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

(* In the body of code, this rewrite uses what [my_closure] is known to be.
   In the body of code [id] that is not a stub, uses [my_closure] and has no
   parameter of that name, [my_closure] is known to be a closure of the code
   [id]: a call finds the body that it runs by the code of its callee.
   Of a variable known to be a closure of code [c], the first pass
   ([know_code_closures]) makes an indirect call of unknown arity direct.
   For a projection from it that names the function slot [f], it uses what
   the sets of closures of the unit with [c] at [f] have, where they agree
   (FlambdaSetsOfCodeSpec.sets_made_have): the code at another function
   slot, or the symbol or constant in a value slot. The second pass
   ([know_code_slots]) also knows the code of a projected value slot where
   every such set records the same closure code there. Simplify knows the
   same of one set from the type of [my_closure] in its code
   (simplify/simplify_set_of_closures.ml, [dacc_inside_function] and
   [type_value_slots_and_make_lifting_decision_for_one_set]).

   This file is to be reviewed: [sibling_code], [slot_held] and
   [slot_closure_code], which say what is known; [know_code_closures]
   and [know_code_slots] and what they are made of; [groups_whole];
   [know_own_closures], which is to be extracted and run by the
   validation of middle_end/flambda2/tests/semantics/; and the
   statements.

   [know_own_closures] applies both passes where [groups_whole] holds and
   leaves the unit as it is otherwise. Its result refines the unit run on
   its own, from its imports and followed by observers; it keeps scope and
   commutes with renaming. The refinements rest on two facts of a run:
   every closure is of a set that the unit makes, and on entry to code that
   the passes rewrite, [my_closure] is bound to a closure of that code
   (FlambdaContextWhereSpec.let_static_code_refines_from_called_statement).
   The README.md of middle_end/flambda2/rocq/ explains the terms refines,
   run on its own, observer, keeps scope and commutes with renaming. The
   proofs are in FlambdaClosureOfCodeProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaBindersSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaStaticsInScopeSpec FlambdaUnusedStaticsSpec
  FlambdaKnownSymbolsSpec FlambdaKnownSlotsSpec FlambdaSetsOfCodeSpec
  FlambdaSlotsOfCodeSpec.
From OxCamlFlambda2 Require Import FlambdaImportsSpec FlambdaObserversSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known of the sets that have a code at a function slot            *)
(* ======================================================================== *)

(* The first set that has the code [c] at the function slot [f]. *)
Definition set_with_code (sets : list set_made) (c : code_id)
    (f : function_slot) : option set_made :=
  find (fun set => has_code_at c f (fst set)) sets.

(* The code that every set with [c] at [f] has at [g], if there is such
   a set and they agree. *)
Definition sibling_code (sets : list set_made) (c : code_id)
    (f g : function_slot) : option code_id :=
  match set_with_code sets c f with
  | Some set =>
    match lookup g (fst set) with
    | Some d =>
      if sets_made_have c f (Code_at g d) sets then Some d else None
    | None => None
    end
  | None => None
  end.

(* The symbol or constant that every set with [c] at [f] puts in the
   value slot, if there is such a set and they agree. *)
Definition slot_held (sets : list set_made) (c : code_id)
    (f : function_slot) (slot : value_slot) : option simple :=
  match set_with_code sets c f with
  | Some set =>
    match lookup slot (snd set) with
    | Some a =>
      if closed_simple a && sets_made_have c f (Slot_holds slot a) sets
      then Some a
      else None
    | None => None
    end
  | None => None
  end.

(* ======================================================================== *)
(* The rewrite of the body of code                                          *)
(* ======================================================================== *)

(* The variables known to be closures, each with the code of the
   closure. *)
Definition closure_codes : Type := finite_map code_id.

(* The code of the closure that a defining expression gives, where it is
   known: that of a function slot projected from a variable that is known
   ([sibling_code]). *)
Definition closure_code_made (sets : list set_made) (known : closure_codes)
    (d : named) : option code_id :=
  match d with
  | Project_function_slot move_from move_to (Var x) =>
    match lookup x known with
    | Some c => sibling_code sets c move_from move_to
    | None => None
    end
  | Project_function_slot _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ =>
    None
  end.

Definition codes_under_let (sets : list set_made) (known : closure_codes)
    (x : variable) (d : named) : closure_codes :=
  match closure_code_made sets known d with
  | Some c => (x, c) :: unbind x known
  | None => unbind x known
  end.

(* A projection of [slot] from a known [x] at the function slot
   [project_from] becomes what [slot_held] gives for the code of [x] there,
   unless that is a symbol not in [syms], the symbols in scope. *)
Definition read_code_slot (sets : list set_made) (syms : list symbol)
    (known : closure_codes) (d : named) : named :=
  match d with
  | Project_value_slot_from project_from slot (Var x) =>
    match lookup x known with
    | Some c =>
      match slot_held sets c project_from slot with
      | Some a => if simple_statics_in_scope syms a then Simple a else d
      | None => d
      end
    | None => d
    end
  | Project_value_slot_from _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_function_slot _ _ _ =>
    d
  end.

(* A call of unknown arity of a known variable becomes a direct call of its
   code. A call of known arity is left as it is: it is undefined where the
   code of its callee has another number of parameters
   (FlambdaKnownAritySpec.known_arity_other_arity_statement). *)
Definition call_code_closure (known : closure_codes) (ap : apply_expr)
    : apply_expr :=
  match ap_call_kind ap, ap_callee ap with
  | Indirect_unknown_arity, Some (Var x) =>
    match lookup x known with
    | Some c =>
      Apply_expr (ap_callee ap) (Direct c) (ap_args ap) (ap_continuation ap)
        (ap_exn_continuation ap) (ap_exn_extra_args ap) (ap_args_arity ap)
        (ap_return_arity ap)
    | None => ap
    end
  | Indirect_unknown_arity, (Some (Symbol _ | Const _) | None)
  | Direct _, _ | Indirect_known_arity _, _ =>
    ap
  end.

(* What is known under a binder of the variables [xs]: nothing of
   them. *)
Fixpoint forget_code_vars (xs : list variable) (known : closure_codes)
    : closure_codes :=
  match xs with
  | [] => known
  | x :: xs => forget_code_vars xs (unbind x known)
  end.

Fixpoint know_in_body (sets : list set_made) (syms : list symbol)
    (known : closure_codes) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (read_code_slot sets syms known d)
      (know_in_body sets syms (codes_under_let sets known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (know_in_body sets syms (forget_code_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (know_in_body sets syms known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (know_in_body_handler sets syms known h)
      (know_in_body sets syms known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, know_in_body_handler sets syms known h))
         handlers)
      (know_in_body sets syms known body)
  | Apply ap => Apply (call_code_closure known ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_in_body_handler (sets : list set_made) (syms : list symbol)
    (known : closure_codes) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (know_in_body sets syms (forget_code_vars params known) handler)
  end.

(* In code that is not a stub, says that [my_closure] is used and has no
   parameter of that name, the pass starts with [my_closure] known to be a
   closure of [id] (FlambdaSemanticsCallSpec.call_code); other code is left. *)
Definition know_in_code (sets : list set_made) (syms : list symbol)
    (id : code_id) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    if
      cm_is_stub metadata || among my_closure params
      || negb (cm_is_my_closure_used metadata)
    then c
    else
      Code params my_closure ret exn metadata
        (know_in_body sets syms [(my_closure, id)] body)
  end.

(* The code that a static binding binds. *)
Definition know_code_in_binding (sets : list set_made) (syms : list symbol)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (know_in_code sets syms id c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* The first pass, over every code that the expression binds outside the
   body of code, handlers included, with the symbols in scope of
   FlambdaStaticsInScopeSpec.expr_statics_in_scope. *)
Fixpoint know_code_closures (sets : list set_made) (syms : list symbol)
    (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (know_code_closures sets syms body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (know_code_closures sets syms body)
  | Let_static bindings body =>
    let all := flat_map symbols_of_binding bindings ++ syms in
    Let_static (map (know_code_in_binding sets all) bindings)
      (know_code_closures sets all body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (know_code_in_handler sets
         (handler_scope symbols_of_binding k body ++ syms) h)
      (know_code_closures sets syms body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k,
             know_code_in_handler sets
               (recursive_scope symbols_of_binding (map fst handlers) body
                ++ syms)
               h))
         handlers)
      (know_code_closures sets syms body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_code_in_handler (sets : list set_made) (syms : list symbol)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (know_code_closures sets syms handler)
  end.

(* ======================================================================== *)
(* A value slot that every set gives a closure of one code                  *)
(* ======================================================================== *)

(* The closure code that every set with [c] at [f] records for the value
   slot, if there is such a set and they all record the same
   (FlambdaSlotsOfCodeSpec.sets_seen_give). *)
Definition slot_closure_code (seen : list set_seen) (c : code_id)
    (f : function_slot) (slot : value_slot) : option code_id :=
  match find (fun set => has_code_at c f (fst set)) seen with
  | Some set =>
    match lookup slot (snd set) with
    | Some (Some d) => if sets_seen_give c f slot d seen then Some d else None
    | Some None | None => None
    end
  | None => None
  end.

(* The code of the closure that a defining expression gives, where it is
   known: what [closure_code_made] gives, and for a value slot projected
   from a variable that is known, what [slot_closure_code] gives. *)
Definition closure_code_read (sets : list set_made) (seen : list set_seen)
    (known : closure_codes) (d : named) : option code_id :=
  match d with
  | Project_value_slot_from project_from slot (Var x) =>
    match lookup x known with
    | Some c => slot_closure_code seen c project_from slot
    | None => None
    end
  | Project_value_slot_from _ _ (Symbol _ | Const _) | Simple _ | Prim _ _
  | Set_of_closures _ _ | Closure_of_set _ _ _ | Project_value_slot _ _
  | Project_function_slot _ _ _ =>
    closure_code_made sets known d
  end.

Definition codes_under_read (sets : list set_made) (seen : list set_seen)
    (known : closure_codes) (x : variable) (d : named) : closure_codes :=
  match closure_code_read sets seen known d with
  | Some c => (x, c) :: unbind x known
  | None => unbind x known
  end.

(* The second pass over the body of code. It changes only calls, by
   [call_code_closure]: the closures need not be identical for their code to
   be known. *)
Fixpoint know_slots_in_body (sets : list set_made) (seen : list set_seen)
    (known : closure_codes) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (know_slots_in_body sets seen (codes_under_read sets seen known x d)
         body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (know_slots_in_body sets seen (forget_code_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (know_slots_in_body sets seen known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (know_slots_in_handler sets seen known h)
      (know_slots_in_body sets seen known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, know_slots_in_handler sets seen known h))
         handlers)
      (know_slots_in_body sets seen known body)
  | Apply ap => Apply (call_code_closure known ap)
  | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_slots_in_handler (sets : list set_made) (seen : list set_seen)
    (known : closure_codes) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (know_slots_in_body sets seen (forget_code_vars params known) handler)
  end.

(* The code [id], as in [know_in_code]. *)
Definition know_slots_in_code (sets : list set_made) (seen : list set_seen)
    (id : code_id) (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    if
      cm_is_stub metadata || among my_closure params
      || negb (cm_is_my_closure_used metadata)
    then c
    else
      Code params my_closure ret exn metadata
        (know_slots_in_body sets seen [(my_closure, id)] body)
  end.

Definition know_slots_in_binding (sets : list set_made)
    (seen : list set_seen) (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (know_slots_in_code sets seen id c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* The second pass, over every code that the expression binds, in its
   handlers too; code bound inside the body of code is left as it is. *)
Fixpoint know_code_slots (sets : list set_made) (seen : list set_seen)
    (e : expr) {struct e} : expr :=
  match e with
  | Let x kind d body => Let x kind d (know_code_slots sets seen body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (know_code_slots sets seen body)
  | Let_static bindings body =>
    Let_static (map (know_slots_in_binding sets seen) bindings)
      (know_code_slots sets seen body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (know_code_slots_in_handler sets seen h)
      (know_code_slots sets seen body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, know_code_slots_in_handler sets seen h))
         handlers)
      (know_code_slots sets seen body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with know_code_slots_in_handler (sets : list set_made)
    (seen : list set_seen) (h : continuation_handler) {struct h}
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (know_code_slots sets seen handler)
  end.

(* Every group of static bindings in the expression, handlers and code
   included, binds each symbol of its static sets of closures to the closure
   at the symbol's function slot (FlambdaWellFormedSpec.static_set_whole). *)
Fixpoint groups_whole (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => groups_whole body
  | Let_static bindings body =>
    forallb (static_set_whole bindings) bindings
    && forallb binding_groups_whole bindings
    && groups_whole body
  | Let_cont_non_recursive _ h body =>
    handler_groups_whole h && groups_whole body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_groups_whole h) handlers
    && groups_whole body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_groups_whole (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => groups_whole handler
  end
with binding_groups_whole (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_groups_whole c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_groups_whole (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => groups_whole body
  end.

(* Both passes, each from the sets that its input makes, where [groups_whole]
   holds; the unit as it is otherwise. The symbols that the unit imports are
   not counted in scope. *)
Definition know_own_closures (e : expr) : expr :=
  if groups_whole e
  then
    let e' := know_code_closures (sets_made e) [] e in
    know_code_slots (sets_made e') (sets_seen [] e') e'
  else e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Where the groups of a unit bind their static sets whole, the first
   pass, from sets [sets] that include those that the unit makes and from
   any symbols [syms], refines the unit, run on its own. *)
Definition know_code_closures_program_refines_statement : Prop :=
  ∀ (sets : list set_made) (syms : list symbol) (e : expr),
    incl (sets_made e) sets ->
    (* CR-someday mshinwell: This premise, and the same premise of the next
       statement, leave out the units whose groups of static bindings do not
       bind their sets of closures whole. *)
    groups_whole e = true ->
    program_refines e (know_code_closures sets syms e).

(* The second pass refines the unit in the same way, where [sets] includes
   the sets that the unit makes and [seen] those that [sets_seen] records. *)
Definition know_code_slots_program_refines_statement : Prop :=
  ∀ (sets : list set_made) (seen : list set_seen) (e : expr),
    incl (sets_made e) sets ->
    incl (sets_seen [] e) seen ->
    groups_whole e = true ->
    program_refines e (know_code_slots sets seen e).

(* The result of [know_own_closures] refines the unit, run on its
   own. *)
Definition know_own_closures_program_refines_statement : Prop :=
  ∀ e : expr, program_refines e (know_own_closures e).

(* The result of [know_own_closures] refines the unit, both run on their
   own from the imports [imports] (FlambdaImportsSpec.unit_refines). *)
Definition know_own_closures_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    unit_refines imports e (know_own_closures e).

(* The result of [know_own_closures] refines the unit, both run from a
   continuation environment [conts] of observers at the value slots [slots]
   and from the static environment of the imports. *)
Definition know_own_closures_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (slots : list value_slot)
    (conts : cont_env) (e : expr),
    (* CR-someday mshinwell: This premise leaves out a term that follows the
       unit and makes sets of closures with a code id of the unit, as a later
       unit that kept a copy of code of the unit under the same code id
       would. *)
    observers slots conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (know_own_closures e) [] conts (imports_statics imports)
         empty_heap no_reads).

(* The rewrite keeps scope. *)
Definition know_own_closures_names_statement : Prop :=
  ∀ e : expr,
    code_closed e = true ->
    code_closed (know_own_closures e) = true
    ∧ incl (free_variables_of_expr (know_own_closures e))
        (free_variables_of_expr e)
    ∧ incl (free_continuations_of_expr (know_own_closures e))
        (free_continuations_of_expr e).

(* The rewrite commutes with renaming. *)
Definition know_own_closures_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    know_own_closures (rename_expr r e) = rename_expr r (know_own_closures e).
