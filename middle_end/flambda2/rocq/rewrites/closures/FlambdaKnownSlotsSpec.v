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

(* This file specifies a rewrite of projections of known value slots.

   This file is to be reviewed: [slots_made] and [slots_known], which
   say what is known; [slots_as], the check; [read_slots] and
   [read_slot], the rewrite, against the rule of scope of
   FlambdaStaticsInScopeSpec.v; [read_known_slots], which is extracted
   and run by the validation of middle_end/flambda2/tests/semantics/;
   [read_known_slots_anywhere], the same with the symbols that the
   unit binds outside code taken to be in scope, which the validation
   runs after its last lifting; and the statements, the last six of
   which are the rewrites computed on small units: a projection
   replaced, a slot that one set gives a variable, a symbol that is not
   in scope, a projection in the code of a stub, a set that the code of
   a stub makes, and the symbol that is not in scope used all the same.

   Simplify simplifies the code of a function with its set of closures,
   where [my_closure] is an alias of the closure, whose value slots have
   the types of their contents (simplify/simplify_set_of_closures.ml,
   [dacc_inside_function]; simplify/simplify_set_of_closures_context.ml,
   [compute_closure_types_inside_functions]). Where the type of a slot
   gives a symbol, Simplify replaces a projection of the slot by it
   (simplify/simplify_unary_primitive.ml, [simplify_project_value_slot]).

   In the model one piece of code may be that of several sets of
   closures, so the rewrite goes by the slot: it replaces a projection of
   a slot, from any closure, by the symbol or constant that every set of
   closures of the unit with that slot gives it ([slots_known], checked by
   [slots_as]). The statements are refinements of the unit run on its own
   or from its imports, alone or followed by an observer, and from a
   static environment whose code and closures agree with the slots known.
   They are not equivalences: a projection that has no value may have one
   once replaced. The rewrite leaves a projection where the symbol is not
   in scope, so that it keeps [statics_in_scope], and it leaves the code
   of a stub as it is. Refinement holds regardless of which code is marked
   as a stub.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, run on its own, from its imports and observer. The proofs
   are in FlambdaKnownSlotsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaStaticsInScopeSpec FlambdaUnusedStaticsSpec
  FlambdaKnownSymbolsSpec.
From OxCamlFlambda2 Require Import FlambdaImportsSpec FlambdaObserversSpec.
From OxCamlFlambda2 Require Import FlambdaSemanticsLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* Value slots, each with the symbol or the constant that it holds. A
   slot may be listed more than once; the first is used. *)
Definition known_slots : Type := list (value_slot * simple).

(* Whether two simples (variables, symbols or constants) are the same. *)
Definition same_simple (a a' : simple) : bool :=
  if simple_eq_dec a a' then true else false.

(* Every slot listed holds a symbol or a constant. *)
Definition closed_slots (known : known_slots) : bool :=
  forallb (fun entry => closed_simple (snd entry)) known.

(* The value slots, with their contents, of the set of closures that a
   defining expression makes; [static_const_slots_made] is the same for a
   static constant. *)
Definition named_slots_made (d : named) : list (value_slot * simple) :=
  match d with
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    value_slots
  | Simple _ | Prim _ _ | Project_value_slot _ _
  | Project_value_slot_from _ _ _ | Project_function_slot _ _ _ =>
    []
  end.

Definition static_const_slots_made (const : static_const)
    : list (value_slot * simple) :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    value_slots
  | Static_const_block _ _ | Static_const_boxed_number _
  | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    []
  end.

(* The same for every set of closures that an expression makes, including
   those in handlers and in code. *)
Fixpoint slots_made (e : expr) : list (value_slot * simple) :=
  match e with
  | Let _ _ d body => named_slots_made d ++ slots_made body
  | Let_set_of_closures _ _ value_slots body => value_slots ++ slots_made body
  | Let_static bindings body =>
    flat_map binding_slots_made bindings ++ slots_made body
  | Let_cont_non_recursive _ h body =>
    handler_slots_made h ++ slots_made body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => handler_slots_made h) handlers
    ++ slots_made body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_slots_made (h : continuation_handler)
    : list (value_slot * simple) :=
  match h with
  | Handler _ _ handler => slots_made handler
  end
with binding_slots_made (binding : static_binding)
    : list (value_slot * simple) :=
  match binding with
  | Bind_code _ c => code_slots_made c
  | Bind_deleted_code _ => []
  | Bind_symbol _ const => static_const_slots_made const
  end
with code_slots_made (c : code) : list (value_slot * simple) :=
  match c with
  | Code _ _ _ _ _ body => slots_made body
  end.

(* The slots made that hold a symbol or a constant, and the same one
   wherever the slot is made. *)
Definition slots_known (made : list (value_slot * simple)) : known_slots :=
  filter
    (fun '(slot, a) =>
       closed_simple a
       && forallb
            (fun '(slot', a') => negb (Pos.eqb slot' slot) || same_simple a' a)
            made)
    made.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* Each value slot of the set that [known] lists holds what [known] lists
   for it. *)
Definition value_slots_as (known : known_slots)
    (value_slots : list (value_slot * simple)) : bool :=
  forallb
    (fun '(slot, a) =>
       match lookup slot known with
       | Some a' => same_simple a a'
       | None => true
       end)
    value_slots.

(* Every set of closures that the expression makes, including those in
   handlers and in code, has its value slots as [known] says. *)
Fixpoint slots_as (known : known_slots) (e : expr) : bool :=
  match e with
  | Let _ _ d body =>
    value_slots_as known (named_slots_made d) && slots_as known body
  | Let_set_of_closures _ _ value_slots body =>
    value_slots_as known value_slots && slots_as known body
  | Let_static bindings body =>
    forallb (binding_slots_as known) bindings && slots_as known body
  | Let_cont_non_recursive _ h body =>
    handler_slots_as known h && slots_as known body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_slots_as known h) handlers
    && slots_as known body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_slots_as (known : known_slots) (h : continuation_handler)
    : bool :=
  match h with
  | Handler _ _ handler => slots_as known handler
  end
with binding_slots_as (known : known_slots) (binding : static_binding)
    : bool :=
  match binding with
  | Bind_code _ c => code_slots_as known c
  | Bind_deleted_code _ => true
  | Bind_symbol _ const =>
    value_slots_as known (static_const_slots_made const)
  end
with code_slots_as (known : known_slots) (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body => slots_as known body
  end.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* A projection of a value slot that [known] lists becomes what [known]
   lists for it, unless that is a symbol not among [syms], the symbols in
   scope. [read_slot] accepts any simple; [read_known_slots] checks
   [closed_slots]. *)
Definition read_slot (known : known_slots) (syms : list symbol) (d : named)
    : named :=
  match d with
  | Project_value_slot slot _ | Project_value_slot_from _ slot _ =>
    match lookup slot known with
    | Some a => if simple_statics_in_scope syms a then Simple a else d
    | None => d
    end
  | Simple _ | Prim _ _ | Set_of_closures _ _ | Closure_of_set _ _ _
  | Project_function_slot _ _ _ =>
    d
  end.

(* Applies [read_slot] at every [Let], in handlers and in code, except in
   the code of a stub ([code_is_stub]); the symbols in scope grow as in
   [expr_statics_in_scope]. By default Simplify simplifies the code of a
   stub only where it is bound, where [my_closure] has an unknown type
   (discrepancy C3-11; driver/oxcaml_flags.ml;
   simplify/simplify_set_of_closures.ml, [simplify_function];
   simplify/simplify_static_const.ml, [simplify_static_stub_function]). *)
Fixpoint read_slots (known : known_slots) (syms : list symbol) (e : expr)
    {struct e} : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (read_slot known syms d) (read_slots known syms body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (read_slots known syms body)
  | Let_static bindings body =>
    let all := flat_map symbols_of_binding bindings ++ syms in
    Let_static (map (read_slots_in_binding known all) bindings)
      (read_slots known all body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k
      (read_slots_in_handler known
         (handler_scope symbols_of_binding k body ++ syms) h)
      (read_slots known syms body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k,
             read_slots_in_handler known
               (recursive_scope symbols_of_binding (map fst handlers) body
                ++ syms)
               h))
         handlers)
      (read_slots known syms body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with read_slots_in_handler (known : known_slots) (syms : list symbol)
    (h : continuation_handler) {struct h} : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (read_slots known syms handler)
  end
with read_slots_in_binding (known : known_slots) (syms : list symbol)
    (binding : static_binding) {struct binding} : static_binding :=
  match binding with
  | Bind_code id c =>
    if code_is_stub c then binding
    else Bind_code id (read_slots_in_code known syms c)
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end
with read_slots_in_code (known : known_slots) (syms : list symbol) (c : code)
    {struct c} : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn metadata (read_slots known syms body)
  end.

(* The unit with the projections of its known slots replaced if [known]
   passes [closed_slots] and the unit [slots_as], and unchanged otherwise.
   No symbol is in scope at the start, the symbols of the imports
   included. *)
Definition read_known_slots (e : expr) : expr :=
  let known := slots_known (slots_made e) in
  if closed_slots known && slots_as known e
  then read_slots known [] e
  else e.

(* The same with the symbols that the unit binds outside code
   ([static_names]) taken to be in scope, so that a projection may be
   replaced above the binding of its symbol, as Simplify does, since it
   binds the new version of the code where the set of closures is. The
   result need not pass [statics_in_scope]. *)
Definition read_known_slots_anywhere (e : expr) : expr :=
  let known := slots_known (slots_made e) in
  if closed_slots known && slots_as known e
  then read_slots known (static_names symbols_of_binding e) e
  else e.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Whether the value is the symbol or the constant [a]. *)
Definition value_is (a : simple) (v : value) : bool :=
  match v with
  | Value_symbol s => same_simple (Symbol s) a
  | Value_const c => same_simple (Const c) a
  | Value_closure _ _ | Value_closure_of_set _ _ _ | Value_block _ _
  | Value_immutable_array _ | Value_boxed_number _ | Value_location _
  | Value_partial_application _ _ _ =>
    false
  end.

(* Each value slot of the closure that [known] lists has the value of
   what [known] lists for it. *)
Definition slot_values_as (known : known_slots)
    (slot_values : list (value_slot * value)) : bool :=
  forallb
    (fun '(slot, v) =>
       match lookup slot known with
       | Some a => value_is a v
       | None => true
       end)
    slot_values.

(* Every closure in the value, through value slots, fields of blocks and
   arrays, and partial applications, has its value slots as [known] says.
   A symbol passes: [allocated_slots_known] asks it of what it is bound to. *)
Fixpoint value_slots_known (known : known_slots) (v : value) : bool :=
  match v with
  | Value_const _ | Value_symbol _ | Value_boxed_number _ | Value_location _ =>
    true
  | Value_closure _ slot_values | Value_closure_of_set _ _ slot_values =>
    slot_values_as known slot_values
    && forallb (fun '(_, contents) => value_slots_known known contents)
         slot_values
  | Value_block _ fields | Value_immutable_array fields =>
    forallb (value_slots_known known) fields
  | Value_partial_application callee args _ =>
    value_slots_known known callee
    && forallb (value_slots_known known) args
  end.

Definition allocated_slots_known (known : known_slots)
    (allocated : statically_allocated_value) : bool :=
  match allocated with
  | Static_closure _ slot_values | Static_closure_of_set _ _ _ slot_values =>
    slot_values_as known slot_values
    && forallb (fun '(_, contents) => value_slots_known known contents)
         slot_values
  | Static_block _ fields => forallb (value_slots_known known) fields
  | Static_immutable_array elements =>
    forallb (value_slots_known known) elements
  | Static_boxed_number contents => value_slots_known known contents
  | Static_string _ | Static_imported _ => true
  end.

(* Every value that the state holds passes [value_slots_known], and what
   each symbol is bound to passes [allocated_slots_known]
   ([state_values_all]). *)
Definition state_slots_known (known : known_slots) (s : state) : Prop :=
  state_values_all (fun _ v => value_slots_known known v = true)
    (fun _ allocated => allocated_slots_known known allocated = true) s.

(* If [known] lists only symbols and constants and every set of closures
   that a unit makes has its value slots as [known] says, every state of
   the run of the unit on its own passes [state_slots_known]. *)
Definition slots_as_kept_statement : Prop :=
  ∀ (known : known_slots) (e : expr) (n : nat) (s : state),
    closed_slots known = true ->
    slots_as known e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Step s ->
    state_slots_known known s.

(* In such a state, a defining expression that has a value has the same
   value once rewritten, whatever the symbols in scope. *)
Definition read_slot_sound_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol) (s : state) (d : named)
    (v : value),
    state_slots_known known s ->
    eval_named (state_statics s) (state_vars s) d = Some v ->
    eval_named (state_statics s) (state_vars s) (read_slot known syms d)
    = Some v.

(* The rewrite makes no set of closures and changes none: a term passes
   [slots_as] if and only if its rewrite does. *)
Definition read_slots_slots_as_statement : Prop :=
  ∀ (known known' : known_slots) (syms : list symbol) (e : expr),
    slots_as known' (read_slots known syms e) = slots_as known' e.

(* If [closed_slots known] and [slots_as known e] hold, the rewrite of the
   unit refines the unit, run on its own, whatever the symbols taken to be
   in scope. *)
Definition read_slots_program_refines_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol) (e : expr),
    closed_slots known = true ->
    slots_as known e = true ->
    program_refines e (read_slots known syms e).

(* So what [read_known_slots] gives refines the unit, run on its
   own. *)
Definition read_known_slots_program_refines_statement : Prop :=
  ∀ e : expr, program_refines e (read_known_slots e).

(* [read_slots_program_refines_statement] from a static environment whose
   code passes [code_slots_as] and whose symbols are bound to what passes
   [allocated_slots_known], with an empty heap. *)
Definition read_slots_refines_from_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol) (e : expr)
    (statics : static_env),
    closed_slots known = true ->
    slots_as known e = true ->
    Forall (fun binding => code_slots_as known (snd binding) = true)
      (static_code statics) ->
    Forall
      (fun binding => allocated_slots_known known (snd binding) = true)
      (static_values statics) ->
    refines (State e [] [] statics empty_heap no_reads)
      (State (read_slots known syms e) [] [] statics empty_heap no_reads).

(* So [read_known_slots] refines the unit, each run from the same imports
   ([unit_refines]): the static environment of the imports has no code,
   and binds each symbol to something imported, which has no value slot. *)
Definition read_known_slots_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    unit_refines imports e (read_known_slots e).

(* [read_slots_refines_from_statement] with the unit followed by an
   observer ([observers]), which is not rewritten. It may project a slot
   from a closure that the unit gave it, but makes no closure, as it names
   no code id. *)
Definition read_slots_refines_observed_statement : Prop :=
  ∀ (known : known_slots) (syms : list symbol) (e : expr) (conts : cont_env)
    (statics : static_env),
    closed_slots known = true ->
    slots_as known e = true ->
    Forall (fun binding => code_slots_as known (snd binding) = true)
      (static_code statics) ->
    Forall
      (fun binding => allocated_slots_known known (snd binding) = true)
      (static_values statics) ->
    observers [] conts ->
    refines (State e [] conts statics empty_heap no_reads)
      (State (read_slots known syms e) [] conts statics empty_heap no_reads).

(* So [read_known_slots] refines the unit, the two followed by the same
   observer and run from the same imports. *)
Definition read_known_slots_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (conts : cont_env) (e : expr),
    observers [] conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (read_known_slots e) [] conts (imports_statics imports)
         empty_heap no_reads).

(* The same three statements of [read_known_slots_anywhere]: the
   refinement does not depend on the symbols taken to be in scope. *)
Definition read_known_slots_anywhere_program_refines_statement : Prop :=
  ∀ e : expr, program_refines e (read_known_slots_anywhere e).

Definition read_known_slots_anywhere_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    unit_refines imports e (read_known_slots_anywhere e).

Definition read_known_slots_anywhere_refines_observed_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (conts : cont_env) (e : expr),
    observers [] conts ->
    refines (State e [] conts (imports_statics imports) empty_heap no_reads)
      (State (read_known_slots_anywhere e) [] conts
         (imports_statics imports) empty_heap no_reads).

(* The rewrite keeps the check of scope: if a term passes
   [expr_statics_in_scope] with symbols [syms'] and code ids [ids] in
   scope, so does its rewrite with [syms], some of [syms'], in scope. *)
Definition read_slots_in_scope_statement : Prop :=
  ∀ (known : known_slots) (syms syms' : list symbol) (ids : list code_id)
    (e : expr),
    incl syms syms' ->
    expr_statics_in_scope syms' ids e = true ->
    expr_statics_in_scope syms' ids (read_slots known syms e) = true.

Definition read_known_slots_in_scope_statement : Prop :=
  ∀ (imports : list symbol) (e : expr),
    statics_in_scope imports e = true ->
    statics_in_scope imports (read_known_slots e) = true.

(* The rewrite commutes with renaming, which renames no symbol, no
   constant and no value slot: the slots known are the same, and what
   is put in place of a projection has no variable in it. *)
Definition read_known_slots_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    read_known_slots (rename_expr r e) = rename_expr r (read_known_slots e).

(* So does [read_known_slots_anywhere]: a renaming renames no symbol,
   so the symbols that the unit binds are the same. *)
Definition read_known_slots_anywhere_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    read_known_slots_anywhere (rename_expr r e)
    = rename_expr r (read_known_slots_anywhere e).

(* ======================================================================== *)
(* Six units                                                                *)
(* ======================================================================== *)

(* The rewrites computed on six small units. In each, the code [reader]
   is that of a closure with two value slots, which it projects from
   [my_closure], and the code [maker] makes that closure, with [in_first]
   in the first slot and its parameter in the second. *)
Section Examples.

Let x : variable := 1%positive.
Let my_closure : variable := 2%positive.
Let first : variable := 3%positive.
Let second : variable := 4%positive.
Let made : variable := 5%positive.
Let ret : continuation := 1%positive.
Let exn : continuation := 2%positive.
Let done : continuation := 3%positive.
Let reader : code_id := 1%positive.
Let maker : code_id := 2%positive.
Let other_maker : code_id := 3%positive.
Let held : symbol := 1%positive.
Let first_slot : value_slot := 1%positive.
Let second_slot : value_slot := 2%positive.

Definition example_arity : arity := [Singleton Value].

(* The code of the closure, with [first_read] as the defining expression
   of its first [Let]. *)
Definition example_reader (first_read : named) : code :=
  Code [x] my_closure ret exn
    (make_code_metadata example_arity example_arity)
    (Let first Value first_read
       (Let second Value (Project_value_slot second_slot (Var my_closure))
          (Apply_cont (Apply_cont_expr ret [Var first] None)))).

(* The code that makes the closure, with [in_first] in its first
   slot. *)
Definition example_maker (in_first : simple) : code :=
  Code [x] my_closure ret exn
    (make_code_metadata example_arity example_arity)
    (Let made Value
       (Set_of_closures reader [(first_slot, in_first); (second_slot, Var x)])
       (Apply_cont (Apply_cont_expr ret [Var made] None))).

Definition example_block : static_const := Static_const_block 0 [].

(* One group binds the two pieces of code and the symbol [held], which
   the closure holds in its first slot. *)
Definition example_read (first_read : named) : expr :=
  Let_static
    [Bind_code reader (example_reader first_read);
     Bind_code maker (example_maker (Symbol held));
     Bind_symbol held example_block]
    (Apply_cont (Apply_cont_expr done [Symbol held] None)).

(* The same with another piece of code, [other_maker], that makes the
   closure with its parameter in the first slot. *)
Definition example_variable : expr :=
  Let_static
    [Bind_code reader
       (example_reader (Project_value_slot first_slot (Var my_closure)));
     Bind_code maker (example_maker (Symbol held));
     Bind_code other_maker (example_maker (Var x));
     Bind_symbol held example_block]
    (Apply_cont (Apply_cont_expr done [Symbol held] None)).

(* The code of the closure bound in a group of its own, before the
   group that binds the symbol and the code that makes the closure. *)
Definition example_out_of_scope : expr :=
  Let_static
    [Bind_code reader
       (example_reader (Project_value_slot first_slot (Var my_closure)))]
    (Let_static
       [Bind_symbol held example_block;
        Bind_code maker (example_maker (Symbol held))]
       (Apply_cont (Apply_cont_expr done [Symbol held] None))).

(* Where every set gives the first slot the symbol, and the symbol is in
   scope in the code, the projection of the first slot is replaced by the
   symbol. The second slot holds a variable: its projection stays. *)
Definition read_known_slots_reads_statement : Prop :=
  read_known_slots
    (example_read (Project_value_slot first_slot (Var my_closure)))
  = example_read (Simple (Symbol held)).

(* Where one set gives the first slot a variable, nothing is replaced. *)
Definition read_known_slots_variable_statement : Prop :=
  read_known_slots example_variable = example_variable.

(* Where the symbol is not in scope in the code that projects the slot,
   the projection stays. The unit passes [statics_in_scope]. *)
Definition read_known_slots_out_of_scope_statement : Prop :=
  statics_in_scope [] example_out_of_scope = true
  ∧ read_known_slots example_out_of_scope = example_out_of_scope.

(* The same unit with the projection of the first slot replaced. *)
Definition example_out_of_scope_read : expr :=
  Let_static [Bind_code reader (example_reader (Simple (Symbol held)))]
    (Let_static
       [Bind_symbol held example_block;
        Bind_code maker (example_maker (Symbol held))]
       (Apply_cont (Apply_cont_expr done [Symbol held] None))).

(* With every symbol that the unit binds taken to be in scope, the
   projection is replaced there too, and the result does not pass
   [statics_in_scope]. *)
Definition read_known_slots_anywhere_out_of_scope_statement : Prop :=
  read_known_slots_anywhere example_out_of_scope = example_out_of_scope_read
  ∧ statics_in_scope [] example_out_of_scope_read = false.

(* The same code, marked as a stub. *)
Definition example_stub (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata body =>
    Code params my_closure ret exn (stub_code_metadata metadata) body
  end.

(* The first unit, with the code of the closure a stub. *)
Definition example_stub_reads : expr :=
  Let_static
    [Bind_code reader
       (example_stub
          (example_reader (Project_value_slot first_slot (Var my_closure))));
     Bind_code maker (example_maker (Symbol held));
     Bind_symbol held example_block]
    (Apply_cont (Apply_cont_expr done [Symbol held] None)).

(* Where the code that projects the slot is a stub, the projection stays,
   though every set gives the slot the symbol and the symbol is in
   scope. *)
Definition read_known_slots_in_stub_statement : Prop :=
  read_known_slots example_stub_reads = example_stub_reads.

(* The second unit, where [other_maker], the code that gives the slot a
   variable, is a stub. *)
Definition example_stub_makes : expr :=
  Let_static
    [Bind_code reader
       (example_reader (Project_value_slot first_slot (Var my_closure)));
     Bind_code maker (example_maker (Symbol held));
     Bind_code other_maker (example_stub (example_maker (Var x)));
     Bind_symbol held example_block]
    (Apply_cont (Apply_cont_expr done [Symbol held] None)).

(* A set that the code of a stub makes counts as any other: where it gives
   the slot a variable, nothing is replaced, even in code that is not a
   stub. A closure that a stub makes may reach code that is not a stub. *)
Definition read_known_slots_stub_makes_statement : Prop :=
  read_known_slots example_stub_makes = example_stub_makes.

End Examples.
