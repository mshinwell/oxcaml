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

(* Lifting: making a [Let] of an allocated value a static binding.

   This file is to be reviewed: [lift_named] and [lift_expr], against
   what Simplify does (below); [exits_plain] and [exits_plain_knowing];
   [strip] and [exits_plain_fine], with the CR at the last;
   [lift_unit], which is extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; the relation [value_lifted];
   and the statements.

   What Simplify does. It may bind a symbol in place of the variable of
   a [Let] of a set of closures whose value slots are constants, symbols,
   or variables defined at toplevel or projected from a symbol
   (simplify/simplify_set_of_closures.ml, [can_lift] in
   [type_value_slots_and_make_lifting_decision_for_one_set], and
   [simplify_and_lift_set_of_closures]). Where the set may be local, a
   variable defined at toplevel that is not such a projection must be
   proved never to hold a local value
   ([T.never_holds_locally_allocated_values]). Simplify may also do so
   for a primitive that only allocates and asks for reification
   ([try_reify]), when the type of its result can be rebuilt as an
   immutable block of values, a boxed number or an immutable array
   (simplify/simplify_named.ml, [allow_lifting];
   simplify/lifting/reification.ml, [try_to_reify],
   [create_static_const] and [lift]; types/reify.ml, [reify]). There
   [lift] can reuse the symbol of an equal constant lifted already
   ([DA.find_shareable_constant]). The model has no name modes,
   coercions or local allocations, and [lift_named] makes none of these
   checks. Simplify also lifts a unique block, which the model makes by
   a primitive of the heap (FlambdaPrimitive.heap_primitive) and
   does not lift.

   [lift_expr] lifts each [Let] of the caller's guess ([lifting]) that
   it reaches and whose target [lift_named] accepts: it binds a symbol
   to the value in place, and binds the variable of the [Let] to the
   symbol. Lifting can change a value at the exit or in the heap at the
   exit; [lift_simulates_statement] relates the exits of the two terms,
   run on their own, up to [value_lifted]. [lift_unit] also asks
   [exits_plain_fine], so that the unit exits with symbols and constants
   only, and FlambdaHeapFreeSpec.free_of_heap_fine, so that its heap at
   the exit is empty; then what it gives refines the unit
   ([lift_unit_program_refines_statement], used by
   FlambdaValidateSpec.validate_unit).

   The README.md of middle_end/flambda2/rocq/ explains the terms run on
   its own, refines and well-formed unit. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaHeapSpec FlambdaSemanticsSpec
  FlambdaNominalSpec FlambdaWellFormedSpec FlambdaClosuresSpec
  FlambdaUnusedStaticsSpec FlambdaMyClosureSpec FlambdaImportsSpec
  FlambdaHeapFreeSpec.
From OxCamlFlambda2 Require Import FlambdaClosureTermsSpec FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is to be lifted                                                     *)
(* ======================================================================== *)

(* What a [Let] is bound to in place of what it makes: a symbol, or for
   a closure of a set, the symbols of all the closures of the set, by
   function slot. *)
Inductive lift_to : Type :=
  | Lift_to_symbol (s : symbol)
  | Lift_to_closure_symbols (closure_symbols : list (function_slot * symbol)).

(* Where a [Let] is in a term: [root] for the term itself, [p~0] for what
   follows the binding at [p], and [p~1] for the handler of the
   non-recursive continuation bound at [p]. The handlers of a recursive
   group bound at [p] are at [p~1~0], [p~1~1~0], [p~1~1~1~0] and so on,
   in their order ([rec_handlers_map]). A [Let] is named by its path, not
   by its variable, so that two [Let]s of one variable are told apart. *)
Definition path : Type := positive.

(* The path of the term itself. *)
Definition root : path := 1%positive.

(* Each handler of a recursive group rewritten by [f], which is given
   the path of the handler; [q] is [p~1] for the group bound at [p]. *)
Fixpoint rec_handlers_map
    (f : path -> continuation_handler -> continuation_handler) (q : path)
    (handlers : list (continuation * continuation_handler))
    : list (continuation * continuation_handler) :=
  match handlers with
  | [] => []
  | (k, h) :: rest => (k, f (xO q) h) :: rec_handlers_map f (xI q) rest
  end.

(* Whether [f] holds of each of the handlers. *)
Fixpoint rec_handlers_forall (f : path -> continuation_handler -> bool)
    (q : path) (handlers : list (continuation * continuation_handler))
    : bool :=
  match handlers with
  | [] => true
  | (_, h) :: rest => f (xO q) h && rec_handlers_forall f (xI q) rest
  end.

(* What [f] gives for each of the handlers, in their order. *)
Fixpoint rec_handlers_bindings
    (f : path -> continuation_handler -> list static_binding) (q : path)
    (handlers : list (continuation * continuation_handler))
    : list static_binding :=
  match handlers with
  | [] => []
  | (_, h) :: rest => f (xO q) h ++ rec_handlers_bindings f (xI q) rest
  end.

(* The caller's guess, read off the term after Simplify; nothing is
   assumed of it. This file uses three fields: [lifting_unit], the
   continuations that the unit returns and raises to, which the check
   of well-formedness takes; [lifted_lets], the [Let]s to lift, by path;
   and [lifted_my_closures], the code ids whose only closure, once those
   [Let]s are lifted, is a symbol, with that symbol. The other fields
   are for the steps that the validation applies around [lift_unit]:
   [lifted_out_of_code] for FlambdaLiftFromCodeSpec.lift_from_code_unit
   and [lifted_to_head] for FlambdaLiftFromArmsSpec.lift_to_head_unit,
   both before it; [lifted_around] and [groups_put] for
   FlambdaLiftAroundSpec.lift_around_unit, after it; [tables_put] for
   FlambdaUnusedHeadStaticsSpec.add_head_tables; [code_copied] for
   FlambdaCopyCodeSpec.with_copies; and [made_closures_called] and
   [own_closures_known] for the rounds that follow the lifting
   (FlambdaValidateSpec.normalise_lifted_own). *)
Record lifting : Type := Lifting {
  lifting_unit : unit_interface;
  lifted_lets : list (path * lift_to);
  lifted_my_closures : list (code_id * symbol);
  lifted_out_of_code : list (code_id * list (path * lift_to));
  lifted_to_head : list (path * lift_to);
  lifted_around : list (path * lift_to);
  groups_put : list (path * list path);
  tables_put : list (symbol * list simple);
  code_copied : list (list (code_id * code_id) * list symbol);
  made_closures_called : bool;
  own_closures_known : bool
}.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* The static bindings that stand for a defining expression, and the
   symbol that stands for its value; [None] if [target] does not fit the
   expression. For a closure of a set, [target] must give a symbol to
   each function slot of the set, in order. The kind of an array is
   dropped: the static constant has none, and every array kind of the
   model is one of values (FlambdaPrimitive.array_kind). The static
   array needs only the values of its elements; the primitive also checks
   their kind (FlambdaPrimitiveSpec.array_made). Physical equality of two
   immutable array values has no value (FlambdaPrimitiveSpec.eval_phys_equal,
   decision D19). *)
Definition lift_named (target : lift_to) (d : named)
    : option (list static_binding * symbol) :=
  match target, d with
  | Lift_to_symbol s,
    Prim (Variadic (Make_block (Block_kind_values tag))) fields =>
    Some ([Bind_symbol s (Static_const_block tag fields)], s)
  | Lift_to_symbol s, Prim (Variadic (Make_immutable_array _)) elements =>
    Some ([Bind_symbol s (Static_const_immutable_value_array elements)], s)
  | Lift_to_symbol s, Prim (Unary (Box_number _)) [contents] =>
    Some ([Bind_symbol s (Static_const_boxed_number contents)], s)
  | Lift_to_symbol s, Set_of_closures code value_slots =>
    Some ([Bind_symbol s (Static_const_set_of_closures code value_slots)], s)
  | Lift_to_closure_symbols closure_symbols,
    Closure_of_set slot function_decls value_slots =>
    match lookup slot closure_symbols with
    | Some s =>
      if
        list_eq_dec Pos.eq_dec (map fst closure_symbols)
          (map fst function_decls)
      then
        Some (bind_closures closure_symbols function_decls value_slots, s)
      else None
    | None => None
    end
  | _, _ => None
  end.

(* The term with the matching [Let]s at the paths of [lets] lifted, each
   where it stands: those whose target [lift_named] accepts, outside the
   bodies of code and the handlers of recursive continuations. [at_path]
   is the path of the term. The variable stays, bound to the symbol. *)
Fixpoint lift_expr (lets : list (path * lift_to)) (at_path : path) (e : expr)
    : expr :=
  match e with
  | Let x kind d body =>
    let body := lift_expr lets (xO at_path) body in
    match lookup at_path lets with
    | Some target =>
      match lift_named target d with
      | Some (bindings, s) =>
        Let_static bindings (Let x kind (Simple (Symbol s)) body)
      | None => Let x kind d body
      end
    | None => Let x kind d body
    end
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (lift_expr lets (xO at_path) body)
  | Let_static bindings body =>
    Let_static bindings (lift_expr lets (xO at_path) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (lift_handler lets (xI at_path) h)
      (lift_expr lets (xO at_path) body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (lift_expr lets (xO at_path) body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with lift_handler (lets : list (path * lift_to)) (at_path : path)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (lift_expr lets at_path handler)
  end.

(* ======================================================================== *)
(* What a unit may exit with                                                *)
(* ======================================================================== *)

(* A symbol or a constant: what has the same value in every environment. *)
Definition plain_simple (s : simple) : bool :=
  match s with
  | Symbol _ | Const _ => true
  | Var _ => false
  end.

(* An application of a continuation that is in scope, or of symbols and
   constants only. *)
Definition apply_cont_exits_plain (scope : list continuation)
    (ac : apply_cont) : bool :=
  among (ac_continuation ac) scope || forallb plain_simple (ac_args ac).

(* CR mshinwell: [exits_plain] refuses a unit that gives a variable to a
   continuation it may leave through: one that returns a variable, one
   in which code applies its exception continuation to a variable (a
   raise of an exception that is not a constant), and one in which a
   call gives a variable as an extra argument to an exception
   continuation that is not bound around the call. A lifted value
   would not always reach the exit in such a unit, so this is a choice,
   made so that what is compared at the exit can stay equality. If an
   exit compared values through symbols (decisions D1 and D6, with the
   design of the heap), the check would go and
   [lift_simulates_statement] would be the whole statement.
   [exits_plain_knowing] below refuses fewer: it accepts such a variable
   where it is known to hold a symbol or a constant. [exits_plain_fine],
   which is what [lift_unit] asks, refuses fewer still: it does not
   look into the code of a unit that calls nothing outside the bodies
   of its code (the CR there). *)

(* The expression gives a variable only to continuations of [scope], and
   every call in it returns to one of them. The exception continuation
   of a call is in [scope], or the extra arguments that the call passes
   to it are symbols and constants. [scope] holds the continuations that
   do not stand for a way out of the unit: those bound by a [Let_cont]
   around the expression and, in code, the return continuation. *)
Fixpoint exits_plain (scope : list continuation) (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => exits_plain scope body
  | Let_static bindings body =>
    forallb binding_exits_plain bindings && exits_plain scope body
  | Let_cont_non_recursive k h body =>
    handler_exits_plain scope h && exits_plain (k :: scope) body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(_, h) => handler_exits_plain (map fst handlers ++ scope) h)
      handlers
    && exits_plain (map fst handlers ++ scope) body
  | Apply ap =>
    among (ap_continuation ap) scope
    && (among (ap_exn_continuation ap) scope
        || forallb plain_simple (exn_extra_simples ap))
  | Apply_cont ac => apply_cont_exits_plain scope ac
  | Switch _ arms =>
    forallb (fun arm => apply_cont_exits_plain scope (snd arm)) arms
  | Invalid => true
  end
with handler_exits_plain (scope : list continuation)
    (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => exits_plain scope handler
  end
with binding_exits_plain (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_exits_plain c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_exits_plain (c : code) : bool :=
  match c with
  | Code _ _ ret _ _ body => exits_plain [ret] body
  end.

(* A value that is a constant or a symbol. *)
Definition plain_value (v : value) : Prop :=
  match v with
  | Value_const _ | Value_symbol _ => True
  | _ => False
  end.

(* A unit that passes the check, run on its own, exits with constants and
   symbols only. *)
Definition exits_plain_sound_statement : Prop :=
  ∀ (e : expr) (n : nat) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    exits_plain [] e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* ======================================================================== *)
(* What a unit may exit with, where some variables are known                *)
(* ======================================================================== *)

(* [exits_plain_knowing] is [exits_plain] with one more thing counted as
   a symbol or a constant: a variable known to hold one. Such a variable
   is a parameter of a non-recursive handler that every way of reaching
   the handler gives a symbol, a constant or such a variable
   ([params_known]). Which parameters of the continuations that a body
   does not bind may be given anything else is computed in one pass
   ([spoils]).

   A handler [k] bound by a [Let_cont] is reached in three ways: by an
   [Apply_cont] of [k], or a [Switch] arm that applies [k], with the
   arguments written; by a call that returns to [k], whose result is not
   known; and by a call whose exception continuation is [k], with what
   the code called gives that continuation followed by the extra
   arguments of each call on the way
   (FlambdaSemanticsApplySpec.with_extra_args).
   What code gives its exception continuation is checked where the code
   is bound ([code_exits_plain_knowing]). Where code has one name for
   its return and exception continuations, that name is in scope in its
   body and stands for the return continuation
   (FlambdaSemanticsCallSpec.call_code). A continuation is not a value, a trap
   action applies nothing, and a partial application goes to the return
   continuation of its call, so there is no other way. *)

(* A symbol, a constant, or a variable known to hold one. *)
Definition plain_or (plain : list variable) (s : simple) : bool :=
  match s with
  | Symbol _ | Const _ => true
  | Var x => among x plain
  end.

(* What an expression may give the parameters of the continuations that
   it does not bind. [(k, Some i)] says that the parameter of [k] at
   position [i] may be given something that is not a symbol, a constant
   or a variable known to hold one: the expression spoils it. [(k, None)]
   says so of every parameter of [k]. *)
Definition spoilt : Type := list (continuation * option nat).

Definition spoils_at (k : continuation) (i : nat) (sp : spoilt) : bool :=
  existsb
    (fun '(k', at_) =>
       Pos.eqb k k'
       && match at_ with
          | None => true
          | Some j => Nat.eqb i j
          end)
    sp.

(* The continuations [ks] are bound here: what is said of them does not
   apply to the continuations of those names outside. *)
Definition forget_conts (ks : list continuation) (sp : spoilt) : spoilt :=
  filter (fun '(k, _) => negb (among k ks)) sp.

(* The positions, from [i] on, whose argument is not known to be a symbol
   or a constant. An application with fewer or more arguments than the
   handler has parameters has no step
   (FlambdaSemanticsApplyContSpec.apply_cont_value), so a position without an
   argument needs no entry. *)
Fixpoint args_spoil (k : continuation) (plain : list variable) (i : nat)
    (args : list simple) : spoilt :=
  match args with
  | [] => []
  | s :: args =>
    (if plain_or plain s then [] else [(k, Some i)])
    ++ args_spoil k plain (S i) args
  end.

Definition apply_cont_spoils (plain : list variable) (ac : apply_cont)
    : spoilt :=
  args_spoil (ac_continuation ac) plain 0 (ac_args ac).

(* What is known in the handler of [k], given what its scope does to its
   parameters ([sp]): [known], what is known where the [Let_cont] stands,
   with each parameter from position [i] on added if the scope gives it
   only symbols, constants and variables known to hold one, and removed
   if not. The order is that of FlambdaSemanticsStateSpec.bind_params, so of two
   parameters of one name the later decides. *)
Fixpoint params_known (k : continuation) (sp : spoilt) (i : nat)
    (params known : list variable) : list variable :=
  match params with
  | [] => known
  | x :: params =>
    params_known k sp (S i) params
      (if spoils_at k i sp then without [x] known else x :: known)
  end.

(* What [e] may give the parameters of the continuations that it does
   not bind, where [plain] holds the variables known to hold a symbol or
   a constant. An application of [k], or a [Switch] arm that applies it,
   spoils the positions whose argument is not known. A call spoils every
   parameter of its return continuation and, if one of its extra
   arguments is not known, every parameter of its exception
   continuation: what the code called gives that continuation comes
   first and may be of any length. Under a non-recursive [Let_cont] of
   [k], the handler is examined with what its scope leaves known, and
   what the scope says of [k] is dropped; the handler is not in the scope
   of [k], so what it says of a continuation of that name is kept. Under
   a recursive group, what its handlers and its body say of its
   continuations is dropped, and the parameters of its handlers are
   never known. Static bindings are not entered: code does not see the
   continuations of the term around it. *)
Fixpoint spoils (plain : list variable) (e : expr) {struct e} : spoilt :=
  match e with
  | Let x _ _ body => spoils (without [x] plain) body
  | Let_set_of_closures xs _ _ body => spoils (without xs plain) body
  | Let_static _ body => spoils plain body
  | Let_cont_non_recursive k (Handler params _ handler) body =>
    let sp := spoils plain body in
    spoils (params_known k sp 0 params plain) handler ++ forget_conts [k] sp
  | Let_cont_recursive handlers body =>
    forget_conts (map fst handlers)
      (flat_map (fun '(_, h) => handler_spoils plain h) handlers
       ++ spoils plain body)
  | Apply ap =>
    (ap_continuation ap, None)
    :: (if forallb (plain_or plain) (exn_extra_simples ap)
        then []
        else [(ap_exn_continuation ap, None)])
  | Apply_cont ac => apply_cont_spoils plain ac
  | Switch _ arms =>
    flat_map (fun arm => apply_cont_spoils plain (snd arm)) arms
  | Invalid => []
  end
with handler_spoils (plain : list variable) (h : continuation_handler)
    {struct h} : spoilt :=
  match h with
  | Handler params _ handler => spoils (without params plain) handler
  end.

Definition apply_cont_exits_plain_knowing (scope : list continuation)
    (plain : list variable) (ac : apply_cont) : bool :=
  among (ac_continuation ac) scope || forallb (plain_or plain) (ac_args ac).

(* [exits_plain] with [plain], the variables known to hold a symbol or a
   constant: the expression gives other variables only to continuations
   of [scope], and every call in it returns to one of them. *)
(* CR-someday mshinwell: [exits_plain] and [exits_plain_knowing] check
   what code raises only in the code that the term binds. No statement
   here covers a run in which code that the model does not have raises a
   block. *)
Fixpoint exits_plain_knowing (scope : list continuation)
    (plain : list variable) (e : expr) {struct e} : bool :=
  match e with
  (* CR-someday mshinwell: [exits_plain_knowing] and [spoils] do not count
     as known a variable that a [Let] binds to a symbol or a constant,
     though counting it would be sound. *)
  | Let x _ _ body => exits_plain_knowing scope (without [x] plain) body
  | Let_set_of_closures xs _ _ body =>
    exits_plain_knowing scope (without xs plain) body
  | Let_static bindings body =>
    forallb binding_exits_plain_knowing bindings
    && exits_plain_knowing scope plain body
  | Let_cont_non_recursive k (Handler params _ handler) body =>
    exits_plain_knowing scope
      (params_known k (spoils plain body) 0 params plain) handler
    && exits_plain_knowing (k :: scope) plain body
  | Let_cont_recursive handlers body =>
    forallb
      (fun '(_, h) =>
         handler_exits_plain_knowing (map fst handlers ++ scope) plain h)
      handlers
    && exits_plain_knowing (map fst handlers ++ scope) plain body
  | Apply ap =>
    among (ap_continuation ap) scope
    && (among (ap_exn_continuation ap) scope
        || forallb (plain_or plain) (exn_extra_simples ap))
  | Apply_cont ac => apply_cont_exits_plain_knowing scope plain ac
  | Switch _ arms =>
    forallb
      (fun arm => apply_cont_exits_plain_knowing scope plain (snd arm))
      arms
  | Invalid => true
  end
with handler_exits_plain_knowing (scope : list continuation)
    (plain : list variable) (h : continuation_handler) {struct h} : bool :=
  match h with
  | Handler params _ handler =>
    exits_plain_knowing scope (without params plain) handler
  end
with binding_exits_plain_knowing (binding : static_binding) {struct binding}
    : bool :=
  match binding with
  | Bind_code _ c => code_exits_plain_knowing c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_exits_plain_knowing (c : code) {struct c} : bool :=
  match c with
  | Code _ _ ret _ _ body => exits_plain_knowing [ret] [] body
  end.

(* [exits_plain_sound_statement] for [exits_plain_knowing]: a unit that
   passes it, run on its own, exits with symbols and constants only. *)
Definition exits_plain_knowing_sound_statement : Prop :=
  ∀ (e : expr) (n : nat) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    exits_plain_knowing [] [] e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* The same, run from a static environment all of whose code passes
   [code_exits_plain_knowing], which the theorem assumes. The empty
   environment and that of the imports (FlambdaImportsSpec.imports_statics)
   bind no code, so the premise holds of them. *)
Definition exits_plain_knowing_sound_from_statement : Prop :=
  ∀ (statics : static_env) (e : expr) (n : nat) (k : continuation)
    (vs : list value) (hp : heap) (rd : read_record),
    (∀ (id : code_id) (c : code),
       lookup id (static_code statics) = Some c ->
       code_exits_plain_knowing c = true) ->
    exits_plain_knowing [] [] e = true ->
    run n (State e [] [] statics empty_heap no_reads) = Exit k vs hp rd ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* Nothing that [exits_plain] accepts is refused, whatever is known. *)
Definition exits_plain_knowing_accepts_statement : Prop :=
  ∀ (scope : list continuation) (plain : list variable) (e : expr),
    exits_plain scope e = true -> exits_plain_knowing scope plain e = true.

(* ======================================================================== *)
(* What a unit may exit with, where its own run enters no code              *)
(* ======================================================================== *)

(* The code with [Invalid] for its body; everything else is unchanged. *)
Definition strip_code (c : code) : code :=
  match c with
  | Code params my_closure ret exn metadata _ =>
    Code params my_closure ret exn metadata Invalid
  end.

Definition strip_binding (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id c => Bind_code id (strip_code c)
  | Bind_deleted_code id => Bind_deleted_code id
  | Bind_symbol s const => Bind_symbol s const
  end.

(* The expression with [Invalid] for the body of every piece of code that
   a [Let_static] in it binds, in handlers too; nothing else changes. It
   is for the check of the exits only: a lifting rewrites the unit, not
   the unit stripped. *)
Fixpoint strip (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (strip body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (strip body)
  | Let_static bindings body =>
    Let_static (map strip_binding bindings) (strip body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (strip_handler h) (strip body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive (map (fun '(k, h) => (k, strip_handler h)) handlers)
      (strip body)
  | Apply ap => Apply ap
  | Apply_cont ac => Apply_cont ac
  | Switch scrutinee arms => Switch scrutinee arms
  | Invalid => Invalid
  end
with strip_handler (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler => Handler params metadata (strip handler)
  end.

(* CR mshinwell: [exits_plain_fine] accepts a unit in which code gives
   its exception continuation a variable (a function that raises a
   block which it makes), where the unit has no [Apply] outside the
   bodies of its code. Its statement is true
   ([exits_plain_fine_sound_statement]): the run of such a unit enters
   no code, so no exit of code is an exit of that run. What is given
   away is not in the statement. The statements of the liftings are of
   the unit's own run, and for a unit whose run enters no code they
   say nothing of the bodies of its functions, with this test or with
   the one before it. [exits_plain_knowing] is of the text of all the
   code of the unit, entered or not: with it a lifting is made, and a
   verdict may rest on it, only in a unit whose code passes the test
   ([code_exits_plain_knowing]). The finer test asks that only of a
   unit that has an [Apply] outside the bodies of its code. So a
   module of a library that has none, and passes the test outside
   those bodies, passes it though its functions raise blocks that
   they make; where the other checks of a lifting pass it may be
   lifted, and a verdict may rest on that lifting, on a run that
   calls none of those functions. What the validation then has of
   the bodies of its functions is that the two terms, bodies
   included, are the same once its rewrites are made, each of which
   has its own statement; that is no theorem about a call of them.
   The other answers: to keep [exits_plain_knowing] as the test,
   when no such lifting is made and a pair that needs it stays not
   validated unless another comparison succeeds, with the second
   check of FlambdaValidateRelatedSpec.v for what it accepts
   (decision D43); or to compare the values of two exits up to the
   lifting, when the test goes altogether (the CR at [exits_plain]).
   Decision D65: yes, provisionally, by the human on 18 November
   2026; to be come back to. *)

(* The check of the exits that the liftings ask: [exits_plain_knowing],
   or, of a unit that has no [Apply] outside the bodies of its code
   ([calls_nothing]), [exits_plain_knowing] of the unit stripped. The run
   of such a unit on its own enters no code (decision D65). *)
Definition exits_plain_fine (e : expr) : bool :=
  exits_plain_knowing [] [] e
  || (calls_nothing e && exits_plain_knowing [] [] (strip e)).

(* A unit that calls nothing outside the bodies of its code and passes
   [exits_plain_knowing] once stripped, run from any static environment
   with no variable or continuation bound, the empty heap and no reads,
   exits with symbols and constants only. Nothing is asked
   of the code that the unit or the static environment binds. *)
Definition calls_nothing_exits_plain_statement : Prop :=
  ∀ (statics : static_env) (e : expr) (n : nat) (k : continuation)
    (vs : list value) (hp : heap) (rd : read_record),
    calls_nothing e = true ->
    exits_plain_knowing [] [] (strip e) = true ->
    run n (State e [] [] statics empty_heap no_reads) = Exit k vs hp rd ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* [exits_plain_sound_statement] for [exits_plain_fine]. *)
Definition exits_plain_fine_sound_statement : Prop :=
  ∀ (e : expr) (n : nat) (k : continuation) (vs : list value) (hp : heap)
    (rd : read_record),
    exits_plain_fine e = true ->
    run n (State e [] [] empty_static_env empty_heap no_reads) = Exit k vs hp rd
      ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* The same from a static environment. The theorem assumes that its code
   passes [code_exits_plain_knowing] only where the unit passes
   [exits_plain_knowing]; a unit that passes only by calling nothing
   needs nothing of it. *)
Definition exits_plain_fine_sound_from_statement : Prop :=
  ∀ (statics : static_env) (e : expr) (n : nat) (k : continuation)
    (vs : list value) (hp : heap) (rd : read_record),
    (exits_plain_knowing [] [] e = true ->
     ∀ (id : code_id) (c : code),
       lookup id (static_code statics) = Some c ->
       code_exits_plain_knowing c = true) ->
    exits_plain_fine e = true ->
    run n (State e [] [] statics empty_heap no_reads) = Exit k vs hp rd ->
    ∀ v : value, v ∈ vs -> plain_value v.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* CR mshinwell: [expr_free_of_heap] below is a limit, and not a
   condition of the lifting. A unit that stores in a cell what is
   lifted exits with a heap that is alike to that of the unit lifted
   up to [value_lifted] ([lift_simulates_statement]) and is not equal
   to it, and FlambdaSemanticsSpec.refines compares the heaps of two
   exits by equality. Decision D40 is taken (27 November 2026): a
   refinement observes neither unreachable garbage nor which location
   a cell is at (FlambdaUpToLocationsSpec.refines_up_to_locations,
   beside [refines]). That relation follows no symbol, is not for a
   whole unit run on its own, and no statement of a whole unit
   concludes it. What a verdict is to mean of a unit whose exits a
   lifting changes is decision D43, which is open. For now, nothing
   is lifted in a unit given
   to [lift_unit] that does not pass
   FlambdaHeapFreeSpec.free_of_heap_fine: one that has a primitive of
   the heap anywhere, unless it has none outside the bodies of its
   code and calls nothing outside them, when its run enters no code
   (decision D65, with the CR at that guard). The three other liftings
   have the same guard (FlambdaLiftFromArmsSpec.lift_to_head_unit,
   FlambdaLiftFromCodeSpec.lift_from_code_unit,
   FlambdaLiftAroundSpec.lift_around_unit). Nothing here justifies
   removing the guard while the heaps of two exits are compared by
   equality; the finer guard has a proof of its own
   (FlambdaHeapFreeSpec.calls_nothing_exits_empty_statement), and the
   measure of the units that it turns is in
   requests/C3-finer-guards.md. With two exits compared up to a
   relation of their heaps that holds of a unit and the unit lifted
   the guard would go, as [exits_plain_knowing] would with their
   values so compared (the CR at [exits_plain]); that is one way for
   it to go, and is not said to be the only one.

   What the guard costs, as another stream measured it on the branch
   that puts the ports of the exchange together, with a tool whose
   conversion made the primitives of the heap before that of this
   tree did (the figures are of that tool, and not of the tool of
   this tree) and which compares the two exits after each verdict:
   10,408 outputs, an output being a unit at one setting. Of 1,226
   outputs that have a primitive of the heap in the term before and
   are accepted at a verdict that rests on a lifting without the
   guard, 1,101 are not accepted with it. Without the guard the two
   exits differ in 536 of those 1,101 and are the same in 516, and
   the run before is undefined in 49. With the guard no accepted
   output has two exits that differ, and no output without a
   primitive of the heap loses its verdict or changes its line. None
   of the 1,101 is accepted by the tool of the tree before the
   exchange, which stops at a primitive of the heap. The sets, and
   the figures set by set, are in status/V3.md. *)

(* The unit with the matching [Let]s of the guess lifted and, in the
   code that the guess names, [my_closure] bound to the symbol given
   (FlambdaMyClosureSpec.bind_my_closures). Where Simplify lifts a set,
   the type of [my_closure] in its code is an alias of the symbol, so a
   recursive function calls itself through its symbol. The function
   answers only if the unit passes [exits_plain_fine] and
   FlambdaHeapFreeSpec.free_of_heap_fine, and the result is a well-formed
   unit that makes no closure of that code but the symbol
   (FlambdaMyClosureSpec.only_closures_of). *)
Definition lift_unit (L : lifting) (e : expr) : option expr :=
  let lifted :=
    bind_my_closures (lifted_my_closures L)
      (lift_expr (lifted_lets L) root e)
  in
  if
    exits_plain_fine e
    && free_of_heap_fine e
    && well_formed_unit (lifting_unit L) lifted
    && only_closures_of (lifted_my_closures L) lifted
  then Some lifted
  else None.

(* ======================================================================== *)
(* A value, and the same value with symbols for some of its parts           *)
(* ======================================================================== *)

(* [value_lifted statics' v v']: [v'] is [v], except that where [v] has a
   closure, a block, a boxed number or an immutable array, at the top
   level or inside a block, an array, a closure or a partial application,
   [v'] may have a symbol that [statics'] binds to the same value with
   its parts lifted. When such a symbol stands for a closure of a set
   with named function slots, [statics'] binds the symbols of the whole
   set, each to the closure at its slot ([static_set_bound]). Constants,
   symbols and locations are related to themselves only, and a partial
   application only to a partial application.

   A location is related to itself whatever the heaps hold there. Under
   the premises of [lift_simulates_statement] the heaps of the two exits
   bind the same locations, entry for entry, so at those exits a
   location names cells that are alike in the two heaps (decision D40).
   The relation looks only at the second static environment: a symbol
   is related to itself whatever either run binds it to
   ([Lifted_symbol]). A symbol that only the second run binds may appear
   in the first term, but a primitive that [eval_prim] evaluates has no
   unbound symbol among its arguments
   (FlambdaPrimitiveLawsSpec.eval_prim_symbols_bound_statement, decision
   D8). *)
Definition slot_lifted (R : value -> value -> Prop)
    (slot slot' : value_slot * value) : Prop :=
  fst slot = fst slot' ∧ R (snd slot) (snd slot').

(* The warning silenced is about induction schemes through lists. *)
#[local] Set Warnings "-register-all".
Inductive value_lifted (statics' : static_env) : value -> value -> Prop :=
  | Lifted_const (c : const) :
    value_lifted statics' (Value_const c) (Value_const c)
  | Lifted_symbol (s : symbol) :
    value_lifted statics' (Value_symbol s) (Value_symbol s)
  | Lifted_boxed_number (c : const) :
    value_lifted statics' (Value_boxed_number c) (Value_boxed_number c)
  | Lifted_block (tag : Z) (fields fields' : list value) :
    Forall2 (value_lifted statics') fields fields' ->
    value_lifted statics' (Value_block tag fields) (Value_block tag fields')
  | Lifted_array (elements elements' : list value) :
    Forall2 (value_lifted statics') elements elements' ->
    value_lifted statics' (Value_immutable_array elements)
      (Value_immutable_array elements')
  | Lifted_closure (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_lifted (value_lifted statics')) value_slots value_slots' ->
    value_lifted statics' (Value_closure code value_slots)
      (Value_closure code value_slots')
  | Lifted_closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) :
    Forall2 (slot_lifted (value_lifted statics')) value_slots value_slots' ->
    value_lifted statics'
      (Value_closure_of_set slot function_decls value_slots)
      (Value_closure_of_set slot function_decls value_slots')
  | Lifted_partial_application (callee callee' : value)
      (args args' : list value) (args_arity : arity) :
    value_lifted statics' callee callee' ->
    Forall2 (value_lifted statics') args args' ->
    value_lifted statics'
      (Value_partial_application callee args args_arity)
      (Value_partial_application callee' args' args_arity)
  | Lifted_to_boxed_number (c : const) (s : symbol) :
    lookup s (static_values statics')
    = Some (Static_boxed_number (Value_const c)) ->
    value_lifted statics' (Value_boxed_number c) (Value_symbol s)
  | Lifted_to_block (tag : Z) (fields fields' : list value) (s : symbol) :
    lookup s (static_values statics') = Some (Static_block tag fields') ->
    Forall2 (value_lifted statics') fields fields' ->
    value_lifted statics' (Value_block tag fields) (Value_symbol s)
  | Lifted_to_array (elements elements' : list value) (s : symbol) :
    lookup s (static_values statics')
    = Some (Static_immutable_array elements') ->
    Forall2 (value_lifted statics') elements elements' ->
    value_lifted statics' (Value_immutable_array elements) (Value_symbol s)
  | Lifted_to_closure (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots value_slots' : list (value_slot * value)) (s : symbol)
      (closure_symbols : list (function_slot * symbol)) :
    lookup slot closure_symbols = Some s ->
    map fst closure_symbols = map fst function_decls ->
    static_set_bound statics' closure_symbols function_decls value_slots' ->
    Forall2 (slot_lifted (value_lifted statics')) value_slots value_slots' ->
    value_lifted statics'
      (Value_closure_of_set slot function_decls value_slots)
      (Value_symbol s)
  | Lifted_to_unnamed_closure (code : code_id)
      (value_slots value_slots' : list (value_slot * value)) (s : symbol) :
    lookup s (static_values statics')
    = Some (Static_closure code value_slots') ->
    Forall2 (slot_lifted (value_lifted statics')) value_slots value_slots' ->
    value_lifted statics' (Value_closure code value_slots) (Value_symbol s)
  | Lifted_location (l : location) :
    value_lifted statics' (Value_location l) (Value_location l).

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Run on its own, the term lifted, with [my_closure] bound to its symbol
   in the code that [known] names, matches each exit of the term by an
   exit through the same continuation, with values related by
   [value_lifted] and heaps alike ([heap_alike]: the same locations,
   bound to cells whose values are related), at the static environment
   of its last state. If the term lifted exits or goes wrong, the term
   goes wrong or exits. The theorem assumes that the term lifted is a
   well-formed unit, which keeps a new binding from running twice or
   binding a symbol that is bound already, and that it makes no closure
   of the code that [known] names but its symbol. *)
Definition lift_simulates_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (known : list (code_id * symbol)) (e : expr),
    let lifted := bind_my_closures known (lift_expr lets root e) in
    well_formed_unit u lifted = true ->
    only_closures_of known lifted = true ->
    (∀ (k : continuation) (vs : list value) (hp : heap),
      behaves (State e [] [] empty_static_env empty_heap no_reads)
        (Exits k vs hp) ->
      ∃ (n : nat) (last : state) (vs' : list value) (hp' : heap)
        (rd : read_record),
        run n (State lifted [] [] empty_static_env empty_heap no_reads)
          = Step last
        ∧ step last = Exit k vs' hp' rd
        ∧ Forall2 (value_lifted (state_statics last)) vs vs'
        ∧ heap_alike (value_lifted (state_statics last)) hp hp')
    ∧ (∀ b : behaviour,
        b <> Diverges ->
        behaves (State lifted [] [] empty_static_env empty_heap no_reads) b ->
        behaves (State e [] [] empty_static_env empty_heap no_reads) Goes_wrong
        ∨ ∃ (k : continuation) (vs : list value) (hp : heap),
            behaves (State e [] [] empty_static_env empty_heap no_reads)
              (Exits k vs hp)).

(* What [lift_unit] gives refines the unit, run on its own. *)
Definition lift_unit_program_refines_statement : Prop :=
  ∀ (L : lifting) (e e' : expr),
    lift_unit L e = Some e' -> program_refines e e'.

(* The same for a unit run from its imports, assuming that the unit
   lifted binds no name that the imports bind
   (FlambdaImportsSpec.static_names_free_in). *)
Definition lift_unit_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (L : lifting) (e e' : expr),
    lift_unit L e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] here leaves out a unit
       whose lifted form binds a name that its imports bind, as when the
       guess gives a [Let] a symbol that is an import. *)
    static_names_free_in (imports_statics imports) e' = true ->
    unit_refines imports e e'.

(* Lifting commutes with renaming, as a [Let] is named by its path. The
   renaming goes into code, and does not rename symbols, code ids or
   slots. *)
Definition lift_expr_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to)) (at_path : path)
    (e : expr),
    rename_expr r (lift_expr lets at_path e)
    = lift_expr lets at_path (rename_expr r e).

(* So does [exits_plain], with the scope renamed with the term. *)
Definition exits_plain_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope : list continuation) (e : expr),
    exits_plain (map (rename_continuation r) scope) (rename_expr r e)
    = exits_plain scope e.

(* So does [exits_plain_knowing], with the known variables renamed too.
   The statement relies on a renaming being a permutation of each sort
   of name, so that no two variables become one. *)
Definition exits_plain_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (scope : list continuation) (plain : list variable)
    (e : expr),
    exits_plain_knowing (map (rename_continuation r) scope)
      (map (rename_variable r) plain) (rename_expr r e)
    = exits_plain_knowing scope plain e.

(* [strip] commutes with renaming, and [exits_plain_fine] gives the same
   answer after renaming. *)
Definition strip_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    strip (rename_expr r e) = rename_expr r (strip e).

Definition exits_plain_fine_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    exits_plain_fine (rename_expr r e) = exits_plain_fine e.
