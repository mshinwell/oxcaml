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

(* What each binder of the terms of FlambdaTermLanguage.v binds, and the
   functions on terms that are about names. In this order:
   - [free_variables_of_simple] to [free_variables_of_expr], and
     [free_continuations_of_expr]: the free variables and the free
     continuations of a term, those of its code included;
   - [names_among], [handler_names_among], [names_in_scope],
     [binders_distinct] and [code_closed]: the three conditions on
     binders that a well-formed unit meets, which FlambdaWellFormedSpec.v
     takes as conjuncts of [well_formed_unit];
   - the statements [closed_code_statement],
     [closed_code_free_names_statement] and [unit_free_names_statement];
   - [binding_binds], [binds_statics] and [handlers_bind_statics]:
     whether a term binds anything static;
   - [variables_in_simple] to [variables_of], [continuations_in_apply],
     [continuations_of] and [names_of]: every variable, every
     continuation and every name that occurs in a term, bound or not;
     and [binders], how many binders a term has.
   The names here are the variables and the continuations, the two sorts
   that a renaming renames. The comment above [free_variables_of_expr]
   lists what each binder binds and where. The proofs are in
   FlambdaBindersProofs.v. The README.md of middle_end/flambda2/rocq/
   explains the terms well-formed unit and renaming. *)

From Stdlib Require Import PArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec.
Import ListNotations.

(* ======================================================================== *)
(* Free variables                                                           *)
(* ======================================================================== *)

(* This file is to be reviewed: the scopes of the binders against the
   compiler's name abstractions; the free names of what has no binder
   against [Named.free_names], [Static_const_or_code.free_names] and
   [Static_const_group.free_names] (terms/flambda.ml) and
   [Code0.free_names] (terms/code0.ml); and the three checks against
   rows 3, 5 and 6 of the table of well-formedness, and against the
   part of its row 15 that is about names
   (requests/C0-well-formed.md). *)

(* The names here are the variables and the continuations: the two
   sorts that a renaming renames. Symbols, code ids, value slots and
   function slots occur in terms too, and the compiler's
   [Name_occurrences.t] records them; they are outside the functions
   here, which are the free names of a term projected on these two
   sorts. (That every symbol and code id mentioned is bound is row 4 of
   well-formedness, not this file's.) *)

(* The free names are lists, read as sets (FlambdaContainerTypesSpec.v): a name
   may
   be repeated, and only [among] is to be asked of them, with one
   exception: FlambdaParamOrderSpec.use_order reads the order in which
   [free_variables_of_expr] lists the free variables of a handler, to
   put the parameters of the handler in an order. A renaming changes
   that list name by name and keeps its order
   (FlambdaFiniteSupportExprSpec.free_variables_equivariant_statement). The
   compiler's
   [Name_occurrences.t] also counts occurrences and tells their modes;
   the model has neither. *)
Definition free_variables_of_simple (s : simple) : list variable :=
  match s with
  | Var x => [x]
  | Symbol _ | Const _ => []
  end.

Definition free_variables_of_simples (args : list simple) : list variable :=
  flat_map free_variables_of_simple args.

Definition free_variables_of_value_slots
    (value_slots : list (value_slot * simple)) : list variable :=
  flat_map (fun slot => free_variables_of_simple (snd slot)) value_slots.

Definition free_variables_of_named (defining_expr : named)
    : list variable :=
  match defining_expr with
  | Simple s => free_variables_of_simple s
  | Prim _ args => free_variables_of_simples args
  | Set_of_closures _ value_slots | Closure_of_set _ _ value_slots =>
    free_variables_of_value_slots value_slots
  | Project_value_slot _ closure | Project_value_slot_from _ _ closure
  | Project_function_slot _ _ closure =>
    free_variables_of_simple closure
  end.

Definition free_variables_of_static_const (const : static_const)
    : list variable :=
  match const with
  | Static_const_set_of_closures _ value_slots
  | Static_const_closure_of_set _ _ _ value_slots =>
    free_variables_of_value_slots value_slots
  | Static_const_block _ fields => free_variables_of_simples fields
  | Static_const_immutable_value_array elements =>
    free_variables_of_simples elements
  | Static_const_boxed_number contents => free_variables_of_simple contents
  | Static_const_immutable_string _ => []
  end.

Definition free_variables_of_apply_cont (ac : apply_cont) : list variable :=
  free_variables_of_simples (ac_args ac).

Definition free_variables_of_apply (ap : apply_expr) : list variable :=
  match ap_callee ap with
  | Some callee => free_variables_of_simple callee
  | None => []
  end
  ++ free_variables_of_simples (ap_args ap)
  ++ free_variables_of_simples (exn_extra_simples ap).

(* The compiler has no function that computes the free names of an
   expression: [Flambda.Expr], [Let_expr], [Let_cont_expr],
   [Continuation_handler] and [Function_params_and_body] have no
   [free_names]. A binder there is a name abstraction
   (nominal/name_abstraction.ml) of the names bound and a body, read by
   [pattern_match], and the free names of an abstraction are those of
   its body less the names bound ([Name_abstraction.free_names]).
   Whoever builds a term supplies the free names of its body
   ([free_names_of_body] of [Let_expr.create] and of
   [Function_params_and_body.create], [free_names_of_handler] of
   [Continuation_handler.create]); Simplify accumulates them as it
   rebuilds a term, and code keeps the summary it was created with
   ([Code0.free_names]). The functions here compute what such a summary
   is to be, for the fragment of the terms that the model has. *)

(* The binders of the fragment, and where what they bind is in scope:
   - [Let x d body]: [x], in [body]; not in [d];
   - [Let_set_of_closures bound_vars function_decls value_slots body]:
     [bound_vars], in [body]; not in [value_slots];
   - [Handler params handler]: [params], in [handler];
   - [Let_cont_non_recursive k h body]: [k], in [body]; not in [h];
   - [Let_cont_recursive handlers body]: the continuations of
     [handlers], in [body] and in every handler of [handlers];
   - [Code params my_closure return_continuation exn_continuation
     body]: [params] and [my_closure], and the two continuations, in
     [body];
   - [Let_static bindings body]: no variable and no continuation.
   Nothing else in the fragment binds one. In particular [let_closures]
   binds each of its variables by a [Let] of its own. (The compiler's
   code also binds [my_depth] and its regions, and a recursive
   [Let_cont] has parameters that its handlers share; the model has
   neither.) *)

(* There is one function for each sort of name and each sort of term,
   and nothing else in the model is to compute free names or scope. The
   statements that a bound name may be renamed
   (FlambdaCanonicalFreeNamesSpec.v) and the rules of alpha-equivalence
   (FlambdaAlphaSpec.v) are written with these. The older accounts that
   are still there, to be restated by these and then removed:
   FlambdaWellFormedSpec.free_continuations and
   [handler_free_continuations], and
   FlambdaNormaliseSpec.expr_in_scope, which are checks that run; and
   the relations [var_free_in_expr], [cont_free_in_expr] and those
   beside them in FlambdaNominalSpec.v, which
   FlambdaInlineSpec.inlinable and the proofs are written with, and the
   three statements about a binding that is not used, which keep them.
   None of those looks into code. On a term whose code is closed they
   say the same as the functions here (FlambdaFreeNamesSpec.v). *)
(* A [Let] binds its variable in its body, a [Let_set_of_closures] its
   variables in its body, a handler its parameters, and code its
   parameters and [my_closure]. *)
Fixpoint free_variables_of_expr (e : expr) : list variable :=
  match e with
  | Let x _ defining_expr body =>
    free_variables_of_named defining_expr
    ++ without [x] (free_variables_of_expr body)
  | Let_set_of_closures bound_vars _ value_slots body =>
    free_variables_of_value_slots value_slots
    ++ without bound_vars (free_variables_of_expr body)
  | Let_static bindings body =>
    flat_map free_variables_of_binding bindings
    ++ free_variables_of_expr body
  | Let_cont_non_recursive _ h body =>
    free_variables_of_handler h ++ free_variables_of_expr body
  | Let_cont_recursive handlers body =>
    flat_map (fun '(_, h) => free_variables_of_handler h) handlers
    ++ free_variables_of_expr body
  | Apply ap => free_variables_of_apply ap
  | Apply_cont ac => free_variables_of_apply_cont ac
  | Switch scrutinee arms =>
    free_variables_of_simple scrutinee
    ++ flat_map (fun arm => free_variables_of_apply_cont (snd arm)) arms
  | Invalid => []
  end
with free_variables_of_handler (h : continuation_handler) : list variable :=
  match h with
  | Handler params _ handler => without params (free_variables_of_expr handler)
  end
with free_variables_of_binding (binding : static_binding) : list variable :=
  match binding with
  | Bind_code _ c => free_variables_of_code c
  | Bind_deleted_code _ => []
  | Bind_symbol _ const => free_variables_of_static_const const
  end
with free_variables_of_code (c : code) : list variable :=
  match c with
  | Code params my_closure _ _ _ body =>
    without (my_closure :: params) (free_variables_of_expr body)
  end.

(* ======================================================================== *)
(* Free continuations                                                       *)
(* ======================================================================== *)

(* A non-recursive [Let_cont] binds its continuation in its body; a
   recursive one binds its continuations in its body and in its handlers;
   code binds its return and exception continuations. *)
Fixpoint free_continuations_of_expr (e : expr) : list continuation :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body =>
    free_continuations_of_expr body
  | Let_static bindings body =>
    flat_map free_continuations_of_binding bindings
    ++ free_continuations_of_expr body
  | Let_cont_non_recursive k h body =>
    free_continuations_of_handler h
    ++ without [k] (free_continuations_of_expr body)
  | Let_cont_recursive handlers body =>
    without (map fst handlers)
      (flat_map (fun '(_, h) => free_continuations_of_handler h) handlers
       ++ free_continuations_of_expr body)
  | Apply ap => [ap_continuation ap; ap_exn_continuation ap]
  | Apply_cont ac => apply_cont_continuations ac
  | Switch _ arms =>
    flat_map (fun arm => apply_cont_continuations (snd arm)) arms
  | Invalid => []
  end
with free_continuations_of_handler (h : continuation_handler)
    : list continuation :=
  match h with
  | Handler _ _ handler => free_continuations_of_expr handler
  end
with free_continuations_of_binding (binding : static_binding)
    : list continuation :=
  match binding with
  | Bind_code _ c => free_continuations_of_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end
with free_continuations_of_code (c : code) : list continuation :=
  match c with
  | Code _ _ return_continuation exn_continuation _ body =>
    without [return_continuation; exn_continuation]
      (free_continuations_of_expr body)
  end.

(* ======================================================================== *)
(* Scope                                                                    *)
(* ======================================================================== *)

(* The three checks are conditions of FlambdaWellFormedSpec.v, which
   takes them as conjuncts of [well_formed_unit]. They are here, and
   not there, because the invariant of a state that goes with them
   (FlambdaScopeSpec.v) is defined from them and is below that file. *)

(* Two of them ask more than the compiler checks: see the comments at
   [binders_distinct] and [code_closed]. *)
(* Every free variable of the expression is one of [vs], and every free
   continuation one of [ks]. *)
Definition names_among (vs : list variable) (ks : list continuation)
    (e : expr) : bool :=
  all_among (free_variables_of_expr e) vs
  && all_among (free_continuations_of_expr e) ks.

Definition handler_names_among (vs : list variable)
    (ks : list continuation) (h : continuation_handler) : bool :=
  all_among (free_variables_of_handler h) vs
  && all_among (free_continuations_of_handler h) ks.

(* Row 3 of well-formedness: the unit has no free variable, and no free
   continuation but its return and exception continuations. *)
Definition names_in_scope (unit_return unit_exn : continuation) (e : expr)
    : bool :=
  names_among [] [unit_return; unit_exn] e.

(* ======================================================================== *)
(* The names of one binder are distinct                                     *)
(* ======================================================================== *)

(* Here the model is stricter than the compiler (decision D32).
   - The continuations of a recursive [Let_cont] are distinct, and there
     is at least one. The compiler always checks both
     ([Bound_continuations.create]).
   - The parameters of a handler are distinct, and so are those of code
     together with [my_closure]. The compiler checks this only when its
     invariant checks are on ([Bound_parameters.create] and
     [check_no_duplicates], [Bound_for_function.create]), and then
     compares whole parameters, so two parameters with one variable and
     different kinds pass. Discrepancies N1-3 and R2-16.
   - The return and exception continuations of code differ. Nothing in
     the compiler checks this. Discrepancy N1-3.
   - The variables of a [Let_set_of_closures] are distinct. No check of
     this is known in the compiler: where it builds the pattern
     ([Bound_pattern.set_of_closures]), it checks that there is a
     variable and that the variables have one name mode. Decision D82.
   The compiler expects these conditions to hold of the terms it builds.
   The machine can run terms with repeated names: a later
   parameter, or a later variable of a [Let_set_of_closures], shadows an
   earlier one, and of two handlers of one continuation the first counts.
   The comparison of FlambdaCompareSpec.v then accepts terms that no
   renaming relates. *)

(* Row 5 of well-formedness, and the part of row 15 that is about names:
   at every binder of the expression, those of handlers and code
   included, the names bound are distinct; and a recursive [Let_cont] has
   a handler. *)
Fixpoint binders_distinct (e : expr) : bool :=
  match e with
  | Let _ _ _ body => binders_distinct body
  | Let_set_of_closures bound_vars _ _ body =>
    distinct bound_vars && binders_distinct body
  | Let_static bindings body =>
    forallb binding_binders_distinct bindings && binders_distinct body
  | Let_cont_non_recursive _ h body =>
    handler_binders_distinct h && binders_distinct body
  | Let_cont_recursive handlers body =>
    negb (Keyed.is_empty handlers)
    && distinct (map fst handlers)
    && forallb (fun '(_, h) => handler_binders_distinct h) handlers
    && binders_distinct body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_binders_distinct (h : continuation_handler) : bool :=
  match h with
  | Handler params _ handler => distinct params && binders_distinct handler
  end
with binding_binders_distinct (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_binders_distinct c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_binders_distinct (c : code) : bool :=
  match c with
  | Code params my_closure return_continuation exn_continuation _ body =>
    distinct (my_closure :: params)
    && negb (Pos.eqb return_continuation exn_continuation)
    && binders_distinct body
  end.

(* ======================================================================== *)
(* Code is closed                                                           *)
(* ======================================================================== *)

(* The free names of a term include those of the code bound in it: the
   free names of code are those of its body less what the code binds.
   This is the compiler's account of code too: its
   [Function_params_and_body] is a name abstraction of the parameters,
   [my_closure] and the two continuations over the body, and the
   summary that code keeps is to be the free names of that abstraction.
   It is why code can be asked to be closed. The human has ruled that
   code is closed (decision D31): [code_closed] is that, as a check. *)
(* Here the model is stricter than the compiler (decisions D31 and D32).
   The compiler refuses code with a free variable or a free continuation
   where the code is created ([Code0.create], by
   [check_free_names_of_params_and_body]), but it tests the free names
   that the caller of [create] supplies, not free names computed from the
   body. In the compiler, it is whoever creates the code that claims it
   is closed. Discrepancies N1-4 and C0-5. *)

(* Row 6 of well-formedness. Every piece of code bound in the
   expression, at any depth, is closed: its body has no free variable but
   those that a call of the code binds ([code_bound_variables]: its
   parameters, and [my_closure] where the code says that it is used), and
   no free continuation but its return and exception continuations
   ([closed_code_statement]). So the code has no free variable and no
   free continuation ([closed_code_free_names_statement]).

   The binder of code binds [my_closure] whatever [cm_is_my_closure_used]
   says. With the distinct binders of row 5, [my_closure] is free in the
   body of closed code only where that field is true. A binder in the
   body may bind the same name. Where the field is false, a call binds the
   parameters but not [my_closure] (FlambdaSemanticsCallSpec.call_code). The
   comment at [code_metadata] (FlambdaTermLanguage.v) says how the compiler sets
   the field. Decision D83. *)
Fixpoint code_closed (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => code_closed body
  | Let_static bindings body =>
    forallb binding_code_closed bindings && code_closed body
  | Let_cont_non_recursive _ h body =>
    handler_code_closed h && code_closed body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => handler_code_closed h) handlers
    && code_closed body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_code_closed (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => code_closed handler
  end
with binding_code_closed (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ c => code_is_closed c
  | Bind_deleted_code _ | Bind_symbol _ _ => true
  end
with code_is_closed (c : code) : bool :=
  match c with
  | Code _ _ _ _ _ body =>
    Keyed.is_empty
      (without (code_bound_variables c) (free_variables_of_expr body))
    && Keyed.is_empty (free_continuations_of_code c)
    && code_closed body
  end.

(* ======================================================================== *)
(* What the checks say                                                      *)
(* ======================================================================== *)

(* [code_is_closed] said of the body: the free names of the body are
   among those that a call of the code binds, and the code bound in the body is
   closed. *)
Definition closed_code_statement : Prop :=
  ∀ c : code,
    code_is_closed c = true
    <-> names_among (code_bound_variables c)
          [code_return_continuation c; code_exn_continuation c]
          (code_body c)
        = true
        ∧ code_closed (code_body c) = true.

(* Closed code adds nothing to the free names of the term that binds
   it: the free variables of a group of static bindings whose code is
   closed are those of its static constants, and the group has no free
   continuation. *)
Definition closed_code_free_names_statement : Prop :=
  ∀ bindings : list static_binding,
    forallb binding_code_closed bindings = true ->
    flat_map free_variables_of_binding bindings
    = flat_map
        (fun binding =>
           match binding with
           | Bind_symbol _ const => free_variables_of_static_const const
           | Bind_code _ _ | Bind_deleted_code _ => []
           end)
        bindings
    ∧ flat_map free_continuations_of_binding bindings = [].

(* What row 3 asks, said of each name: no variable is free in the unit,
   and a continuation free in it is one of the two given. *)
Definition unit_free_names_statement : Prop :=
  ∀ (unit_return unit_exn : continuation) (e : expr),
    names_in_scope unit_return unit_exn e = true
    <-> (∀ x : variable, among x (free_variables_of_expr e) = false)
        ∧ (∀ k : continuation,
            among k (free_continuations_of_expr e) = true ->
            k = unit_return ∨ k = unit_exn).

(* Whether a static binding binds a name: deleted code binds none. *)
Definition binding_binds (binding : static_binding) : bool :=
  match binding with
  | Bind_deleted_code _ => false
  | Bind_code _ _ | Bind_symbol _ _ => true
  end.

(* Whether an expression has a [Let_static] that binds something, in its
   body or in a handler. The code that a [Let_static] binds is not looked
   into: it is checked when it is called. *)
Fixpoint binds_statics (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => binds_statics body
  | Let_static bindings body =>
    existsb binding_binds bindings || binds_statics body
  | Let_cont_non_recursive _ h body =>
    handler_binds_statics h || binds_statics body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => handler_binds_statics h) handlers
    || binds_statics body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with handler_binds_statics (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => binds_statics handler
  end.

(* Whether one of the handlers binds something static. *)
Definition handlers_bind_statics
    (handlers : list (continuation * continuation_handler)) : bool :=
  existsb (fun '(_, h) => handler_binds_statics h) handlers.

Definition variables_in_simple (s : simple) : list variable :=
  match s with
  | Var x => [x]
  | Symbol _ | Const _ => []
  end.

Definition variables_in_simples (args : list simple) : list variable :=
  flat_map variables_in_simple args.

Definition variables_in_slots (slots : list (value_slot * simple))
    : list variable :=
  flat_map (fun slot => variables_in_simple (snd slot)) slots.

Definition variables_in_named (d : named) : list variable :=
  match d with
  | Simple s => variables_in_simple s
  | Prim _ args => variables_in_simples args
  | Set_of_closures _ slots | Closure_of_set _ _ slots =>
    variables_in_slots slots
  | Project_value_slot _ closure | Project_value_slot_from _ _ closure
  | Project_function_slot _ _ closure =>
    variables_in_simple closure
  end.

Definition variables_in_static_const (const : static_const)
    : list variable :=
  match const with
  | Static_const_set_of_closures _ slots
  | Static_const_closure_of_set _ _ _ slots =>
    variables_in_slots slots
  | Static_const_block _ fields => variables_in_simples fields
  | Static_const_immutable_value_array elements =>
    variables_in_simples elements
  | Static_const_boxed_number contents => variables_in_simple contents
  | Static_const_immutable_string _ => []
  end.

Definition variables_in_apply_cont (ac : apply_cont) : list variable :=
  variables_in_simples (ac_args ac).

Definition variables_in_apply (ap : apply_expr) : list variable :=
  match ap_callee ap with
  | Some callee => variables_in_simple callee
  | None => []
  end
  ++ variables_in_simples (ap_args ap)
  ++ variables_in_simples (exn_extra_simples ap).

(* The variables of an expression, bound or free, including those of its
   code. *)
Fixpoint variables_of (e : expr) : list variable :=
  match e with
  | Let x _ d body => x :: variables_in_named d ++ variables_of body
  | Let_set_of_closures bound_vars _ slots body =>
    bound_vars ++ variables_in_slots slots ++ variables_of body
  | Let_static bindings body =>
    flat_map variables_in_binding bindings ++ variables_of body
  | Let_cont_non_recursive _ h body =>
    variables_in_handler h ++ variables_of body
  | Let_cont_recursive handlers body =>
    flat_map (fun kh => variables_in_handler (snd kh)) handlers
    ++ variables_of body
  | Apply ap => variables_in_apply ap
  | Apply_cont ac => variables_in_apply_cont ac
  | Switch scrutinee arms =>
    variables_in_simple scrutinee
    ++ flat_map (fun arm => variables_in_apply_cont (snd arm)) arms
  | Invalid => []
  end
with variables_in_handler (h : continuation_handler) : list variable :=
  match h with
  | Handler params _ handler => params ++ variables_of handler
  end
with variables_in_binding (binding : static_binding) : list variable :=
  match binding with
  | Bind_code _ c => variables_in_code c
  | Bind_deleted_code _ => []
  | Bind_symbol _ const => variables_in_static_const const
  end
with variables_in_code (c : code) : list variable :=
  match c with
  | Code params my_closure _ _ _ body =>
    my_closure :: params ++ variables_of body
  end.

Definition continuations_in_apply (ap : apply_expr) : list continuation :=
  [ap_continuation ap; ap_exn_continuation ap].

(* The continuations of an expression, likewise. *)
Fixpoint continuations_of (e : expr) : list continuation :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => continuations_of body
  | Let_static bindings body =>
    flat_map continuations_in_binding bindings ++ continuations_of body
  | Let_cont_non_recursive k h body =>
    k :: continuations_in_handler h ++ continuations_of body
  | Let_cont_recursive handlers body =>
    flat_map (fun kh => fst kh :: continuations_in_handler (snd kh)) handlers
    ++ continuations_of body
  | Apply ap => continuations_in_apply ap
  | Apply_cont ac => apply_cont_continuations ac
  | Switch _ arms =>
    flat_map (fun arm => apply_cont_continuations (snd arm)) arms
  | Invalid => []
  end
with continuations_in_handler (h : continuation_handler)
    : list continuation :=
  match h with
  | Handler _ _ handler => continuations_of handler
  end
with continuations_in_binding (binding : static_binding)
    : list continuation :=
  match binding with
  | Bind_code _ c => continuations_in_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => []
  end
with continuations_in_code (c : code) : list continuation :=
  match c with
  | Code _ _ return_continuation exn_continuation _ body =>
    return_continuation :: exn_continuation :: continuations_of body
  end.

(* The names of an expression, of both sorts. *)
Definition names_of (e : expr) : list positive :=
  variables_of e ++ continuations_of e.

(* The number of binders of an expression, which is the number of new
   names that it takes. *)
Fixpoint binders (e : expr) : nat :=
  match e with
  | Let _ _ _ body => S (binders body)
  | Let_set_of_closures bound_vars _ _ body =>
    length bound_vars + binders body
  | Let_static bindings body =>
    list_sum (map binders_in_binding bindings) + binders body
  | Let_cont_non_recursive _ h body => binders_in_handler h + S (binders body)
  | Let_cont_recursive handlers body =>
    length handlers
    + list_sum (map (fun kh => binders_in_handler (snd kh)) handlers)
    + binders body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => O
  end
with binders_in_handler (h : continuation_handler) : nat :=
  match h with
  | Handler params _ handler => length params + binders handler
  end
with binders_in_binding (binding : static_binding) : nat :=
  match binding with
  | Bind_code _ c => binders_in_code c
  | Bind_deleted_code _ | Bind_symbol _ _ => O
  end
with binders_in_code (c : code) : nat :=
  match c with
  | Code params _ _ _ _ body => S (length params + S (S (binders body)))
  end.
