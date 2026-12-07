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


(* How [binders_distinct] passes from a term to its parts, and along a run.

   [binders_distinct] (terms/FlambdaBindersSpec.v) asks that at every
   binder of a term, including those of its handlers and code, the
   variables bound together are distinct and so are the continuations, and
   that a recursive [Let_cont] has a handler. It is a condition of
   [well_formed_unit] (FlambdaWellFormedSpec.v), and many statements of the
   model take it as a premise. Four equivalences say what it asks of a
   binder and of its parts. [state_binders_distinct] is an invariant of the
   machine: a unit that passes [binders_distinct], run on its own from its
   imports, starts in a state that passes it, and a step or a run keeps it.
   The README.md of middle_end/flambda2/rocq/ explains the term run on its
   own from its imports. The proofs are in FlambdaDistinctBindersProofs.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaCode
  FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaBindersSpec
  FlambdaImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* From a term to its parts                                                 *)
(* ======================================================================== *)

(* A [Let_set_of_closures] has distinct binders exactly when its
   variables are distinct and its body has distinct binders. *)
Definition binders_distinct_let_set_statement : Prop :=
  ∀ (bound_vars : list variable)
    (function_decls : list (function_slot * code_id))
    (value_slots : list (value_slot * simple)) (body : expr),
    binders_distinct
      (Let_set_of_closures bound_vars function_decls value_slots body)
    = true
    <-> distinct bound_vars = true ∧ binders_distinct body = true.

(* A [Let_cont] that is not recursive has distinct binders exactly when
   the parameters of its handler are distinct and the handler and the
   body have distinct binders. *)
Definition binders_distinct_let_cont_statement : Prop :=
  ∀ (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler body : expr),
    binders_distinct
      (Let_cont_non_recursive k (Handler params metadata handler) body)
    = true
    <-> distinct params = true
        ∧ binders_distinct handler = true
        ∧ binders_distinct body = true.

(* A recursive [Let_cont] has distinct binders exactly when it has a
   handler, its continuations are distinct, the parameters of each of
   its handlers are distinct, and each handler and the body have
   distinct binders. *)
Definition binders_distinct_let_cont_recursive_statement : Prop :=
  ∀ (handlers : list (continuation * continuation_handler)) (body : expr),
    binders_distinct (Let_cont_recursive handlers body) = true
    <-> handlers <> []
        ∧ distinct (map fst handlers) = true
        ∧ (∀ (k : continuation) (params : list variable)
             (metadata : handler_metadata) (handler : expr),
             (k, Handler params metadata handler) ∈ handlers ->
             distinct params = true ∧ binders_distinct handler = true)
        ∧ binders_distinct body = true.

(* A [Let_static] has distinct binders exactly when its body has distinct
   binders and, for each piece of code that it binds, the parameters and
   the closure variable are distinct, the return continuation differs from
   the exception continuation, and the code's body has distinct binders. *)
Definition binders_distinct_let_static_statement : Prop :=
  ∀ (bindings : list static_binding) (body : expr),
    binders_distinct (Let_static bindings body) = true
    <-> (∀ (id : code_id) (params : list variable) (my_closure : variable)
           (ret exn : continuation) (metadata : code_metadata)
           (code_body : expr),
           Bind_code id (Code params my_closure ret exn metadata code_body)
           ∈ bindings ->
           distinct (my_closure :: params) = true
           ∧ ret <> exn
           ∧ binders_distinct code_body = true)
        ∧ binders_distinct body = true.

(* ======================================================================== *)
(* The states of the machine                                                *)
(* ======================================================================== *)

(* A continuation value has distinct binders when every handler that it
   holds, at any depth, has distinct binders. A way out holds none. *)
Fixpoint cont_binders_distinct (c : cont_value) : bool :=
  match c with
  | Outer _ => true
  | Closure h _ conts recursive =>
    handler_binders_distinct h
    && forallb (fun '(_, c) => cont_binders_distinct c) conts
    && forallb (fun '(_, h) => handler_binders_distinct h) recursive
  | Extra_args c _ => cont_binders_distinct c
  | Over_application _ _ _ return_to exn_to =>
    cont_binders_distinct return_to && cont_binders_distinct exn_to
  | Return_at _ return_to => cont_binders_distinct return_to
  end.

(* The state's expression, its continuation handlers and its static code
   have distinct binders. The check includes handlers and code in entries
   hidden by an earlier entry. *)
Definition state_binders_distinct (s : state) : Prop :=
  binders_distinct (state_expr s) = true
  ∧ forallb (fun '(_, c) => cont_binders_distinct c) (state_conts s) = true
  ∧ forallb (fun '(_, c) => code_binders_distinct c)
      (static_code (state_statics s))
    = true.

(* A unit with distinct binders, run on its own from its imports, starts
   in a state that passes [state_binders_distinct]: nothing is bound but
   the imports, and they bind no code. *)
Definition unit_starts_binders_distinct_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (e : expr),
    binders_distinct e = true ->
    state_binders_distinct
      (State e [] [] (imports_statics imports) empty_heap no_reads).

(* Every successor of a state with distinct binders has distinct binders. *)
Definition step_keeps_binders_distinct_statement : Prop :=
  ∀ s s' : state,
    state_binders_distinct s -> step s = Step s' -> state_binders_distinct s'.

(* Every state that a run reaches from a state with distinct binders has
   distinct binders. *)
Definition run_keeps_binders_distinct_statement : Prop :=
  ∀ (n : nat) (s s' : state),
    state_binders_distinct s -> run n s = Step s' -> state_binders_distinct s'.
