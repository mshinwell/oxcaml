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

(* The static bindings that need nothing from the unit, bound first.
   [hoist_statics] is a normalisation of a unit that is run on its own.

   This file is to be reviewed: [is_hoisted], [hoisted_bindings],
   [without_hoisted] and [hoist_statics], which are extracted and run
   by the validation of middle_end/flambda2/tests/semantics/, and the
   statements.

   The two terms of a unit may bind their symbols in different places.
   Simplify lifts a closure, a block or a boxed number whose parts are
   symbols and constants out of an arm of a test, a loop or the code of a
   function (FlambdaLiftFromArmsSpec.v); the validation, on the term
   before, binds such a symbol at the head of the unit or where its [Let]
   stood. On a unit that passes its checks, [hoist_statics] binds first,
   in one group, the bindings of code and the bindings of symbols whose
   constants have a value in the empty environment ([is_hoisted]).

   With these bindings first, a unit may be defined where it was not:
   where a closure is called before its code is bound, or a symbol is
   read before it is bound. So the pass asks, among other things, that
   every symbol and code id of the unit is in scope where it is
   mentioned, with no import ([statics_in_scope]). A unit that passes is
   then equivalent to the unit with those bindings first.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, run on its own, equivalent and commutes with renaming.
   The proofs are in FlambdaHoistStaticsProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaStaticsInScopeSpec FlambdaImportsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is bound first                                                      *)
(* ======================================================================== *)

(* A binding of code, or of a symbol to a constant that has a value in
   the empty environment: such a constant mentions no variable. *)
Definition is_hoisted (binding : static_binding) : bool :=
  match binding with
  | Bind_code _ _ => true
  | Bind_deleted_code _ => false
  | Bind_symbol _ const =>
    match eval_static_const [] const with
    | Some _ => true
    | None => false
    end
  end.

(* The bindings that [is_hoisted] accepts in the groups of static
   bindings of an expression. It takes the body of a non-recursive
   [Let_cont] before its handler, and skips code and recursive handlers. *)
Fixpoint hoisted_bindings (e : expr) : list static_binding :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => hoisted_bindings body
  | Let_static bindings body =>
    filter is_hoisted bindings ++ hoisted_bindings body
  | Let_cont_non_recursive _ h body =>
    hoisted_bindings body ++ handler_hoisted_bindings h
  | Let_cont_recursive _ body => hoisted_bindings body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_hoisted_bindings (h : continuation_handler)
    : list static_binding :=
  match h with
  | Handler _ _ handler => hoisted_bindings handler
  end.

(* The expression with those bindings removed. A group left with no
   binding stays. *)
Fixpoint without_hoisted (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (without_hoisted body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (without_hoisted body)
  | Let_static bindings body =>
    Let_static (filter (fun binding => negb (is_hoisted binding)) bindings)
      (without_hoisted body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (handler_without_hoisted h)
      (without_hoisted body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (without_hoisted body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with handler_without_hoisted (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (without_hoisted handler)
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The unit with those bindings first, if it passes the checks: among
   them, that the unit is well formed and that its symbols and code ids
   are in scope where they are mentioned, with no import. *)
Definition hoist_statics (u : unit_interface) (e : expr) : option expr :=
  if
    well_formed_unit u e
    (* CR-someday mshinwell: [statics_in_scope [] e] refuses a unit that
       mentions a symbol that it does not bind, such as an import, and the
       functions that call the pass leave such a unit as it is. A pass that
       takes the imports of the unit to be in scope is not in this tree. *)
    && statics_in_scope [] e
    && interface_conts_not_rebound u e
    && static_names_apart [] e
  then Some (Let_static (hoisted_bindings e) (without_hoisted e))
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* A unit that passes is equivalent, run on its own, to the unit with
   those bindings first. *)
Definition hoist_statics_program_equivalent_statement : Prop :=
  ∀ (u : unit_interface) (e e' : expr),
    hoist_statics u e = Some e' ->
    equivalent (State e [] [] empty_static_env empty_heap no_reads)
      (State e' [] [] empty_static_env empty_heap no_reads).

(* The same, with the two units run from the static environment of a
   list of imports ([imports_statics]), if the unit binds no symbol and
   no code id that this environment binds ([static_names_free_in]). *)
Definition hoist_statics_equivalent_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (e e' : expr),
    hoist_statics u e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] excludes the run of a
       unit that binds a symbol of the imports, and such a unit can pass
       [hoist_statics]. *)
    static_names_free_in (imports_statics imports) e = true ->
    equivalent (State e [] [] (imports_statics imports) empty_heap no_reads)
      (State e' [] [] (imports_statics imports) empty_heap no_reads).

(* [hoisted_bindings] and [without_hoisted] commute with renaming. A
   renaming moves no symbol and no code id, and a constant that has a
   value in the empty environment still has one when it is renamed. *)
Definition hoisted_bindings_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    hoisted_bindings (rename_expr r e)
    = map (rename_static_binding r) (hoisted_bindings e).

Definition without_hoisted_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    rename_expr r (without_hoisted e) = without_hoisted (rename_expr r e).
