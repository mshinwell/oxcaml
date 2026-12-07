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


(* Lifting to a group around: a [Let] becomes an alias of a symbol.
   A group of static bindings around it binds the symbol to the closure,
   immutable block, boxed number or immutable array that it makes.

   This file is to be reviewed: [constant_known], [forget],
   [putable_group], [group_in_scope], [lift_around], [around_ok] and
   [groups_of], against what Simplify does (below);
   [lift_around_unit], which is extracted and run by the validation
   of middle_end/flambda2/tests/semantics/; and the statements.

   Simplify does this in three cases. In an arm or loop run by the unit,
   Simplify can bind a symbol before the test or loop for a block or
   closure whose field variables are all in scope there. Where a [Let]
   makes the constant of a symbol of the unit, Simplify uses that symbol
   if the constant mentions no variable (reification.ml,
   [Static_const.can_share]); the check here also accepts one whose
   variables are not bound again in between.

   A guess names [Let]s by their paths, with a symbol, or a symbol per
   function slot for a closure of a set, and names [Let_cont]s, each
   with the [Let]s whose bindings make the group put before it
   ([groups_of]). No guess is trusted: [around_ok] checks that the
   groups around each [Let] made an alias hold its bindings, with no
   variable of them bound again in between ([forget]).

   [lift_around_unit] applies a guess that passes the check to a unit
   that passes the two tests of FlambdaLiftSpec.lift_unit, if the result
   is well formed. The statements say that the result refines the unit,
   run on its own, or from its imports if it binds none of their names, and
   that the rewrite, the check and [groups_of] commute with renaming. What
   becomes an alias has no identity (FlambdaLiftSpec.v, "Identity"; D19).

   The README.md of middle_end/flambda2/rocq/ explains the terms refines,
   run on its own and commutes with renaming. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaBindersSpec FlambdaSemanticsSpec FlambdaNominalSpec
  FlambdaWellFormedSpec FlambdaUnusedStaticsSpec FlambdaImportsSpec
  FlambdaHeapFreeSpec FlambdaLiftSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the groups around a place bind                                      *)
(* ======================================================================== *)

(* Symbols that the groups of static bindings around a place bind, each
   with the constant that it is bound to. *)
Definition known_constants : Type := list (symbol * static_const).

(* The symbols that a group binds, with their constants. *)
Definition constants_of_group (bindings : list static_binding)
    : known_constants :=
  flat_map
    (fun binding =>
       match binding with
       | Bind_symbol s const => [(s, const)]
       | Bind_code _ _ | Bind_deleted_code _ => []
       end)
    bindings.

(* The binding binds a symbol to a constant, and [known] pairs that
   symbol with the same constant. *)
Definition constant_known (known : known_constants)
    (binding : static_binding) : bool :=
  match binding with
  | Bind_symbol s const =>
    existsb
      (fun bound =>
         Pos.eqb s (fst bound)
         && if static_const_eq_dec const (snd bound) then true else false)
      known
  | Bind_code _ _ | Bind_deleted_code _ => false
  end.

(* What is still known once the variables given are bound again: the
   entries whose constants mention none of them. *)
Definition forget (bound : list variable) (known : known_constants)
    : known_constants :=
  filter
    (fun constant =>
       negb
         (existsb (fun x => among x bound)
            (free_variables_of_static_const (snd constant))))
    known.

(* ======================================================================== *)
(* The rewrite                                                              *)
(* ======================================================================== *)

(* At a path of the guess, the bindings and the symbol that
   FlambdaLiftSpec.lift_named gives for [d], if it gives any. [alias_of]
   puts the bindings nowhere: [around_ok] asks that they are known. *)
Definition alias_of (lets : list (path * lift_to)) (at_path : path)
    (d : named) : option (list static_binding * symbol) :=
  match lookup at_path lets with
  | Some target => lift_named target d
  | None => None
  end.

(* The group to put before the [Let_cont] at [at_path]. *)
Definition group_at (groups : list (path * list static_binding))
    (at_path : path) : list static_binding :=
  match lookup at_path groups with
  | Some bindings => bindings
  | None => []
  end.

(* [e] at path [at_path] (paths as in FlambdaLiftSpec.lift_expr), with
   each [Let] for which [alias_of] gives a symbol made an alias of it, and
   each [Let_cont] whose group is not empty put in a [Let_static] of it. *)
(* CR-someday mshinwell: [lift_around] does not go into the bodies of
   code, so a [Let] there is not made an alias of a symbol bound around
   the code. *)
Fixpoint lift_around (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (at_path : path) (e : expr)
    : expr :=
  match e with
  | Let x kind d body =>
    let body := lift_around lets groups (xO at_path) body in
    match alias_of lets at_path d with
    | Some (_, s) => Let x kind (Simple (Symbol s)) body
    | None => Let x kind d body
    end
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (lift_around lets groups (xO at_path) body)
  | Let_static bindings body =>
    Let_static bindings (lift_around lets groups (xO at_path) body)
  | Let_cont_non_recursive k h body =>
    let rest :=
      Let_cont_non_recursive k (lift_around_handler lets groups (xI at_path) h)
        (lift_around lets groups (xO at_path) body)
    in
    match group_at groups at_path with
    | [] => rest
    | binding :: bindings => Let_static (binding :: bindings) rest
    end
  | Let_cont_recursive handlers body =>
    let rest :=
      Let_cont_recursive
        (rec_handlers_map (lift_around_handler lets groups) (xI at_path)
           handlers)
        (lift_around lets groups (xO at_path) body)
    in
    match group_at groups at_path with
    | [] => rest
    | binding :: bindings => Let_static (binding :: bindings) rest
    end
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with lift_around_handler (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (at_path : path)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (lift_around lets groups at_path handler)
  end.

(* ======================================================================== *)
(* The check                                                                *)
(* ======================================================================== *)

(* A constant that has a value wherever its variables have one: any but
   a closure at a function slot that its set does not have
   (FlambdaSemanticsLetSpec.eval_static_const). *)
Definition total_const (const : static_const) : bool :=
  match const with
  | Static_const_closure_of_set slot _ function_decls _ =>
    match lookup slot function_decls with
    | Some _ => true
    | None => false
    end
  | Static_const_set_of_closures _ _ | Static_const_block _ _
  | Static_const_boxed_number _ | Static_const_immutable_string _
  | Static_const_immutable_value_array _ =>
    true
  end.

(* A group that may be put: it binds symbols only, to such constants. *)
Definition putable_group (bindings : list static_binding) : bool :=
  forallb
    (fun binding =>
       match binding with
       | Bind_symbol _ const => total_const const
       | Bind_code _ _ | Bind_deleted_code _ => false
       end)
    bindings.

(* The variables of the group are among the free variables of the
   expression that it is put before. *)
Definition group_in_scope (bindings : list static_binding) (e : expr) : bool :=
  all_among (flat_map free_variables_of_binding bindings)
    (free_variables_of_expr e).

(* The check of a guess: every [Let] made an alias stands for bindings in
   [known], every group passes [putable_group] and [group_in_scope], and
   the recursive handlers bind something statically after rewriting if
   and only if they did before. *)
Fixpoint around_ok (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (known : known_constants)
    (at_path : path) (e : expr) : bool :=
  match e with
  | Let x _ d body =>
    match alias_of lets at_path d with
    | Some (bindings, _) => forallb (constant_known known) bindings
    | None => true
    end
    && around_ok lets groups (forget [x] known) (xO at_path) body
  | Let_set_of_closures xs _ _ body =>
    around_ok lets groups (forget xs known) (xO at_path) body
  | Let_static bindings body =>
    around_ok lets groups (constants_of_group bindings ++ known)
      (xO at_path) body
  | Let_cont_non_recursive _ h body =>
    let bindings := group_at groups at_path in
    let known := constants_of_group bindings ++ known in
    putable_group bindings
    && group_in_scope bindings e
    && handler_around_ok lets groups known (xI at_path) h
    && around_ok lets groups known (xO at_path) body
  | Let_cont_recursive handlers body =>
    let bindings := group_at groups at_path in
    let known := constants_of_group bindings ++ known in
    putable_group bindings
    && group_in_scope bindings e
    && Bool.eqb
         (handlers_bind_statics
            (rec_handlers_map (lift_around_handler lets groups) (xI at_path)
               handlers))
         (handlers_bind_statics handlers)
    && rec_handlers_forall (handler_around_ok lets groups known) (xI at_path)
         handlers
    && around_ok lets groups known (xO at_path) body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => true
  end
with handler_around_ok (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (known : known_constants)
    (at_path : path) (h : continuation_handler) : bool :=
  match h with
  | Handler params _ handler =>
    around_ok lets groups (forget params known) at_path handler
  end.

(* ======================================================================== *)
(* The groups, read off the unit                                            *)
(* ======================================================================== *)

(* The bindings that stand for the [Let]s of the expression that are at
   the paths [wanted], in the order of the expression. The bodies of
   code are not gone into. *)
Fixpoint bindings_of_lets (lets : list (path * lift_to))
    (wanted : list path) (at_path : path) (e : expr) : list static_binding :=
  match e with
  | Let _ _ d body =>
    (if among at_path wanted
     then
       match alias_of lets at_path d with
       | Some (bindings, _) => bindings
       | None => []
       end
     else [])
    ++ bindings_of_lets lets wanted (xO at_path) body
  | Let_set_of_closures _ _ _ body =>
    bindings_of_lets lets wanted (xO at_path) body
  | Let_static _ body => bindings_of_lets lets wanted (xO at_path) body
  | Let_cont_non_recursive _ h body =>
    bindings_of_lets lets wanted (xO at_path) body
    ++ handler_bindings_of_lets lets wanted (xI at_path) h
  | Let_cont_recursive handlers body =>
    bindings_of_lets lets wanted (xO at_path) body
    ++ rec_handlers_bindings (handler_bindings_of_lets lets wanted)
         (xI at_path) handlers
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => []
  end
with handler_bindings_of_lets (lets : list (path * lift_to))
    (wanted : list path) (at_path : path) (h : continuation_handler)
    : list static_binding :=
  match h with
  | Handler _ _ handler => bindings_of_lets lets wanted at_path handler
  end.

(* The groups that a guess puts: for each [Let_cont] that it names, by
   its path, the bindings that stand for the [Let]s that it names with
   it, by their paths. *)
Definition groups_of (lets : list (path * lift_to))
    (places : list (path * list path)) (e : expr)
    : list (path * list static_binding) :=
  map (fun place => (fst place, bindings_of_lets lets (snd place) root e))
    places.

(* ======================================================================== *)
(* The unit                                                                 *)
(* ======================================================================== *)

(* The unit with the guess applied, if the unit passes [exits_plain_fine]
   and [free_of_heap_fine], the guess passes [around_ok], and the result
   is well formed. If the unit has no call outside its code bodies, it
   suffices for both tests to pass outside them (D65). *)
Definition lift_around_unit (u : unit_interface)
    (lets : list (path * lift_to)) (places : list (path * list path))
    (e : expr) : option expr :=
  let groups := groups_of lets places e in
  let lifted := lift_around lets groups root e in
  if
    exits_plain_fine e
    && free_of_heap_fine e
    && around_ok lets groups [] root e
    && well_formed_unit u lifted
  then Some lifted
  else None.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* What [lift_around_unit] gives refines the unit, run on its own. *)
Definition lift_around_unit_program_refines_statement : Prop :=
  ∀ (u : unit_interface) (lets : list (path * lift_to))
    (places : list (path * list path)) (e e' : expr),
    lift_around_unit u lets places e = Some e' -> program_refines e e'.

(* The same of a unit run from its imports, assuming that the result
   binds no name of the imports: a group put binds its symbols even in a
   run that does not reach the [Let]s that it stands for. *)
Definition lift_around_unit_refines_imports_statement : Prop :=
  ∀ (imports : list (symbol * import_class)) (u : unit_interface)
    (lets : list (path * lift_to)) (places : list (path * list path))
    (e e' : expr),
    lift_around_unit u lets places e = Some e' ->
    (* CR-someday mshinwell: [static_names_free_in] leaves out a result
       that binds a name of the imports in a binding that no run
       reaches. *)
    static_names_free_in (imports_statics imports) e' = true ->
    unit_refines imports e e'.

(* The groups, renamed: the constants that they bind may mention
   variables. *)
Definition rename_groups (r : renaming)
    (groups : list (path * list static_binding))
    : list (path * list static_binding) :=
  map (fun group => (fst group, map (rename_static_binding r) (snd group)))
    groups.

(* What is known, renamed. *)
Definition rename_known_constants (r : renaming) (known : known_constants)
    : known_constants :=
  map (fun constant => (fst constant, rename_static_const r (snd constant)))
    known.

(* The rewrite commutes with renaming: the guess names a [Let] by its
   path, and the groups put are renamed with the term. *)
Definition lift_around_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (at_path : path) (e : expr),
    rename_expr r (lift_around lets groups at_path e)
    = lift_around lets (rename_groups r groups) at_path (rename_expr r e).

(* So does the check, what is known being renamed too. *)
Definition around_ok_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to))
    (groups : list (path * list static_binding)) (known : known_constants)
    (at_path : path) (e : expr),
    around_ok lets (rename_groups r groups) (rename_known_constants r known)
      at_path (rename_expr r e)
    = around_ok lets groups known at_path e.

(* The groups that a guess puts are read off the unit, so those of the
   unit renamed are those of the unit, renamed. *)
Definition groups_of_equivariant_statement : Prop :=
  ∀ (r : renaming) (lets : list (path * lift_to))
    (places : list (path * list path)) (e : expr),
    groups_of lets places (rename_expr r e)
    = rename_groups r (groups_of lets places e).
