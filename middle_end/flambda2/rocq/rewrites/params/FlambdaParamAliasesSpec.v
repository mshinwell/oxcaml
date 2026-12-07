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

(* Binding a parameter to the one value that every application gives it.

   This file is to be reviewed: [bind_aliased_params] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   Simplify finds the parameters of a continuation to which every path
   brings one value: a constant, a symbol, or a variable in scope where the
   continuation is defined (simplify/flow/dominator_graph.ml,
   [dominator_analysis]). It can remove such a parameter with its arguments
   and bind its name to that value by a [Let] at the start of the handler
   (simplify/flow/control_flow_graph.ml,
   [minimize_extra_args_for_one_continuation]; the [Let]s are put in by
   simplify/simplify_let_cont_expr.ml). The front end makes such parameters
   for mutable variables, at loops and after an [if].

   [bind_aliased_params] adds the [Let]s, and the validation then removes
   the parameters left unused, with their arguments, by
   FlambdaDeadParamsSpec.drop_dead_params. The pass looks at the
   applications of one continuation at a time ([aliases_of]): one step of
   Simplify's analysis of the whole graph, which the rounds of the
   validation repeat.

   The statement says that the result refines the term, under all
   environments. [bind_aliased_params_equivariant_statement]
   (validation/names/FlambdaValidatorEquivarianceSpec.v) says that the pass
   commutes with renaming. The README.md of middle_end/flambda2/rocq/
   explains the terms refinement, normalisation and round. The proofs are in
   FlambdaParamAliasesProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaUnusedParamsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What the applications of a continuation give it                          *)
(* ======================================================================== *)

Definition simple_eqb (s s' : simple) : bool :=
  if simple_eq_dec s s' then true else false.

(* Whether an expression may bind the variable: by a [Let], by a
   [Let_set_of_closures], or as a parameter of a handler. *)
Fixpoint binds_var (x : variable) (e : expr) : bool :=
  match e with
  | Let y _ _ body => Pos.eqb x y || binds_var x body
  | Let_set_of_closures ys _ _ body => among x ys || binds_var x body
  | Let_static _ body => binds_var x body
  | Let_cont_non_recursive _ h body =>
    binds_var_in_handler x h || binds_var x body
  | Let_cont_recursive handlers body =>
    existsb (fun '(_, h) => binds_var_in_handler x h) handlers
    || binds_var x body
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => false
  end
with binds_var_in_handler (x : variable) (h : continuation_handler) : bool :=
  match h with
  | Handler params _ handler => among x params || binds_var x handler
  end.

(* Constants and symbols pass. A variable passes if [binds_var] finds no
   binding of it in [e]. *)
Definition stable (s : simple) (e : expr) : bool :=
  match s with
  | Var x => negb (binds_var x e)
  | Symbol _ | Const _ => true
  end.

(* The arguments of [ac], if it applies [k]. *)
Definition args_if_applies (k : continuation) (ac : apply_cont)
    : option (list simple) :=
  if Pos.eqb (ac_continuation ac) k then Some (ac_args ac) else None.

Definition first_some {A : Type} (a b : option A) : option A :=
  match a with
  | Some _ => a
  | None => b
  end.

(* The arguments of some application of [k] in the expression, if it has
   one. *)
Fixpoint some_args (k : continuation) (e : expr) : option (list simple) :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    some_args k body
  | Let_cont_non_recursive _ h body =>
    first_some (some_args k body) (some_args_in_handler k h)
  | Let_cont_recursive handlers body =>
    first_some (some_args k body)
      (fold_right
         (fun '(_, h) found => first_some (some_args_in_handler k h) found)
         None handlers)
  | Apply _ | Invalid => None
  | Apply_cont ac => args_if_applies k ac
  | Switch _ arms =>
    fold_right
      (fun arm found => first_some (args_if_applies k (snd arm)) found)
      None arms
  end
with some_args_in_handler (k : continuation) (h : continuation_handler)
    : option (list simple) :=
  match h with
  | Handler _ _ handler => some_args k handler
  end.

(* Whether an application, if it is of [k], has at position [i] an
   argument that [ok] accepts. *)
Definition given (k : continuation) (i : nat) (ok : simple -> bool)
    (ac : apply_cont) : bool :=
  negb (Pos.eqb (ac_continuation ac) k)
  || match nth_error (ac_args ac) i with
     | Some arg => ok arg
     | None => false
     end.

(* Whether every application of [k] in the expression passes [given]. *)
Fixpoint always_given (k : continuation) (i : nat) (ok : simple -> bool)
    (e : expr) : bool :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body | Let_static _ body =>
    always_given k i ok body
  | Let_cont_non_recursive _ h body =>
    always_given_in_handler k i ok h && always_given k i ok body
  | Let_cont_recursive handlers body =>
    forallb (fun '(_, h) => always_given_in_handler k i ok h) handlers
    && always_given k i ok body
  | Apply _ | Invalid => true
  | Apply_cont ac => given k i ok ac
  | Switch _ arms => forallb (fun arm => given k i ok (snd arm)) arms
  end
with always_given_in_handler (k : continuation) (i : nat)
    (ok : simple -> bool) (h : continuation_handler) : bool :=
  match h with
  | Handler _ _ handler => always_given k i ok handler
  end.

(* What [alias_at] returns for each parameter, the first being at
   position [i]. *)
Fixpoint aliases_from (i : nat) (params : list variable)
    (alias_at : nat -> variable -> option simple) : list (option simple) :=
  match params with
  | [] => []
  | param :: params =>
    alias_at i param :: aliases_from (S i) params alias_at
  end.

(* Each [Some s] says that every application of [k] in [body] passes [s],
   which is [stable] in [whole], at that position. An application in the
   handler [loop] of a recursive [k] may pass the parameter itself instead,
   and [loop] must not bind the parameter again. *)
Definition aliases_of (k : continuation) (params : list variable)
    (metadata : handler_metadata) (loop : option expr) (body whole : expr)
    : list (option simple) :=
  if
    returned_to k whole || hm_is_exn_handler metadata
    || negb (distinct params)
    || negb (Nat.eqb (length (hm_params_kinds metadata)) (length params))
  then []
  else
    match some_args k body with
    | None => []
    | Some args =>
      aliases_from 0 params
        (fun i param =>
           match nth_error args i with
           | None => None
           | Some s =>
             if
               stable s whole
               && always_given k i (fun arg => simple_eqb arg s) body
               && match loop with
                  | None => true
                  | Some handler =>
                    always_given k i
                      (fun arg =>
                         simple_eqb arg s || simple_eqb arg (Var param))
                      handler
                    && negb (binds_var param handler)
                  end
             then Some s
             else None
           end)
    end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* [handler] with a [Let] at its start for each parameter that [aliases]
   gives a value, binding the parameter to it at its kind in [kinds]. *)
Fixpoint bind_aliases (params : list variable) (kinds : list flambda_kind)
    (aliases : list (option simple)) (handler : expr) : expr :=
  match params, kinds, aliases with
  | param :: params, kind :: kinds, alias :: aliases =>
    let handler := bind_aliases params kinds aliases handler in
    match alias with
    | Some s => Let param kind (Simple s) handler
    | None => handler
    end
  | _, _, _ => handler
  end.

Definition alone {A : Type} (l : list A) : bool :=
  match l with
  | [_] => true
  | _ => false
  end.

(* The pass goes into no body of code (FlambdaNormaliseSpec.rewrite_code
   applies it there), and binds the parameters of a recursive continuation
   only if it is alone in its [Let_cont]. *)
Fixpoint bind_aliased_params (e : expr) : expr :=
  match e with
  | Let x kind d body => Let x kind d (bind_aliased_params body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (bind_aliased_params body)
  | Let_static bindings body => Let_static bindings (bind_aliased_params body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata
         (bind_aliases params (hm_params_kinds metadata)
            (aliases_of k params metadata None body e)
            (bind_aliased_params handler)))
      (bind_aliased_params body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map
         (fun '(k, h) =>
            (k, bind_aliased_params_in_loop (alone handlers) k body e h))
         handlers)
      (bind_aliased_params body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with bind_aliased_params_in_loop (alone : bool) (k : continuation)
    (body whole : expr) (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    let aliases :=
      if alone
      then aliases_of k params metadata (Some handler) body whole
      else []
    in
    Handler params metadata
      (bind_aliases params (hm_params_kinds metadata) aliases
         (bind_aliased_params handler))
  end.

Definition bind_aliased_params_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (bind_aliased_params e).
