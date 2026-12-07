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

(* Forwarding, as an equivalence, of applications of continuations.

   This file is to be reviewed: [forward_kinded] and
   [forward_kinded_in_code] with what they are made of, which are
   extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the two statements.

   [FlambdaForwardSpec.forward_applications] can make an application of a
   non-recursive continuation whose handler is one [Apply_cont] go where
   that [Apply_cont] goes, with the arguments put for the parameters. The
   result skips the evaluation, tests and binding of the first
   application, so that rewrite only refines and is applied to the term
   before. The term after needs it as an equivalence: Simplify leaves such
   applications there, for example where a handler ends a region, which
   the model does not have.

   [forward_kinded] forwards an application only where the arguments,
   the parameters and the kinds that the handler gives agree in number,
   and each argument has the kind of its parameter and satisfies any
   subkind stated for that parameter (decision D25). The argument itself, or
   what is known of the variables and symbols in scope, shows this. An
   application with a trap action keeps it. [forward_kinded_in_code]
   applies the pass to the bodies of the code that a term binds outside
   any code body.

   The two statements say that each pass gives an equivalent term. The
   README.md of middle_end/flambda2/rocq/ explains the terms normalisation,
   equivalent, refines, the term before and the term after. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaValueSpec FlambdaSemanticsSpec
  FlambdaNormaliseSpec
  FlambdaCodeLetsSpec FlambdaForwardSpec FlambdaStatedScopeSpec
  FlambdaStatedSymbolsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The kinds of what is bound around a point                                *)
(* ======================================================================== *)

(* For the non-recursive continuations bound around a point, the kinds
   that the handler gives its parameters and what it states of them. *)
Definition cont_kinds : Type :=
  list (continuation * (list flambda_kind * list param_subkind)).

(* Whether the arguments are known, from [G], to have these kinds, one
   each. *)
Fixpoint have_kinds (G : kinds_in_scope) (args : list simple)
    (kinds : list flambda_kind) : bool :=
  match args, kinds with
  | [], [] => true
  | s :: args, kind :: kinds =>
    match kind_of_simple_in_scope G s with
    | Some kind' => kind_eqb kind' kind && have_kinds G args kinds
    | None => false
    end
  | _, _ => false
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The entry of [k] given by [FlambdaForwardSpec.forwarding], if its
   handler gives as many kinds as it has parameters. [handler] is the
   handler after the pass, and [body] the body of the [Let_cont]. *)
Definition kinded_entry (k : continuation) (params : list variable)
    (metadata : handler_metadata) (handler body : expr)
    : option (list variable * apply_cont) :=
  if Nat.eqb (length params) (length (hm_params_kinds metadata))
  then forwarding k params metadata handler body
  else None.

(* Forwards an [Apply_cont] by its entries in [F] and [K], if the handler's
   [Apply_cont] has no trap action and the arguments match the parameters in
   number, kind and stated subkind. It keeps its own trap action. *)
Definition forward_kinded_apply_cont (Y : symbols_stated)
    (G : kinds_in_scope) (S : stated_in_scope) (K : cont_kinds)
    (F : forwards) (ac : apply_cont) : apply_cont :=
  match forward_of F (ac_continuation ac), lookup (ac_continuation ac) K with
  | Some (params, target), Some (kinds, sks) =>
    if
      Nat.eqb (length (ac_args ac)) (length params)
      && no_trap_action target
      && have_kinds G (ac_args ac) kinds
      && are_stated_knowing Y S (ac_args ac) sks
    then forwarded_keeping (ac_trap_action ac) params (ac_args ac) target
    else ac
  | _, _ => ac
  end.

(* The same for an arm of a [Switch], but an arm with no arguments and no
   trap action, to a continuation of no parameters and no kinds, becomes the
   handler's [Apply_cont] with its trap action; the machine reads none (D73). *)
(* CR-someday mshinwell: [forward_kinded_arm] can copy the trap action of
   the handler's [Apply_cont] to an arm of a [Switch]. This file states no
   equivalence for that rewrite on the machine with a stack of handlers
   (FlambdaTrapSpec.v). *)
Definition forward_kinded_arm (Y : symbols_stated) (G : kinds_in_scope)
    (S : stated_in_scope) (K : cont_kinds) (F : forwards) (ac : apply_cont)
    : apply_cont :=
  match
    forward_of F (ac_continuation ac), lookup (ac_continuation ac) K,
    ac_args ac
  with
  | Some ([], target), Some ([], _), [] =>
    if no_trap_action ac then forwarded [] [] target
    else forward_kinded_apply_cont Y G S K F ac
  | _, _, _ => forward_kinded_apply_cont Y G S K F ac
  end.

(* [Y] is what is known of the symbols in scope, [G] the kinds of the variables
   and [S] what is known of them, [K] the parameters' kinds and subkinds for
   non-recursive continuations, and [F] the forwarding entries. *)
Fixpoint forward_kinded_under (Y : symbols_stated) (G : kinds_in_scope)
    (S : stated_in_scope) (K : cont_kinds) (F : forwards) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d
      (forward_kinded_under Y ((x, kind) :: G)
         ((x, stated_of_named S d) :: S) K F body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (forward_kinded_under Y
         (params_in_scope xs (map (fun _ => Value) xs) G)
         (params_stated xs [] S) K F body)
  | Let_static bindings body =>
    Let_static bindings
      (forward_kinded_under (statics_stated bindings Y) G S K F body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let kinds := hm_params_kinds metadata in
    let sks := hm_params_subkinds metadata in
    let handler :=
      forward_kinded_under Y (params_in_scope params kinds G)
        (params_stated params sks S) K F handler
    in
    Let_cont_non_recursive k (Handler params metadata handler)
      (forward_kinded_under Y G S ((k, (kinds, sks)) :: K)
         ((k, kinded_entry k params metadata handler body) :: F) body)
  | Let_cont_recursive handlers body =>
    let F := map (fun '(k, _) => (k, None)) handlers ++ F in
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_kinded_in_handler Y G S K F h))
         handlers)
      (forward_kinded_under Y G S K F body)
  | Apply _ | Invalid => e
  | Apply_cont ac => Apply_cont (forward_kinded_apply_cont Y G S K F ac)
  | Switch scrutinee arms =>
    Switch scrutinee
      (map (fun arm => (fst arm, forward_kinded_arm Y G S K F (snd arm)))
         arms)
  end
with forward_kinded_in_handler (Y : symbols_stated) (G : kinds_in_scope)
    (S : stated_in_scope) (K : cont_kinds) (F : forwards)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (forward_kinded_under Y
         (params_in_scope params (hm_params_kinds metadata) G)
         (params_stated params (hm_params_subkinds metadata) S) K F handler)
  end.

Definition forward_kinded (e : expr) : expr :=
  forward_kinded_under [] [] [] [] [] e.

Definition forward_kinded_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (forward_kinded e).

(* ======================================================================== *)
(* The pass in the bodies of code                                           *)
(* ======================================================================== *)

(* The pass in the body of a piece of code, starting from the kinds of
   what a call binds ([code_in_scope]), what the code states of it
   ([code_stated]), and what is known of the symbols ([Y]). *)
Definition forward_kinded_in_binding (Y : symbols_stated)
    (binding : static_binding) : static_binding :=
  match binding with
  | Bind_code id (Code params my_closure ret exn metadata body) =>
    Bind_code id
      (Code params my_closure ret exn metadata
         (forward_kinded_under Y (code_in_scope params my_closure metadata)
            (code_stated params my_closure metadata) [] [] body))
  | Bind_deleted_code _ | Bind_symbol _ _ => binding
  end.

(* The pass in the bodies of the code that a term binds outside any code
   body. [Y] is what is known of the symbols bound around the point; the
   code of a group and its [Let_static]'s body see what the group adds. *)
Fixpoint forward_kinded_in_code_under (Y : symbols_stated) (e : expr)
    : expr :=
  match e with
  | Let x kind d body => Let x kind d (forward_kinded_in_code_under Y body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots (forward_kinded_in_code_under Y body)
  | Let_static bindings body =>
    Let_static
      (map (forward_kinded_in_binding (statics_stated bindings Y)) bindings)
      (forward_kinded_in_code_under (statics_stated bindings Y) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (forward_kinded_in_code_handler Y h)
      (forward_kinded_in_code_under Y body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, forward_kinded_in_code_handler Y h)) handlers)
      (forward_kinded_in_code_under Y body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with forward_kinded_in_code_handler (Y : symbols_stated)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata (forward_kinded_in_code_under Y handler)
  end.

Definition forward_kinded_in_code (e : expr) : expr :=
  forward_kinded_in_code_under [] e.

Definition forward_kinded_in_code_equivalent_statement : Prop :=
  ∀ e : expr, expr_equivalent e (forward_kinded_in_code e).
