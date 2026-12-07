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

(* Comparing expressions up to bound names, letting the second state less.

   This file is to be reviewed: the definitions, against [expr_eqb], of
   which [expr_says_at_least] is a copy but for the metadata of two
   paired binders; and the statements.

   The README.md of middle_end/flambda2/rocq/ explains the terms
   refinement, under all environments, and the term before and after.

   [expr_eqb] asks that two paired binders state the same, but Simplify
   sometimes states less: it gives no subkind to a parameter that
   replaces another. [expr_says_at_least] lets the second expression,
   the term after, state less than the first, the term before
   ([params_say_at_least]). The machine has no step where a handler or
   code is entered with a value that fails what its parameter states
   (decision D25, at parameters; [apply_cont_value], [call_code]). So
   the second may run where the first is undefined, and it refines the
   first.

   [expr_says_at_least_sound_statement] says that if [expr_says_at_least]
   accepts the two terms with empty name maps, the second refines the
   first under all environments. By [expr_eqb_says_at_least_statement],
   the comparison accepts every pair that [expr_eqb] accepts with the
   same maps. What code states of its results is compared too, the same
   way round, but the machine does not test returned values against it.

   The proofs are in FlambdaCompareOrderProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaSemanticsSpec
  FlambdaSubkindOrderSpec FlambdaCompareSpec.
Import ListNotations.

(* ======================================================================== *)
(* The metadata of two paired binders                                       *)
(* ======================================================================== *)

(* It asks for the same kinds and the same [hm_is_exn_handler], and that
   [m] state at least as much as [m'] of the parameters. *)
Definition handler_metadata_says_at_least (m m' : handler_metadata) : bool :=
  kinds_eqb (hm_params_kinds m) (hm_params_kinds m')
  && params_say_at_least (hm_params_subkinds m) (hm_params_subkinds m')
  && Bool.eqb (hm_is_exn_handler m) (hm_is_exn_handler m').

(* It asks for the same arities, flags and [cm_newer_version_of], and
   that [m] state at least as much as [m'] of the parameters and of the
   results. *)
Definition code_metadata_says_at_least (m m' : code_metadata) : bool :=
  arity_eqb (cm_params_arity m) (cm_params_arity m')
  && params_say_at_least (cm_params_subkinds m) (cm_params_subkinds m')
  && arity_eqb (cm_result_arity m) (cm_result_arity m')
  && params_say_at_least (cm_result_subkinds m) (cm_result_subkinds m')
  && Bool.eqb (cm_is_tupled m) (cm_is_tupled m')
  && Bool.eqb (cm_is_stub m) (cm_is_stub m')
  && newer_version_of_eqb (cm_newer_version_of m) (cm_newer_version_of m')
  && Bool.eqb (cm_is_my_closure_used m) (cm_is_my_closure_used m').

(* ======================================================================== *)
(* The comparison                                                           *)
(* ======================================================================== *)

(* This is [expr_eqb], with the two functions above where it has
   [handler_metadata_eqb] and [code_metadata_eqb]. *)
Fixpoint expr_says_at_least (vm km : name_map) (e e' : expr) {struct e}
    : bool :=
  match e, e' with
  | Let x kind d body, Let x' kind' d' body' =>
    kind_eqb kind kind' && named_eqb vm d d'
    && expr_says_at_least ((x, x') :: vm) km body body'
  | Let_set_of_closures bound_vars decls slots body,
    Let_set_of_closures bound_vars' decls' slots' body' =>
    match bind_names bound_vars bound_vars' vm with
    | Some vm' =>
      names_eqb decls decls' && value_slots_eqb vm slots slots'
      && expr_says_at_least vm' km body body'
    | None => false
    end
  | Let_static bindings body, Let_static bindings' body' =>
    forall2b (binding_says_at_least vm) bindings bindings'
    && expr_says_at_least vm km body body'
  | Let_cont_non_recursive k h body, Let_cont_non_recursive k' h' body' =>
    handler_says_at_least vm km h h'
    && expr_says_at_least vm ((k, k') :: km) body body'
  | Let_cont_recursive handlers body, Let_cont_recursive handlers' body' =>
    match combine_names (map fst handlers) (map fst handlers') km with
    | Some km' =>
      forall2b (fun '(_, h) '(_, h') => handler_says_at_least vm km' h h')
        handlers handlers'
      && expr_says_at_least vm km' body body'
    | None => false
    end
  | Apply ap, Apply ap' => apply_eqb vm km ap ap'
  | Apply_cont ac, Apply_cont ac' => apply_cont_eqb vm km ac ac'
  | Switch scrutinee arms, Switch scrutinee' arms' =>
    simple_eqb vm scrutinee scrutinee'
    && forall2b
         (fun arm arm' =>
            Z.eqb (fst arm) (fst arm')
            && apply_cont_eqb vm km (snd arm) (snd arm'))
         arms arms'
  | Invalid, Invalid => true
  | _, _ => false
  end
with handler_says_at_least (vm km : name_map) (h h' : continuation_handler)
    {struct h} : bool :=
  match h, h' with
  | Handler params metadata handler, Handler params' metadata' handler' =>
    match bind_names params params' vm with
    | Some vm' =>
      handler_metadata_says_at_least metadata metadata'
      && expr_says_at_least vm' km handler handler'
    | None => false
    end
  end
with binding_says_at_least (vm : name_map)
    (binding binding' : static_binding) {struct binding} : bool :=
  match binding, binding' with
  | Bind_code id c, Bind_code id' c' =>
    Pos.eqb id id' && code_says_at_least c c'
  | Bind_deleted_code id, Bind_deleted_code id' => Pos.eqb id id'
  | Bind_symbol s const, Bind_symbol s' const' =>
    Pos.eqb s s' && static_const_eqb vm const const'
  | _, _ => false
  end
with code_says_at_least (c c' : code) {struct c} : bool :=
  match c, c' with
  | Code params my_closure ret exn metadata body,
    Code params' my_closure' ret' exn' metadata' body' =>
    match bind_names params params' [(my_closure, my_closure')] with
    | Some vm =>
      code_metadata_says_at_least metadata metadata'
      && expr_says_at_least vm [(ret, ret'); (exn, exn')] body body'
    | None => false
    end
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

(* Under all environments the second refines the first: [expr_refines]
   has the source first. *)
Definition expr_says_at_least_sound_statement : Prop :=
  ∀ e e' : expr, expr_says_at_least [] [] e e' = true -> expr_refines e e'.

(* What [expr_eqb] accepts, it accepts. *)
Definition expr_eqb_says_at_least_statement : Prop :=
  ∀ (vm km : name_map) (e e' : expr),
    expr_eqb vm km e e' = true -> expr_says_at_least vm km e e' = true.
