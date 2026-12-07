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


(* Unboxing the parameters of continuations whose arguments are known.
   The pass is a normalisation that refines.

   This file is to be reviewed: [unbox_known_params] and what it is made
   of, and the statement. The validation does not run [unbox_known_params]:
   it runs [unbox_variants_knowing] (FlambdaUnboxVariantsSpec.v), which is
   built in the same way and uses the definitions here.

   Simplify chooses what to unbox from the types of the parameters
   ([Unbox_continuation_params.make_decisions]) and can add a load at an
   application. This pass goes instead by the [Let]s of a unary primitive
   on a parameter at the head of the handler of a non-recursive
   [Let_cont]: while [may_take] and [extend_applications] allow it, the
   variable of such a [Let] becomes the last parameter, and each
   application of the continuation passes what [projection_of] finds. The
   parameter that was read stays. Simplify adds its new parameters in the
   reverse order of the fields ([Continuation_extra_params_and_args.add]),
   this pass in the order of the [Let]s. The pass unboxes continuations in
   the body of a recursive [Let_cont], but does not unbox its handlers or
   enter code bodies.

   The statement says that the result refines the term. The two need not
   be equivalent: a load of a field of a static block that is not of kind
   value is undefined, while an application may pass that field to a new
   parameter of the field's kind.

   The README.md of middle_end/flambda2/rocq/ explains normalisation and
   refinement. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaBlockLoadSpec
  FlambdaUnboxSpec FlambdaCseSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* The primitives by which a handler reads a parameter that Simplify may
   unbox: a load of a field not marked [Mutable], the two tests of a
   variant, and the unwrapping of a number. *)
Definition reads_a_box (p : unary_primitive) : bool :=
  match p with
  | Block_load _ (Immutable | Immutable_unique) _ | Is_int _ | Get_tag
  | Unbox_number _ | Untag_immediate =>
    true
  | Block_load _ Mutable _ | Is_null | Array_length _ | String_length
  | Opaque_identity _ | Unary_int_arith _ _ | Num_conv _ _ | Boolean_not
  | Box_number _ | Tag_immediate | Reinterpret_64_bit_word _ =>
    false
  end.

(* What is known in scope: the blocks and wrapped numbers that
   FlambdaBlockLoadSpec.v and FlambdaUnboxSpec.v track, and the reads of
   variables made by [Let]s in scope, as FlambdaCseSpec.v keeps them. *)
Record facts : Type := Facts {
  facts_blocks : known_blocks;
  facts_numbers : known_numbers;
  facts_reads : computed
}.

Definition no_facts : facts := Facts no_blocks no_numbers [].

(* The reads known in the body of a [Let] of [x] to [d]: those that do
   not mention [x], and the read that [d] makes, if [d] is a primitive
   that reads a box applied to a variable other than [x]. *)
Definition reads_under_let (known : computed) (x : variable) (d : named)
    : computed :=
  let known := forget_computed x known in
  match d with
  | Prim (Unary p) [Var y] =>
    if reads_a_box p && negb (Pos.eqb x y)
    then (x, (Unary p, [Var y])) :: known
    else known
  | _ => known
  end.

(* What is known in the body of a [Let], in the body of a [Let_static],
   and in a handler, whose parameters are binders. *)
Definition facts_under_let (known : facts) (x : variable) (d : named)
    : facts :=
  Facts (known_under_let (facts_blocks known) x d)
    (numbers_under_let (facts_numbers known) x d)
    (reads_under_let (facts_reads known) x d).

Definition facts_under_statics (known : facts)
    (bindings : list static_binding) : facts :=
  Facts (known_under_statics (facts_blocks known) bindings)
    (numbers_under_statics (facts_numbers known) bindings)
    (facts_reads known).

Definition facts_under_params (known : facts) (params : list variable)
    : facts :=
  Facts (forget_vars params (facts_blocks known))
    (forget_wrapped_vars params (facts_numbers known))
    (forget_computed_vars params (facts_reads known)).

(* ======================================================================== *)
(* What reading a box gives                                                 *)
(* ======================================================================== *)

(* What can replace the read of [arg] by [p], if [p] reads a box and the
   term shows it: it folds a constant, uses facts about a block or wrapped
   number, or reuses a variable bound to the same read. *)
Definition projection_of (known : facts) (p : unary_primitive)
    (arg : simple) : option simple :=
  if reads_a_box p
  then
    let d := Prim (Unary p) [arg] in
    match fold_named d with
    | Simple s => Some s
    | _ =>
      match load_known_named (facts_blocks known) d with
      | Simple s => Some s
      | _ =>
        match unbox_known_named (facts_numbers known) d with
        | Simple s => Some s
        | _ =>
          option_map Var (computed_by (facts_reads known) (Unary p) [arg])
        end
      end
    end
  else None.

(* ======================================================================== *)
(* One more argument at every application                                   *)
(* ======================================================================== *)

(* The arguments of an application with one more at the end: what [p]
   gives of the argument at position [i], if that is known. *)
Definition extend_args (known : facts) (i : nat) (p : unary_primitive)
    (args : list simple) : option (list simple) :=
  let* arg := nth_error args i in
  let* projection := projection_of known p arg in
  Some (args ++ [projection]).

(* An application, with one more argument if it is of [k]. Its trap
   action stays. *)
Definition extend_apply_cont (known : facts) (k : continuation) (i : nat)
    (p : unary_primitive) (ac : apply_cont) : option apply_cont :=
  if Pos.eqb (ac_continuation ac) k
  then
    let* args := extend_args known i p (ac_args ac) in
    Some (Apply_cont_expr (ac_continuation ac) args (ac_trap_action ac))
  else Some ac.

Fixpoint extend_arms (known : facts) (k : continuation) (i : nat)
    (p : unary_primitive) (arms : list (Z * apply_cont))
    : option (list (Z * apply_cont)) :=
  match arms with
  | [] => Some []
  | (discriminant, ac) :: arms =>
    let* ac := extend_apply_cont known k i p ac in
    let* arms := extend_arms known k i p arms in
    Some ((discriminant, ac) :: arms)
  end.

(* The values of the list, if none of them is [None]. *)
Fixpoint all_some {A : Type} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | a :: l =>
    let* a := a in
    let* l := all_some l in
    Some (a :: l)
  end.

(* Each application of the outer [k] extended by [extend_args], stopping
   where [k] is bound again; [None] if [extend_args] fails at one, if an
   [Apply] returns or raises to that [k], or at a [Let_set_of_closures]. *)
Fixpoint extend_applications (known : facts) (k : continuation) (i : nat)
    (p : unary_primitive) (e : expr) : option expr :=
  match e with
  | Let x kind d body =>
    let* body :=
      extend_applications (facts_under_let known x d) k i p body
    in
    Some (Let x kind d body)
  | Let_set_of_closures _ _ _ _ => None
  | Let_static bindings body =>
    let* body :=
      extend_applications (facts_under_statics known bindings) k i p body
    in
    Some (Let_static bindings body)
  | Let_cont_non_recursive k' h body =>
    let* h := extend_in_handler known k i p h in
    if Pos.eqb k' k then Some (Let_cont_non_recursive k' h body)
    else
      let* body := extend_applications known k i p body in
      Some (Let_cont_non_recursive k' h body)
  | Let_cont_recursive handlers body =>
    if is_bound k handlers then Some e
    else
      let* handlers :=
        all_some
          (map
             (fun '(k', h) =>
                let* h := extend_in_handler known k i p h in
                Some (k', h))
             handlers)
      in
      let* body := extend_applications known k i p body in
      Some (Let_cont_recursive handlers body)
  | Apply ap =>
    if Pos.eqb (ap_continuation ap) k || Pos.eqb (ap_exn_continuation ap) k
    then None
    else Some e
  | Apply_cont ac =>
    let* ac := extend_apply_cont known k i p ac in
    Some (Apply_cont ac)
  | Switch scrutinee arms =>
    let* arms := extend_arms known k i p arms in
    Some (Switch scrutinee arms)
  | Invalid => Some e
  end
with extend_in_handler (known : facts) (k : continuation) (i : nat)
    (p : unary_primitive) (h : continuation_handler)
    : option continuation_handler :=
  match h with
  | Handler params metadata handler =>
    let* handler :=
      extend_applications (facts_under_params known params) k i p handler
    in
    Some (Handler params metadata handler)
  end.

(* ======================================================================== *)
(* One more argument at every application, by a function of the arguments   *)
(* ======================================================================== *)

(* [extend_applications] with the new arguments given by [extend] in the
   place of [extend_args]. FlambdaUnboxVariantsSpec.v uses it. *)
Definition extend_apply_cont_by
    (extend : facts -> list simple -> option (list simple)) (known : facts)
    (k : continuation) (ac : apply_cont) : option apply_cont :=
  if Pos.eqb (ac_continuation ac) k
  then
    let* args := extend known (ac_args ac) in
    Some (Apply_cont_expr (ac_continuation ac) args (ac_trap_action ac))
  else Some ac.

Fixpoint extend_arms_by
    (extend : facts -> list simple -> option (list simple)) (known : facts)
    (k : continuation) (arms : list (Z * apply_cont))
    : option (list (Z * apply_cont)) :=
  match arms with
  | [] => Some []
  | (discriminant, ac) :: arms =>
    let* ac := extend_apply_cont_by extend known k ac in
    let* arms := extend_arms_by extend known k arms in
    Some ((discriminant, ac) :: arms)
  end.

Fixpoint extend_applications_by
    (extend : facts -> list simple -> option (list simple)) (known : facts)
    (k : continuation) (e : expr) : option expr :=
  match e with
  | Let x kind d body =>
    let* body :=
      extend_applications_by extend (facts_under_let known x d) k body
    in
    Some (Let x kind d body)
  | Let_set_of_closures _ _ _ _ => None
  | Let_static bindings body =>
    let* body :=
      extend_applications_by extend (facts_under_statics known bindings) k
        body
    in
    Some (Let_static bindings body)
  | Let_cont_non_recursive k' h body =>
    let* h := extend_in_handler_by extend known k h in
    if Pos.eqb k' k then Some (Let_cont_non_recursive k' h body)
    else
      let* body := extend_applications_by extend known k body in
      Some (Let_cont_non_recursive k' h body)
  | Let_cont_recursive handlers body =>
    if is_bound k handlers then Some e
    else
      let* handlers :=
        all_some
          (map
             (fun '(k', h) =>
                let* h := extend_in_handler_by extend known k h in
                Some (k', h))
             handlers)
      in
      let* body := extend_applications_by extend known k body in
      Some (Let_cont_recursive handlers body)
  | Apply ap =>
    if Pos.eqb (ap_continuation ap) k || Pos.eqb (ap_exn_continuation ap) k
    then None
    else Some e
  | Apply_cont ac =>
    let* ac := extend_apply_cont_by extend known k ac in
    Some (Apply_cont ac)
  | Switch scrutinee arms =>
    let* arms := extend_arms_by extend known k arms in
    Some (Switch scrutinee arms)
  | Invalid => Some e
  end
with extend_in_handler_by
    (extend : facts -> list simple -> option (list simple)) (known : facts)
    (k : continuation) (h : continuation_handler)
    : option continuation_handler :=
  match h with
  | Handler params metadata handler =>
    let* handler :=
      extend_applications_by extend (facts_under_params known params) k
        handler
    in
    Some (Handler params metadata handler)
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The position of [x] in [xs], counting from 0. *)
Fixpoint position (x : variable) (xs : list variable) : option nat :=
  match xs with
  | [] => None
  | y :: xs => if Pos.eqb x y then Some 0 else option_map S (position x xs)
  end.

(* Whether a handler with these parameters may take [f] as a new one: it
   is not an exception handler, its parameters are distinct and as many
   as its kinds, and [f] is not one of them. *)
Definition may_take (params : list variable) (metadata : handler_metadata)
    (f : variable) : bool :=
  negb (hm_is_exn_handler metadata)
  && distinct params
  && Nat.eqb (length (hm_params_kinds metadata)) (length params)
  && negb (among f params).

(* The metadata of a handler given a last parameter of kind [kind]; it is
   not an exception handler. Subkinds are kept for the old parameters only,
   so the new one has none (decision D25: they are tested at applications). *)
Definition with_one_more (metadata : handler_metadata) (kind : flambda_kind)
    : handler_metadata :=
  {| hm_params_kinds := hm_params_kinds metadata ++ [kind];
     hm_params_subkinds :=
       firstn (length (hm_params_kinds metadata))
         (hm_params_subkinds metadata);
     hm_is_exn_handler := false |}.

(* The [Let_cont] of [k], with each leading [Let] of a unary primitive on
   a parameter made the last parameter while [may_take] and
   [extend_applications] succeed. Only an application of [k] in [body]
   needs the primitive to read a box. *)
Fixpoint unbox_heads (known : facts) (k : continuation)
    (params : list variable) (metadata : handler_metadata)
    (handler body : expr) : expr :=
  match handler with
  | Let f kind (Prim (Unary p) [Var x]) rest =>
    match
      (if may_take params metadata f then position x params else None)
    with
    | Some i =>
      match extend_applications known k i p body with
      | Some body =>
        unbox_heads known k (params ++ [f]) (with_one_more metadata kind)
          rest body
      | None => Let_cont_non_recursive k (Handler params metadata handler) body
      end
    | None => Let_cont_non_recursive k (Handler params metadata handler) body
    end
  | _ => Let_cont_non_recursive k (Handler params metadata handler) body
  end.

Fixpoint unbox_params_knowing (known : facts) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (unbox_params_knowing (facts_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (unbox_params_knowing (facts_under_params known xs) body)
  | Let_static bindings body =>
    Let_static bindings
      (unbox_params_knowing (facts_under_statics known bindings) body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    unbox_heads known k params metadata
      (unbox_params_knowing (facts_under_params known params) handler)
      (unbox_params_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (unbox_params_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition unbox_known_params (e : expr) : expr :=
  unbox_params_knowing no_facts e.

Definition unbox_known_params_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (unbox_known_params e).
