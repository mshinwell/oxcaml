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


(* Unboxing continuation parameters that a handler reads under a test.
   It is a normalisation that refines.

   This file is to be reviewed: [unbox_variant_params] and what it is
   made of, and the statement. The validation runs the pass in the
   first phase of its normalisation of the term before
   (FlambdaValidateSpec.normalise_expr_params).

   The pass is made as FlambdaUnboxParamsSpec.unbox_known_params is,
   with four differences that the handler of a variant needs. The [Let]
   that reads a parameter need not be the first thing in the handler,
   and [next_read] chooses the read to try. For a read below the head,
   [extend_args_certain] gives a constant, as
   [Unboxing_epa.compute_extra_args_for_variant] does, where the tests
   of the box show that the application does not come to the read, or
   where [no_value_on] shows that the primitive has no value on the
   argument. A load stops the pass where the applications that may come
   to it give blocks of two known tags ([loads_of_two_tags]). Other
   reads of the same parameter by the same primitive are shared where
   [shares_reads] allows it. The pass stops at the first read that it
   cannot make a parameter.

   The result refines the term under all environments
   ([unbox_variant_params_refines_statement]): the pass is for the term
   before Simplify. FlambdaUnboxVariantsRenameSpec.v states that it
   commutes with renaming and keeps scope. The README.md of
   middle_end/flambda2/rocq/ explains these terms. The proofs, in
   FlambdaUnboxVariantsProofs.v, need no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaPrimitiveSpec FlambdaSemanticsSpec
  FlambdaNormaliseSpec FlambdaBlockLoadSpec FlambdaUnboxSpec
  FlambdaUnusedContsSpec FlambdaCompareSpec FlambdaUnboxParamsSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* The argument for a parameter that is read under a test                   *)
(* ======================================================================== *)

(* The constant given in the place of a read: 0 at the kind of naked
   immediates for [Get_tag], [Is_int], and the untagging of a box that
   the handler also tests by [Is_int] ([variant]); otherwise [poison] of
   the kind given. Simplify gives the same in
   [Unboxing_epa.compute_extra_args_for_variant] ([Tag.Scannable.zero],
   [extra_arg_for_is_int], [extra_arg_for_ctor],
   [access_kind_and_poison_const], [Unboxers.Immediate]). *)
Definition dummy_of (variant : bool) (p : unary_primitive)
    (kind : flambda_kind) : const :=
  match p with
  | Get_tag | Is_int _ =>
    if kind_eqb kind (Naked_number Kind_naked_immediate)
    then Naked_immediate 0
    else Poison kind
  | Untag_immediate =>
    if variant && kind_eqb kind (Naked_number Kind_naked_immediate)
    then Naked_immediate 0
    else Poison kind
  | _ => Poison kind
  end.

(* Whether the term shows that the primitive has no value on the
   argument: a load or [Get_tag] of a constant, or the untagging of a
   symbol or of a variable that a [Let] in scope made a block. *)
Definition no_value_on (known : facts) (p : unary_primitive) (arg : simple)
    : bool :=
  match p, arg with
  | (Block_load _ _ _ | Get_tag), Const _ => true
  | Untag_immediate, Var y => is_bound y (known_vars (facts_blocks known))
  | Untag_immediate, Symbol _ => true
  | _, _ => false
  end.

(* The field that a load not marked [Mutable] reads, at the kind of
   values, of a block that a [Let] in scope made. A static block is not
   used, as nothing tests the kinds of its fields. *)
Definition made_field (known : facts) (p : unary_primitive)
    (kind : flambda_kind) (arg : simple) : option simple :=
  match p, arg with
  | Block_load access (Immutable | Immutable_unique) field, Var y =>
    let* block := lookup y (known_vars (facts_blocks known)) in
    let* contents := field_loaded access field block in
    if kind_eqb kind Value then Some contents else None
  | _, _ => None
  end.

(* The number in a box that a [Let] in scope made, for its unboxing at
   the kind of the number, or the number that a [Let] in scope tagged,
   for its untagging at the kind of naked immediates. *)
Definition made_number (known : facts) (p : unary_primitive)
    (kind : flambda_kind) (arg : simple) : option simple :=
  match p, arg with
  | Unbox_number boxed, Var y =>
    let* contents := unwrapped (facts_numbers known) (Boxed boxed) (Var y) in
    if kind_eqb kind (unboxed_kind boxed) then Some contents else None
  | Untag_immediate, Var y =>
    let* contents := unwrapped (facts_numbers known) Tagged (Var y) in
    if kind_eqb kind (Naked_number Kind_naked_immediate)
    then Some contents
    else None
  | _, _ => None
  end.

(* What the primitive certainly gives of the argument, at the kind
   given: a constant of that kind from [projection_of], or else what
   [made_field] or [made_number] gives. *)
Definition certain_projection (known : facts) (p : unary_primitive)
    (kind : flambda_kind) (arg : simple) : option simple :=
  match projection_of known p arg with
  | Some (Const c) =>
    if kind_eqb (kind_of_const c) kind then Some (Const c) else None
  | Some (Var _ | Symbol _) | None =>
    match made_field known p kind arg with
    | Some contents => Some contents
    | None => made_number known p kind arg
    end
  end.

(* The parameters that an application gives a constant naked immediate,
   with that number. *)
Fixpoint known_immediates (params : list variable) (args : list simple)
    : list (variable * Z) :=
  match params, args with
  | param :: params, Const (Naked_immediate i) :: args =>
    (param, i) :: known_immediates params args
  | _ :: params, _ :: args => known_immediates params args
  | _, _ => []
  end.

(* What is known of the variables that [bound] does not bind again. *)
Definition forget_immediates (bound : list variable)
    (consts : list (variable * Z)) : list (variable * Z) :=
  filter (fun entry => negb (among (fst entry) bound)) consts.

(* The expression with a [Switch] on a variable whose number is known
   replaced by its arm for that number, if it has one. The handlers of
   a recursive [Let_cont] are left as they are. *)
Fixpoint take_arms (consts : list (variable * Z)) (e : expr) : expr :=
  match e with
  | Let y kind d body =>
    Let y kind d (take_arms (forget_immediates [y] consts) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (take_arms (forget_immediates xs consts) body)
  | Let_static bindings body => Let_static bindings (take_arms consts body)
  | Let_cont_non_recursive k (Handler handler_params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler handler_params metadata
         (take_arms (forget_immediates handler_params consts) handler))
      (take_arms consts body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (take_arms consts body)
  | Switch (Var t) arms =>
    match lookup t consts with
    | Some i =>
      match find_arm i arms with
      | Some ac => Apply_cont ac
      | None => e
      end
    | None => e
    end
  | Switch (Symbol _ | Const _) _ | Apply _ | Apply_cont _ | Invalid => e
  end.

(* Whether the numbers [consts] that an application gives show that it
   does not come to a read: [expr_eqb] accepts the handler and the
   handler without the read once [take_arms] and [remove_unused_conts]
   have run on both. *)
Definition never_reads (consts : list (variable * Z))
    (handler without : expr) : bool :=
  expr_eqb [] []
    (remove_unused_conts (take_arms consts handler))
    (remove_unused_conts (take_arms consts without)).

(* What is known of the variables [tests], and of no other. *)
Definition only_of (tests : list variable) (consts : list (variable * Z))
    : list (variable * Z) :=
  filter (fun entry => among (fst entry) tests) consts.

(* The arguments of an application with one more, the last: the
   constant of [dummy_of] if [never_reads] holds by the numbers given to
   [tests]; otherwise [certain_projection] of the argument at position
   [i]; or else that constant again, if [no_value_on] holds. *)
Definition extend_args_certain (variant : bool)
    (tests params : list variable) (handler without : expr) (known : facts)
    (i : nat) (p : unary_primitive) (kind : flambda_kind)
    (args : list simple) : option (list simple) :=
  let* arg := nth_error args i in
  if never_reads (only_of tests (known_immediates params args)) handler
       without
  then Some (args ++ [Const (dummy_of variant p kind)])
  else
    match certain_projection known p kind arg with
    | Some projection => Some (args ++ [projection])
    | None =>
      if no_value_on known p arg
      then Some (args ++ [Const (dummy_of variant p kind)])
      else None
    end.

(* ======================================================================== *)
(* The first read of a parameter                                            *)
(* ======================================================================== *)

(* A [Let] that reads a box: its variable and its kind, the primitive,
   the position of the parameter read, and the expression without the
   [Let]. *)
Record read : Type := Read {
  read_variable : variable;
  read_kind : flambda_kind;
  read_primitive : unary_primitive;
  read_position : nat;
  read_without : expr
}.

(* The sorts of reads, in the order in which [next_read] takes them;
   [reads_any] takes every sort. *)
Definition reads_tag (p : unary_primitive) : bool :=
  match p with
  | Get_tag => true
  | _ => false
  end.

Definition reads_constant_constructor (p : unary_primitive) : bool :=
  match p with
  | Untag_immediate => true
  | _ => false
  end.

Definition reads_is_int (p : unary_primitive) : bool :=
  match p with
  | Is_int _ => true
  | _ => false
  end.

Definition reads_contents (p : unary_primitive) : bool :=
  match p with
  | Block_load _ _ _ | Unbox_number _ => true
  | _ => false
  end.

Definition reads_any (p : unary_primitive) : bool := true.

(* The primitive and the position of the parameter, where a [Let] of [f]
   to [d] reads a parameter by a primitive of [reads_a_box] that is
   [wanted], and neither that parameter nor [f] is in [bound]. *)
Definition param_read (wanted : unary_primitive -> bool)
    (params bound : list variable) (f : variable) (d : named)
    : option (unary_primitive * nat) :=
  match d with
  | Prim (Unary p) [Var x] =>
    if wanted p && reads_a_box p && negb (among x bound)
       && negb (among f bound)
    then option_map (fun i => (p, i)) (position x params)
    else None
  | _ => None
  end.

(* The [Let] that the expression begins with, if it reads a
   parameter. *)
Definition head_read (params : list variable) (e : expr) : option read :=
  match e with
  | Let f kind d rest =>
    let* '(p, i) := param_read reads_any params [] f d in
    Some (Read f kind p i rest)
  | _ => None
  end.

(* The variable that a load reads, and the field. *)
Definition load_read (d : named) : option (variable * Z) :=
  match d with
  | Prim (Unary (Block_load _ _ field)) [Var x] => Some (x, field)
  | _ => None
  end.

(* Whether a primitive is a load of a field greater than [field]. *)
Definition loads_above (field : Z) (p : unary_primitive) : bool :=
  match p with
  | Block_load _ _ field' => (field <? field')%Z
  | _ => false
  end.

(* The first [Let] that reads a parameter by a [wanted] primitive,
   going down through the bodies of [Let]s and the bodies, then the
   handlers, of non-recursive [Let_cont]s; [bound] is what the binders
   on the way bind. Below a load, a load of the same parameter at a
   greater field is taken in its place, and so on down. As the front
   end puts the continuation of the first arm of a match outermost and
   loads the fields of a constructor from the first, the fields come in
   Simplify's order: of the last tag and the last field first. *)
Fixpoint first_read (wanted : unary_primitive -> bool)
    (params bound : list variable) (e : expr) : option read :=
  match e with
  | Let y kind d body =>
    match param_read wanted params bound y d with
    | Some (p, i) =>
      match
        (let* '(x, field) := load_read d in
         first_read (loads_above field) [x] (y :: bound) body)
      with
      | Some r =>
        Some
          (Read (read_variable r) (read_kind r) (read_primitive r) i
             (Let y kind d (read_without r)))
      | None => Some (Read y kind p i body)
      end
    | None =>
      let* r := first_read wanted params (y :: bound) body in
      Some
        (Read (read_variable r) (read_kind r) (read_primitive r)
           (read_position r) (Let y kind d (read_without r)))
    end
  | Let_cont_non_recursive k (Handler handler_params metadata handler) body =>
    match first_read wanted params bound body with
    | Some r =>
      Some
        (Read (read_variable r) (read_kind r) (read_primitive r)
           (read_position r)
           (Let_cont_non_recursive k
              (Handler handler_params metadata handler) (read_without r)))
    | None =>
      let* r :=
        first_read wanted params (handler_params ++ bound) handler
      in
      Some
        (Read (read_variable r) (read_kind r) (read_primitive r)
           (read_position r)
           (Let_cont_non_recursive k
              (Handler handler_params metadata (read_without r)) body))
    end
  | Let_set_of_closures _ _ _ _ | Let_static _ _ | Let_cont_recursive _ _
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid =>
    None
  end.

(* The read to try next: the first [Get_tag] that [first_read] finds,
   else the first [Untag_immediate], else [Is_int], else a load or an
   unboxing. That is the order of Simplify's new parameters for a
   variant ([Unboxing_epa.add_extra_params_and_args]). *)
Definition next_read (params : list variable) (handler : expr)
    : option read :=
  match first_read reads_tag params [] handler with
  | Some r => Some r
  | None =>
    match first_read reads_constant_constructor params [] handler with
    | Some r => Some r
    | None =>
      match first_read reads_is_int params [] handler with
      | Some r => Some r
      | None => first_read reads_contents params [] handler
      end
    end
  end.

(* A bound on the number of reads that [unbox_reads] makes parameters,
   no smaller than the number of [Let]s that [first_read] may come to. *)
Fixpoint lets_in (e : expr) : nat :=
  match e with
  | Let _ _ _ body | Let_set_of_closures _ _ _ body => S (lets_in body)
  | Let_cont_non_recursive _ (Handler _ _ handler) body =>
    lets_in handler + lets_in body
  | Let_static _ _ | Let_cont_recursive _ _ | Apply _ | Apply_cont _
  | Switch _ _ | Invalid =>
    0
  end.

(* ======================================================================== *)
(* The pass                                                                 *)
(* ======================================================================== *)

(* The parameters with the variable of the read added last, the metadata
   with its kind, the handler without the read, and [body] with the
   applications of [k] extended by [extend]; nothing unless [may_take]
   allows the variable, it is not free in the handler, and every
   extension succeeds (FlambdaUnboxParamsSpec.extend_applications_by). *)
Definition unbox_read
    (extend : facts -> list simple -> option (list simple)) (known : facts)
    (k : continuation) (params : list variable) (metadata : handler_metadata)
    (handler body : expr) (r : read)
    : option (list variable * handler_metadata * expr * expr) :=
  if may_take params metadata (read_variable r)
     && negb (var_free_b (read_variable r) handler)
  then
    let* body := extend_applications_by extend known k body in
    Some
      (params ++ [read_variable r], with_one_more metadata (read_kind r),
       read_without r, body)
  else None.

(* Whether the handler reads [Is_int] of the parameter at position
   [i]. *)
Definition tested_is_int (params : list variable) (i : nat) (handler : expr)
    : bool :=
  match nth_error params i with
  | Some param => is_some (first_read reads_is_int [param] [] handler)
  | None => false
  end.

(* The reads that are tests of a box. *)
Definition reads_test (p : unary_primitive) : bool :=
  reads_tag p || reads_constant_constructor p || reads_is_int p.

(* The positions of the parameter at position [i] and of the parameters
   that it was read from, as [above] records them for each parameter
   that the pass made. *)
Fixpoint boxes_of (i : nat) (above : list (nat * list nat)) : list nat :=
  match above with
  | [] => [i]
  | (j, boxes) :: above => if Nat.eqb i j then boxes else boxes_of i above
  end.

(* The parameters that the pass made from a test of the parameter at
   position [i], or of one that it was read from; [made] gives each
   with the position that it read. [never_reads] uses only these, as
   Simplify gives a field wherever its block is there. *)
Definition tests_of (i : nat) (made : list (variable * nat))
    (above : list (nat * list nat)) : list variable :=
  map fst
    (filter (fun entry => existsb (Nat.eqb (snd entry)) (boxes_of i above))
       made).

(* The numbers that [tag_of] gives at the applications of [k] in an
   expression, with what is known at each: those that
   FlambdaUnboxParamsSpec.extend_applications_by extends, and those
   under a binding of a set of closures, where it gives nothing. *)
Definition tags_at_apply_cont (tag_of : facts -> list simple -> list Z)
    (known : facts) (k : continuation) (ac : apply_cont) : list Z :=
  if Pos.eqb (ac_continuation ac) k then tag_of known (ac_args ac) else [].

Fixpoint tags_given (tag_of : facts -> list simple -> list Z) (known : facts)
    (k : continuation) (e : expr) : list Z :=
  match e with
  | Let x _ d body => tags_given tag_of (facts_under_let known x d) k body
  | Let_set_of_closures xs _ _ body =>
    tags_given tag_of (facts_under_params known xs) k body
  | Let_static bindings body =>
    tags_given tag_of (facts_under_statics known bindings) k body
  | Let_cont_non_recursive k' h body =>
    tags_given_in_handler tag_of known k h
    ++ (if Pos.eqb k' k then [] else tags_given tag_of known k body)
  | Let_cont_recursive handlers body =>
    if is_bound k handlers then []
    else
      flat_map (fun '(_, h) => tags_given_in_handler tag_of known k h)
        handlers
      ++ tags_given tag_of known k body
  | Apply_cont ac => tags_at_apply_cont tag_of known k ac
  | Switch _ arms =>
    flat_map (fun '(_, ac) => tags_at_apply_cont tag_of known k ac) arms
  | Apply _ | Invalid => []
  end
with tags_given_in_handler (tag_of : facts -> list simple -> list Z)
    (known : facts) (k : continuation) (h : continuation_handler) : list Z :=
  match h with
  | Handler params _ handler =>
    tags_given tag_of (facts_under_params known params) k handler
  end.

(* The tag of the block that the argument at position [i] is known to
   be (FlambdaBlockLoadSpec.known_block_of), as a list; none if no block
   is known or if [never_reads] shows that the application does not
   come to the read. *)
Definition tag_read (tests params : list variable) (handler without : expr)
    (i : nat) (known : facts) (args : list simple) : list Z :=
  match nth_error args i with
  | Some arg =>
    if never_reads (only_of tests (known_immediates params args)) handler
         without
    then []
    else
      match known_block_of (facts_blocks known) arg with
      | Some block => [fst block]
      | None => []
      end
  | None => []
  end.

(* Whether the numbers are all the same. *)
Definition all_same (tags : list Z) : bool :=
  match tags with
  | [] => true
  | tag :: tags => forallb (Z.eqb tag) tags
  end.

(* The reads that are loads of a field of a block. *)
Definition reads_field (p : unary_primitive) : bool :=
  match p with
  | Block_load _ _ _ => true
  | _ => false
  end.

(* Whether the read is a load to which blocks of more than one tag may
   come, by [tag_read] at the applications of [k] in [body]. Simplify
   makes the parameters for the fields of a variant tag by tag
   ([fields_by_tag] of [Unboxing_types.decision]), and replaces a load
   by one of them only where the tag is known
   ([Build_unboxing_denv.denv_of_decision],
   [simplify_immutable_block_load]). *)
Definition loads_of_two_tags (known : facts) (k : continuation)
    (tests params : list variable) (handler body : expr) (r : read) : bool :=
  reads_field (read_primitive r)
  && negb
       (all_same
          (tags_given
             (tag_read tests params handler (read_without r)
                (read_position r))
             known k body)).

(* Whether [d] is the primitive [p] applied to [x]. *)
Definition reads_same (p : unary_primitive) (x : variable) (d : named)
    : bool :=
  match d with
  | Prim (Unary p') [Var x'] =>
    prim_eqb (Unary p') (Unary p) && Pos.eqb x' x
  | _ => false
  end.

(* [d] with [f] in the place of its argument, if [d] is a unary
   primitive applied to one of the variables [same]. *)
Definition read_of_same (f : variable) (same : list variable) (d : named)
    : named :=
  match d with
  | Prim (Unary p') [Var z] =>
    if among z same then Prim (Unary p') [Var f] else d
  | _ => d
  end.

(* The expression with every [Let] of a variable to [p] applied to [x]
   made a [Let] of that variable to [f], going down through the bodies
   of [Let]s and of bindings of sets of closures, and through the
   handlers and bodies of non-recursive [Let_cont]s, until [x] or [f]
   is bound again. [same] is the variables so bound that are in scope:
   a unary primitive or a [Switch] on one of them is made one on [f]. *)
Fixpoint share_reads (p : unary_primitive) (x f : variable)
    (same : list variable) (e : expr) : expr :=
  match e with
  | Let y kind d body =>
    let d := read_of_same f same d in
    let shared := reads_same p x d in
    Let y kind (if shared then Simple (Var f) else d)
      (if Pos.eqb y x || Pos.eqb y f
       then body
       else
         share_reads p x f
           (if shared then y :: same else without [y] same) body)
  | Let_set_of_closures ys decls slots body =>
    Let_set_of_closures ys decls slots
      (if among x ys || among f ys
       then body
       else share_reads p x f (without ys same) body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    Let_cont_non_recursive k
      (Handler params metadata
         (if among x params || among f params
          then handler
          else share_reads p x f (without params same) handler))
      (share_reads p x f same body)
  | Switch (Var z) arms =>
    if among z same then Switch (Var f) arms else e
  | Switch (Symbol _ | Const _) _ | Let_static _ _ | Let_cont_recursive _ _
  | Apply _ | Apply_cont _ | Invalid =>
    e
  end.

(* The read with, if [share] holds, the other reads of the same
   parameter by the same primitive in the rest of the handler made
   [Let]s of its variable ([share_reads]): Simplify has one parameter
   for what a handler reads in several places. *)
Definition with_reads_shared (share : bool) (params : list variable)
    (r : read) : read :=
  if share
  then
    match nth_error params (read_position r) with
    | Some x =>
      Read (read_variable r) (read_kind r) (read_primitive r)
        (read_position r)
        (share_reads (read_primitive r) x (read_variable r) []
           (read_without r))
    | None => r
    end
  else r.

(* Whether the other reads of the same parameter by the same primitive
   are shared with the read: unless, with them shared, the read is a
   load of which [loads_of_two_tags] holds, as Simplify's parameters
   for the fields of one tag are not those of another. Loads of which
   no tag, or one, is known are shared. *)
Definition shares_reads (known : facts) (k : continuation)
    (tests params : list variable) (handler body : expr) (r : read) : bool :=
  negb
    (loads_of_two_tags known k tests params handler body
       (with_reads_shared true params r)).

(* The [Let_cont] of [k] with the reads of its parameters made
   parameters in the order of [next_read], shared where [shares_reads]
   says so, until a load of which [loads_of_two_tags] holds or a read
   that [unbox_read] cannot make a parameter. A read at the head of the
   handler gets the arguments of FlambdaUnboxParamsSpec.extend_args, and
   any other those of [extend_args_certain]. [made] and [above] keep,
   for [tests_of], the tests made so far and where each parameter was
   read from. *)
(* CR-someday mshinwell: [unbox_reads] stops at a read that it cannot make a
   parameter, though a later read in the order of [next_read], such as a head
   load, could be made one. *)
Fixpoint unbox_reads (fuel : nat) (known : facts) (k : continuation)
    (made : list (variable * nat)) (above : list (nat * list nat))
    (params : list variable) (metadata : handler_metadata)
    (handler body : expr) : expr :=
  let unchanged :=
    Let_cont_non_recursive k (Handler params metadata handler) body
  in
  match fuel with
  | 0 => unchanged
  | S fuel =>
    let certain (r : read) :=
      unbox_read
        (fun known =>
           extend_args_certain
             (tested_is_int params (read_position r) handler)
             (tests_of (read_position r) made above)
             params handler (read_without r) known
             (read_position r) (read_primitive r) (read_kind r))
        known k params metadata handler body r
    in
    match
      option_map
        (fun found =>
           (shares_reads known k (tests_of (read_position found) made above)
              params handler body found,
            found))
        (next_read params handler)
    with
    | Some (share, found) =>
      let r := with_reads_shared share params found in
      if loads_of_two_tags known k (tests_of (read_position r) made above)
           params handler body r
      then unchanged
      else
        let step :=
          match head_read params handler with
          | Some head =>
            if Pos.eqb (read_variable head) (read_variable r)
            then
              unbox_read
                (fun known =>
                   extend_args known (read_position head)
                     (read_primitive head))
                known k params metadata handler body
                (with_reads_shared share params head)
            else certain r
          | None => certain r
          end
        in
        match step with
        | Some (params', metadata, handler, body) =>
          unbox_reads fuel known k
            (if reads_test (read_primitive r)
             then (read_variable r, read_position r) :: made
             else made)
            ((length params,
              length params :: boxes_of (read_position r) above)
             :: above)
            params' metadata handler body
        | None => unchanged
        end
    | None => unchanged
    end
  end.

Fixpoint unbox_variants_knowing (known : facts) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind d (unbox_variants_knowing (facts_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (unbox_variants_knowing (facts_under_params known xs) body)
  | Let_static bindings body =>
    Let_static bindings
      (unbox_variants_knowing (facts_under_statics known bindings) body)
  | Let_cont_non_recursive k (Handler params metadata handler) body =>
    let handler :=
      unbox_variants_knowing (facts_under_params known params) handler
    in
    unbox_reads (lets_in handler) known k [] [] params metadata handler
      (unbox_variants_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (unbox_variants_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end.

Definition unbox_variant_params (e : expr) : expr :=
  unbox_variants_knowing no_facts e.

Definition unbox_variant_params_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (unbox_variant_params e).
