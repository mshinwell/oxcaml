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


(* Loading a field of a known block: a normalisation that refines.

   This file is to be reviewed: [load_known_blocks] and what it is made
   of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/, and the statement.

   Simplify replaces an immutable load by what the field holds where the
   type of the block says it
   ([Simplify_unary_primitive.simplify_immutable_block_load]), and
   simplifies [Is_int] and [Get_tag] of a known block. A unit, for example,
   loads the fields of its module from the block that the module body made.
   [load_known_blocks] does this from the term instead of types: it knows a
   variable bound by a [Let] to a [Make_block], which in the model is
   immutable and of values only, and a symbol bound by a [Let_static] to a
   [Static_const_block]. Where it replaces a primitive, the [Let] stays,
   and FlambdaAliasesSpec.follow_aliases can follow the alias.

   A load marked [Mutable] is left alone, as
   [Simplify_unary_primitive.simplify_mutable_block_load] leaves one whose
   argument is not a constant. The pass does not do what the flow analysis
   of Simplify does: for a [Make_block] that it unboxes
   ([Mutable_unboxing.blocks_to_unbox]), it replaces each load from the
   block recorded by [Flow_acc.record_let_binding], whatever its mark, by
   what the field holds at that point if the block has the field and it is
   of the kind of the load, and otherwise makes the load [Invalid].

   The result refines the term ([load_known_blocks_refines_statement]). It
   need not be equivalent to it: the load of a field of a static block that
   is not of kind [Value] is undefined, and the field itself is not. So the
   pass is for the term before Simplify. The README.md of
   middle_end/flambda2/rocq/ explains refinement and the term before. The
   proofs are in FlambdaBlockLoadProofs.v, which needs no review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaPrimitive FlambdaPrimitiveSpec FlambdaSemanticsSpec
  FlambdaNormaliseSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* What is known of a block: its tag and, of each field, what it holds if
   that is known. There is an entry for every field of the block, so the
   number of fields is known. *)
Definition known_block : Type := (Z * list (option simple))%type.

(* The variables and the symbols that are known to be blocks. A name may
   be listed more than once, and then all that is listed of it holds. *)
Record known_blocks : Type := Known_blocks {
  known_vars : list (variable * known_block);
  known_symbols : list (symbol * known_block)
}.

Definition no_blocks : known_blocks := Known_blocks [] [].

(* What is known of a field once [x] is bound again: nothing if it mentions
   [x]. *)
Definition forget_field (x : variable) (field : option simple)
    : option simple :=
  match field with
  | Some s => if var_in_simple x s then None else field
  | None => None
  end.

Definition forget_in_block (x : variable) (block : known_block)
    : known_block :=
  (fst block, map (forget_field x) (snd block)).

(* What is known once [x] is bound again: nothing of [x], nor of a field
   that mentions it. The rest stays known: a function inlined twice binds
   the same names twice, and the second copy reads the block the first made. *)
Definition forget_var (x : variable) (known : known_blocks) : known_blocks :=
  Known_blocks
    (map (fun entry => (fst entry, forget_in_block x (snd entry)))
       (filter (fun entry => negb (Pos.eqb x (fst entry)))
          (known_vars known)))
    (map (fun entry => (fst entry, forget_in_block x (snd entry)))
       (known_symbols known)).

(* [forget_var] of each of [xs], in order. *)
Fixpoint forget_vars (xs : list variable) (known : known_blocks)
    : known_blocks :=
  match xs with
  | [] => known
  | x :: xs => forget_vars xs (forget_var x known)
  end.

(* The block that [d] makes, if it is a [Make_block]. The model's
   [Make_block] makes an immutable block of values. *)
Definition block_made (d : named) : option known_block :=
  match d with
  | Prim (Variadic (Make_block (Block_kind_values tag))) fields =>
    Some (tag, map Some fields)
  | _ => None
  end.

(* What is known in the body of a [Let] of [x] to [d]: what [forget_var]
   leaves and, if [d] makes a block, that [x] is that block, with nothing
   known of its fields that mention the old [x]. *)
Definition known_under_let (known : known_blocks) (x : variable) (d : named)
    : known_blocks :=
  let known := forget_var x known in
  match block_made d with
  | Some block =>
    Known_blocks ((x, forget_in_block x block) :: known_vars known)
      (known_symbols known)
  | None => known
  end.

(* The block that a static binding binds a symbol to. *)
Definition static_block_made (binding : static_binding)
    : list (symbol * known_block) :=
  match binding with
  | Bind_symbol s (Static_const_block tag fields) =>
    [(s, (tag, map Some fields))]
  | _ => []
  end.

(* What is known in the body of a [Let_static]: what was known, and the
   blocks that it binds symbols to. *)
Definition known_under_statics (known : known_blocks)
    (bindings : list static_binding) : known_blocks :=
  Known_blocks (known_vars known)
    (flat_map static_block_made bindings ++ known_symbols known).

(* ======================================================================== *)
(* Loading from a known block                                               *)
(* ======================================================================== *)

Definition known_block_of (known : known_blocks) (s : simple)
    : option known_block :=
  match s with
  | Var x => lookup x (known_vars known)
  | Symbol sym => lookup sym (known_symbols known)
  | Const _ => None
  end.

(* An [Any_value] load gives the known contents of a field that the block
   has, where the tag and the size that the access kind gives, if any, are
   those of the block ([known_is]). An [Immediate] load gives nothing. *)
Definition field_loaded (kind : block_access_kind) (field : Z)
    (block : known_block) : option simple :=
  match kind with
  | Block_access_values tag size Any_value =>
    if known_is tag (fst block)
       && known_is size (Z.of_nat (length (snd block)))
       && (0 <=? field)%Z
    then
      match nth_error (snd block) (Z.to_nat field) with
      | Some (Some contents) => Some contents
      | Some None | None => None
      end
    else None
  | Block_access_values _ _ Immediate => None
  end.

(* What a unary primitive computes of a known block: a load not marked
   [Mutable], the field ([field_loaded]); [Is_int], the naked immediate 0;
   [Get_tag], the tag, a naked immediate. *)
Definition of_known_block (p : unary_primitive) (block : known_block)
    : option simple :=
  match p with
  | Block_load kind (Immutable | Immutable_unique) field =>
    field_loaded kind field block
  | Is_int _ => Some (Const (Naked_immediate 0))
  | Get_tag => Some (Const (Naked_immediate (fst block)))
  | _ => None
  end.

(* The unary primitive and its argument, if [p] is unary and [args] has
   exactly one element. *)
Definition unary_applied (p : prim) (args : list simple)
    : option (unary_primitive * simple) :=
  match p, args with
  | Unary p, [arg] => Some (p, arg)
  | _, _ => None
  end.

(* A primitive applied to a known block becomes what [of_known_block]
   computes of it, where that gives a result. *)
Definition load_known_named (known : known_blocks) (d : named) : named :=
  match d with
  | Prim p args =>
    match unary_applied p args with
    | Some (p, block) =>
      match known_block_of known block with
      | Some known_block =>
        match of_known_block p known_block with
        | Some result => Simple result
        | None => d
        end
      | None => d
      end
    | None => d
    end
  | _ => d
  end.

(* The pass, given what is known. The handler of a non-recursive
   continuation is rewritten with what is known where it is defined;
   recursive handlers and the bodies of code are left as they are. *)
Fixpoint load_blocks_knowing (known : known_blocks) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (load_known_named known d)
      (load_blocks_knowing (known_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (load_blocks_knowing (forget_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings
      (load_blocks_knowing (known_under_statics known bindings) body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (load_blocks_in_handler known h)
      (load_blocks_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive handlers (load_blocks_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with load_blocks_in_handler (known : known_blocks) (h : continuation_handler)
    : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (load_blocks_knowing (forget_vars params known) handler)
  end.

Definition load_known_blocks (e : expr) : expr :=
  load_blocks_knowing no_blocks e.

Definition load_known_blocks_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (load_known_blocks e).
