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

(* Common subexpression elimination: a normalisation that refines.

   This file is to be reviewed: [share_known_primitives] and what it is
   made of, which are extracted and run by the validation of
   middle_end/flambda2/tests/semantics/; what it means for what the
   pass knows to hold ([all_computed], [all_computed_or_made]); the
   action of a renaming on what the pass knows ([rename_computed]);
   and the statements.

   [share_known_primitives] records each [Let] of a variable to a primitive
   in [shareable] whose arguments do not mention that variable ([computed]).
   A later [Let] of the same primitive on the same arguments becomes a [Let]
   of that variable ([share_named]). Simplify shares the primitives that
   [Flambda_primitive.Eligible_for_cse] accepts ([Simplify_primitive]).
   What mentions a variable is forgotten under a binder of it. Every
   handler, recursive or not, is entered with what is known where its
   continuation is bound, less what mentions its parameters; the bodies of
   code are left as they are. Simplify enters the reachable recursive
   handlers under the environment where the [Let_cont] is
   (simplify/simplify_let_cont_expr.ml, [prepare_dacc_for_handlers],
   [simplify_single_recursive_handler]).

   Two more facts are known. Under a [Let] of [x] to the untagging of
   another variable [t], [t] holds the tagging of [x] ([tagged_again]), as
   in [Simplify_unary_primitive.simplify_untag_immediate]. Under a [Let] of
   [x] to [Make_mutable_array] with arguments that do not mention [x], a
   later [Array_length] of [x] becomes the number of arguments, if it fits
   in a tagged immediate, before any other sharing ([made_length_named]).
   Simplify finds the length in the type of the array
   ([Simplify_variadic_primitive.simplify_make_array],
   [Simplify_unary_primitive.simplify_array_length]).

   The result refines the term ([share_known_primitives_refines_statement])
   and FlambdaCseEquivalentSpec.v states that it is equivalent; the pass
   commutes with renaming ([share_known_primitives_equivariant_statement]).
   The README.md of middle_end/flambda2/rocq/ explains the terms
   normalisation, refinement and commuting with renaming. *)

(* CR mshinwell: sharing an allocation makes two values one, which
   physical equality can tell apart in the program. The compiler
   shares immutable allocations all the same. This file follows it
   for boxed numbers only: that is sound in the model because
   [Phys_equal] has no value on two allocated values (decision D19),
   so the model says nothing of a run that executes a comparison of
   those two boxed values. Blocks and arrays are not shared here. The
   other answer would be that the validation never makes two
   allocations one: [Box_number] would leave [shareable], and a pair
   of terms whose validation needs this sharing could then stay not
   validated. Decision D42. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaTermLanguage
  FlambdaContainerTypesSpec FlambdaPrimitive FlambdaPrimitiveSpec
  FlambdaSemanticsSpec FlambdaNormaliseSpec FlambdaNominalSpec.
From OxCamlFlambda2 Require Import FlambdaPrimitiveLawsSpec FlambdaHeapLawsSpec.
Import ListNotations.

(* ======================================================================== *)
(* What is known                                                            *)
(* ======================================================================== *)

(* The primitives whose result may stand for a later application to the
   same arguments: those that compute from numbers or look at a value
   without reading memory that can change, the loads marked [Immutable] or
   [Immutable_unique], and [Box_number]. Simplify also shares some immutable
   allocations ([Make_block], [Make_immutable_array]), and finds the field
   of an immutable block through the typing environment
   ([Simplify_common.simplify_projection]) rather than by sharing the
   [Block_load]. *)
(* The load of an element of an immutable array rests on decision D49: an
   [Array_load] so marked has no value on an array that has an identity
   (FlambdaHeapSpec.exec_binary_on_cell), so where the first of two such
   loads has a value, the second has the same. *)
Definition shareable (p : prim) : bool :=
  match p with
  | Unary
      (Is_int _ | Get_tag | Num_conv _ _ | Boolean_not | Unbox_number _
      | Box_number _
      | Untag_immediate | Tag_immediate | String_length | Array_length _
      | Unary_int_arith _ _
      | Block_load _ (Immutable | Immutable_unique) _) =>
    true
  | Binary (Phys_equal _ | Int_arith _ _ | Int_shift _ _ | Int_comp _ _) =>
    true
  | Binary (Array_load _ _ (Immutable | Immutable_unique)) => true
  | _ => false
  end.

(* The variables known to hold the result of a primitive, each with the
   primitive and its arguments. The pass records applications of
   primitives in [shareable] ([computed_under_let]) and allocations of
   mutable arrays ([array_made_under_let]). *)
Definition computed : Type := list (variable * (prim * list simple)).

(* What is known that does not mention [x], as the variable of an entry or
   among its arguments. Forgetting an entry is always sound. *)
Definition forget_computed (x : variable) (known : computed) : computed :=
  filter
    (fun entry =>
       negb (Pos.eqb x (fst entry))
       && negb (var_in_simples x (snd (snd entry))))
    known.

(* The same for a list of variables, forgotten in turn. *)
Fixpoint forget_computed_vars (xs : list variable) (known : computed)
    : computed :=
  match xs with
  | [] => known
  | x :: xs => forget_computed_vars xs (forget_computed x known)
  end.

(* For [x] bound to the untagging of [Var t], [t] holds the tagging of
   [x]; [computed_under_let] adds this only where [t] is not [x]. Other
   primitives give nothing. *)
(* CR-someday mshinwell: [tagged_again] has no like rule for a boxed
   number: unboxing a symbol and boxing the result again gives a boxed
   number, not the symbol. *)
Definition tagged_again (x : variable) (p : prim) (args : list simple)
    : computed :=
  match p, args with
  | Unary Untag_immediate, [Var t] => [(t, (Unary Tag_immediate, [Var x]))]
  | _, _ => []
  end.

(* What is known in the body of a [Let] of [x] to [d]: what is known less
   what mentions [x]; and, if [d] is a primitive in [shareable] whose
   arguments do not mention [x], that [x] holds its result, with what
   [tagged_again] adds. *)
Definition computed_under_let (known : computed) (x : variable) (d : named)
    : computed :=
  let known := forget_computed x known in
  match d with
  | Prim p args =>
    if shareable p && negb (var_in_simples x args)
    then (x, (p, args)) :: tagged_again x p args ++ known
    else known
  | _ => known
  end.

(* An entry holds at a heap and a read record when its primitive is stable
   (FlambdaHeapLawsSpec.stable_prim: its value stays the same as the heap
   evolves) and, run on its arguments as at a
   [Let] (FlambdaSemanticsLetSpec.exec_named), gives the value of the variable
   and
   leaves the heap and the record as they are. It is to hold at the heap
   and the record that the [Let] of the entry left, and at any that they
   evolve to (FlambdaSemanticsLawsSpec.memory_evolves). *)
Definition computed_holds (statics : static_env) (hp : heap) (rd : read_record)
    (vars : env) (entry : variable * (prim * list simple)) : Prop :=
  stable_prim (fst (snd entry)) = true
  ∧ ∃ v : value,
      exec_named statics hp rd vars (Prim (fst (snd entry)) (snd (snd entry)))
      = Some (v, hp, rd)
      ∧ lookup (fst entry) vars = Some v.

(* No statement in FlambdaSimplifySwitchMergeSpec.v gives [all_computed]
   for the primitives that Simplify remembers at a [Switch]. *)
Definition all_computed (known : computed) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) : Prop :=
  ∀ entry : variable * (prim * list simple),
    entry ∈ known -> computed_holds statics hp rd vars entry.

(* Every primitive in [shareable] is stable, as [computed_holds] asks of
   the entries that [computed_under_let] adds. *)
Definition shareable_stable_statement : Prop :=
  ∀ p : prim, shareable p = true -> stable_prim p = true.

(* ======================================================================== *)
(* The arrays that are known to have been made                              *)
(* ======================================================================== *)

(* Under a [Let] of [x] to the allocation of a mutable array, [x] holds the
   array made of its arguments; nothing is known if an argument mentions
   [x]. The entry is forgotten as the others are ([forget_computed]);
   [made_length] counts its arguments. *)
Definition array_made_under_let (x : variable) (d : named) : computed :=
  match d with
  | Prim (Heap (Make_mutable_array kind)) args =>
    if var_in_simples x args
    then []
    else [(x, (Heap (Make_mutable_array kind), args))]
  | _ => []
  end.

(* What the pass knows in the body of a [Let] of [x] to [d]: what
   [computed_under_let] gives, and the array that [d] makes. *)
Definition computed_or_made_under_let (known : computed) (x : variable)
    (d : named) : computed :=
  array_made_under_let x d ++ computed_under_let known x d.

(* An entry of the allocation of a mutable array holds at a heap when the
   variable is bound to what the allocation gave on as many values as the
   entry has arguments, and the heap that it left has evolved to this one
   (FlambdaHeapLawsSpec.heap_evolves). The length of the array is then that
   number, if it fits in a tagged immediate
   (FlambdaHeapLawsSpec.array_length_known_statement). There is no read
   record here, as FlambdaHeapSpec.exec_prim has none. *)
Definition array_made_holds (statics : static_env) (hp : heap) (vars : env)
    (entry : variable * (prim * list simple)) : Prop :=
  ∃ (kind : array_kind) (h h1 : heap) (vs : list value) (v : value),
    fst (snd entry) = Heap (Make_mutable_array kind)
    ∧ length vs = length (snd (snd entry))
    ∧ exec_prim statics h (Heap (Make_mutable_array kind)) vs = Some (v, h1)
    ∧ heap_evolves h1 hp
    ∧ lookup (fst entry) vars = Some v.

(* Every entry holds in one of the two ways. An entry of a primitive in
   [shareable] can hold only by [computed_holds], and one of the allocation
   of a mutable array only by [array_made_holds], since the allocation is
   not a stable primitive. *)
Definition all_computed_or_made (known : computed) (vars : env)
    (statics : static_env) (hp : heap) (rd : read_record) : Prop :=
  ∀ entry : variable * (prim * list simple),
    entry ∈ known ->
    computed_holds statics hp rd vars entry
    ∨ array_made_holds statics hp vars entry.

(* ======================================================================== *)
(* Sharing                                                                  *)
(* ======================================================================== *)

Definition same_simples (args args' : list simple) : bool :=
  if list_eq_dec simple_eq_dec args args' then true else false.

(* The first variable known to hold the result of [p] applied to
   [args]. *)
Fixpoint computed_by (known : computed) (p : prim) (args : list simple)
    : option variable :=
  match known with
  | [] => None
  | (x, (p', args')) :: known =>
    if prim_eqb p p' && same_simples args args'
    then Some x
    else computed_by known p args
  end.

(* The number of arguments of the first entry that says that [x] holds a
   mutable array made of them. A list that the pass builds has at most one
   such entry for each variable. *)
Fixpoint made_length (known : computed) (x : variable) : option Z :=
  match known with
  | [] => None
  | (y, (Heap (Make_mutable_array _), args)) :: known =>
    if Pos.eqb x y
    then Some (Z.of_nat (length args))
    else made_length known x
  | _ :: known => made_length known x
  end.

(* An [Array_length], at any length kind, of a variable known to hold an
   array made of so many arguments becomes that number, if it fits in a
   tagged immediate; FlambdaPrimitiveSpec.array_length_of then gives that
   number. Other defining expressions give nothing. *)
Definition made_length_named (known : computed) (d : named) : option named :=
  match d with
  | Prim (Unary (Array_length _)) [Var x] =>
    match made_length known x with
    | Some n =>
      if in_range (int_width Standard_tagged_immediate) n
      then Some (Simple (Const (Tagged_immediate n)))
      else None
    | None => None
    end
  | _ => None
  end.

(* First, the length of an array known to have been made becomes its
   constant ([made_length_named]). Otherwise a primitive in [shareable] with
   a known application to the same arguments becomes the variable that
   holds its result. Nothing else is rewritten; the test of [shareable]
   keeps two allocations of mutable arrays from being made one. *)
Definition share_named (known : computed) (d : named) : named :=
  match made_length_named known d with
  | Some d' => d'
  | None =>
    match d with
    | Prim p args =>
      if shareable p
      then
        match computed_by known p args with
        | Some x => Simple (Var x)
        | None => d
        end
      else d
    | _ => d
    end
  end.

Fixpoint share_primitives_knowing (known : computed) (e : expr) : expr :=
  match e with
  | Let x kind d body =>
    Let x kind (share_named known d)
      (share_primitives_knowing (computed_or_made_under_let known x d) body)
  | Let_set_of_closures xs decls slots body =>
    Let_set_of_closures xs decls slots
      (share_primitives_knowing (forget_computed_vars xs known) body)
  | Let_static bindings body =>
    Let_static bindings (share_primitives_knowing known body)
  | Let_cont_non_recursive k h body =>
    Let_cont_non_recursive k (share_primitives_in_handler known h)
      (share_primitives_knowing known body)
  | Let_cont_recursive handlers body =>
    Let_cont_recursive
      (map (fun '(k, h) => (k, share_primitives_in_handler known h)) handlers)
      (share_primitives_knowing known body)
  | Apply _ | Apply_cont _ | Switch _ _ | Invalid => e
  end
with share_primitives_in_handler (known : computed)
    (h : continuation_handler) : continuation_handler :=
  match h with
  | Handler params metadata handler =>
    Handler params metadata
      (share_primitives_knowing (forget_computed_vars params known) handler)
  end.

Definition share_known_primitives (e : expr) : expr :=
  share_primitives_knowing [] e.

Definition share_known_primitives_refines_statement : Prop :=
  ∀ e : expr, expr_refines e (share_known_primitives e).

(* ======================================================================== *)
(* The pass commutes with renaming                                          *)
(* ======================================================================== *)

(* A renaming acts on the variables of what is known: the one bound to
   each result and those among the arguments. *)
Definition rename_computed (r : renaming) (known : computed) : computed :=
  map
    (fun entry =>
       (rename_variable r (fst entry),
        (fst (snd entry), map (rename_simple r) (snd (snd entry)))))
    known.

(* The pass commutes with renaming, what is known being renamed with the
   term. *)
Definition share_primitives_knowing_equivariant_statement : Prop :=
  ∀ (r : renaming) (known : computed) (e : expr),
    share_primitives_knowing (rename_computed r known) (rename_expr r e)
    = rename_expr r (share_primitives_knowing known e).

(* The pass as the validation runs it, with nothing known. *)
Definition share_known_primitives_equivariant_statement : Prop :=
  ∀ (r : renaming) (e : expr),
    share_known_primitives (rename_expr r e)
    = rename_expr r (share_known_primitives e).
