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

(* Refinement up to locations: two exits compared up to a renaming of
   locations, and only on what the values of the exit reach.

   This file is to be reviewed: [reaches], [exits_up_to_locations],
   [worlds_up_to_locations], [refines_up_to_locations],
   [expr_refines_up_to_locations], and the statements.

   [FlambdaSemanticsSpec.refines] compares two exits by their heaps,
   which must be equal: so it sees a cell that nothing reaches, and at
   which location each cell is. Decision D40 (ruled on 27 November
   2026) is that a refinement is to see neither. This file has the
   comparison that sees neither, and the refinement at that
   comparison. It stands beside [refines], which stays as the strict
   relation and implies it
   ([refines_up_to_locations_of_refines_statement]): what is proved of
   [refines] is proved of this relation. A statement says which of the
   two it concludes.

   UNREACHABLE GARBAGE IS NOT OBSERVED. Nothing is asked of a cell
   that the values of the exit do not reach, in either heap. What
   they reach ([reaches]): every location that occurs in one of the
   values, at any depth (FlambdaHeapLawsSpec.locations_of_value: in a
   field of an immutable block, an element of an immutable array, a
   value slot of a closure, the callee or an argument of a partial
   application); and every location that occurs in the cell that the
   heap binds a location reached to (the fields of a block made
   [Mutable] or [Immutable_unique], the elements of an array).

   NO SYMBOL IS FOLLOWED. A symbol is compared by its name, as
   [refines] compares it, and what it is bound to is not read: so a
   cell that is reached only through a symbol is not compared, even
   where what runs next could read it through the symbol
   ([behind_a_symbol_not_observed_statement]). An exit world has its
   static environment (FlambdaExitWorldSpec.exit_world); the
   comparison does not read it, as [refines] does not: [refines]
   relates runs whose static environments differ, so a comparison that
   read them would not follow from it. A comparison that follows
   symbols is decision D57, which is open.

   SO THIS RELATION IS NOT FOR A WHOLE UNIT RUN ON ITS OWN. On normal
   return, every unit that the compiler makes gives its return
   continuation the symbol of its module
   ([Closure_conversion.wrap_final_module_block]). Where two units,
   each run with no continuation bound, come to that exit, this
   relation compares the continuation and the name of the symbol, and
   no cell: a unit that stores another number into a cell that its
   module holds is related to the unit before. An exit by the
   exception continuation is compared by the exception that it
   carries. The normal return alone is enough: no statement of a
   whole unit is made at this relation, and those conclude [refines].
   The relation is for two expressions under every environment
   ([expr_refines_up_to_locations]), where a continuation that reads
   through the symbol tells two such units apart. What a statement of
   a whole unit is to conclude where a pass deletes garbage is not
   decided.

   LOCATIONS ARE COMPARED UP TO RENAMING. The values and the cells of
   the second exit are those of the first under a permutation of
   locations (FlambdaLocationsSpec.permute_value, permute_cell). Which
   location a cell is at is not observed; whether two locations
   reached are one location is, a permutation being one to one
   ([aliasing_observed_statement]).

   What is still observed: the continuation of the exit; the values,
   with their symbols and code ids by name; and of each cell reached,
   whether it is a block or an array, its mutability and tag or its
   kind, how many values it holds, and those values. An entry of the
   heap that a later write hides is not observed: a cell is read by
   [lookup]. The read record is not compared, as in [refines].

   Of two expressions the relation is asked from the states whose heap
   binds every location that they hold
   (FlambdaLocationsMachineSpec.state_locations_bound). The locations
   that a state holds are those of
   FlambdaLocationsSpec.locations_of_state: in the values of its
   variables, in what its continuations stand for, in its static
   environment, in every entry of its heap, an entry that a later
   write hides among them, and in its read record. It is the one
   premise. The state from which a unit starts holds no location
   (FlambdaLocationsMachineSpec.no_location_bound_statement), and a
   step keeps the premise ([step_keeps_locations_bound_statement]
   there). It is needed: from a state that holds a location that is
   not bound, a term that allocates may bind that very location, and
   the term without the allocation does not
   (FlambdaUpToLocationsMachineSpec.unbound_location_observed_statement).

   What the machine does with two states that this relation is to
   relate, and the first use, are in FlambdaUpToLocationsMachineSpec.v.

   The proofs are in FlambdaUpToLocationsProofs.v, which needs no
   review. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaSemanticsSpec FlambdaHeapSpec FlambdaNominalSpec
  FlambdaNameAbstractionSpec FlambdaLocationsSpec
  FlambdaLocationsPrimitiveSpec FlambdaLocationsMachineSpec
  FlambdaExitWorldSpec.
Import ListNotations.

(* ======================================================================== *)
(* The comparison of two exits                                              *)
(* ======================================================================== *)

(* The locations that the values reach in the heap: those in the
   values, and those in the cell of a location reached. No symbol is
   followed. *)
Inductive reaches (hp : heap) (vs : list value) : location -> Prop :=
  | Reaches_value (l : location) :
    l ∈ locations_of_values vs -> reaches hp vs l
  | Reaches_cell (l l' : location) (c : cell) :
    reaches hp vs l ->
    lookup l hp = Some c ->
    l' ∈ locations_of_cell c ->
    reaches hp vs l'.

(* Two exits are the same up to locations: the values of the second
   are those of the first under a permutation of locations, and at
   every location that the values of the first reach, the second heap
   binds the location moved to the cell moved, or binds neither.
   UNREACHABLE GARBAGE IS NOT OBSERVED: nothing is asked of a cell
   that the values do not reach, in either heap. LOCATIONS ARE
   COMPARED UP TO RENAMING: which location a cell is at is not
   observed, only whether two are one. *)
Definition exits_up_to_locations (vs : list value) (hp : heap)
    (vs' : list value) (hp' : heap) : Prop :=
  ∃ p : permutation,
    vs' = map (permute_value p) vs
    ∧ ∀ l : location,
        reaches hp vs l ->
        lookup (permute p l) hp'
        = option_map (permute_cell p) (lookup l hp).

(* The same of two worlds that exits leave: the same continuation,
   and values and heaps the same up to locations. The static
   environments and the read records are not compared. *)
Definition worlds_up_to_locations (w w' : exit_world) : Prop :=
  exit_cont w = exit_cont w'
  ∧ exits_up_to_locations (exit_values w) (exit_heap w) (exit_values w')
      (exit_heap w').

(* ======================================================================== *)
(* The refinement                                                           *)
(* ======================================================================== *)

(* [FlambdaSemanticsSpec.refines], with two exits compared up to
   locations. *)
Definition refines_up_to_locations : state -> state -> Prop :=
  refines_world worlds_up_to_locations.

(* The same for expressions: from every state whose heap binds every
   location that the state holds. *)
Definition expr_refines_up_to_locations (source target : expr) : Prop :=
  ∀ (vars : env) (conts : cont_env) (statics : static_env) (hp : heap)
    (rd : read_record),
    state_locations_bound (State source vars conts statics hp rd) ->
    refines_up_to_locations (State source vars conts statics hp rd)
      (State target vars conts statics hp rd).

(* ======================================================================== *)
(* The comparison is an equivalence                                         *)
(* ======================================================================== *)

Definition exits_up_to_locations_refl_statement : Prop :=
  ∀ (vs : list value) (hp : heap), exits_up_to_locations vs hp vs hp.

Definition exits_up_to_locations_sym_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (vs' : list value) (hp' : heap),
    exits_up_to_locations vs hp vs' hp' ->
    exits_up_to_locations vs' hp' vs hp.

Definition exits_up_to_locations_trans_statement : Prop :=
  ∀ (vs1 : list value) (hp1 : heap) (vs2 : list value) (hp2 : heap)
    (vs3 : list value) (hp3 : heap),
    exits_up_to_locations vs1 hp1 vs2 hp2 ->
    exits_up_to_locations vs2 hp2 vs3 hp3 ->
    exits_up_to_locations vs1 hp1 vs3 hp3.

(* What makes it one: the permutation carries what the first values
   reach onto what the second reach. *)
Definition reaches_up_to_locations_statement : Prop :=
  ∀ (p : permutation) (vs : list value) (hp hp' : heap),
    (∀ l : location,
       reaches hp vs l ->
       lookup (permute p l) hp'
       = option_map (permute_cell p) (lookup l hp)) ->
    ∀ l : location,
      reaches hp' (map (permute_value p) vs) (permute p l)
      <-> reaches hp vs l.

(* ======================================================================== *)
(* [refines] implies it, and it is a preorder                               *)
(* ======================================================================== *)

(* Two exits that [refines] takes for the same are the same up to
   locations. *)
Definition same_exit_up_to_locations_statement : Prop :=
  ∀ w w' : exit_world, same_exit w w' -> worlds_up_to_locations w w'.

(* So what is proved of [refines] is proved of this relation: of two
   states, with no premise; of two expressions, from the states that
   the relation is asked from. *)
Definition refines_up_to_locations_of_refines_statement : Prop :=
  ∀ source target : state,
    refines source target -> refines_up_to_locations source target.

Definition expr_refines_up_to_locations_of_expr_refines_statement : Prop :=
  ∀ source target : expr,
    expr_refines source target ->
    expr_refines_up_to_locations source target.

Definition refines_up_to_locations_refl_statement : Prop :=
  ∀ s : state, refines_up_to_locations s s.

Definition refines_up_to_locations_trans_statement : Prop :=
  ∀ s1 s2 s3 : state,
    refines_up_to_locations s1 s2 ->
    refines_up_to_locations s2 s3 ->
    refines_up_to_locations s1 s3.

Definition expr_refines_up_to_locations_refl_statement : Prop :=
  ∀ e : expr, expr_refines_up_to_locations e e.

Definition expr_refines_up_to_locations_trans_statement : Prop :=
  ∀ e1 e2 e3 : expr,
    expr_refines_up_to_locations e1 e2 ->
    expr_refines_up_to_locations e2 e3 ->
    expr_refines_up_to_locations e1 e3.

(* ======================================================================== *)
(* What it sees and what it does not                                        *)
(* ======================================================================== *)

(* A cell that the values do not reach is not seen: a heap with one
   entry more, at a location that the values do not reach in it, is
   the same as the heap without. *)
Definition garbage_not_observed_statement : Prop :=
  ∀ (vs : list value) (hp : heap) (l : location) (c : cell),
    ~ reaches ((l, c) :: hp) vs l ->
    exits_up_to_locations vs ((l, c) :: hp) vs hp.

(* Which location a cell is at is not seen: an exit and the exit moved
   by a permutation are the same. *)
Definition location_names_not_observed_statement : Prop :=
  ∀ (p : permutation) (vs : list value) (hp : heap),
    exits_up_to_locations vs hp (map (permute_value p) vs)
      (permute_heap p hp).

(* A cell that only a symbol reaches is not seen: two exits with one
   symbol are the same whatever their heaps. *)
Definition behind_a_symbol_not_observed_statement : Prop :=
  ∀ (s : symbol) (hp hp' : heap),
    exits_up_to_locations [Value_symbol s] hp [Value_symbol s] hp'.

(* Two cells are told from one cell twice. *)
Definition aliasing_observed_statement : Prop :=
  ∀ (l1 l2 l : location) (c : cell),
    l1 <> l2 ->
    ~ exits_up_to_locations [Value_location l1; Value_location l2]
        [(l1, c); (l2, c)] [Value_location l; Value_location l] [(l, c)].

(* What a cell reached holds is seen: a cell that holds no location is
   told from every other cell. (Of two cells that hold locations, which
   locations they are is not seen: see above.) *)
Definition contents_observed_statement : Prop :=
  ∀ (l l' : location) (c c' : cell),
    locations_of_cell c = [] ->
    c <> c' ->
    ~ exits_up_to_locations [Value_location l] [(l, c)] [Value_location l']
        [(l', c')].
