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


(* Examples of what the n-way join of types in FlambdaJoinTypes.v computes.

   To be reviewed: the environment side of the examples, which is
   defined here and is not the join of environments, and each
   statement, against what
   middle_end/flambda2/types/meet_and_n_way_join.ml answers on the
   same types.

   FlambdaJoinTypesSpec.v proves, under contracts on the environment
   side, that a type that the join answers is an upper bound; the
   unknown type is one too. These examples, on small types, say what
   the transcription computes: the union of sets of numbers, the
   cases of variants tag by tag, the fields of blocks of one tag, a
   variable made for [Is_int] or [Get_tag] where the inputs disagree,
   the function types of closures, and the answers that are [None].

   The environment side is a stub. The environments joined are empty,
   so nothing is looked up, no scope is checked, and [Simple]s are
   compared as written. To compare with the compiler an example that
   mentions a variable, give the compiler environments in which the
   variable is bound and canonical. The join compares types and block
   shapes with the tests of FlambdaTypeEqualSpec.v. No statement shows
   that the stub meets the contracts that [n_way_join_sound_statement]
   (FlambdaJoinTypesSpec.v) assumes of the environment side.

   The sets of numbers of the model are lists; the order of the numbers
   in an answer has no meaning. The proofs are by computation. *)

From Stdlib Require Import ZArith List Bool PeanoNat.
From OxCamlStdlib Require Import OxCamlLogic OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaContainerTypesSpec
  FlambdaSemanticsSpec.
From OxCamlFlambda2Types Require Import FlambdaTypeGrammar
  FlambdaTypeMeaningSpec FlambdaBindingTime FlambdaEnvAliases
  FlambdaTypeEqualSpec FlambdaTypingEnv FlambdaTypingEnvSpec FlambdaJoinEnv
  FlambdaJoinTypes.
Import ListNotations.

Local Open Scope Z_scope.

(* ======================================================================== *)
(* The environment side of the examples                                     *)
(* ======================================================================== *)

(* Every environment joined is the empty one. *)
Definition example_joined_env (_ : positive) (_ : Index.t)
    : option Typing_env.t :=
  Some Typing_env.create.

(* Empty input gives bottom. Identical simples give that simple.
   Otherwise the stub returns [Var s] and advances the state. The
   compiler gives its existential variable the join of the simples'
   types in the target. *)
Definition example_n_way_join_simples (s : positive) (_ : flambda_kind)
    (simples : list (Index.t * simple))
    : option (Or_bottom.t simple * positive) :=
  match simples with
  | [] => Some (Or_bottom.Bottom, s)
  | (_, first) :: others =>
    if forallb (fun other => simple_equal (snd other) first) others
    then Some (Or_bottom.Ok first, s)
    else Some (Or_bottom.Ok (Var s), Pos.succ s)
  end.

(* Importing a type does nothing. *)
Definition example_import_type (s : positive) (_ : flambda_type)
    : option positive :=
  Some s.

(* The join of extensions answers the empty extension. *)
Definition example_n_way_join_env_extension (s : positive)
    (_ : list (Index.t * env_extension))
    : option (Or_bottom.t (env_extension * positive)) :=
  Some (Or_bottom.Ok (empty_env_extension, s)).

(* A type that is not an alias expands to itself. An alias to a naked
   or a tagged immediate expands as [Expand_head] expands it, whatever
   the kind of the alias; on another alias the answer is [None]. *)
Definition example_expand_head (_ : Typing_env.t) (ty : flambda_type)
    : option Expanded_type.t :=
  let of_descr {head : Type} (kind : flambda_kind)
      (inject : head -> Expanded_type.t) (ty : type_descr head)
      : option Expanded_type.t :=
    match ty with
    | Unknown => Some (Expanded_type.create_unknown kind)
    | Bottom => Some (Expanded_type.create_bottom kind)
    | Ok (No_alias head) => Some (inject head)
    | Ok (Equals (Const (Naked_immediate i))) =>
      Some
        (Expanded_type.create_naked_immediate
           (Head_of_kind_naked_immediate (Or_unknown.Known [i]) []))
    | Ok (Equals (Const (Tagged_immediate i))) =>
      Some
        (Expanded_type.create_value
           (Head_of_kind_value
              (Ok
                 (Variant None (Or_unknown.Known (this_naked_immediate i))
                    None (Or_unknown.Known row_like_for_blocks_bottom)
                    No_extensions false))
              Not_null))
    | Ok (Equals _) => None
    end
  in
  match ty with
  | Type_value ty => of_descr Value Expanded_type.create_value ty
  | Type_naked_immediate ty =>
    of_descr (Naked_number Kind_naked_immediate)
      Expanded_type.create_naked_immediate ty
  | Type_naked_number k ty =>
    of_descr (Naked_number k) (Expanded_type.create_naked_number k) ty
  | Type_rec_info ty => of_descr Rec_info Expanded_type.create_rec_info ty
  | Type_region ty => of_descr Region Expanded_type.create_region ty
  end.

(* A head of naked immediates reduces to itself. *)
Definition example_reduce (_ : Typing_env.t)
    (head : head_of_kind_naked_immediate)
    : Or_bottom.t head_of_kind_naked_immediate :=
  Or_bottom.Ok head.

(* The join of types with the environment side above, at the fuel
   given and from the state 1. *)
Definition example_join (fuel : nat) (ts : list flambda_type)
    : option (Or_unknown.t flambda_type * positive) :=
  n_way_join example_joined_env example_n_way_join_simples example_import_type
    example_n_way_join_env_extension example_expand_head example_reduce
    type_eqb block_shape_eqb fuel 1%positive
    (combine (seq 0 (length ts)) ts).

(* ======================================================================== *)
(* What the examples are written with                                       *)
(* ======================================================================== *)

Definition example_join_naked_immediate : flambda_kind :=
  Naked_number Kind_naked_immediate.

(* A variant with the variables given for [Is_int] and [Get_tag], the
   immediates given, and for each tag listed the blocks on the heap of
   exactly the fields given, which are values. With no variable and no
   immediate, and one tag, it is [immutable_block]. *)
Definition example_join_variant (is_int : option variable)
    (immediates : flambda_type) (get_tag : option variable)
    (blocks : list (Z * list flambda_type)) : flambda_type :=
  non_null_value
    (Variant is_int (Or_unknown.Known immediates) get_tag
       (Or_unknown.Known
          (Row_like_for_blocks
             (map
                (fun block =>
                   (fst block,
                    Or_unknown.Known
                      (Row_like_case (snd block)
                         (Row_like_index
                            (Row_like_index_domain.Known (length (snd block)))
                            (Scannable Value_only))
                         empty_env_extension)))
                blocks)
             Or_bottom.Bottom Alloc_mode.Heap))
       No_extensions false).

(* A block on the heap with the tag and the fields given. *)
Definition example_join_block (tag : Z) (fields : list flambda_type)
    : flambda_type :=
  immutable_block false tag (Scannable Value_only) Alloc_mode.Heap fields.

(* The function slot and the value slot of the closures below. *)
Definition example_join_function_slot : function_slot := 1%positive.
Definition example_join_value_slot : value_slot := 1%positive.

(* The closure at [example_join_function_slot], with a function type at
   that slot for each code id listed, and one value slot of the type
   given. *)
Definition example_join_closure (function_types : list code_id)
    (value_slot_type : flambda_type) : flambda_type :=
  exactly_this_closure example_join_function_slot
    (map
       (fun code_id =>
          (example_join_function_slot,
           Or_unknown.Known (Function_type code_id)))
       function_types)
    []
    [(example_join_value_slot, value_slot_type)]
    Alloc_mode.Heap.

(* ======================================================================== *)
(* Numbers                                                                  *)
(* ======================================================================== *)

(* The join of two sets of naked immediates is their union. Fuel 1 is
   enough. *)
Definition example_join_naked_immediates_statement : Prop :=
  example_join 1 [these_naked_immediates [1; 2]; these_naked_immediates [2; 3]]
  = Some (Or_unknown.Known (these_naked_immediates [1; 2; 3]), 1%positive).

(* The join of two sets of tagged immediates is their union too. They
   are variants with no block, whose immediates are a type joined in its
   turn, so the fuel is 2. *)
Definition example_join_tagged_immediates_statement : Prop :=
  example_join 2
    [these_tagged_immediates [1; 2]; these_tagged_immediates [3; 4]]
  = Some (Or_unknown.Known (these_tagged_immediates [3; 4; 1; 2]), 1%positive).

(* The contents of boxed floats are joined. *)
Definition example_join_boxed_floats_statement : Prop :=
  example_join 2
    [box_number Boxable_naked_float
       (Type_naked_number Kind_naked_float (Ok (No_alias [1; 2])))
       Alloc_mode.Heap;
     box_number Boxable_naked_float
       (Type_naked_number Kind_naked_float (Ok (No_alias [3])))
       Alloc_mode.Heap]
  = Some
      (Or_unknown.Known
         (box_number Boxable_naked_float
            (Type_naked_number Kind_naked_float (Ok (No_alias [1; 2; 3])))
            Alloc_mode.Heap),
       1%positive).

(* The join of two sets of strings is their union. *)
Definition example_join_strings_statement : Prop :=
  example_join 1
    [this_immutable_string [104; 105]; this_immutable_string [111]]
  = Some
      (Or_unknown.Known (non_null_value (String [[104; 105]; [111]])),
       1%positive).

(* ======================================================================== *)
(* Constants and other aliases                                              *)
(* ======================================================================== *)

(* The type of a number is an alias to it. The join of aliases is an
   alias to the join of the [Simple]s: the constant, if they are all
   that constant. *)
Definition example_join_one_constant_statement : Prop :=
  example_join 1 [this_tagged_immediate 5; this_tagged_immediate 5]
  = Some (Or_unknown.Known (this_tagged_immediate 5), 1%positive).

(* Of two constants, the join is an alias to a variable made for them,
   and the state moves to the next variable. *)
Definition example_join_two_constants_statement : Prop :=
  example_join 1 [this_tagged_immediate 5; this_tagged_immediate 6]
  = Some (Or_unknown.Known (alias_type_of Value (Var 1%positive)), 2%positive).

(* An alias beside a type that is not one is expanded, and the heads
   are joined. *)
Definition example_join_constant_and_set_statement : Prop :=
  example_join 2 [this_tagged_immediate 5; these_tagged_immediates [1; 2]]
  = Some (Or_unknown.Known (these_tagged_immediates [1; 2; 5]), 1%positive).

(* ======================================================================== *)
(* Unknown, bottom, and heads of different forms                            *)
(* ======================================================================== *)

(* An unknown input makes the join unknown: the answer is the unknown
   type of the kind, as a known answer. *)
Definition example_join_unknown_statement : Prop :=
  example_join 1
    [these_naked_immediates [1; 2]; unknown example_join_naked_immediate]
  = Some
      (Or_unknown.Known (unknown example_join_naked_immediate), 1%positive).

(* A bottom input is left out. *)
Definition example_join_bottom_statement : Prop :=
  example_join 1
    [these_naked_immediates [1; 2]; bottom example_join_naked_immediate]
  = Some (Or_unknown.Known (these_naked_immediates [1; 2]), 1%positive).

(* If every input is bottom, so is the join. *)
Definition example_join_all_bottom_statement : Prop :=
  example_join 1 [bottom Value; bottom Value]
  = Some (Or_unknown.Known (bottom Value), 1%positive).

(* A string and a tagged immediate: the heads are not of one form, and
   all that is kept is that the value is not null. *)
Definition example_join_string_and_immediate_statement : Prop :=
  example_join 2 [this_immutable_string [104; 105]; any_tagged_immediate]
  = Some (Or_unknown.Known any_non_null_value, 1%positive).

(* Null and a tagged immediate: a tagged immediate that may be null,
   with no variable for [Is_null]. *)
Definition example_join_null_and_immediate_statement : Prop :=
  example_join 2 [null; any_tagged_immediate]
  = Some
      (Or_unknown.Known
         (Type_value
            (Ok
               (No_alias
                  (Head_of_kind_value
                     (Ok
                        (Variant None Or_unknown.Unknown None
                           (Or_unknown.Known row_like_for_blocks_bottom)
                           No_extensions false))
                     (Maybe_null None))))),
       1%positive).

(* Two mutable blocks: the allocation modes are joined. *)
Definition example_join_mutable_blocks_statement : Prop :=
  example_join 1
    [mutable_block Alloc_mode.Heap; mutable_block Alloc_mode.Local]
  = Some
      (Or_unknown.Known (mutable_block Alloc_mode.Heap_or_local), 1%positive).

(* ======================================================================== *)
(* Blocks and variants                                                      *)
(* ======================================================================== *)

(* Blocks of one tag and one size: the fields are joined position by
   position. *)
Definition example_join_fields_statement : Prop :=
  example_join 3
    [example_join_block 0 [these_tagged_immediates [1; 2]];
     example_join_block 0 [these_tagged_immediates [3; 4]]]
  = Some
      (Or_unknown.Known
         (example_join_block 0 [these_tagged_immediates [1; 2; 3; 4]]),
       1%positive).

(* If the fields are the same in every input (here aliases to one
   variable), they are kept as they are and nothing is joined. *)
Definition example_join_same_fields_statement : Prop :=
  example_join 2
    [example_join_block 0 [alias_type_of Value (Var 7%positive)];
     example_join_block 0 [alias_type_of Value (Var 7%positive)]]
  = Some
      (Or_unknown.Known
         (example_join_block 0 [alias_type_of Value (Var 7%positive)]),
       1%positive).

(* If they are aliases to two variables, the field is an alias to a
   variable made for them. *)
Definition example_join_fields_of_two_variables_statement : Prop :=
  example_join 3
    [example_join_block 0 [alias_type_of Value (Var 7%positive)];
     example_join_block 0 [alias_type_of Value (Var 8%positive)]]
  = Some
      (Or_unknown.Known
         (example_join_block 0 [alias_type_of Value (Var 1%positive)]),
       2%positive).

(* Blocks of one tag and two sizes: the join is the blocks of that tag
   with at least as many fields as the smaller, those fields joined. *)
Definition example_join_two_sizes_statement : Prop :=
  example_join 3
    [example_join_block 0 [these_tagged_immediates [1; 2]];
     example_join_block 0
       [these_tagged_immediates [3; 4]; any_tagged_immediate]]
  = Some
      (Or_unknown.Known
         (create_variant false
            (Or_unknown.Known (bottom example_join_naked_immediate))
            (Or_unknown.Known
               (row_like_for_blocks_create_at_least 0 1
                  (Scannable Value_only)
                  [these_tagged_immediates [1; 2; 3; 4]] Alloc_mode.Heap))
            No_extensions),
       1%positive).

(* Blocks of one tag and two shapes (two fields that are values; a
   value and then a naked float): the join is the blocks of that tag on
   the heap, of which nothing more is known. *)
Definition example_join_two_shapes_statement : Prop :=
  example_join 2
    [example_join_block 0 [any_tagged_immediate; any_tagged_immediate];
     immutable_block false 0 (Scannable (Mixed_record 1 [Kind_naked_float]))
       Alloc_mode.Heap
       [any_tagged_immediate; unknown (Naked_number Kind_naked_float)]]
  = Some
      (Or_unknown.Known (blocks_with_these_tags [0] Alloc_mode.Heap),
       1%positive).

(* Blocks of two tags: a variant with the two cases, each as it was.
   The tag is the constant 0 in one input and 1 in the other, so a
   variable is made for [Get_tag]. *)
Definition example_join_two_tags_statement : Prop :=
  example_join 2
    [example_join_block 0 [any_tagged_immediate];
     example_join_block 1
       [these_tagged_immediates [1; 2]; any_tagged_immediate]]
  = Some
      (Or_unknown.Known
         (example_join_variant None (bottom example_join_naked_immediate)
            (Some 1%positive)
            [(0, [any_tagged_immediate]);
             (1, [these_tagged_immediates [1; 2]; any_tagged_immediate])]),
       2%positive).

(* A constant constructor and a block, as [None] and [Some _] are. A
   variable is made for [Is_int], which is 1 in one input and 0 in the
   other; none for [Get_tag], as the only tag is 0. *)
Definition example_join_immediate_and_block_statement : Prop :=
  example_join 2
    [this_tagged_immediate 0; example_join_block 0 [any_tagged_immediate]]
  = Some
      (Or_unknown.Known
         (example_join_variant (Some 1%positive) (this_naked_immediate 0) None
            [(0, [any_tagged_immediate])]),
       2%positive).

(* Two variants: the immediates are joined, the case of a tag that both
   have is joined field by field, and that of a tag that one has is
   kept. No variable is made for [Is_int] or [Get_tag]. *)
Definition example_join_variants_statement : Prop :=
  example_join 4
    [example_join_variant None (this_naked_immediate 0) None
       [(0, [these_tagged_immediates [1; 2]]);
        (1, [these_tagged_immediates [3; 4]; any_tagged_immediate])];
     example_join_variant None (these_naked_immediates [0; 1]) None
       [(1, [these_tagged_immediates [5; 6]; any_tagged_immediate])]]
  = Some
      (Or_unknown.Known
         (example_join_variant None (these_naked_immediates [0; 1]) None
            [(0, [these_tagged_immediates [1; 2]]);
             (1,
              [these_tagged_immediates [3; 4; 5; 6]; any_tagged_immediate])]),
       1%positive).

(* ======================================================================== *)
(* Closures                                                                 *)
(* ======================================================================== *)

(* Two closures of one set of closures and one code: the function type
   is kept and the types of the value slot are joined. *)
Definition example_join_closures_statement : Prop :=
  example_join 4
    [example_join_closure [1%positive] (these_tagged_immediates [1; 2]);
     example_join_closure [1%positive] (these_tagged_immediates [3; 4])]
  = Some
      (Or_unknown.Known
         (example_join_closure [1%positive]
            (these_tagged_immediates [3; 4; 1; 2])),
       1%positive).

(* Of two codes: the function type of the slot is unknown. *)
Definition example_join_closures_of_two_codes_statement : Prop :=
  example_join 4
    [example_join_closure [1%positive] (these_tagged_immediates [1; 2]);
     example_join_closure [2%positive] (these_tagged_immediates [3; 4])]
  = Some
      (Or_unknown.Known
         (exactly_this_closure example_join_function_slot
            [(example_join_function_slot, Or_unknown.Unknown)] []
            [(example_join_value_slot, these_tagged_immediates [3; 4; 1; 2])]
            Alloc_mode.Heap),
       1%positive).

(* The second input, with at least the slots given, has no function
   type for the slot, so the join has none: one kept from the first
   would not be an upper bound (discrepancy T1-4). *)
Definition example_join_closures_one_without_function_type_statement : Prop :=
  example_join 4
    [example_join_closure [1%positive] (these_tagged_immediates [1; 2]);
     at_least_this_closure example_join_function_slot [] []
       [(example_join_value_slot, these_tagged_immediates [3; 4])]
       Alloc_mode.Heap]
  = Some
      (Or_unknown.Known
         (at_least_this_closure example_join_function_slot [] []
            [(example_join_value_slot, these_tagged_immediates [3; 4; 1; 2])]
            Alloc_mode.Heap),
       1%positive).

(* ======================================================================== *)
(* The answers that are [None]                                              *)
(* ======================================================================== *)

(* No type, and types of two kinds: the two fatal errors of
   [n_way_join]. *)
Definition example_join_no_type_statement : Prop :=
  example_join 1 [] = None.

Definition example_join_two_kinds_statement : Prop :=
  example_join 1 [these_naked_immediates [1; 2]; any_tagged_immediate] = None.

(* The fuel runs out. The compiler has no such bound. *)
Definition example_join_bound_reached_statement : Prop :=
  example_join 1
    [these_tagged_immediates [1; 2]; these_tagged_immediates [3; 4]]
  = None.

(* The closure types of a set are of kind value, and the compiler's
   [Product.Function_slot_indexed.create] stops on another kind. Here
   an alias of kind value to a naked immediate, joined with the unknown
   type, gives the unknown type of naked immediates, which is refused. *)
Definition example_join_closure_types_of_another_kind_statement : Prop :=
  example_join 3
    [exactly_this_closure example_join_function_slot
       [(example_join_function_slot,
         Or_unknown.Known (Function_type 1%positive))]
       [(example_join_function_slot,
         alias_type_of Value (Const (Naked_immediate 1)))]
       [] Alloc_mode.Heap;
     exactly_this_closure example_join_function_slot
       [(example_join_function_slot,
         Or_unknown.Known (Function_type 1%positive))]
       [(example_join_function_slot, unknown Value)] [] Alloc_mode.Heap]
  = None.

(* The alias expands to a head of naked immediates, but the other input
   has a value head. Joining the two reaches the [assert false] of
   [n_way_join_expanded_head] (discrepancy T5b-3). The contract of the
   join asks for kinded types, and this alias is not kinded: its
   constant is not of its kind. *)
Definition example_join_alias_of_another_kind_statement : Prop :=
  example_join 2
    [any_tagged_immediate; Type_value (Ok (Equals (Const (Naked_immediate 1))))]
  = None.
