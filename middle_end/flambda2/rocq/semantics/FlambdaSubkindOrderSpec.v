(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2017--2019 OCamlPro SAS                                    *)
(*   Copyright 2017--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* The order on subkinds: when one says at least as much as another.

   This file is to be reviewed: the definitions and the statements.

   By decision D25, a run is undefined where a parameter is bound to a
   value that does not pass the test of its subkind ([values_of_subkinds],
   FlambdaSubkindSpec.v). If [a] says at least as much as [b], the test
   accepts at [b] every value that it accepts at [a]. The validation asks
   of paired binders that the binder of the term before says at least as
   much as the binder of the term after.

   The order is not the largest with that property. Every subkind says at
   least as much as [Subkind_anything]. A tagged immediate, or a variant
   with no constructor that is a block, says at least as much as a tagged
   immediate: the test of a variant accepts a constant constructor only if
   its number is in the range of a tagged immediate. A boxed number says
   at least as much as a boxed number of the same kind. A variant says at
   least as much as another when each of its constant constructors and
   tags is one of the other's and, for each tag, taking the first entry of
   each, the first gives fields wherever the other does, as many of them,
   each saying at least as much as the other's field at the same place.
   A field or a parameter that may not be null says at least as much as
   the same one that may be. As in the metadata, a shorter list states
   nothing of the parameters left over: a list says at least as much as a
   longer one only if each parameter left over may be null and has the
   subkind [Subkind_anything] ([says_nothing]).

   The statements: the order on lists is reflexive and transitive, and if
   the test accepts values at a list [a], it accepts them at every list
   [b] such that [a] says at least as much as [b]. The proofs are in
   FlambdaSubkindOrderProofs.v, which needs no review. *)

(* One part of this file has the structure of a function of the compiler;
   the file as a whole transcribes no file. The function is
   [With_subkind.Non_null_value_subkind.compatible] of
   middle_end/flambda2/kinds/flambda_kind.ml. The part is the comparison of
   two variants in [subkind_says_at_least], [shapes_say_at_least] and
   [fields_say_at_least]: the shapes are taken tag by tag; a shape that
   gives its fields says as much as one that does not, and not the converse;
   where both give them there must be as many, and they are compared one by
   one, by recursion. The route that is recorded is not a reading of that
   function: the three were moved, clause by clause, from a function in
   OCaml over the compiler's subkinds that the author of this file had
   written for a measurement, which is not in this tree and which compares
   two variants in this way already. No record says whether [compatible]
   was open when that function was written, and it is not claimed that it
   was written without it. What is not as in [compatible]: the constant
   constructors and the tags of the first variant need only be among those
   of the second, where [compatible] asks for the same sets; a variant with
   no constructor that is a block says as much as a tagged immediate;
   whether a field or a parameter may be null is compared; the model's
   subkinds have no shape of a block, which [compatible] compares; of the
   entries of the first variant for one tag only the first is read. The
   order on the lists of parameters and the three statements are this
   work's own.

   The header above is that of
   middle_end/flambda2/kinds/flambda_kind.ml,
   the file of the compiler that the lines above name. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaTermLanguage FlambdaValueSpec
  FlambdaSubkindSpec.
Import ListNotations.

(* ======================================================================== *)
(* The order                                                                *)
(* ======================================================================== *)

(* [shape_of_tag] gives the first entry of [shapes] for a tag: [Some None]
   where that entry does not give the fields. *)
Fixpoint shape_of_tag (tag : Z) (shapes : constructor_shapes)
    : option (option field_subkinds) :=
  match shapes with
  | Shapes_nil => None
  | Shape_undetermined tag' rest =>
    if Z.eqb tag tag' then Some None else shape_of_tag tag rest
  | Shape_determined tag' sks rest =>
    if Z.eqb tag tag' then Some (Some sks) else shape_of_tag tag rest
  end.

(* [a] says at least as much as [b]. In the shapes of a variant, [seen]
   holds the tags of the entries already passed: a later entry for one of
   these tags is ignored, as the test ignores it. *)
Fixpoint subkind_says_at_least (a b : subkind) {struct a} : bool :=
  match b with
  | Subkind_anything => true
  | Subkind_tagged_immediate =>
    match a with
    | Subkind_tagged_immediate => true
    | Subkind_variant _ Shapes_nil => true
    | Subkind_anything | Subkind_boxed_number _ | Subkind_variant _ _ =>
      false
    end
  | Subkind_boxed_number n' =>
    match a with
    | Subkind_boxed_number n => boxable_number_eqb n n'
    | Subkind_anything | Subkind_tagged_immediate | Subkind_variant _ _ =>
      false
    end
  | Subkind_variant consts' shapes' =>
    match a with
    | Subkind_variant consts shapes =>
      forallb (fun i => existsb (Z.eqb i) consts') consts
      && shapes_say_at_least [] shapes shapes'
    | Subkind_anything | Subkind_tagged_immediate | Subkind_boxed_number _ =>
      false
    end
  end
with shapes_say_at_least (seen : list Z) (shapes shapes' : constructor_shapes)
    {struct shapes} : bool :=
  match shapes with
  | Shapes_nil => true
  | Shape_undetermined tag rest =>
    (existsb (Z.eqb tag) seen
     || match shape_of_tag tag shapes' with
        | Some None => true
        | Some (Some _) | None => false
        end)
    && shapes_say_at_least (tag :: seen) rest shapes'
  | Shape_determined tag sks rest =>
    (existsb (Z.eqb tag) seen
     || match shape_of_tag tag shapes' with
        | Some None => true
        | Some (Some sks') => fields_say_at_least sks sks'
        | None => false
        end)
    && shapes_say_at_least (tag :: seen) rest shapes'
  end
with fields_say_at_least (sks sks' : field_subkinds) {struct sks} : bool :=
  match sks, sks' with
  | Fields_nil, Fields_nil => true
  | Fields_cons nullable sk rest, Fields_cons nullable' sk' rest' =>
    (negb nullable || nullable')
    && subkind_says_at_least sk sk'
    && fields_say_at_least rest rest'
  | _, _ => false
  end.

(* Whether what one parameter states, whether it may be null and its
   subkind, says at least as much as what another states. *)
Definition param_says_at_least (a b : param_subkind) : bool :=
  (negb (fst a) || fst b) && subkind_says_at_least (snd a) (snd b).

(* Whether the list that one binder states says at least as much as the
   list of another. A list that is shorter states nothing of the
   parameters that are left. *)
Fixpoint params_say_at_least (a b : list param_subkind) {struct b} : bool :=
  match b with
  | [] => true
  | pb :: b' =>
    match a with
    | [] => says_nothing (fst pb) (snd pb) && params_say_at_least [] b'
    | pa :: a' => param_says_at_least pa pb && params_say_at_least a' b'
    end
  end.

(* ======================================================================== *)
(* The statements                                                           *)
(* ======================================================================== *)

Definition params_say_at_least_refl_statement : Prop :=
  ∀ a : list param_subkind, params_say_at_least a a = true.

Definition params_say_at_least_trans_statement : Prop :=
  ∀ a b c : list param_subkind,
    params_say_at_least a b = true ->
    params_say_at_least b c = true ->
    params_say_at_least a c = true.

(* If the test of the machine accepts values at a list [a], it accepts
   them at every list [b] such that [a] says at least as much as [b]. *)
Definition values_of_subkinds_weaken_statement : Prop :=
  ∀ (statics : static_env) (vs : list value) (a b : list param_subkind),
    params_say_at_least a b = true ->
    values_of_subkinds statics vs a = true ->
    values_of_subkinds statics vs b = true.
