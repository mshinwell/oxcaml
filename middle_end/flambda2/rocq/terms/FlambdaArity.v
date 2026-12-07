(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* Arities, after kinds/flambda_arity.ml of the compiler: what the
   parameters of a function or of a handler, or its results, are made
   of, and the functions on them that the model uses. In this order:
   - [arity_component], the compiler's [Flambda_arity.Component.t]
     without subkinds: a kind ([Singleton]) or an unboxed product of
     components, which stands for as many variables as it has kinds in
     it; and [arity], one component to a parameter;
   - [unarize_component], [unarize] and [unarize_per_parameter], the
     kinds of the variables that an arity stands for, left to right, as
     one list or as one list to a parameter;
   - [arity_of_kinds], the arity of parameters none of which is an
     unboxed product ([Flambda_arity.create_singletons]);
   - [arity_component_eq_dec], [arity_eqb] and [kinds_per_parameter_eqb],
     the tests of equality;
   - [cardinal_unarized], how many variables an arity stands for, and
     [partially_apply], the arity that is left once some parameters are
     given.
   The comment on each function names the function of [Flambda_arity]
   that it is after. What code and handlers state of their parameters
   beyond kinds is kept apart, in their metadata (FlambdaCodeMetadata.v,
   FlambdaTermLanguage.v).
   Where its parts come from: PROVENANCE.md of this folder. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaKind.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* [Flambda_arity.Component.t], without subkinds: what one parameter of a
   function, or its result, is made of. An unboxed product stands for as
   many variables as it has kinds in it, and the unboxed product of
   nothing ("void") for none. (The warning silenced is about induction
   schemes through the list, which nothing uses.) *)

Inductive arity_component : Type :=
  | Singleton (k : flambda_kind)
  | Unboxed_product (components : list arity_component).

(* [Flambda_arity.t] (at [`Complex]): one component to a parameter. *)
Definition arity : Type := list arity_component.

(* [Flambda_arity.Component.unarize]: the kinds of the variables that a
   component stands for, left to right. *)
Fixpoint unarize_component (c : arity_component) : list flambda_kind :=
  match c with
  | Singleton k => [k]
  | Unboxed_product components => flat_map unarize_component components
  end.

(* [Flambda_arity.unarize]. *)
Definition unarize (a : arity) : list flambda_kind :=
  flat_map unarize_component a.

(* [Flambda_arity.unarize_per_parameter]. *)
Definition unarize_per_parameter (a : arity) : list (list flambda_kind) :=
  map unarize_component a.

(* [Flambda_arity.create_singletons]: the arity of parameters none of
   which is an unboxed product. *)
Definition arity_of_kinds (kinds : list flambda_kind) : arity :=
  map Singleton kinds.

Definition arity_component_eq_dec :
  ∀ c c' : arity_component, {c = c'} + {c <> c'}.
Proof.
  fix eq_dec 1. intros [k | components] [k' | components'];
    try (right; discriminate).
  - destruct (kind_eq_dec k k') as [-> | Hne];
      [ left; reflexivity | right; congruence ].
  - destruct (list_eq_dec eq_dec components components') as [-> | Hne];
      [ left; reflexivity | right; congruence ].
Defined.

(* [Flambda_arity.equal_ignoring_subkinds]: the same components, with the
   same unboxed products in them. *)
Definition arity_eqb (a a' : arity) : bool :=
  if list_eq_dec arity_component_eq_dec a a' then true else false.

(* Equality of lists of lists of kinds, one list to a parameter. *)
Definition kinds_per_parameter_eqb
    (kinds kinds' : list (list flambda_kind)) : bool :=
  if list_eq_dec (list_eq_dec kind_eq_dec) kinds kinds' then true else false.

(* [Flambda_arity.cardinal_unarized]: how many variables the parameters
   of an arity are, unarized. *)
Definition cardinal_unarized (a : arity) : nat := length (unarize a).

(* [Flambda_arity.partially_apply]: the arity that is left once the
   first [provided] parameters are given. *)
Definition partially_apply (a : arity) (provided : nat) : arity :=
  skipn provided a.
