(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows
   middle_end/flambda2/simplify/unboxing/is_unboxing_beneficial.ml (Git blob
   9b9a8b2168a343a0a913fbf5df9ba6c201be9957): the short names [U] and
   [Extra_param_and_args] that it gives to modules and its definitions
   [is_unboxing_beneficial_for_epa] and [filter_non_beneficial_decisions],
   under the compiler's names; the numbers in the comments are the lines of
   that file. tools/portgen wrote it from the compiler's typed tree of that
   file. The Rocq-specific forms (the monad, introduced temporaries [tmpN],
   positional application and explicit fuel) are translation conventions
   specified by GUIDE.md; the translated definitions and their control flow
   still follow that file. It has one comment PORT-GAP, at the place where the
   text departs from that file. No proof. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Import Simplify_import.
From SimplifyPort.decl Require Apply_cont_rewrite_id
  Continuation_extra_params_and_args Flambda_kind Int_ids List Reg_width_const
  Simple Tag Unboxing_types Value_slot.
(* CONSTRUCTORS-WITHOUT-MODULE: Flambda_kind.Naked_number_kind.t
   Unboxing_types.do_not_unbox_reason Unboxing_types.unboxing_decision *)
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* 17 *)
(*OCAML
open! Simplify_import
OCAML*)

(* 18-19 *)
From SimplifyPort.abbrev.is_unboxing_beneficial Require Import Port_abbreviations.

(*OCAML
module U = Unboxing_types
module Extra_param_and_args = U.Extra_param_and_args
OCAML*)

(* 21-33 *)
Definition is_unboxing_beneficial_for_epa (epa : Extra_param_and_args.t)
    : M bool :=
  Apply_cont_rewrite_id.Map.exists_
    (fun (_ : Apply_cont_rewrite_id.Map.key)
         (extra_arg : Continuation_extra_params_and_args.Extra_arg.t) =>
     match extra_arg with
     | Continuation_extra_params_and_args.Extra_arg.Already_in_scope simple =>
       Simple.pattern_match simple
         (fun (_ : Int_ids.Name.t) (_ : Int_ids.Coercion.t) => ret true)
         (fun (const : Int_ids.Const.t) =>
          let! tmp1 := Reg_width_const.is_poison const in
          match tmp1 with
          | Some _ => ret false
          | None => ret true
          end)
     | Continuation_extra_params_and_args.Extra_arg.New_let_binding _ _
     | Continuation_extra_params_and_args.Extra_arg.New_let_binding_with_named_args _ _ =>
       ret false
     end)
    epa.(Unboxing_types.Extra_param_and_args.args).

(* 35-98 *)
(* PORT-GAP(loose): line 41, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the record
   pattern; line 57, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the record pattern; line
   74, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the record pattern. *)
Fixpoint filter_non_beneficial_decisions (fuel : fuel) (decision : U.decision_)
    {struct fuel} : M U.decision_ :=
  recursive! fuel in
  let& matched := decision in
  match matched with
  | U.Do_not_unbox _ => ret decision
  | U.Unbox (U.Unique_tag_and_size tag shape fields) =>
    let* '(is_unboxing_beneficial, fields) :=
      List.fold_left_map
        (fun (is_unboxing_beneficial : bool)
             (field_decision : U.field_decision) =>
         Unboxing_types.match_field_decision field_decision
           (fun epa decision kind =>
            let* is_unboxing_beneficial :=
              or_else is_unboxing_beneficial
                (is_unboxing_beneficial_for_epa epa)
            in
            let* decision := filter_non_beneficial_decisions fuel decision in
            ret
              (is_unboxing_beneficial,
               Unboxing_types.mk_field_decision epa decision kind)))
        false fields
    in
    if is_unboxing_beneficial
    then ret (U.Unbox (U.Unique_tag_and_size tag shape fields))
    else ret (U.Do_not_unbox U.Not_beneficial)
  | U.Unbox (U.Closure_single_entry function_slot vars_within_closure) =>
    let* is_unboxing_beneficial := mk_ref false in
    let* vars_within_closure :=
      Value_slot.Map.map
        (fun (field_decision : U.field_decision) =>
         Unboxing_types.match_field_decision field_decision
           (fun epa decision kind =>
            (let! tmp1 := get is_unboxing_beneficial in
             let! tmp2 := or_else tmp1 (is_unboxing_beneficial_for_epa epa) in
             set is_unboxing_beneficial tmp2) ;;
            let* decision := filter_non_beneficial_decisions fuel decision in
            ret (Unboxing_types.mk_field_decision epa decision kind)))
        vars_within_closure
    in
    let! tmp1 := get is_unboxing_beneficial in
    if tmp1
    then
      ret (U.Unbox (U.Closure_single_entry function_slot vars_within_closure))
    else ret (U.Do_not_unbox U.Not_beneficial)
  | U.Unbox (U.Variant tag const_ctors fields_by_tag) =>
    let* is_unboxing_beneficial := mk_ref false in
    let* fields_by_tag :=
      Tag.Scannable.Map.map
        (fun
             '((shape, fields) : (Flambda_kind.Block_shape.t * list U.field_decision))
             =>
         let! tmp1 :=
           List.map
             (fun (field_decision : U.field_decision) =>
              Unboxing_types.match_field_decision field_decision
                (fun epa decision kind =>
                 (let! tmp2 := get is_unboxing_beneficial in
                  let! tmp3 :=
                    or_else tmp2 (is_unboxing_beneficial_for_epa epa)
                  in
                  set is_unboxing_beneficial tmp3) ;;
                 let* decision :=
                   filter_non_beneficial_decisions fuel decision
                 in
                 ret (Unboxing_types.mk_field_decision epa decision kind)))
             fields
         in
         ret (shape, tmp1))
        fields_by_tag
    in
    let! tmp1 := get is_unboxing_beneficial in
    if tmp1
    then ret (U.Unbox (U.Variant tag const_ctors fields_by_tag))
    else ret (U.Do_not_unbox U.Not_beneficial)
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_immediate _) =>
    let& decision := matched in
    (* At worst, this unboxing untags an integer *)
    ret decision
  | U.Unbox (U.Number (Flambda_kind.Naked_number_kind.Naked_float | Flambda_kind.Naked_number_kind.Naked_float32 | Flambda_kind.Naked_number_kind.Naked_int8 | Flambda_kind.Naked_number_kind.Naked_int16 | Flambda_kind.Naked_number_kind.Naked_int32 | Flambda_kind.Naked_number_kind.Naked_int64 | Flambda_kind.Naked_number_kind.Naked_nativeint | Flambda_kind.Naked_number_kind.Naked_vec128 | Flambda_kind.Naked_number_kind.Naked_vec256 | Flambda_kind.Naked_number_kind.Naked_vec512 | Flambda_kind.Naked_number_kind.Naked_mask) epa) =>
    let& decision := matched in
    let! tmp1 := is_unboxing_beneficial_for_epa epa in
    if tmp1 then ret decision else ret (U.Do_not_unbox U.Not_beneficial)
  end.
