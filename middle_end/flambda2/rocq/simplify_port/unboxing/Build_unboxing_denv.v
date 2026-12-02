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
   middle_end/flambda2/simplify/unboxing/build_unboxing_denv.ml (Git blob
   dadd8c183fc46486a88ad95d3e5a404a5a010b19): the short name [U] that it gives
   to a module and its definitions [add_equation_on_var],
   [denv_of_number_decision] and [denv_of_decision], under the compiler's
   names; the numbers in the comments are the lines of that file. tools/portgen
   wrote it from the compiler's typed tree of that file. The Rocq-specific
   forms (the monad, introduced temporaries [tmpN], positional application and
   explicit fuel) are translation conventions specified by GUIDE.md; the
   translated definitions and their control flow still follow that file. It has
   one comment PORT-GAP, at the place where the text departs from that file. No
   proof. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Import Simplify_import.
From SimplifyPort.decl Require Alloc_mode Flambda_debug_uid Flambda_kind
  Int_ids List Misc Name Name_mode Or_bottom Simple Tag Unboxing_types
  Value_slot Variable_.
(* CONSTRUCTORS-WITHOUT-MODULE: Flambda_kind.Naked_number_kind.t Or_bottom.t
   Unboxing_types.const_ctors_decision Unboxing_types.unboxing_decision *)
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* 17 *)
(*OCAML
open! Simplify_import
OCAML*)

(* 18 *)
From SimplifyPort.abbrev.build_unboxing_denv Require Import Port_abbreviations.

(*OCAML
module U = Unboxing_types
OCAML*)

(* 20-26 *)
Definition add_equation_on_var (denv : DE.t) (var : Int_ids.Variable_.t)
    (shape : T.t) : M DE.t :=
  let* kind := T.kind shape in
  let* var_type :=
    let! tmp1 := Simple.var var in
    T.alias_type_of kind tmp1
  in
  let! tmp1 := DE.typing_env denv in
  let! tmp2 := T.meet tmp1 var_type shape in
  match tmp2 with
  | Or_bottom.Ok (_ty, typing_env) => DE.with_typing_env denv typing_env
  | Or_bottom.Bottom =>
    fatal_errorf0 "Meet failed whereas prove and meet previously succeeded"
  end.

(* 28-32 *)
Definition denv_of_number_decision (naked_kind : K.t) (shape : T.t)
    (param_var : Int_ids.Variable_.t)
    (param_var_debug_uid : Flambda_debug_uid.t) (naked_var : Variable_.t)
    (denv : DE.t) : M DE.t :=
  let* naked_name :=
    VB.create naked_var param_var_debug_uid Name_mode.normal
  in
  let* denv := DE.define_extra_variable denv naked_name naked_kind in
  add_equation_on_var denv param_var shape.

(* 34-291 *)
(* PORT-GAP(loose): line 41, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the record
   pattern; line 51, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the reading of the field
   [epa]; line 62, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the reading of the field
   [decision]; line 62, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the reading of
   the field [epa]; line 68, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the record
   pattern; line 76, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the record pattern; line
   87, the type of the record is abstract in Rocq: its eliminator
   [Unboxing_types.match_field_decision] stands for the reading of the field
   [decision]; line 87, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the reading of
   the field [epa]; line 164, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the record
   pattern; line 180, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the reading of
   the field [epa]; line 195, the type of the record is abstract in Rocq: its
   eliminator [Unboxing_types.match_field_decision] stands for the reading of
   the field [decision]; line 195, the type of the record is abstract in Rocq:
   its eliminator [Unboxing_types.match_field_decision] stands for the reading
   of the field [epa]. *)
Fixpoint denv_of_decision (fuel : fuel) (denv : DE.t) (param_var : Variable_.t)
    (decision : U.decision_) {struct fuel} : M DE.t :=
  recursive! fuel in
  match decision with
  | U.Do_not_unbox _ => ret denv
  | U.Unbox (U.Unique_tag_and_size tag shape fields) =>
    let* denv :=
      Misc.Stdlib.List.fold_lefti
        (fun (index : int) (denv : DE.t) (field_decision : U.field_decision) =>
         Unboxing_types.match_field_decision field_decision
           (fun
                '{| Unboxing_types.Extra_param_and_args.param := var; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}
                _ _ =>
            let* v := VB.create var param_debug_uid Name_mode.normal in
            let! tmp1 := K.Block_shape.element_kind shape index in
            DE.define_extra_variable denv v tmp1))
        denv fields
    in
    let& type_of_var :=
      fun (index : int) (field : U.field_decision) =>
      let! tmp1 :=
        Unboxing_types.match_field_decision field (fun epa _ _ => ret epa)
      in
      let! tmp2 :=
        Simple.var tmp1.(Unboxing_types.Extra_param_and_args.param)
      in
      let! tmp3 := K.Block_shape.element_kind shape index in
      T.alias_type_of tmp3 tmp2
    in
    let* field_types := List.mapi type_of_var fields in
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      let! tmp2 := DE.machine_width denv in
      T.immutable_block tmp2 false tag shape tmp1 field_types
    in
    let* denv := add_equation_on_var denv param_var shape in
    List.fold_left
      (fun (denv : DE.t) (field : U.field_decision) =>
       let! tmp1 :=
         Unboxing_types.match_field_decision field
           (fun _ decision1 _ => ret decision1)
       in
       let! tmp2 :=
         Unboxing_types.match_field_decision field (fun epa _ _ => ret epa)
       in
       denv_of_decision fuel denv
         tmp2.(Unboxing_types.Extra_param_and_args.param) tmp1)
      denv fields
  | U.Unbox (U.Closure_single_entry function_slot vars_within_closure) =>
    let* denv :=
      Value_slot.Map.fold
        (fun (_ : Value_slot.Map.key) (field_decision : U.field_decision)
             (denv : DE.t) =>
         Unboxing_types.match_field_decision field_decision
           (fun
                '{| Unboxing_types.Extra_param_and_args.param := var; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}
                _ kind =>
            let* v := VB.create var param_debug_uid Name_mode.normal in
            let! tmp1 := K.With_subkind.kind kind in
            DE.define_extra_variable denv v tmp1))
        vars_within_closure denv
    in
    let* map :=
      Value_slot.Map.map
        (fun (field_decision : U.field_decision) =>
         Unboxing_types.match_field_decision field_decision
           (fun
                '{| Unboxing_types.Extra_param_and_args.param := var; Unboxing_types.Extra_param_and_args.param_debug_uid := _; Unboxing_types.Extra_param_and_args.args := _ |}
                _ kind =>
            let! tmp1 := K.With_subkind.kind kind in
            ret (var, tmp1)))
        vars_within_closure
    in
    let* shape :=
      T.closure_with_at_least_these_value_slots function_slot map
    in
    let* denv := add_equation_on_var denv param_var shape in
    Value_slot.Map.fold
      (fun (_ : Value_slot.Map.key) (field : U.field_decision) (denv : DE.t) =>
       let! tmp1 :=
         Unboxing_types.match_field_decision field
           (fun _ decision1 _ => ret decision1)
       in
       let! tmp2 :=
         Unboxing_types.match_field_decision field (fun epa _ _ => ret epa)
       in
       denv_of_decision fuel denv
         tmp2.(Unboxing_types.Extra_param_and_args.param) tmp1)
      vars_within_closure denv
  | U.Unbox (U.Variant tag const_ctors fields_by_tag) =>
    (* Adapt the denv for the tag *)
    let* tag_v :=
      VB.create tag.(Unboxing_types.Extra_param_and_args.param)
        tag.(Unboxing_types.Extra_param_and_args.param_debug_uid)
        Name_mode.normal
    in
    let* denv := DE.define_extra_variable denv tag_v K.naked_immediate in
    let* denv :=
      DE.map_typing_env denv
        (fun (tenv : TE.t) =>
         let! tmp1 := Simple.var param_var in
         let! tmp2 :=
           Name.var tag.(Unboxing_types.Extra_param_and_args.param)
         in
         TE.add_get_tag_relation tenv tmp2 tmp1)
    in
    let* get_tag_prim :=
      let! tmp1 := Name.var param_var in
      P.Eligible_for_cse.create_get_tag tmp1
    in
    let* denv :=
      let! tmp1 :=
        Simple.var tag.(Unboxing_types.Extra_param_and_args.param)
      in
      DE.add_cse denv get_tag_prim tmp1 Name_mode.normal
    in
    (* Same thing for is_int *)
    let* denv :=
      match const_ctors with
      | U.Zero => ret denv
      | U.At_least_one is_int _ =>
        let* is_int_v :=
          VB.create is_int.(Unboxing_types.Extra_param_and_args.param)
            is_int.(Unboxing_types.Extra_param_and_args.param_debug_uid)
            Name_mode.normal
        in
        let* denv :=
          DE.define_extra_variable denv is_int_v K.naked_immediate
        in
        let* denv :=
          DE.map_typing_env denv
            (fun (tenv : TE.t) =>
             let! tmp1 := Simple.var param_var in
             let! tmp2 :=
               Name.var is_int.(Unboxing_types.Extra_param_and_args.param)
             in
             TE.add_is_int_relation tenv tmp2 tmp1)
        in
        let* is_int_prim :=
          let! tmp1 := Name.var param_var in
          P.Eligible_for_cse.create_is_int true tmp1
        in
        let* denv :=
          let! tmp1 :=
            Simple.var is_int.(Unboxing_types.Extra_param_and_args.param)
          in
          DE.add_cse denv is_int_prim tmp1 Name_mode.normal
        in
        ret denv
      end
    in
    let* '(denv, const_ctors) :=
      match const_ctors with
      | U.Zero =>
        let! tmp1 := T.bottom K.naked_immediate in
        ret (denv, tmp1)
      | U.At_least_one _ (U.Do_not_unbox _) =>
        let! tmp1 := T.unknown K.naked_immediate in
        ret (denv, tmp1)
      | U.At_least_one _ (U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_immediate ctor_epa)) =>
        let* v :=
          VB.create ctor_epa.(Unboxing_types.Extra_param_and_args.param)
            ctor_epa.(Unboxing_types.Extra_param_and_args.param_debug_uid)
            Name_mode.normal
        in
        let* denv := DE.define_extra_variable denv v K.naked_immediate in
        let* ty :=
          let! tmp1 :=
            Simple.var ctor_epa.(Unboxing_types.Extra_param_and_args.param)
          in
          T.alias_type_of K.naked_immediate tmp1
        in
        ret (denv, ty)
      | U.At_least_one _ (U.Unbox (U.Unique_tag_and_size _ _ _ | U.Variant _ _ _ | U.Closure_single_entry _ _ | U.Number (Flambda_kind.Naked_number_kind.Naked_float | Flambda_kind.Naked_number_kind.Naked_float32 | Flambda_kind.Naked_number_kind.Naked_int8 | Flambda_kind.Naked_number_kind.Naked_int16 | Flambda_kind.Naked_number_kind.Naked_int32 | Flambda_kind.Naked_number_kind.Naked_int64 | Flambda_kind.Naked_number_kind.Naked_nativeint | Flambda_kind.Naked_number_kind.Naked_vec128 | Flambda_kind.Naked_number_kind.Naked_vec256 | Flambda_kind.Naked_number_kind.Naked_vec512 | Flambda_kind.Naked_number_kind.Naked_mask) _)) =>
        fatal_errorf0
          "Variant constant constructor unboxed with a kind other than naked_immediate."
      end
    in
    let* denv :=
      Tag.Scannable.Map.fold
        (fun (_ : Tag.Scannable.Map.key)
             (x : (Flambda_kind.Block_shape.t * list U.field_decision))
             (denv : DE.t) =>
         let* '(shape, block_fields) := ret x in
         Misc.Stdlib.List.fold_lefti
           (fun (index : int) (denv : DE.t) (field_decision : U.field_decision)
                =>
            Unboxing_types.match_field_decision field_decision
              (fun
                   '{| Unboxing_types.Extra_param_and_args.param := var; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}
                   _ _ =>
               let* v := VB.create var param_debug_uid Name_mode.normal in
               let! tmp1 := K.Block_shape.element_kind shape index in
               DE.define_extra_variable denv v tmp1))
           denv block_fields)
        fields_by_tag denv
    in
    let* non_const_ctors :=
      Tag.Scannable.Map.map
        (fun
             '((shape, block_fields) : (Flambda_kind.Block_shape.t * list U.field_decision))
             =>
         let! tmp1 :=
           List.mapi
             (fun (i : int) (field : U.field_decision) =>
              let! tmp2 :=
                Unboxing_types.match_field_decision field
                  (fun epa _ _ => ret epa)
              in
              let! tmp3 :=
                Simple.var tmp2.(Unboxing_types.Extra_param_and_args.param)
              in
              let! tmp4 := K.Block_shape.element_kind shape i in
              T.alias_type_of tmp4 tmp3)
             block_fields
         in
         ret (shape, tmp1))
        fields_by_tag
    in
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      let! tmp2 := DE.machine_width denv in
      T.variant tmp2 const_ctors non_const_ctors tmp1
    in
    let* denv := add_equation_on_var denv param_var shape in
    (* Recurse on the fields *)
    Tag.Scannable.Map.fold
      (fun (_ : Tag.Scannable.Map.key)
           (x : (Flambda_kind.Block_shape.t * list U.field_decision))
           (denv : DE.t) =>
       let* '(_shape, block_fields) := ret x in
       List.fold_left
         (fun (denv : DE.t) (field : U.field_decision) =>
          let! tmp1 :=
            Unboxing_types.match_field_decision field
              (fun _ decision1 _ => ret decision1)
          in
          let! tmp2 :=
            Unboxing_types.match_field_decision field (fun epa _ _ => ret epa)
          in
          denv_of_decision fuel denv
            tmp2.(Unboxing_types.Extra_param_and_args.param) tmp1)
         denv block_fields)
      fields_by_tag denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_immediate {| Unboxing_types.Extra_param_and_args.param := naked_immediate; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape := T.tagged_immediate_alias_to naked_immediate in
    denv_of_number_decision K.naked_immediate shape param_var param_debug_uid
      naked_immediate denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_float32 {| Unboxing_types.Extra_param_and_args.param := naked_float32; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_float32_alias_to naked_float32 tmp1
    in
    denv_of_number_decision K.naked_float32 shape param_var param_debug_uid
      naked_float32 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_float {| Unboxing_types.Extra_param_and_args.param := naked_float; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_float_alias_to naked_float tmp1
    in
    denv_of_number_decision K.naked_float shape param_var param_debug_uid
      naked_float denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_int8 {| Unboxing_types.Extra_param_and_args.param := naked_int8; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let& shape := T.any_naked_int8 in
    denv_of_number_decision K.naked_int8 shape param_var param_debug_uid
      naked_int8 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_int16 {| Unboxing_types.Extra_param_and_args.param := naked_int16; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let& shape := T.any_naked_int16 in
    denv_of_number_decision K.naked_int16 shape param_var param_debug_uid
      naked_int16 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_int32 {| Unboxing_types.Extra_param_and_args.param := naked_int32; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_int32_alias_to naked_int32 tmp1
    in
    denv_of_number_decision K.naked_int32 shape param_var param_debug_uid
      naked_int32 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_int64 {| Unboxing_types.Extra_param_and_args.param := naked_int64; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_int64_alias_to naked_int64 tmp1
    in
    denv_of_number_decision K.naked_int64 shape param_var param_debug_uid
      naked_int64 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_nativeint {| Unboxing_types.Extra_param_and_args.param := naked_nativeint; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_nativeint_alias_to naked_nativeint tmp1
    in
    denv_of_number_decision K.naked_nativeint shape param_var param_debug_uid
      naked_nativeint denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_vec128 {| Unboxing_types.Extra_param_and_args.param := naked_vec128; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_vec128_alias_to naked_vec128 tmp1
    in
    denv_of_number_decision K.naked_vec128 shape param_var param_debug_uid
      naked_vec128 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_vec256 {| Unboxing_types.Extra_param_and_args.param := naked_vec256; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_vec256_alias_to naked_vec256 tmp1
    in
    denv_of_number_decision K.naked_vec256 shape param_var param_debug_uid
      naked_vec256 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_vec512 {| Unboxing_types.Extra_param_and_args.param := naked_vec512; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_vec512_alias_to naked_vec512 tmp1
    in
    denv_of_number_decision K.naked_vec512 shape param_var param_debug_uid
      naked_vec512 denv
  | U.Unbox (U.Number Flambda_kind.Naked_number_kind.Naked_mask {| Unboxing_types.Extra_param_and_args.param := naked_mask; Unboxing_types.Extra_param_and_args.param_debug_uid := param_debug_uid; Unboxing_types.Extra_param_and_args.args := _ |}) =>
    let* shape :=
      let! tmp1 := Alloc_mode.For_types.unknown tt in
      T.boxed_mask_alias_to naked_mask tmp1
    in
    denv_of_number_decision K.naked_mask shape param_var param_debug_uid
      naked_mask denv
  end.
