open Flambda2_identifiers

(* [Reg_width_const.const_null] is made once, when the compiler is loaded. After
   [Int_ids.reset] it must still be the constant [Null], and a [Null] that is
   imported after the reset must be that same constant. *)

let is_null_by_descr const =
  match Reg_width_const.descr const with
  | Null -> true
  | Naked_immediate _ | Tagged_immediate _ | Naked_float32 _ | Naked_float _
  | Naked_int8 _ | Naked_int16 _ | Naked_int32 _ | Naked_int64 _
  | Naked_nativeint _ | Naked_vec128 _ | Naked_vec256 _ | Naked_vec512 _
  | Naked_mask _ | Poison _ ->
    false

let () =
  let null = Reg_width_const.const_null in
  let exported = Reg_width_const.export (Reg_width_const.Set.singleton null) in
  Int_ids.reset ();
  Format.eprintf "after a reset, const_null is Null: %b@."
    (is_null_by_descr Reg_width_const.const_null);
  let imported = Reg_width_const.import exported null in
  Format.eprintf "after a reset, an imported Null is Null: %b@."
    (is_null_by_descr imported);
  Format.eprintf "after a reset, an imported Null is const_null: %b@."
    (Reg_width_const.is_null imported)
