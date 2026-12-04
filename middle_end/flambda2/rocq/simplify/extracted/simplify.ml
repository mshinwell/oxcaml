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

(* Extracted by Rocq from middle_end/flambda2/rocq/simplify/Simplify.v, which
   follows middle_end/flambda2/simplify/simplify.ml function by function. Do not
   edit this file: change the .v file and run make in
   middle_end/flambda2/rocq/simplify. *)

open! Simplify_import

type simplify_result =
  { free_names : Name_occurrences.t;
    final_typing_env : Typing_env.t;
    all_code : Exported_code.t;
    slot_offsets : Slot_offsets.t;
    unit : Flambda_unit.t
  }

open Port_monad

(** val run : Flambda_cmx.loader -> Target_system.Machine_width.t -> int ->
    Slot_offsets.t Code_id.Map.t -> Flambda_unit.t -> simplify_result coq_M **)

let run cmx_loader machine_width round code_slot_offsets unit0 =
  let return_continuation = FU.return_continuation unit0 in
  let exn_continuation = FU.exn_continuation unit0 in
  let toplevel_my_alloc_region = FU.toplevel_my_alloc_region unit0 in
  let module_symbol = FU.module_symbol unit0 in
  let resolver = Flambda_cmx.load_cmx_file_contents cmx_loader in
  let get_imported_code = Flambda_cmx.get_imported_code cmx_loader in
  let denv =
    DE.create round machine_width resolver get_imported_code
      (Flambda_features.float_const_prop ())
      exn_continuation return_continuation toplevel_my_alloc_region
  in
  let dacc = DA.create denv code_slot_offsets Continuation_uses_env.empty in
  let body, uacc =
    Simplify_expr.simplify_toplevel dacc (FU.body unit0) return_continuation
      (Flambda_arity.create_singletons (K.With_subkind.any_value :: []))
      exn_continuation
  in
  let body0 = Rebuilt_expr.to_expr body (UA.are_rebuilding_terms uacc) in
  let name_occurrences = UA.name_occurrences uacc in
  let () =
    NO.fold_names name_occurrences () (fun _ name ->
        Name.pattern_match name
          (fun var ->
            if Stdlib.not (Variable.equal var toplevel_my_alloc_region)
            then
              Misc.fatal_errorf
                "Variable %a not expected to be free in whole-compilation-unit \
                 term:@ %a"
                Variable.print var Expr.print body0
            else ())
          (fun _ -> ()))
  in
  let () =
    if Stdlib.not (LCS.is_empty (UA.lifted_constants uacc))
    then
      Misc.fatal_errorf "Lifted constants accumulator should be empty:@ %a"
        UA.print uacc
    else ()
  in
  let final_typing_env =
    let cont_uses_env = DA.continuation_uses_env (UA.creation_dacc uacc) in
    match
      Continuation_uses_env.get_typing_env_no_more_than_one_use cont_uses_env
        return_continuation
    with
    | Some final_typing_env -> final_typing_env
    | None ->
      TE.add_symbol_definition (TE.create machine_width resolver) module_symbol
  in
  let () = TE.notify_test_observer final_typing_env return_continuation in
  let all_code =
    Exported_code.merge (UA.all_code uacc)
      (Exported_code.mark_as_imported (get_imported_code ()))
  in
  let name_occurrences0 = UA.name_occurrences uacc in
  let slot_offsets =
    match UA.slot_offsets uacc with
    | Known slot_offsets -> slot_offsets
    | Unknown ->
      Misc.fatal_error "Slot offsets must be computed and cannot be unknown"
  in
  let unit1 =
    FU.create return_continuation exn_continuation toplevel_my_alloc_region
      body0 module_symbol
  in
  (fun x__1 x__2 x__3 x__4 x__5 ->
    { free_names = x__1;
      final_typing_env = x__2;
      all_code = x__3;
      slot_offsets = x__4;
      unit = x__5
    })
    name_occurrences0 final_typing_env all_code slot_offsets unit1
