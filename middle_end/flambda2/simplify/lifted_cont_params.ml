(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                        Guillaume Bury, OCamlPro                        *)
(*                                                                        *)
(*   Copyright 2023--2024 OCamlPro SAS                                    *)
(*   Copyright 2023--2024 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

module BP = Bound_parameter

type t =
  { len : int;
    new_params_indexed : BP.t BP.Map.t;
    keys_newest_first : BP.t list
        (* The keys of [new_params_indexed], the last one added first: the
           parameters are listed in the order in which they were added, not in
           the order of [BP.compare]. *)
  }

let print ppf { len = _; new_params_indexed; keys_newest_first = _ } =
  Format.fprintf ppf "@[<hov 1>(@[<hov 1>(new_params_indexed@ %a)@])@]"
    (BP.Map.print BP.print) new_params_indexed

let empty =
  { len = 0; new_params_indexed = BP.Map.empty; keys_newest_first = [] }

let is_empty { len; _ } = len = 0

let length { len; _ } = len

let new_param t ~replay_history bound_param =
  let key =
    match Replay_history.replay_variable_mapping replay_history with
    | Still_recording -> bound_param
    | Replayed variable_mapping ->
      let param_var, param_duid = BP.var_and_uid bound_param in
      let original_var = Variable.Map.find param_var variable_mapping in
      BP.create original_var (BP.kind bound_param) param_duid
  in
  let keys_newest_first =
    if BP.Map.mem key t.new_params_indexed
    then t.keys_newest_first
    else key :: t.keys_newest_first
  in
  let new_params_indexed = BP.Map.add key bound_param t.new_params_indexed in
  { len = t.len + 1; new_params_indexed; keys_newest_first }

let rename t =
  let bindings =
    List.rev_map
      (fun key -> key, BP.Map.find key t.new_params_indexed)
      t.keys_newest_first
  in
  let keys, bound_param_list = List.split bindings in
  let bound_params = Bound_parameters.create bound_param_list in
  let new_bound_params = Bound_parameters.rename bound_params in
  let renaming =
    Bound_parameters.renaming bound_params ~guaranteed_fresh:new_bound_params
  in
  let new_params_indexed =
    BP.Map.of_list
      (List.combine keys (Bound_parameters.to_list new_bound_params))
  in
  { t with new_params_indexed }, renaming

let fold_aux ~init ~f { len = _; new_params_indexed; keys_newest_first } =
  List.fold_left
    (fun acc key -> f key (BP.Map.find key new_params_indexed) acc)
    init keys_newest_first

let fold ~init ~f t = fold_aux ~init ~f:(fun _ param acc -> f param acc) t

let rec find_arg bp = function
  | [] ->
    Misc.fatal_errorf
      "Missing lifted param id: %a not found in lifted_cont_params stack"
      BP.print bp
  | { len = _; new_params_indexed; keys_newest_first = _ } :: r -> (
    match BP.Map.find_opt bp new_params_indexed with
    | Some param -> BP.simple param
    | None -> find_arg bp r)

(* NOTE about the order of the returned args/params for the {args} and
   {bound_parameters} functions: The exact order does not matter as long as both
   functions return params (or their corresponding arguments) **in the same
   order**.

   Both return them in the order in which the parameters were added. *)
let args ~callee_lifted_params ~caller_stack_lifted_params =
  fold_aux callee_lifted_params ~init:[] ~f:(fun bp_key _callee_param acc ->
      find_arg bp_key caller_stack_lifted_params :: acc)

let bound_parameters t =
  Bound_parameters.create
  @@ fold t ~init:[] ~f:(fun bound_param acc -> bound_param :: acc)
