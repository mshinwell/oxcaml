open Flambda2_bound_identifiers
open Flambda2_identifiers
open Flambda2_kinds
open Flambda2_nominal
open Flambda2_numbers
open Flambda2_term_basics
module K = Flambda_kind
module T = Flambda2_types
module TE = T.Typing_env

(* An equation is added to a canonical name, and the meet that this runs makes
   the name an alias of another name. The type that the meet answers must then
   go to that other name, and the first name must keep its alias type. Run with
   the check that a type which is not an alias is only given to a canonical
   name. *)

let machine_width = Target_system.Machine_width.Sixty_four

let test_alias_during_meet () =
  let y = Variable.create "y" K.value in
  let x = Variable.create "x" K.value in
  let env =
    List.fold_left
      (fun env var ->
        TE.add_definition env
          (Bound_name.create_var
             (Bound_var.create var Flambda_debug_uid.none Name_mode.normal))
          K.value)
      (TE.create ~resolver:(fun _ -> None) ~machine_width)
      [y; x]
  in
  let alias var = T.alias_type_of K.value (Simple.var var) in
  let block fields =
    T.immutable_block ~machine_width ~is_unique:false Tag.zero
      ~shape:(K.Block_shape.Scannable Value_only) Alloc_mode.For_types.heap
      ~fields
  in
  (* [x] is a block whose first field is [y]. *)
  let env =
    TE.add_equation env (Name.var x) (block [alias y; T.any_tagged_immediate])
  in
  (* The new type of [x] says that the first field is [x], which makes [x] an
     alias of [y], and that the second field is 5 or 6. *)
  let five_or_six =
    T.these_tagged_immediates
      (Target_ocaml_int.Set.of_list
         (List.map (Target_ocaml_int.of_int machine_width) [5; 6]))
  in
  let env = TE.add_equation env (Name.var x) (block [alias x; five_or_six]) in
  List.iter
    (fun var ->
      Format.eprintf "@[<hov 2>%a :@ %a@]@." Variable.print var T.print
        (TE.find env (Name.var var) (Some K.value)))
    [y; x]

let () =
  let comp_unit =
    let linkage_name = Compilation_unit.Name.of_string "camlTest" in
    Compilation_unit.create Compilation_unit.Prefix.empty linkage_name
  in
  let unit_info = Unit_info.make_dummy ~input_name:"camlTest" comp_unit in
  Env.set_current_unit unit_info;
  Oxcaml_flags.Flambda2.Debug.concrete_types_only_on_canonicals := true;
  List.iter
    (fun (name, join_algorithm) ->
      Oxcaml_flags.Flambda2.join_algorithm := Oxcaml_flags.Set join_algorithm;
      Format.eprintf "With the %s join:@." name;
      Misc.Colours.without_colours ~f:test_alias_during_meet)
    ["binary", Oxcaml_flags.Binary; "n-way", Oxcaml_flags.N_way]
