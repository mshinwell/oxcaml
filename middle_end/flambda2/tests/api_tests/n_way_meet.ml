open Flambda2_bound_identifiers
open Flambda2_identifiers
open Flambda2_kinds
open Flambda2_nominal
open Flambda2_term_basics
module K = Flambda_kind
module T = Flambda2_types
module TE = T.Typing_env

(* Tests of the meet with the n-way join, with heavy invariant checks. *)

let machine_width = Target_system.Machine_width.Sixty_four

let heap = Alloc_mode.For_types.heap

let values = K.Block_shape.Scannable Value_only

let create_env vars =
  List.fold_left
    (fun env var ->
      TE.add_definition env
        (Bound_name.create_var
           (Bound_var.create var Flambda_debug_uid.none Name_mode.normal))
        K.value)
    (TE.create ~resolver:(fun _ -> None) ~machine_width)
    vars

let alias var = T.alias_type_of K.value (Simple.var var)

let pair ty1 ty2 =
  T.immutable_block ~machine_width ~is_unique:false Tag.zero ~shape:values heap
    ~fields:[ty1; ty2]

let variant ~const_ctors non_const_ctors =
  T.variant ~machine_width ~const_ctors
    ~non_const_ctors:
      (Tag.Scannable.Map.of_list
         (List.map
            (fun (tag, fields) ->
              Tag.Scannable.create_exn tag, (values, fields))
            non_const_ctors))
    heap

let print_type_of env var =
  Format.eprintf "@[<hov 2>%a :@ %a@]@." Variable.print var T.print
    (TE.find env (Name.var var) (Some K.value))

(* The join inside a meet can bring a variable of a joined environment into its
   result under the variable's own name. The meet must not define that variable
   again. *)
let test_variable_brought_in_by_join () =
  let p = Variable.create "p" K.value in
  let x = Variable.create "x" K.value in
  let y = Variable.create "y" K.value in
  let env = create_env [p; x; y] in
  let env = TE.add_equation env (Name.var x) T.any_tagged_immediate in
  let env = TE.add_equation env (Name.var y) T.any_tagged_immediate in
  let no_const_ctors = T.bottom K.naked_immediate in
  (* The meet of the inner types has two cases: under tag 0, [p] is a pair of
     [x] and [x]; under tag 1, a pair of [y] and [y]. The join of the two cases
     makes a variable for the fields of [p]. *)
  let inner1 =
    variant ~const_ctors:no_const_ctors [0, [alias p]; 1, [alias p]]
  in
  let inner2 =
    variant ~const_ctors:no_const_ctors
      [0, [pair (alias x) (alias x)]; 1, [pair (alias y) (alias y)]]
  in
  (* Tag 0 is the only tag of both outer types, so the outer meet joins one
     environment: the one that the meet of the inner types answered. That join
     brings in the variable for the fields of [p]. *)
  let outer1 = variant ~const_ctors:no_const_ctors [0, [inner1]; 1, []] in
  let outer2 = variant ~const_ctors:no_const_ctors [0, [inner2]; 2, []] in
  Format.eprintf "Variable brought in by the join inside a meet:@.";
  match T.meet env outer1 outer2 with
  | Bottom -> Format.eprintf "Bottom@."
  | Ok (_, env) ->
    print_type_of env p;
    Name_occurrences.fold_variables
      (T.free_names (TE.find env (Name.var p) (Some K.value)))
      ~init:()
      ~f:(fun () var -> print_type_of env var)

let () =
  let comp_unit =
    let linkage_name = Compilation_unit.Name.of_string "camlTest" in
    Compilation_unit.create Compilation_unit.Prefix.empty linkage_name
  in
  let unit_info = Unit_info.make_dummy ~input_name:"camlTest" comp_unit in
  Env.set_current_unit unit_info;
  Oxcaml_flags.Flambda2.join_algorithm := Oxcaml_flags.Set Oxcaml_flags.N_way;
  Clflags.flambda_invariant_checks := Clflags.Heavy_checks;
  Misc.Colours.without_colours ~f:test_variable_brought_in_by_join
