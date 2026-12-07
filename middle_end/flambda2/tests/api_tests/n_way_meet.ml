open Flambda2_bound_identifiers
open Flambda2_identifiers
open Flambda2_kinds
open Flambda2_nominal
open Flambda2_numbers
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
        (Variable.kind var))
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

(* Where the meet of two block types keeps one case only, the variables that the
   meet of that case defined can occur in the type answered. The environment
   answered must bind them. *)
let test_variables_of_single_case () =
  let q = Variable.create "q" K.value in
  let a = Variable.create "a" K.value in
  let b = Variable.create "b" K.value in
  let env = create_env [q; a; b] in
  let any_const_ctor = T.any_naked_immediate in
  (* The meet of the two fields keeps both immediates and blocks. Its blocks
     have two cases: under tag 0, [q] is a pair of [a] and [a]; under tag 1, a
     pair of [b] and [b]. The join of the two cases makes a variable for the
     fields of [q]; the type answered names that variable, in what it says of
     [q] when the field is a block. *)
  let field1 =
    variant ~const_ctors:any_const_ctor [0, [alias q]; 1, [alias q]]
  in
  let field2 =
    variant ~const_ctors:any_const_ctor
      [0, [pair (alias a) (alias a)]; 1, [pair (alias b) (alias b)]]
  in
  (* The two outer types have the one tag 0. *)
  let block field =
    T.immutable_block ~machine_width ~is_unique:false Tag.zero ~shape:values
      heap ~fields:[field]
  in
  Format.eprintf "Variables of the single case of a meet:@.";
  match T.meet env (block field1) (block field2) with
  | Bottom -> Format.eprintf "Bottom@."
  | Ok (ty, env) -> (
    Format.eprintf "@[<hov 2>Result type:@ %a@]@." T.print ty;
    let unbound =
      Name_occurrences.fold_names (T.free_names ty) ~init:[] ~f:(fun acc name ->
          if TE.mem env name then acc else name :: acc)
    in
    (match unbound with
    | [] -> Format.eprintf "Every name of the result type is bound.@."
    | _ :: _ ->
      Format.eprintf "@[<hov 2>Names of the result type not bound:@ %a@]@."
        (Format.pp_print_list ~pp_sep:Format.pp_print_space Name.print)
        unbound);
    (* Learn that the field is a block. *)
    let field_is_block =
      variant
        ~const_ctors:(T.bottom K.naked_immediate)
        [0, [T.any_value]; 1, [T.any_value]]
    in
    match T.meet env ty (block field_is_block) with
    | Bottom -> Format.eprintf "Bottom@."
    | Ok (_, env) ->
      print_type_of env q;
      Name_occurrences.fold_variables
        (T.free_names (TE.find env (Name.var q) (Some K.value)))
        ~init:()
        ~f:(fun () var -> print_type_of env var))

(* The join inside a meet carries no equation on a symbol. What the meet of a
   case learnt of a symbol through a relation (here, its tag) must be found
   again when the joined types are added to the result, in whichever order they
   are added. They are added in the order of the names, so the test is run with
   the variables created in two orders. *)
let test_tag_of_symbol ~tags_created_first =
  let create name kind () = Variable.create name kind in
  let create_tag1 = create "tag1" K.naked_immediate in
  let create_tag2 = create "tag2" K.naked_immediate in
  let create_block1 = create "block1" K.value in
  let create_block2 = create "block2" K.value in
  let tag1, tag2, block1, block2 =
    if tags_created_first
    then
      let tag1 = create_tag1 () in
      let tag2 = create_tag2 () in
      let block1 = create_block1 () in
      let block2 = create_block2 () in
      tag1, tag2, block1, block2
    else
      let block1 = create_block1 () in
      let block2 = create_block2 () in
      let tag2 = create_tag2 () in
      let tag1 = create_tag1 () in
      tag1, tag2, block1, block2
  in
  let symbol =
    Symbol.create
      (Current_unit.get_cu_exn ())
      (Linkage_name.of_string
         (if tags_created_first then "symbol1" else "symbol2"))
  in
  let env = create_env [tag1; tag2; block1; block2] in
  let env = TE.add_definition env (Bound_name.create_symbol symbol) K.value in
  (* [tag1] is the tag of the symbol and of [block2]. [tag2] is the tag of
     [block1], and it is 1 or 2. *)
  let env =
    TE.add_get_tag_relation env (Name.var tag1)
      ~scrutinee:(Simple.symbol symbol)
  in
  let env =
    TE.add_get_tag_relation env (Name.var tag1) ~scrutinee:(Simple.var block2)
  in
  let env =
    TE.add_get_tag_relation env (Name.var tag2) ~scrutinee:(Simple.var block1)
  in
  let env =
    TE.add_equation env (Name.var tag2)
      (T.these_naked_immediates
         (Target_ocaml_int.Set.of_list
            (List.map (Target_ocaml_int.of_int machine_width) [1; 2])))
  in
  (* The meet makes [block2] an alias of [block1], and so [tag2] an alias of
     [tag1]: the symbol has the tag 1 or 2. This is learnt in the environment of
     the only case of the meet, which is then joined. *)
  let block field =
    T.immutable_block ~machine_width ~is_unique:false Tag.zero ~shape:values
      heap ~fields:[field]
  in
  Format.eprintf "Tag of a symbol, learnt in the case of a meet:@.";
  match T.meet env (block (alias block1)) (block (alias block2)) with
  | Bottom -> Format.eprintf "Bottom@."
  | Ok (_, env) ->
    Format.eprintf "@[<hov 2>%a :@ %a@]@." Symbol.print symbol T.print
      (TE.find env (Name.symbol symbol) (Some K.value))

let () =
  let comp_unit =
    let linkage_name = Compilation_unit.Name.of_string "camlTest" in
    Compilation_unit.create Compilation_unit.Prefix.empty linkage_name
  in
  let unit_info = Unit_info.make_dummy ~input_name:"camlTest" comp_unit in
  Env.set_current_unit unit_info;
  Oxcaml_flags.Flambda2.join_algorithm := Oxcaml_flags.Set Oxcaml_flags.N_way;
  Clflags.flambda_invariant_checks := Clflags.Heavy_checks;
  Misc.Colours.without_colours ~f:test_variable_brought_in_by_join;
  Misc.Colours.without_colours ~f:test_variables_of_single_case;
  Misc.Colours.without_colours ~f:(fun () ->
      test_tag_of_symbol ~tags_created_first:true);
  Misc.Colours.without_colours ~f:(fun () ->
      test_tag_of_symbol ~tags_created_first:false)
