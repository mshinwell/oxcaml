(* Tests of the maps of [Container_types.Make], which are maps of the standard
   library: [union_sharing] and [union_shared] must give the union, also where
   the second map binds a key that the first does not. *)

module Int_things = Flambda2_algorithms.Container_types.Make (struct
  type t = int

  let compare = Int.compare

  let equal = Int.equal

  let hash i = i

  let print = Format.pp_print_int
end)

module Map = Int_things.Map

let print_map ppf map =
  Format.fprintf ppf "{%a}"
    (Format.pp_print_list
       ~pp_sep:(fun ppf () -> Format.fprintf ppf "; ")
       (fun ppf (key, datum) -> Format.fprintf ppf "%d -> %s" key datum))
    (Map.bindings map)

let () =
  let left _key datum1 _datum2 = Some datum1 in
  let one = Map.singleton 1 "x" in
  let two = Map.singleton 2 "y" in
  let both = Map.add 2 "y" one in
  Format.printf "union: %a@." print_map (Map.union left one two);
  Format.printf "union_sharing: %a@." print_map (Map.union_sharing left one two);
  Format.printf "union_shared: %a@." print_map (Map.union_shared left one two);
  (* Where the second map adds nothing, the result is the first map itself. *)
  Format.printf
    "union_sharing, nothing to add, gives the first map itself: %b@."
    (Map.union_sharing left both two == both);
  Format.printf "union_shared, nothing to add, gives the first map itself: %b@."
    (Map.union_shared left both two == both)
