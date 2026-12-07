(* [Map.valid] must refuse a tree that is not well formed. The other tests of
   this directory make their maps with the operations of the interface, which
   make well-formed trees only, and the interface gives no access to the
   representation. So this test makes its trees with [Obj]. It relies on the
   representation of a map of [Patricia_tree]: the map is the tree itself; a
   leaf is a block with the tag 0 that holds the key and the datum; a branch is
   a block with the tag 1 that holds the prefix and bit and the two subtrees.

   On each of the ill-formed trees below, [fold] visits a key twice, or visits a
   key that [find_opt] does not find. *)

module Tree = Flambda2_algorithms.Patricia_tree.Make (struct
  let print = Format.pp_print_int
end)

module Map = Tree.Map

let leaf (key : int) (datum : string) : string Map.t = Obj.magic (key, datum)

let branch (prefix_and_bit : int) (t0 : string Map.t) (t1 : string Map.t) :
    string Map.t =
  let block = Obj.new_block 1 3 in
  Obj.set_field block 0 (Obj.repr prefix_and_bit);
  Obj.set_field block 1 (Obj.repr t0);
  Obj.set_field block 2 (Obj.repr t1);
  Obj.obj block

let print_keys ppf keys =
  Format.pp_print_list
    ~pp_sep:(fun ppf () -> Format.pp_print_string ppf ", ")
    Format.pp_print_int ppf keys

let show name map =
  let visited = List.rev (Map.fold (fun key _ keys -> key :: keys) map []) in
  let found =
    List.filter (fun key -> Option.is_some (Map.find_opt key map)) visited
  in
  Format.printf "%s: valid: %b; fold visits %a; find_opt finds %a@." name
    (Map.valid map) print_keys visited print_keys found

let () =
  (* Well formed: the keys 0 and 1 under the branch of the prefix 0 and the bit
     1. It is the tree that [add] makes. *)
  let well_formed = branch 1 (leaf 0 "a") (leaf 1 "b") in
  show "keys 0 and 1 in their places" well_formed;
  Format.printf "the same map made by add: equal: %b@."
    (Map.equal String.equal well_formed (Map.add 0 "a" (Map.singleton 1 "b")));
  (* The first subtree of that branch may only hold the key 0. *)
  show "key 5 in the place of the key 0" (branch 1 (leaf 5 "a") (leaf 1 "b"));
  show "key 1 in the place of the key 0" (branch 1 (leaf 1 "a") (leaf 1 "b"));
  (* A branch must have a bit. The first of the two trees is also refused for
     its keys; the second is refused for the missing bit alone. *)
  show "branch with no bit, keys 5 and 7" (branch 0 (leaf 5 "a") (leaf 7 "b"));
  show "branch with no bit, key 0 twice" (branch 0 (leaf 0 "a") (leaf 0 "b"));
  (* The same fault below another branch. *)
  show "key 6 in the place of the key 0, below a branch"
    (branch 4 (branch 1 (leaf 6 "a") (leaf 1 "b")) (leaf 4 "c"))
