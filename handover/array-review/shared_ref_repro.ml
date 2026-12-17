let time name f =
  let t = Sys.time () in
  f ();
  Printf.printf "%-60s %6.3fs\n%!" name (Sys.time () -. t)

(* Lean's [ST.Ref.modify]: take, then set. *)
let accumulate r n elt =
  for i = 1 to n do
    let a : Lean_array.t = Obj.obj (Lean_ref.take r) in
    Lean_ref.put r (Obj.repr (Lean_array.push a (elt i)))
  done

let update r n elt =
  for i = 1 to n do
    let a : Lean_array.t = Obj.obj (Lean_ref.take r) in
    Lean_ref.put r (Obj.repr (Lean_array.set a (i mod Lean_array.size a) (elt i)))
  done

let () =
  let int i = Obj.repr i and blk i = Obj.repr (Some i) in
  List.iter (fun n ->
    let local () = Lean_ref.make (Obj.repr (Lean_array.create ~capacity:0)) in
    let shared () = Lean_share.persist (local ()) in
    time (Printf.sprintf "local ref, %d pushes (scalars)" n) (fun () -> accumulate (local ()) n int);
    time (Printf.sprintf "shared ref, %d pushes (scalars)" n) (fun () -> accumulate (shared ()) n int);
    time (Printf.sprintf "local ref, %d pushes (blocks)" n) (fun () -> accumulate (local ()) n blk);
    time (Printf.sprintf "shared ref, %d pushes (blocks)" n) (fun () -> accumulate (shared ()) n blk);
    let r = shared () in accumulate r n blk;
    time (Printf.sprintf "shared ref, size %d, 2000 sets (blocks)" n) (fun () -> update r 2000 blk))
    [5_000; 10_000; 20_000]
