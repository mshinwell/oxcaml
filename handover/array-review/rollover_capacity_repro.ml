let time name f =
  let t = Sys.time () in
  let w0 = Gc.minor_words () +. (Gc.quick_stat ()).major_words in
  f ();
  let w1 = Gc.minor_words () +. (Gc.quick_stat ()).major_words in
  Printf.printf "%-55s %6.3fs  %.0f Mwords allocated\n%!" name (Sys.time () -. t) ((w1 -. w0) /. 1e6)

let grow n elt =
  let a = ref (Lean_array.create ~capacity:0) in
  for i = 0 to n - 1 do a := Lean_array.push !a (elt i) done;
  !a

let shrink a k =
  let a = ref a in
  while Lean_array.size !a > k do a := Lean_array.pop !a done;
  !a

let worklist a rounds elt =
  let a = ref a in
  for i = 1 to rounds do
    a := Lean_array.push !a (elt i);
    a := Lean_array.pop !a
  done;
  ignore (Sys.opaque_identity !a)

let sets a rounds elt =
  let a = ref a in
  for i = 1 to rounds do a := Lean_array.set !a 0 (elt i) done;
  ignore (Sys.opaque_identity !a)

let () =
  let int i = Obj.repr i and blk i = Obj.repr (Some i) in
  List.iter (fun n ->
    Printf.printf "N = %d\n" n;
    time "pop all (scalars)" (fun () -> ignore (shrink (grow n int) 0));
    time "pop all (blocks)" (fun () -> ignore (shrink (grow n blk) 0));
    let small = shrink (grow n int) 4 in
    time "100k push/pop at size 4, buffer N (scalars)" (fun () -> worklist small 100_000 int);
    time "100k set at size 4, buffer N (scalars)" (fun () -> sets small 100_000 int);
    let small = shrink (grow n blk) 4 in
    time "100k push/pop at size 4, buffer N (blocks)" (fun () -> worklist small 100_000 blk);
    time "100k set at size 4, buffer N (blocks)" (fun () -> sets small 100_000 blk);
    let fresh = grow 4 blk in
    time "100k push/pop at size 4, fresh (blocks)" (fun () -> worklist fresh 100_000 blk);
    let cap = Lean_array.push (Lean_array.create ~capacity:n) (blk 0) in
    time "100k set at size 1, mkEmpty N (blocks)" (fun () -> sets cap 100_000 blk))
    [10_000; 40_000]
