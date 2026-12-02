(* TEST *)

(* A field read from a stack-allocated block must be read before the block's
   region ends, also when the only use of the value is in a continuation that
   is reached after the end of the region. [finish] is a local function called
   in tail position from two places, each under [exclave_]: it becomes a
   continuation shared by the two arms, and the region of [f] is ended in each
   arm before the jump. The only use of [x] is in that continuation, which
   first allocates on the stack, in the slot that [q] occupied. If [fst q]
   were read there, it would read the new block. The expected output is
   "10 10". *)

let[@inline never] mk (a : int) (b : int) = exclave_ stack_ (a, b)

let[@inline never] f a b c =
  let q = mk a b in
  let x = fst q in
  let finish y =
    let p = Sys.opaque_identity (stack_ (y + 1000, y + 2000)) in
    let u, v = p in
    x + u + v - 3000 - (2 * y)
  in
  if c then exclave_ finish 1 else exclave_ finish 2

let () =
  let t = Sys.opaque_identity true in
  let n1 = f 10 20 t in
  let n2 = f 10 20 (not t) in
  Printf.printf "%d %d\n" n1 n2
