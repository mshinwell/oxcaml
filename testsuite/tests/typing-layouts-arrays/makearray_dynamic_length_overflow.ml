(* TEST
 stack-allocation;
 flambda2;
 {
   bytecode;
 } {
   native;
 }
*)

(* [%makearray_dynamic] at an unboxed product must refuse a length that,
   multiplied by the number of components of the product, is more than a
   block can hold.  The runtime used to compute that product modulo 2^64 and
   test the result, so a length whose product wraps to a small number was
   accepted and a small block was made:

   - with four components, [min_int + 1] gave an array of length 1 (never
     initialized when the product has no pointer);
   - with five components, 3689348814741910324 (2^64 / 5, rounded up) gave a
     block of four words, and with eight, 2^61 gave the empty array; when the
     product has no pointer the elements are then written by a loop over the
     length that was asked for, which wrote outside the block.

   The lengths are for a 64-bit machine, the only kind on which arrays of
   unboxed products exist. *)

external[@layout_poly] make : ('a : any mod separable). int -> 'a -> 'a array
  = "%makearray_dynamic"

external[@layout_poly] make_local :
  ('a : any mod separable). int -> 'a -> 'a array @ local
  = "%makearray_dynamic"

external[@layout_poly] make_uninit : ('a : any mod separable). int -> 'a array
  = "%makearray_dynamic_uninit"

external[@layout_poly] length :
  ('a : any mod separable). ('a array[@local_opt]) -> int = "%array_length"

(* The message of [Invalid_argument] is not the same in bytecode. *)
let test name f =
  match f () with
  | l -> Printf.printf "%s: no exception, length %d\n%!" name l
  | exception Invalid_argument _ ->
    Printf.printf "%s: Invalid_argument\n%!" name

let fifth = 3689348814741910324 (* 5 * fifth = 2^64 + 4 *)
let eighth = 2305843009213693952 (* 8 * eighth = 2^64 *)

let () =
  (* Lengths that are fine, and lengths that never passed the test. *)
  test "5 x int64#, 3" (fun () -> length (make 3 #(#1L, #2L, #3L, #4L, #5L)));
  test "5 with pointers, 3" (fun () ->
    length (make 3 #("a", 1, "b", 2, "c")));
  test "4 x int64#, -1" (fun () -> length (make (-1) #(#1L, #2L, #3L, #4L)));
  test "5 x int64#, max_int" (fun () ->
    length (make max_int #(#1L, #2L, #3L, #4L, #5L)));
  (* Lengths whose product with the number of components wraps. *)
  test "4 x int64#, min_int + 1" (fun () ->
    length (make (min_int + 1) #(#1L, #2L, #3L, #4L)));
  test "4 with pointers, min_int + 1" (fun () ->
    length (make (min_int + 1) #("a", 1, "b", 2)));
  test "5 with pointers, 2^64 / 5" (fun () ->
    length (make fifth #("a", 1, "b", 2, "c")));
  test "5 x float#, uninitialized, 2^64 / 5" (fun () ->
    length
      (make_uninit fifth
        : #(float# * float# * float# * float# * float#) array));
  test "5 x int64#, 2^64 / 5" (fun () ->
    length (make fifth #(#1L, #2L, #3L, #4L, #5L)));
  test "5 x int64#, local, 2^64 / 5" (fun () ->
    let a = make_local fifth #(#1L, #2L, #3L, #4L, #5L) in
    length a);
  test "8 x float#, 2^61" (fun () ->
    length (make eighth #(#1., #2., #3., #4., #5., #6., #7., #8.)))
