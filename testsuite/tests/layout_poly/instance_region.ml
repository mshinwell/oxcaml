(* TEST
 flags = "-extension layout_poly_alpha -extension let_mutable";
 expect.opt;
*)

(* An instance of a layout-polymorphic function is a closure made where the
   name of the function is written. When the function is local that closure
   is in the region that is open there, and it must not leave that region. *)

let[@inline never] touch (_x @ local) = ()
let[@inline never] call (h : (int -> int -> int) @ local) = h 10 20
[%%expect{|
val touch : 'a @ local -> unit = <fun>
val call : (int -> int -> int) @ local -> int = <fun>
|}]

(* Bound in an inner function and returned by [exclave_]. The function
   captures a local value, so it cannot be global: refused. *)
let returned (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let get () = let g = f in exclave_ g in
  let h = get () in
  call h + !r
[%%expect{|
Line 3, characters 37-38:
3 |   let get () = let g = f in exclave_ g in
                                         ^
Error: The value "g" is local, so it cannot be used inside an exclave_
|}]

(* The plain result of an inner function: a function may return a value of
   a region further out, and the instance is not one. *)
let returned_plain (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let get () = f in
  let h = get () in
  call h + !r
[%%expect{|
Line 3, characters 15-16:
3 |   let get () = f in
                   ^
Error: This value is "local"
       but is expected to be "local" to the parent region or "global"
         because it is a function return value.
         Hint: Use exclave_ to return a local value.
|}]

(* An argument of a tail call: the region of [last] ends before the call. *)
let tail_arg (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let last () = call f in
  let x = last () in
  x + !r
[%%expect{|
Line 3, characters 21-22:
3 |   let last () = call f in
                         ^
Error: This value is "local"
       but is expected to be "local" to the parent region or "global"
         because it is an argument in a tail call.
|}]

(* The same when the function captures nothing local: the use makes the
   function global, and the instance is on the heap. *)
let[@inline never] returned_global (r : int ref) =
  let poly_ f a b = r := !r + a; b in
  let[@inline never] get () = let g = f in exclave_ g in
  let h = get () in
  let junk = stack_ (ref 0, ref 1, ref 2, ref 3) in
  touch junk;
  let x = call h in
  x + !r

let returned_global_result = returned_global (ref 100)
[%%expect{|
val returned_global : int ref -> int = <fun>
val returned_global_result : int = 130
|}]

(* Made in the body of a loop and kept in a variable of the function. *)
let kept (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let mutable keep = f in
  for _ = 1 to 3 do
    keep <- f
  done;
  call keep + !r
[%%expect{|
Line 5, characters 12-13:
5 |     keep <- f
                ^
Error: This value is "local"
       but is expected to be "local" to the parent region or "global".
|}]

(* The function of a tail call. *)
let last (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let last x = f x 20 in
  let x = last 10 in
  x + !r
[%%expect{|
Line 3, characters 15-16:
3 |   let last x = f x 20 in
                   ^
Error: This value is "local"
       but is expected to be "local" to the parent region or "global"
         because it is the function in a tail call.
|}]

(* With [@nontail] the region stays open over the call. *)
let[@inline never] last_nontail (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let[@inline never] last x = f x 20 [@nontail] in
  let x = last 10 in
  x + !r

let last_nontail_result = last_nontail (ref 100)
[%%expect{|
val last_nontail : int ref @ local -> int = <fun>
val last_nontail_result : int = 130
|}]

(* Made inside the exclave: it is in the region of the caller. *)
let[@inline never] in_exclave (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let[@inline never] get () = exclave_ f in
  let h = get () in
  let junk = stack_ (ref 0, ref 1, ref 2, ref 3) in
  touch junk;
  let x = call h in
  x + !r

let in_exclave_result = in_exclave (ref 100)
[%%expect{|
val in_exclave : int ref @ local -> int = <fun>
val in_exclave_result : int = 130
|}]

(* Made and used in an inner region, without leaving it. *)
let[@inline never] used_inside (r : int ref @ local) =
  let poly_ f a b = r := !r + a; b in
  let s = ref 0 in
  for _ = 1 to 3 do
    let g = f in
    let x = call g in
    s := !s + x
  done;
  !s + !r - 60

let used_inside_result = used_inside (ref 100)
[%%expect{|
val used_inside : int ref @ local -> int = <fun>
val used_inside_result : int = 130
|}]
