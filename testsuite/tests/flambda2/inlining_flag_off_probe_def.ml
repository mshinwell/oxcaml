(* Compiled with -no-flambda2-inlining by inlining_flag_off_probe.ml. *)

let[@inline always] f x =
  [%probe "inlining_flag_off_probe" (ignore (Sys.opaque_identity x))];
  x + 1
