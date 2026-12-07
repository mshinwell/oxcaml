open BinNums
open BinPos

type permutation = (positive * positive) list

(** val swap : positive -> positive -> positive -> positive **)

let swap a b name =
  if Pos.eqb name a then b else if Pos.eqb name b then a else name

(** val permute : permutation -> positive -> positive **)

let rec permute p name =
  match p with
  | [] -> name
  | p0 :: p1 ->
    let a, b = p0 in
    swap a b (permute p1 name)
