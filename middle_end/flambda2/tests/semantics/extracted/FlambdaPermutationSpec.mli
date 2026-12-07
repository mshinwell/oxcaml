open BinNums
open BinPos

type permutation = (positive * positive) list

val swap : positive -> positive -> positive -> positive

val permute : permutation -> positive -> positive
