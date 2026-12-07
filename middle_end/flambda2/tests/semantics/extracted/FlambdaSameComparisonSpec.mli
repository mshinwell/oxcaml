open BinNums
open FlambdaIdentifiers
open FlambdaPrimitive
open FlambdaTermLanguage

val same_answer : equality_comparison -> const

val different_answer : equality_comparison -> const

val fold_same_comparison : named -> named

val fold_same_comparisons : expr -> expr
