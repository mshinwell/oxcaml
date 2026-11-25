open BinPos
open Datatypes
open FlambdaModel
open FlambdaNormaliseSpec
open FlambdaSinkContsSpec
open FlambdaUnusedContsSpec
open List

val sink_to_use : continuation -> continuation_handler -> expr -> expr

val sink_conts_to_uses : expr -> expr
