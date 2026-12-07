open BinInt
open BinNums
open FlambdaApplyContExpr
open FlambdaHeapSpec
open FlambdaIdentifiers
open FlambdaSemanticsStateSpec
open FlambdaTermLanguage
open FlambdaValueSpec

(** val find_arm : coq_Z -> (coq_Z * apply_cont) list -> apply_cont option **)

let rec find_arm i = function
  | [] -> None
  | p :: arms0 ->
    let discriminant, ac = p in
    if Z.eqb i discriminant then Some ac else find_arm i arms0

(** val naked_immediate_of_value : value -> coq_Z option **)

let naked_immediate_of_value = function
  | Value_const c -> ( match c with Naked_immediate i -> Some i | _ -> None)
  | _ -> None

(** val rule_switch : simple -> (coq_Z * apply_cont) list -> env -> cont_env ->
    static_env -> heap -> read_record -> step_result **)

let rule_switch scrutinee arms vars conts statics hp rd =
  match eval_simple vars scrutinee with
  | Some v -> (
    match naked_immediate_of_value v with
    | Some i -> (
      match find_arm i arms with
      | Some ac ->
        Step
          { state_expr = Apply_cont ac;
            state_vars = vars;
            state_conts = conts;
            state_statics = statics;
            state_heap = hp;
            state_reads = rd
          }
      | None -> Undefined)
    | None -> Undefined)
  | None -> Undefined
