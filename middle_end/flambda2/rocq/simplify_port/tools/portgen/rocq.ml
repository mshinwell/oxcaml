(******************************************************************************
 *                                  OxCaml                                    *
 * -------------------------------------------------------------------------- *
 *                               MIT License                                  *
 *                                                                            *
 * Copyright (c) 2026 Jane Street Group LLC                                   *
 * opensource-contacts@janestreet.com                                         *
 *                                                                            *
 * Permission is hereby granted, free of charge, to any person obtaining a    *
 * copy of this software and associated documentation files (the "Software"), *
 * to deal in the Software without restriction, including without limitation  *
 * the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
 * and/or sell copies of the Software, and to permit persons to whom the      *
 * Software is furnished to do so, subject to the following conditions:       *
 *                                                                            *
 * The above copyright notice and this permission notice shall be included    *
 * in all copies or substantial portions of the Software.                     *
 *                                                                            *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
 * IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
 * FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
 * THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
 * LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
 * FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
 * DEALINGS IN THE SOFTWARE.                                                  *
 ******************************************************************************)

(* It takes from tools/declgen, among them: quote, word for word from
   print.ml. *)

(* The port tree: a ported file in the forms of GUIDE.md, as data, and its text.
   Nothing here knows OCaml's typed tree; port.ml makes this tree and this file
   prints it. This file follows no file of the compiler. *)

type label = Donor.label

type ty =
  | Ty of string * ty list  (** [Foo.t], [list A], [M (a * b)] *)
  | Arrow of ty list * ty  (** the arguments, then the result as it is *)
  | Product of ty * ty  (** [(a * b)] *)

type pattern =
  | Pany
  | Pvar of string
  | Pconstr of string * pattern list  (** also [T3 a b c] *)
  | Pinfix of string * pattern * pattern  (** [a :: l] *)
  | Ppair of pattern * pattern
  | Precord of (string * pattern) list
  | Palias of pattern * string
  | Por of pattern list
  | Pliteral of string
  | Ptyped of pattern * ty

type binder =
  { b_pattern : pattern;
    b_type : ty option;
    b_label : label
        (** the label that the compiler's parameter has: kept, not written *)
  }

type term =
  | Name of string
  | Literal of string  (** [0], [true], [tt]: written as it is *)
  | String of string  (** a string of OCaml: its characters *)
  | App of term * (label * term) list
      (** the label of each argument is kept, not written *)
  | Infix of string * term * term
  | Fun of binder list * term
  | Ret of term
  | Let_star of pattern * term * term
  | Let_amp of string * term * term
  | Let_bang of int * term * term  (** a temporary, by its identity *)
  | Tmp of int
  | Seq of term * term
  | If of term * term * term
  | Match of term list * (pattern list * term) list
  | Tuple of term list  (** two: a pair; three to six: [T3] .. [T6] *)
  | Record of (string * term) list
  | Field of term * string
  | List of term list
  | Typed of term * ty
  | Let_fix of string * binder list * ty * term * term
      (** a local recursive function on its fuel: the name, the binders after
          the fuel, the type of the result, the body, and what follows *)
  | Let_fuel of term
  | Recursive of term
  | Marked of string * term  (** a comment (a mark, a note) before the term *)

type clause =
  { name : string;
    type_variables : string list;
    binders : binder list;
    fuel : bool;  (** [fuel] is its first parameter and it goes down on it *)
    structural : string option;  (** [{struct l}] *)
    result : ty;
    body : term;
    note : string  (** the comment before it: the lines of the donor *)
  }

type item =
  | Definition of clause  (** a function or a value *)
  | Fixpoint of clause list
  | Inductive of
      { i_name : string;
        i_parameters : string list;
        i_constructors : (string * ty list) list;
        i_note : string
      }
  | Record_type of
      { r_name : string;
        r_parameters : string list;
        r_fields : (string * ty) list;
        r_note : string
      }
  | Type_abbreviation of
      { a_name : string;
        a_parameters : string list;
        a_body : ty;
        a_note : string
      }
  | Sentence of string  (** a directive or another sentence, as text *)
  | Ocaml_block of
      { at_end : bool;
        text : string list;
        o_note : string
      }
  | Comment of string
  | Together of item list  (** sentences with no blank line between them *)
  | Mutual of item list
      (** inductive types without parameters that are defined together
          ([Inductive a .. with b ..]) *)
  | Module of string * item list * string  (** the name, the items, the note *)

(* ---- the temporaries ------------------------------------------------ *)

(* Each [let!] gets the number of its temporary, [tmp1], [tmp2], ..: one more
   than the temporaries that are bound around it, and what stands inside the
   right side of a [let!], or after it, counts from the number after its own. So
   a number is never bound again where it is still to be used, and
   tools/lint.py, which counts the word [tmpN] after each [let! tmpN], finds it
   once. *)
let number_temporaries (t : term) : term =
  let names : (int, int) Hashtbl.t = Hashtbl.create 17 in
  let rec go next t =
    let g = go next in
    match t with
    | Name _ | Literal _ | String _ -> t
    | Tmp id -> (
      match Hashtbl.find_opt names id with
      | Some n -> Name (Printf.sprintf "tmp%d" n)
      | None -> failwith "a temporary that no let! binds")
    | Let_bang (id, rhs, k) ->
      Hashtbl.replace names id next;
      let rhs = go (next + 1) rhs in
      let k = go (next + 1) k in
      Let_bang (next, rhs, k)
    | App (f, args) -> App (g f, List.map (fun (l, a) -> l, g a) args)
    | Infix (op, a, b) -> Infix (op, g a, g b)
    | Fun (b, body) -> Fun (b, g body)
    | Ret v -> Ret (g v)
    | Let_star (p, rhs, k) -> Let_star (p, g rhs, g k)
    | Let_amp (x, rhs, k) -> Let_amp (x, g rhs, g k)
    | Seq (a, k) -> Seq (g a, g k)
    | If (c, a, b) -> If (g c, g a, g b)
    | Match (ss, cases) ->
      Match (List.map g ss, List.map (fun (p, b) -> p, g b) cases)
    | Tuple l -> Tuple (List.map g l)
    | Record l -> Record (List.map (fun (f, v) -> f, g v) l)
    | Field (r, f) -> Field (g r, f)
    | List l -> List (List.map g l)
    | Typed (v, ty) -> Typed (g v, ty)
    | Let_fix (f, b, ty, body, k) -> Let_fix (f, b, ty, g body, g k)
    | Let_fuel k -> Let_fuel (g k)
    | Recursive k -> Recursive (g k)
    | Marked (c, k) -> Marked (c, g k)
  in
  go 1 t

(* ---- the text ------------------------------------------------------- *)

let width = 79

let spaces n = String.make (max n 0) ' '

(* The column after the text [s] is written from the column [col]. *)
let column_after col s =
  match String.rindex_opt s '\n' with
  | Some i -> String.length s - i - 1
  | None -> col + String.length s

let one_line s = not (String.contains s '\n')

let quote s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      if c = '"' then Buffer.add_string b "\"\"" else Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* Types. [level]: 0 anywhere, 1 the side of an arrow or of a product, 2 an
   argument. *)
let rec ty_text level (t : ty) =
  let paren s = "(" ^ s ^ ")" in
  match t with
  | Ty (name, []) -> name
  | Ty (name, args) ->
    let s = name ^ " " ^ String.concat " " (List.map (ty_text 2) args) in
    if level >= 2 then paren s else s
  | Arrow (args, result) ->
    let s =
      String.concat " -> " (List.map (ty_text 1) args @ [ty_text 1 result])
    in
    if level >= 1 then paren s else s
  | Product (a, b) -> paren (ty_text 1 a ^ " * " ^ ty_text 1 b)

(* [level]: 0 the pattern of a case; 1 a part of a pair or the value of a field
   (alternatives take parentheses); 2 an argument. *)
let rec pattern_text level (p : pattern) =
  let paren_at n s = if level >= n then "(" ^ s ^ ")" else s in
  match p with
  | Pany -> "_"
  | Pvar x -> x
  | Pconstr (c, []) -> c
  | Pconstr (c, args) ->
    paren_at 2 (c ^ " " ^ String.concat " " (List.map (pattern_text 2) args))
  | Pinfix (op, a, b) ->
    paren_at 2 (pattern_text 2 a ^ " " ^ op ^ " " ^ pattern_text 2 b)
  | Ppair (a, b) -> "(" ^ pattern_text 1 a ^ ", " ^ pattern_text 1 b ^ ")"
  | Precord fields ->
    "{| "
    ^ String.concat "; "
        (List.map (fun (f, p) -> f ^ " := " ^ pattern_text 1 p) fields)
    ^ " |}"
  | Palias (p, x) -> "(" ^ pattern_text 2 p ^ " as " ^ x ^ ")"
  | Por l -> paren_at 1 (String.concat " | " (List.map (pattern_text 0) l))
  | Pliteral s -> s
  | Ptyped (p, t) -> "(" ^ pattern_text 1 p ^ " : " ^ ty_text 0 t ^ ")"

let binder_text (b : binder) =
  match b.b_pattern, b.b_type with
  | Pvar x, None -> x
  | Pany, None -> "_"
  | Pvar x, Some t -> "(" ^ x ^ " : " ^ ty_text 0 t ^ ")"
  | Pany, Some t -> "(_ : " ^ ty_text 0 t ^ ")"
  | p, None -> "'" ^ pattern_text 2 p
  | p, Some t -> "'(" ^ pattern_text 1 p ^ " : " ^ ty_text 0 t ^ ")"

(* A term that stands on lines of its own: it is never written after other text
   on a line. *)
let rec is_statement (t : term) =
  match t with
  | Let_star _ | Let_amp _ | Let_bang _ | Seq _ | Match _ | Let_fix _
  | Let_fuel _ | Recursive _ | Marked _ ->
    true
  | Typed (t, _) -> is_statement t
  | _ -> false

(* [level]: 0 where anything may stand, 1 the side of an operator, 2 an
   argument. *)
let needs_parentheses level (t : term) =
  match t with
  | Name _ | Literal _ | String _ | Tmp _ | Record _ | List _ | Typed _ -> false
  | Tuple [_; _] -> false
  | Field _ -> false
  | App (_, []) -> false
  | App _ | Ret _ | Tuple _ -> level >= 2
  | Infix _ -> level >= 1
  | Fun _ | If _ | Let_star _ | Let_amp _ | Let_bang _ | Seq _ | Match _
  | Let_fix _ | Let_fuel _ | Recursive _ | Marked _ ->
    level >= 1

(* The text of a term on one line, if it has one. *)
let rec flat level (t : term) : string option =
  let ( let* ) = Option.bind in
  let all f l =
    List.fold_right
      (fun x acc ->
        let* acc = acc in
        let* s = f x in
        Some (s :: acc))
      l (Some [])
  in
  let body =
    match t with
    | Name x -> Some x
    | Literal s -> Some s
    | String s -> if one_line s then Some (quote s) else None
    | Tmp id -> Some (Printf.sprintf "tmp?%d" id)
    | App (f, []) -> flat level f
    | App (f, args) ->
      let* f = flat 2 f in
      let* args = all (fun (_, a) -> flat 2 a) args in
      Some (String.concat " " (f :: args))
    | Infix (op, a, b) ->
      let* a = flat 1 a in
      let* b = flat 1 b in
      Some (a ^ " " ^ op ^ " " ^ b)
    | Fun (binders, body) ->
      let* body = if is_statement body then None else flat 0 body in
      Some
        ("fun "
        ^ String.concat " " (List.map binder_text binders)
        ^ " => " ^ body)
    | Ret v ->
      let* v = flat 2 v in
      Some ("ret " ^ v)
    | If (c, a, b) ->
      let* c = flat 0 c in
      let* a = if is_statement a then None else flat 0 a in
      let* b = if is_statement b then None else flat 0 b in
      Some ("if " ^ c ^ " then " ^ a ^ " else " ^ b)
    | Tuple [a; b] ->
      let* a = flat 0 a in
      let* b = flat 0 b in
      Some ("(" ^ a ^ ", " ^ b ^ ")")
    | Tuple l ->
      let* l = all (flat 2) l in
      Some (Printf.sprintf "T%d %s" (List.length l) (String.concat " " l))
    | Record fields ->
      let* fields =
        all
          (fun (f, v) ->
            let* v = flat 0 v in
            Some (f ^ " := " ^ v))
          fields
      in
      Some ("{| " ^ String.concat "; " fields ^ " |}")
    | Field (r, f) ->
      let* r = flat 2 r in
      Some (r ^ ".(" ^ f ^ ")")
    | List l ->
      let* l = all (flat 0) l in
      Some ("[" ^ String.concat "; " l ^ "]")
    | Typed (v, ty) ->
      let* v = flat 0 v in
      Some ("(" ^ v ^ " : " ^ ty_text 0 ty ^ ")")
    | Let_star _ | Let_amp _ | Let_bang _ | Seq _ | Match _ | Let_fix _
    | Let_fuel _ | Recursive _ | Marked _ ->
      None
  in
  let* s = body in
  if needs_parentheses level t then Some ("(" ^ s ^ ")") else Some s

(* The text of a term whose first character stands at the column [col] of a line
   that is indented by [ind]; [after] characters will follow its last line.
   Lines after the first are indented from [ind]. *)
let rec layout ~ind ~col ?(after = 0) level (t : term) : string =
  match flat level t with
  | Some s when col + String.length s + after <= width -> s
  | _ ->
    if needs_parentheses level t
    then "(" ^ broken ~ind:(col + 1) ~col:(col + 1) ~after:(after + 1) t ^ ")"
    else broken ~ind ~col ~after t

(* A term on lines of its own, from the indentation [ind]. *)
and block ~ind ?(after = 0) (t : term) = layout ~ind ~col:ind ~after 0 t

and let_text ~ind keyword left rhs k =
  let head = keyword ^ " " ^ left ^ " :=" in
  let first =
    match if is_statement rhs then None else flat 0 rhs with
    | Some r when ind + String.length head + 1 + String.length r + 3 <= width ->
      head ^ " " ^ r ^ " in"
    | _ ->
      head ^ "\n"
      ^ spaces (ind + 2)
      ^ block ~ind:(ind + 2) rhs
      ^ "\n" ^ spaces ind ^ "in"
  in
  first ^ "\n" ^ spaces ind ^ block ~ind k

and branch ~ind keyword (t : term) =
  (* [then a], or [then] and the branch on the lines after it *)
  match if is_statement t then None else flat 0 t with
  | Some s when ind + String.length keyword + 1 + String.length s <= width ->
    keyword ^ " " ^ s
  | _ -> keyword ^ "\n" ^ spaces (ind + 2) ^ block ~ind:(ind + 2) t

and comment_text ~ind (c : string) =
  (* the lines of a comment, the first at the column where it is written *)
  String.concat ("\n" ^ spaces ind) (String.split_on_char '\n' c)

and broken ~ind ~col ?(after = 0) (t : term) : string =
  match t with
  | Name _ | Literal _ | Tmp _ | Field _ -> Option.get (flat 0 t)
  | String s -> quote s
  | Typed (v, ty) ->
    "(" ^ layout ~ind:(col + 1) ~col:(col + 1) 0 v ^ " : " ^ ty_text 0 ty ^ ")"
  | Let_star (Pvar x, rhs, k) -> let_text ~ind "let*" x rhs k
  | Let_star (Pany, rhs, k) -> let_text ~ind "let*" "_" rhs k
  | Let_star (p, rhs, k) -> let_text ~ind "let*" ("'" ^ pattern_text 2 p) rhs k
  | Let_amp (x, rhs, k) -> let_text ~ind "let&" x rhs k
  | Let_bang (n, rhs, k) ->
    let_text ~ind "let!" (Printf.sprintf "tmp%d" n) rhs k
  | Seq (a, k) ->
    let a =
      match a with
      | App _ | Name _ -> block ~ind ~after:3 a
      | _ -> "(" ^ block ~ind:(ind + 1) ~after:4 a ^ ")"
    in
    a ^ " ;;\n" ^ spaces ind ^ block ~ind k
  | Marked (c, k) -> comment_text ~ind c ^ "\n" ^ spaces ind ^ block ~ind k
  | Let_fuel k -> "let_fuel! fuel in\n" ^ spaces ind ^ block ~ind k
  | Recursive k -> "recursive! fuel in\n" ^ spaces ind ^ block ~ind k
  | Let_fix (f, binders, result, body, k) ->
    let head =
      fill ~ind:(ind + 6) ~col:(ind + 2)
        (("fix " ^ f) :: "(fuel : Port_monad.fuel)"
         :: List.map binder_text binders
        @ ["{struct fuel}"; ": " ^ ty_text 0 result ^ " :="])
    in
    "let " ^ f ^ " :=\n"
    ^ spaces (ind + 2)
    ^ head ^ "\n"
    ^ spaces (ind + 4)
    ^ block ~ind:(ind + 4) (Recursive body)
    ^ "\n" ^ spaces ind ^ "in\n" ^ spaces ind ^ block ~ind k
  | If (c, a, b) ->
    "if "
    ^ layout ~ind:(col + 3) ~col:(col + 3) 0 c
    ^ "\n" ^ spaces ind ^ branch ~ind "then" a ^ "\n" ^ spaces ind
    ^ branch ~ind "else" b
  | Match (scrutinees, cases) ->
    let s =
      String.concat ", "
        (List.map
           (fun s -> layout ~ind:(col + 6) ~col:(col + 6) 1 s)
           scrutinees)
    in
    let case (patterns, body) =
      let level = if List.length patterns > 1 then 1 else 0 in
      let p = String.concat ", " (List.map (pattern_text level) patterns) in
      let p =
        (* each alternative of an or-pattern on its own line, if it is long *)
        match patterns with
        | [Por l] when ind + 2 + String.length p + 3 > width ->
          String.concat ("\n" ^ spaces ind ^ "| ") (List.map (pattern_text 0) l)
        | _ -> p
      in
      "| " ^ branch ~ind (p ^ " =>") body
    in
    "match " ^ s ^ " with\n" ^ spaces ind
    ^ String.concat ("\n" ^ spaces ind) (List.map case cases)
    ^ "\n" ^ spaces ind ^ "end"
  | Fun (binders, body) ->
    let head =
      fill ~ind:(col + 4) ~col (("fun" :: List.map binder_text binders) @ ["=>"])
    in
    (* the body of a function that is an argument is indented from its
       parenthesis; the body of one that stands alone, as the function is *)
    let ind' = if col > ind then col + 1 else ind in
    head ^ "\n" ^ spaces ind' ^ block ~ind:ind' ~after body
  | Ret v -> arguments ~ind ~col ~after "ret" [v]
  | App (f, args) ->
    let head = layout ~ind ~col 2 f in
    arguments ~ind ~col ~after head (List.map snd args)
  | Tuple [a; b] ->
    "("
    ^ layout ~ind:(col + 1) ~col:(col + 1) ~after:1 0 a
    ^ ",\n"
    ^ spaces (col + 1)
    ^ layout ~ind:(col + 1) ~col:(col + 1) ~after:1 0 b
    ^ ")"
  | Tuple l ->
    arguments ~ind ~col ~after (Printf.sprintf "T%d" (List.length l)) l
  | Record fields ->
    "{| "
    ^ String.concat
        (";\n" ^ spaces (col + 3))
        (List.map
           (fun (f, v) ->
             let head = f ^ " := " in
             head
             ^ layout ~ind:(col + 3)
                 ~col:(col + 3 + String.length head)
                 ~after:1 0 v)
           fields)
    ^ "\n" ^ spaces col ^ "|}"
  | List l ->
    "["
    ^ String.concat
        (";\n" ^ spaces (col + 1))
        (List.map
           (fun v -> layout ~ind:(col + 1) ~col:(col + 1) ~after:1 0 v)
           l)
    ^ "]"
  | Infix (op, a, b) ->
    let a = layout ~ind ~col 1 a in
    a ^ "\n"
    ^ spaces (ind + 2)
    ^ op ^ " "
    ^ layout ~ind:(ind + 2) ~col:(ind + 3 + String.length op) ~after 1 b

(* A head and its arguments: as many on each line as fit; a line that is begun
   again is indented by two from [ind]. *)
and arguments ~ind ~col ~after head (args : term list) =
  let b = Buffer.create 256 in
  Buffer.add_string b head;
  let column = ref (column_after col head) in
  let fresh = ref (not (one_line head)) in
  let n = List.length args in
  List.iteri
    (fun i a ->
      let after = if i = n - 1 then after else 0 in
      let on_this_line =
        if !fresh
        then None
        else
          match flat 2 a with
          | Some s when !column + 1 + String.length s + after <= width -> Some s
          | _ -> None
      in
      match on_this_line with
      | Some s ->
        Buffer.add_char b ' ';
        Buffer.add_string b s;
        column := !column + 1 + String.length s
      | None ->
        let s = layout ~ind:(ind + 2) ~col:(ind + 2) ~after 2 a in
        Buffer.add_char b '\n';
        Buffer.add_string b (spaces (ind + 2));
        Buffer.add_string b s;
        column := column_after (ind + 2) s;
        fresh := not (one_line s))
    args;
  Buffer.contents b

(* Words on one line as long as they fit, then on lines indented by [ind]. *)
and fill ~ind ~col (words : string list) =
  let b = Buffer.create 256 in
  let column = ref col in
  List.iteri
    (fun i w ->
      if i = 0
      then (
        Buffer.add_string b w;
        column := col + String.length w)
      else if !column + 1 + String.length w <= width
      then (
        Buffer.add_char b ' ';
        Buffer.add_string b w;
        column := !column + 1 + String.length w)
      else (
        Buffer.add_char b '\n';
        Buffer.add_string b (spaces ind);
        Buffer.add_string b w;
        column := ind + String.length w))
    words;
  Buffer.contents b

(* ---- the items ------------------------------------------------------ *)

let clause_text keyword (c : clause) =
  let variables =
    match c.type_variables with
    | [] -> []
    | l -> ["{" ^ String.concat " " l ^ " : Type}"]
  in
  let fuel = if c.fuel then ["(fuel : fuel)"] else [] in
  let structural =
    match c.structural, c.fuel with
    | Some x, _ -> ["{struct " ^ x ^ "}"]
    | None, true -> ["{struct fuel}"]
    | None, false -> []
  in
  let head =
    fill ~ind:4 ~col:0
      ((keyword :: c.name :: variables)
      @ fuel
      @ List.map binder_text c.binders
      @ structural
      @ [": " ^ ty_text 0 c.result ^ " :="])
  in
  let body = number_temporaries c.body in
  let body = if c.fuel then Recursive body else body in
  (* a body of one line stands after [:=] if the whole sentence fits *)
  match if is_statement body then None else flat 0 body with
  | Some s
    when one_line head && String.length head + 1 + String.length s + 1 <= width
    ->
    head ^ " " ^ s
  | _ -> head ^ "\n  " ^ block ~ind:2 ~after:1 body

let note_text note = if note = "" then "" else note ^ "\n"

let rec item_text (i : item) : string =
  match i with
  | Definition c -> note_text c.note ^ clause_text "Definition" c ^ "."
  | Fixpoint clauses ->
    String.concat "\n\n"
      (List.mapi
         (fun i (c : clause) ->
           note_text c.note
           ^ clause_text (if i = 0 then "Fixpoint" else "with") c)
         clauses)
    ^ "."
  | Inductive { i_name; i_parameters; i_constructors; i_note } -> (
    let params =
      match i_parameters with
      | [] -> ""
      | l -> " (" ^ String.concat " " l ^ " : Type)"
    in
    let self =
      match i_parameters with
      | [] -> i_name
      | l -> i_name ^ " " ^ String.concat " " l
    in
    note_text i_note ^ "Inductive " ^ i_name ^ params ^ " : Type :=\n"
    ^ String.concat "\n"
        (List.map
           (fun (c, args) ->
             fill ~ind:4 ~col:0
               (("| " ^ c ^ " :")
                :: List.map (fun t -> ty_text 1 t ^ " ->") args
               @ [self]))
           i_constructors)
    ^ "."
    (* the parameters of the type are not written where a constructor is used *)
    ^
    match i_parameters with
    | [] -> ""
    | l ->
      String.concat ""
        (List.map
           (fun (c, _) ->
             Printf.sprintf "\nArguments %s {%s}." c (String.concat " " l))
           i_constructors))
  | Record_type { r_name; r_parameters; r_fields; r_note } -> (
    let params =
      match r_parameters with
      | [] -> ""
      | l -> " (" ^ String.concat " " l ^ " : Type)"
    in
    note_text r_note ^ "Record " ^ r_name ^ params ^ " : Type :=\n  { "
    ^ String.concat ";\n    "
        (List.map (fun (f, t) -> f ^ " : " ^ ty_text 0 t) r_fields)
    ^ "\n  }."
    (* the parameters of the type are not written where a field is read *)
    ^
    match r_parameters with
    | [] -> ""
    | l ->
      String.concat ""
        (List.map
           (fun (f, _) ->
             Printf.sprintf "\nArguments %s {%s}." f (String.concat " " l))
           r_fields))
  | Type_abbreviation { a_name; a_parameters; a_body; a_note } ->
    let params =
      match a_parameters with
      | [] -> ""
      | l -> " (" ^ String.concat " " l ^ " : Type)"
    in
    note_text a_note
    ^ fill ~ind:2 ~col:0
        ["Definition"; a_name ^ params; ": Type :="; ty_text 0 a_body ^ "."]
  | Sentence s -> s
  | Ocaml_block { at_end; text; o_note } ->
    note_text o_note
    ^ (if at_end then "(*OCAML-END\n" else "(*OCAML\n")
    ^ String.concat "\n" text
    ^ if at_end then "\nOCAML-END*)" else "\nOCAML*)"
  | Comment c -> c
  | Together items -> String.concat "\n" (List.map item_text items)
  | Mutual items ->
    String.concat "\n"
      (List.mapi
         (fun i item ->
           let text = item_text item in
           (* the full stop is that of the last one, and the word is [with]
              after the first *)
           let text =
             if i < List.length items - 1
             then String.sub text 0 (String.length text - 1)
             else text
           in
           let word = "Inductive " in
           let n = String.length word in
           if i > 0 && String.length text > n && String.sub text 0 n = word
           then "with " ^ String.sub text n (String.length text - n)
           else text)
         items)
  | Module (name, items, note) ->
    note_text note ^ "Module " ^ name ^ ".\n\n"
    ^ String.concat "\n\n" (List.map item_text items)
    ^ "\n\nEnd " ^ name ^ "."

let file_text (head : string list) (items : item list) =
  String.concat "\n" head ^ "\n\n"
  ^ String.concat "\n\n" (List.map item_text items)
  ^ "\n"
