(******************************************************************************
 *                                  OxCaml                                    *
 *                                Jane Street                                 *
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

type ty =
  | Object
  | Tobject
  | Tagged
  | Erased
  | Void
  | Uint8
  | Uint16
  | Uint32
  | Uint64
  | Usize
  | Float
  | Float32

type var = int

type arg =
  | Var of var
  | Erased_arg

type binder =
  { var : var;
    hint : string;
    ty : ty
  }

type ctor =
  { ctor_name : string;
    cidx : int;
    size : int;
    usize : int;
    ssize : int;
    scalars : (int * ty) list
  }

type inductive =
  { type_name : string;
    ctors : ctor list
  }

type lit =
  | Nat of string
  | Str of string
  | U8 of int
  | U16 of int
  | U32 of int
  | U64 of int64
  | Usize_lit of int64

type value =
  | Lit of lit
  | Erased_value
  | Ap of var * arg list
  | Mk of string * arg list
  | Plain_object of int * arg list
  | Oproj of int * var * string option
  | Uproj of int * var * string option
  | Sproj of int * int * var * string option
  | Fap of string * arg list
  | Pap of string * arg list
  | Box of ty * var
  | Unbox of var
  | Ctor_index of string * var * value
  | Unsupported_value of string

type code =
  | Let of binder * value * code
  | Jp of var * binder list * code * code
  | Jmp of var * arg list
  | Cases of var * string option * alt list
  | Ret of var
  | Unreach
  | Uset of var * int * var * code
  | Sset of var * int * int * var * ty * code
  | Unsupported of string

and alt =
  | Alt of string * code
  | Default of code

type body =
  | Code of code
  | Extern of string
  | Init of string
  | Import of string
  | Extern_unsupported of string

(** A source range: lines are counted from 1, columns from 0. *)
type location =
  { file : string;
    line : int;
    column : int;
    end_line : int;
    end_column : int
  }

(** Lean's inlining attributes. *)
type inline_attribute =
  | Default_inline
  | Inline
  | Noinline
  | Macro_inline
  | Inline_if_reduce
  | Always_inline

type decl =
  { name : string;
    is_root : bool;
    params : binder list;
    result : ty;
    loc : location option;
        (** For a declaration made by the Lean compiler, that of the declaration
            it derives from. *)
    inline : inline_attribute;
    body : body
  }

type t =
  { module_name : string;
    decls : decl list;
    inductives : inductive list;
    init_order : string list;
    missing : string list
  }

let ty_is_scalar = function
  | Object | Tobject | Tagged | Erased | Void -> false
  | Uint8 | Uint16 | Uint32 | Uint64 | Usize | Float | Float32 -> true

(* S-expressions *)

type sexp =
  | Atom of string
  | String of string
  | List of sexp list

let fail fmt = Misc.fatal_errorf ("Malformed LCNF file: " ^^ fmt)

let hex_value c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> Char.code c - Char.code 'a' + 10
  | 'A' .. 'F' -> Char.code c - Char.code 'A' + 10
  | _ -> fail "bad hex digit %c" c

let parse_sexps (s : string) : sexp list =
  let len = String.length s in
  let rec skip i =
    if i < len
    then match s.[i] with ' ' | '\n' | '\t' | '\r' -> skip (i + 1) | _ -> i
    else i
  in
  let string_lit i =
    let buf = Buffer.create 16 in
    let rec go i =
      if i >= len
      then fail "unterminated string"
      else
        match s.[i] with
        | '"' -> String (Buffer.contents buf), i + 1
        | '\\' when i + 1 < len -> (
          match s.[i + 1] with
          | 'x' when i + 3 < len ->
            Buffer.add_char buf
              (Char.chr ((hex_value s.[i + 2] * 16) + hex_value s.[i + 3]));
            go (i + 4)
          | c ->
            Buffer.add_char buf c;
            go (i + 2))
        | c ->
          Buffer.add_char buf c;
          go (i + 1)
    in
    go i
  in
  let atom i =
    let rec go j =
      if j < len
      then
        match s.[j] with
        | ' ' | '\n' | '\t' | '\r' | '(' | ')' | '"' -> j
        | _ -> go (j + 1)
      else j
    in
    let j = go i in
    Atom (String.sub s i (j - i)), j
  in
  let rec one i =
    let i = skip i in
    if i >= len
    then fail "unexpected end of file"
    else
      match s.[i] with
      | '(' ->
        let items, i = many (i + 1) [] in
        List items, i
      | ')' -> fail "unexpected ')' at offset %d" i
      | '"' -> string_lit (i + 1)
      | _ -> atom i
  and many i acc =
    let i = skip i in
    if i >= len
    then fail "missing ')'"
    else if Char.equal s.[i] ')'
    then List.rev acc, i + 1
    else
      let item, i = one i in
      many i (item :: acc)
  in
  let rec top i acc =
    let i = skip i in
    if i >= len
    then List.rev acc
    else
      let item, i = one i in
      top i (item :: acc)
  in
  top 0 []

let rec print_sexp ppf = function
  | Atom s -> Format.pp_print_string ppf s
  | String s -> Format.fprintf ppf "%S" s
  | List l ->
    Format.fprintf ppf "(%a)"
      (Format.pp_print_list ~pp_sep:Format.pp_print_space print_sexp)
      l

let int = function
  | Atom s -> (
    match int_of_string_opt s with
    | Some n -> n
    | None -> fail "expected an integer, got %s" s)
  | (String _ | List _) as sexp ->
    fail "expected an integer, got %a" print_sexp sexp

let unsigned_int64 = function
  | Atom s -> (
    match Int64.of_string_opt ("0u" ^ s) with
    | Some n -> n
    | None -> fail "expected an unsigned 64-bit integer, got %s" s)
  | (String _ | List _) as sexp ->
    fail "expected an integer, got %a" print_sexp sexp

let string = function
  | String s -> s
  | (Atom _ | List _) as sexp ->
    fail "expected a string, got %a" print_sexp sexp

let ty sexp =
  match string sexp with
  | "obj" -> Object
  | "tobj" -> Tobject
  | "tagged" -> Tagged
  | "lcErased" -> Erased
  | "lcVoid" -> Void
  | "UInt8" -> Uint8
  | "UInt16" -> Uint16
  | "UInt32" -> Uint32
  | "UInt64" -> Uint64
  | "USize" -> Usize
  | "Float" -> Float
  | "Float32" -> Float32
  | s -> fail "unknown type %s" s

let arg = function
  | Atom "erased" -> Erased_arg
  | (Atom _ | String _ | List _) as sexp -> Var (int sexp)

let param = function
  | List [var; hint; t] -> { var = int var; hint = string hint; ty = ty t }
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad parameter %a" print_sexp sexp

let ctor = function
  | List
      [ Atom "ctor";
        name;
        cidx;
        size;
        usize;
        ssize;
        List (Atom "scalars" :: scalars) ] ->
    let scalars =
      List.map
        (function
          | List [offset; t] -> int offset, ty t
          | (Atom _ | String _ | List _) as sexp ->
            fail "bad scalar field %a" print_sexp sexp)
        scalars
    in
    { ctor_name = string name;
      cidx = int cidx;
      size = int size;
      usize = int usize;
      ssize = int ssize;
      scalars
    }
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad constructor %a" print_sexp sexp

let ctor_name = function
  | [] -> None
  | [name] -> Some (string name)
  | _ :: _ :: _ as sexps ->
    fail "bad constructor name %a" print_sexp (List sexps)

let rec value = function
  | List [Atom "nat"; n] -> Lit (Nat (string n))
  | List [Atom "str"; s] -> Lit (Str (string s))
  | List [Atom "u8"; n] -> Lit (U8 (int n))
  | List [Atom "u16"; n] -> Lit (U16 (int n))
  | List [Atom "u32"; n] -> Lit (U32 (int n))
  | List [Atom "u64"; n] -> Lit (U64 (unsigned_int64 n))
  | List [Atom "usize"; n] -> Lit (Usize_lit (unsigned_int64 n))
  | List [Atom "erased"] -> Erased_value
  | List (Atom "ap" :: f :: args) -> Ap (int f, List.map arg args)
  | List (Atom "mk" :: c :: args) -> Mk (string c, List.map arg args)
  | List (Atom "object" :: tag :: args) ->
    Plain_object (int tag, List.map arg args)
  | List (Atom "oproj" :: i :: x :: c) -> Oproj (int i, int x, ctor_name c)
  | List (Atom "uproj" :: i :: x :: c) -> Uproj (int i, int x, ctor_name c)
  | List (Atom "sproj" :: n :: offset :: x :: c) ->
    Sproj (int n, int offset, int x, ctor_name c)
  | List [Atom "ctoridx"; type_name; x; v] ->
    Ctor_index (string type_name, int x, value v)
  | List (Atom "fap" :: f :: args) -> Fap (string f, List.map arg args)
  | List (Atom "pap" :: f :: args) -> Pap (string f, List.map arg args)
  | List [Atom "box"; t; x] -> Box (ty t, int x)
  | List [Atom "unbox"; x] -> Unbox (int x)
  | List [Atom "bytes"] -> Unsupported_value "byte array literal"
  | List [Atom "unsupported"] -> Unsupported_value "unexpected LCNF value"
  | (Atom _ | String _ | List _) as sexp -> fail "bad value %a" print_sexp sexp

let rec code = function
  | List [Atom "let"; var; hint; t; v; k] ->
    Let ({ var = int var; hint = string hint; ty = ty t }, value v, code k)
  | List [Atom "jp"; j; List params; body; k] ->
    Jp (int j, List.map param params, code body, code k)
  | List (Atom "jmp" :: j :: args) -> Jmp (int j, List.map arg args)
  | List (Atom "cases" :: x :: String type_name :: alts) ->
    Cases (int x, Some type_name, List.map alt alts)
  | List (Atom "cases" :: x :: alts) -> Cases (int x, None, List.map alt alts)
  | List [Atom "ret"; x] -> Ret (int x)
  | List [Atom "unreach"] -> Unreach
  | List [Atom "uset"; x; i; y; k] -> Uset (int x, int i, int y, code k)
  | List [Atom "sset"; x; n; offset; y; t; k] ->
    Sset (int x, int n, int offset, int y, ty t, code k)
  | List [Atom "unsupported"] -> Unsupported "unexpected LCNF code"
  | (Atom _ | String _ | List _) as sexp -> fail "bad code %a" print_sexp sexp

and alt = function
  | List [Atom "alt"; c; k] -> Alt (string c, code k)
  | List [Atom "default"; k] -> Default (code k)
  | List [Atom "unsupported"] -> Default (Unsupported "unexpected LCNF alt")
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad alternative %a" print_sexp sexp

let body = function
  | List [Atom "code"; c] -> Code (code c)
  | List [Atom "extern"; name] -> Extern (string name)
  | List [Atom "init"; name] -> Init (string name)
  | List [Atom "import"; unit_name] -> Import (string unit_name)
  | List [Atom "extern-inline"; pattern] ->
    Extern_unsupported ("inline extern " ^ string pattern)
  | List [Atom "extern-opaque"] -> Extern_unsupported "opaque extern"
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad declaration body %a" print_sexp sexp

let location = function
  | List [Atom "noloc"] -> None
  | List [Atom "loc"; file; line; column; end_line; end_column] ->
    Some
      { file = string file;
        line = int line;
        column = int column;
        end_line = int end_line;
        end_column = int end_column
      }
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad location %a" print_sexp sexp

let inline_attribute = function
  | Atom "default" -> Default_inline
  | Atom "inline" -> Inline
  | Atom "noinline" -> Noinline
  | Atom "macro_inline" -> Macro_inline
  | Atom "inline_if_reduce" -> Inline_if_reduce
  | Atom "always_inline" -> Always_inline
  | (Atom _ | String _ | List _) as sexp ->
    fail "bad inline attribute %a" print_sexp sexp

let read_file filename =
  let contents = In_channel.with_open_bin filename In_channel.input_all in
  match parse_sexps contents with
  | List [Atom "lcnf"; Atom "4"; module_name] :: items ->
    let decls, inductives, initialisers, missing =
      List.fold_left
        (fun (decls, inductives, initialisers, missing) item ->
          match item with
          | List
              [Atom "decl"; name; Atom root; List params; result; loc; inline; b]
            ->
            let decl =
              { name = string name;
                is_root = String.equal root "root";
                params = List.map param params;
                result = ty result;
                loc = location loc;
                inline = inline_attribute inline;
                body = body b
              }
            in
            decl :: decls, inductives, initialisers, missing
          | List (Atom "inductive" :: name :: ctors) ->
            let inductive =
              { type_name = string name; ctors = List.map ctor ctors }
            in
            decls, inductive :: inductives, initialisers, missing
          | List (Atom "init-order" :: names) ->
            decls, inductives, initialisers @ List.map string names, missing
          | List [Atom "missing"; name] ->
            decls, inductives, initialisers, string name :: missing
          | (Atom _ | String _ | List _) as sexp ->
            fail "bad item %a" print_sexp sexp)
        ([], [], [], []) items
    in
    { module_name = string module_name;
      decls = List.rev decls;
      inductives = List.rev inductives;
      init_order = initialisers;
      missing = List.rev missing
    }
  | (Atom _ | String _ | List _) :: _ | [] -> fail "missing (lcnf 4 ...) header"
