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

(* It takes from tools/declgen, among them: build_root, source_root, fix_dir,
   env_cache, env_of, starts_with and has_double_underscore, word for word from
   common.ml, with the body of its init_load_path; and about ten lines of its
   iterator, after uses.ml. *)

(* census BUILD_ROOT SOURCE_ROOT OUT_DIR

   The census of the constructs of OCaml that the files of middle_end/flambda2/
   use, the tests left out: the table that says for which subset of the language
   a ported file can be written from a typed tree. This file follows no file of
   the compiler.

   BUILD_ROOT is the [_build/default] of a dune build of the compiler; every
   typed tree of an implementation ([.cmt]) under its middle_end/flambda2/ is
   read, but for those under tests/ and rocq/. SOURCE_ROOT is the root of the
   sources of the same commit: a typed tree is counted as of the tree only if
   the digest that it holds of its source is that of the file of the same name
   there. Nothing is written under either. Into OUT_DIR:

   - census.tsv: directory, group, construct, count; - census-by-file.tsv: file,
   group, construct, count; - census-places.tsv: group, construct, the number of
   files that have it, and up to four places (file and line); -
   census-files.tsv: each typed tree that was found, its source, its directory,
   and whether it was counted; - CENSUS.md: the tables, with the directory
   simplify/ beside all the others.

   The typed tree is that of the OCaml that compiles the first stage of the
   build. In it what OxCaml adds to the language (modes, kinds) can only be an
   attribute: the attributes are counted by name. *)

open Typedtree
module SS = Set.Make (String)

let build_root = ref ""

let source_root = ref ""

(* ---- the tables ---------------------------------------------------- *)

let counts : (string * string * string, int ref) Hashtbl.t = Hashtbl.create 997

let by_file : (string * string * string, int ref) Hashtbl.t =
  Hashtbl.create 9973

let in_files : (string * string, SS.t ref) Hashtbl.t = Hashtbl.create 997

let places : (string * string, string list ref) Hashtbl.t = Hashtbl.create 997

let cur_dir = ref ""

let cur_file = ref ""

let place (loc : Location.t) =
  Printf.sprintf "%s:%d" loc.loc_start.pos_fname loc.loc_start.pos_lnum

let bump tbl k =
  match Hashtbl.find_opt tbl k with
  | Some r -> incr r
  | None -> Hashtbl.replace tbl k (ref 1)

(* A file that the build makes (the parser that menhir writes, the copies of
   files of another folder) is counted in census.tsv under a directory of its
   own, and nowhere else. *)
let generated = ref false

let note ?loc group name =
  bump counts (!cur_dir, group, name);
  if not !generated
  then (
    bump by_file (!cur_file, group, name);
    let k = group, name in
    (match Hashtbl.find_opt in_files k with
    | Some r -> r := SS.add !cur_file !r
    | None -> Hashtbl.replace in_files k (ref (SS.singleton !cur_file)));
    match loc with
    | None -> ()
    | Some loc -> (
      if not loc.Location.loc_ghost
      then
        match Hashtbl.find_opt places k with
        | Some r -> if List.length !r < 4 then r := place loc :: !r
        | None -> Hashtbl.replace places k (ref [place loc])))

(* ---- types --------------------------------------------------------- *)

let env_cache : (Env.t * Env.t) list ref = ref []

let env_of (e : Env.t) =
  match List.assq_opt e !env_cache with
  | Some e' -> e'
  | None ->
    let e' = try Envaux.env_of_only_summary e with _ -> e in
    env_cache
      := (e, e')
         :: (match !env_cache with a :: b :: c :: _ -> [a; b; c] | l -> l);
    e'

let is_arrow env ty =
  let ty = try Ctype.expand_head (env_of env) ty with _ -> ty in
  match Types.get_desc ty with Tarrow _ -> true | _ -> false

(* The type of the first argument of a function type: is it [int]? *)
let first_argument_is_int env ty =
  let expand ty = try Ctype.expand_head (env_of env) ty with _ -> ty in
  match Types.get_desc (expand ty) with
  | Tarrow (_, a, _, _) -> (
    match Types.get_desc (expand a) with
    | Tconstr (p, [], _) -> Path.same p Predef.path_int
    | _ -> false)
  | _ -> false

let is_format env ty =
  let ty = try Ctype.expand_head (env_of env) ty with _ -> ty in
  match Types.get_desc ty with
  | Tconstr (p, _, _) -> Path.name p = "CamlinternalFormatBasics.format6"
  | _ -> false

(* ---- names --------------------------------------------------------- *)

(* A name that begins at a compilation unit, as a list. *)
let rec flatten (p : Path.t) =
  match p with
  | Pident id -> if Ident.persistent id then Some [Ident.name id] else None
  | Pdot (p, s) -> Option.map (fun l -> l @ [s]) (flatten p)
  | Papply _ | Pextra_ty _ -> None

let starts_with ~prefix s =
  String.length s >= String.length prefix
  && String.sub s 0 (String.length prefix) = prefix

let has_double_underscore u =
  let n = String.length u in
  let rec go i =
    i + 1 < n && ((u.[i] = '_' && u.[i + 1] = '_') || go (i + 1))
  in
  go 0

let is_capitalised s = s <> "" && s.[0] >= 'A' && s.[0] <= 'Z'

(* The use of a value by its name. *)
let value_use ~loc (p : Path.t) =
  match flatten p with
  | None -> ()
  | Some comps -> (
    match comps with
    | ["Stdlib"; v] -> note ~loc "Stdlib (the initial module)" v
    | "Stdlib" :: m :: _ ->
      note ~loc "standard library, by module" ("Stdlib." ^ m);
      note ~loc "standard library, by value" (String.concat "." comps)
    | u :: m :: _ :: _
      when starts_with ~prefix:"Flambda2_" u
           && (not (has_double_underscore u))
           && is_capitalised m ->
      note ~loc "values of other units, by unit" (u ^ "." ^ m)
    | [("Misc" as u); v] ->
      note ~loc "values of other units, by unit" u;
      if starts_with ~prefix:"fatal_error" v
      then note ~loc "expression" ("Misc." ^ v)
    | u :: _ -> note ~loc "values of other units, by unit" u
    | [] -> ())

let const_kind (c : Asttypes.constant) =
  match c with
  | Const_int _ -> "int"
  | Const_char _ -> "char"
  | Const_string _ -> "string"
  | Const_float _ -> "float"
  | Const_int32 _ -> "int32"
  | Const_int64 _ -> "int64"
  | Const_nativeint _ -> "nativeint"

let constructor_kind (cd : Data_types.constructor_description) =
  if cd.cstr_inlined <> None
  then "constructor with an inline record"
  else if cd.cstr_generalized
  then "constructor of a GADT"
  else
    match cd.cstr_tag with
    | Cstr_extension _ -> "constructor of an exception (or extensible type)"
    | _ -> (
      match cd.cstr_name with
      | "()" -> "constructor: ()"
      | "true" | "false" -> "constructor: true, false"
      | "::" | "[]" -> "constructor: list"
      | "Some" | "None" -> "constructor: option"
      | _ -> "constructor of a variant")

(* ---- definitions ---------------------------------------------------- *)

(* An expression that runs nothing when it is evaluated, as far as its form
   tells: a constant, a name, a function, or a constructor, a tuple or a record
   of such. *)
let rec syntactic_value (e : expression) =
  match e.exp_desc with
  | Texp_constant _ | Texp_ident _ | Texp_function _ | Texp_lazy _ -> true
  | Texp_construct (_, _, args) -> List.for_all syntactic_value args
  | Texp_variant (_, None) -> true
  | Texp_variant (_, Some e) -> syntactic_value e
  | Texp_tuple l -> List.for_all (fun (_, e) -> syntactic_value e) l
  | Texp_record { fields; extended_expression = None; _ } ->
    Array.for_all
      (fun (_, d) ->
        match d with Kept _ -> true | Overridden (_, e) -> syntactic_value e)
      fields
  | Texp_array (_, []) -> true
  | _ -> false

let functor_depth = ref 0

let module_depth = ref 0

let binding_pattern (p : pattern) =
  match p.pat_desc with
  | Tpat_var _ -> "a variable"
  | Tpat_any -> "_"
  | Tpat_construct (_, { cstr_name = "()"; _ }, [], _) -> "()"
  | Tpat_alias _ -> "an alias (p as x)"
  | Tpat_tuple _ -> "a tuple"
  | Tpat_record _ -> "a record"
  | Tpat_construct _ -> "a constructor"
  | _ -> "another pattern"

let definition ~loc (vb : value_binding) =
  let n = note ~loc "definition (let at the top of a structure)" in
  (match vb.vb_expr.exp_desc with
  | Texp_function _ -> n "of a function (a fun or function literal)"
  | _ ->
    if syntactic_value vb.vb_expr
    then n "of a value that runs nothing (constant, name, constructor)"
    else n "of a value computed when the module starts (a call or other work)");
  n ("the pattern is " ^ binding_pattern vb.vb_pat);
  if !functor_depth > 0 then n "inside the body of a functor";
  if !module_depth > 1 && !functor_depth = 0 then n "inside a sub-module"

let local_binding ~loc (vb : value_binding) =
  let n = note ~loc "local let" in
  (match vb.vb_expr.exp_desc with
  | Texp_function _ -> n "of a function (a fun or function literal)"
  | Texp_apply _ -> n "of an application"
  | _ ->
    if syntactic_value vb.vb_expr
    then n "of a value that runs nothing (constant, name, constructor)"
    else n "of another expression (match, if, record with calls, ..)");
  n ("the pattern is " ^ binding_pattern vb.vb_pat)

(* ---- the walk ------------------------------------------------------- *)

let attributes where (l : attributes) =
  List.iter
    (fun (a : attribute) ->
      note ~loc:a.attr_loc "attribute, by name and place"
        (a.attr_name.txt ^ ", on " ^ where))
    l

let guards cases =
  List.iter
    (fun (c : _ case) ->
      match c.c_guard with
      | Some g -> note ~loc:g.exp_loc "expression" "case with a guard (when)"
      | None -> ())
    cases

let rec has_exception_pattern : type k. k general_pattern -> bool =
 fun p ->
  match p.pat_desc with
  | Tpat_exception _ -> true
  | Tpat_or (a, b, _) -> has_exception_pattern a || has_exception_pattern b
  | _ -> false

let comparisons =
  [ "%equal";
    "%notequal";
    "%lessthan";
    "%lessequal";
    "%greaterthan";
    "%greaterequal";
    "%compare" ]

let rec expr (it : Tast_iterator.iterator) (e : expression) =
  match e.exp_desc with
  | Texp_construct (_, { cstr_name = "Format"; _ }, [_; _])
    when is_format e.exp_env e.exp_type ->
    (* a string literal that OCaml types as a format: its typed tree is a term
       of constructors that the source does not write *)
    note ~loc:e.exp_loc "expression"
      "format string (a literal typed as a format)"
  | _ -> expr_ it e

and expr_ (it : Tast_iterator.iterator) (e : expression) =
  attributes "an expression" e.exp_attributes;
  List.iter
    (fun (x, loc, a) ->
      attributes "an expression" a;
      match x with
      | Texp_constraint _ -> note ~loc "expression" "constraint (e : t)"
      | Texp_coerce _ -> note ~loc "expression" "coercion (e :> t)"
      | Texp_poly _ -> note ~loc "expression" "poly (the body of a method)"
      | Texp_newtype _ -> note ~loc "expression" "fun (type a) -> ..")
    e.exp_extra;
  let loc = e.exp_loc in
  let n = note ~loc "expression" in
  (match e.exp_desc with
  | Texp_ident (p, _, vd) -> (
    n "name of a value";
    value_use ~loc p;
    match vd.val_kind with
    | Val_prim d ->
      note ~loc "primitive (external), by name" d.prim_name;
      if List.mem d.prim_name comparisons
      then
        note ~loc "comparison primitives, by the type compared"
          (d.prim_name
          ^
          if first_argument_is_int e.exp_env e.exp_type
          then " at int"
          else " at another type")
    | _ -> ())
  | Texp_constant c -> n ("constant: " ^ const_kind c)
  | Texp_let (rf, vbs, _) ->
    n
      (match rf with
      | Recursive -> "let rec .. in"
      | Nonrecursive -> "let .. in");
    if List.length vbs > 1
    then
      n
        (match rf with
        | Recursive -> "let rec .. and .. in"
        | Nonrecursive -> "let .. and .. in");
    List.iter
      (fun (vb : value_binding) ->
        attributes "a local let" vb.vb_attributes;
        local_binding ~loc vb)
      vbs
  | Texp_function (params, body) ->
    (match body with
    | Tfunction_cases { attributes = a; _ } -> attributes "an expression" a
    | Tfunction_body _ -> ());
    (match body, params with
    | Tfunction_body _, _ -> n "fun .. -> e"
    | Tfunction_cases { cases; partial; _ }, [] ->
      n "function (cases)";
      guards cases;
      if partial = Partial then n "function (cases) that is not exhaustive"
    | Tfunction_cases { cases; partial; _ }, _ :: _ ->
      n "fun .. -> function (cases)";
      guards cases;
      if partial = Partial then n "function (cases) that is not exhaustive");
    List.iter
      (fun (p : function_param) ->
        let n = note ~loc:p.fp_loc "parameter of a function" in
        (match p.fp_arg_label, p.fp_kind with
        | Nolabel, _ -> n "without a label"
        | Labelled _, _ -> n "with a label (~x)"
        | Optional _, Tparam_optional_default _ ->
          n "optional with a default (?(x = e))"
        | Optional _, Tparam_pat _ -> n "optional (?x)");
        (match p.fp_kind with
        | Tparam_pat pat | Tparam_optional_default (pat, _) -> (
          match binding_pattern pat with
          | "a variable" -> ()
          | k -> n ("the parameter is " ^ k)));
        if p.fp_partial = Partial then n "a pattern that is not exhaustive";
        if p.fp_newtypes <> [] then n "followed by (type a)")
      params
  | Texp_apply (f, args) ->
    n "application";
    (match f.exp_desc with
    | Texp_ident (Pident _, _, { val_kind = Val_reg; _ }) ->
      n "application of a name without a module"
    | Texp_ident (_, _, { val_kind = Val_prim _; _ }) ->
      n "application of a primitive (external)"
    | Texp_ident _ -> n "application of a name of another module"
    | _ -> n "application of an expression that is not a name");
    if is_arrow e.exp_env e.exp_type
    then n "application whose result is a function";
    let seen_omitted = ref false in
    List.iter
      (fun ((l : Asttypes.arg_label), (a : apply_arg)) ->
        let n = note ~loc "argument of an application" in
        match a with
        | Omitted () -> seen_omitted := true
        | Arg a -> (
          (match l with
          | Nolabel -> n "without a label"
          | Labelled _ -> n "with a label (~l:e)"
          | Optional _ -> n "for an optional parameter (?l:e or ~l:e)");
          match a.exp_desc with
          | Texp_apply _ -> n "that is itself an application"
          | Texp_function _ -> n "that is a function literal"
          | _ -> ()))
      args;
    if !seen_omitted then n "application with arguments left out by label"
  | Texp_match (scrutinee, cases, effect_cases, partial) ->
    n "match";
    guards cases;
    if List.exists (fun (c : _ case) -> has_exception_pattern c.c_lhs) cases
    then n "match with an exception case";
    if effect_cases <> [] then n "match with an effect case";
    (match scrutinee.exp_desc with
    | Texp_tuple _ -> n "match on several values (a tuple written in place)"
    | Texp_apply _ -> n "match on an application"
    | _ -> ());
    if partial = Partial then n "match that is not exhaustive"
  | Texp_try (_, cases, effect_cases) ->
    n "try";
    guards cases;
    if effect_cases <> [] then n "try with an effect case";
    if
      List.exists
        (fun (c : value case) ->
          match c.c_lhs.pat_desc with
          | Tpat_any | Tpat_var _ -> true
          | _ -> false)
        cases
    then n "try with a handler for every exception"
  | Texp_tuple l ->
    n "tuple";
    if List.exists (fun (l, _) -> l <> None) l then n "tuple with labels"
  | Texp_construct (_, cd, _) -> n (constructor_kind cd)
  | Texp_variant _ -> n "polymorphic variant (`A)"
  | Texp_record { fields; representation; extended_expression } ->
    (match extended_expression with
    | Some _ -> n "record update ({ e with f = v })"
    | None -> n "record ({ f = v; .. })");
    (match representation with
    | Record_inlined _ -> n "record that is the inline record of a constructor"
    | _ -> ());
    let work =
      Array.fold_left
        (fun acc (_, d) ->
          match d with
          | Overridden (_, e) when not (syntactic_value e) -> acc + 1
          | _ -> acc)
        0 fields
    in
    if work > 1
    then n "record with work in more than one field (no fixed order)";
    if
      Array.exists
        (fun ((l : Data_types.label_description), _) -> l.lbl_mut = Mutable)
        fields
    then n "record with a mutable field, built"
  | Texp_atomic_loc _ -> n "atomic location"
  | Texp_field (_, _, l) ->
    n "field read (r.f)";
    if l.lbl_mut = Mutable then n "field read of a mutable field"
  | Texp_setfield _ -> n "field write (r.f <- v)"
  | Texp_array (_, l) ->
    n "array literal";
    if l = [] then n "array literal that is empty"
  | Texp_ifthenelse (_, _, Some _) -> n "if then else"
  | Texp_ifthenelse (_, _, None) -> n "if then (no else)"
  | Texp_sequence _ -> n "sequence (e1; e2)"
  | Texp_while _ -> n "while"
  | Texp_for _ -> n "for"
  | Texp_send _ -> n "object: method call"
  | Texp_new _ -> n "object: new"
  | Texp_instvar _ -> n "object: instance variable"
  | Texp_setinstvar _ -> n "object: instance variable set"
  | Texp_override _ -> n "object: override"
  | Texp_object _ -> n "object: object .. end"
  | Texp_letmodule _ -> n "let module M = .. in"
  | Texp_letexception _ -> n "let exception E in"
  | Texp_assert
      ({ exp_desc = Texp_construct (_, { cstr_name = "false"; _ }, _); _ }, _)
    ->
    n "assert false"
  | Texp_assert _ -> n "assert e"
  | Texp_lazy _ -> n "lazy e"
  | Texp_pack _ -> n "first-class module ((module M))"
  | Texp_letop { let_; ands; _ } ->
    n "binding operator (let* .. in)";
    List.iter
      (fun (b : binding_op) ->
        note ~loc:b.bop_loc "binding operator, by name" b.bop_op_name.txt)
      (let_ :: ands)
  | Texp_unreachable -> n "unreachable case (.)"
  | Texp_extension_constructor _ -> n "[%extension_constructor E]"
  | Texp_open _ -> n "local open (let open M in e, M.(e))");
  Tast_iterator.default_iterator.expr it e

let pat : type k. Tast_iterator.iterator -> k general_pattern -> unit =
 fun it p ->
  attributes "a pattern" p.pat_attributes;
  List.iter
    (fun (x, loc, a) ->
      attributes "a pattern" a;
      match x with
      | Tpat_constraint _ -> note ~loc "pattern" "constraint (p : t)"
      | Tpat_type _ -> note ~loc "pattern" "#t"
      | Tpat_open _ -> note ~loc "pattern" "local open (M.(p))"
      | Tpat_unpack -> note ~loc "pattern" "first-class module ((module M))")
    p.pat_extra;
  let n = note ~loc:p.pat_loc "pattern" in
  (match p.pat_desc with
  | Tpat_any -> n "_"
  | Tpat_var _ -> n "variable"
  | Tpat_alias _ -> n "alias (p as x)"
  | Tpat_constant c -> n ("constant: " ^ const_kind c)
  | Tpat_tuple l ->
    n "tuple";
    if List.exists (fun (l, _) -> l <> None) l then n "tuple with labels"
  | Tpat_construct (_, cd, _, annot) -> (
    n (constructor_kind cd);
    match annot with
    | Some (_ :: _, _) -> n "constructor with (type a) and a type"
    | Some ([], _) -> n "constructor with a type for its argument"
    | None -> ())
  | Tpat_variant _ -> n "polymorphic variant (`A)"
  | Tpat_record (_, closed) -> (
    n "record";
    match closed with Open -> n "record with ; _" | Closed -> ())
  | Tpat_array _ -> n "array"
  | Tpat_lazy _ -> n "lazy"
  | Tpat_value _ -> ()
  | Tpat_exception _ -> n "exception"
  | Tpat_or _ -> n "or (p | q)");
  Tast_iterator.default_iterator.pat it p

let type_declaration (it : Tast_iterator.iterator) (d : type_declaration) =
  attributes "a type declaration" d.typ_attributes;
  (match d.typ_kind with
  | Ttype_variant cds ->
    List.iter
      (fun cd ->
        attributes "a constructor" cd.cd_attributes;
        match cd.cd_args with
        | Cstr_record lds ->
          List.iter (fun ld -> attributes "a field" ld.ld_attributes) lds
        | Cstr_tuple _ -> ())
      cds
  | Ttype_record lds ->
    List.iter (fun ld -> attributes "a field" ld.ld_attributes) lds
  | Ttype_abstract | Ttype_open -> ());
  let n = note ~loc:d.typ_loc "type declaration" in
  (match d.typ_kind, d.typ_manifest with
  | Ttype_abstract, None -> n "abstract (no definition)"
  | Ttype_abstract, Some m -> (
    (match d.typ_private with
    | Private -> n "private abbreviation"
    | Public -> n "abbreviation");
    match m.ctyp_desc with
    | Ttyp_variant _ -> n "abbreviation of a polymorphic variant"
    | Ttyp_object _ -> n "abbreviation of an object type"
    | Ttyp_package _ -> n "abbreviation of a first-class module type"
    | Ttyp_arrow _ -> n "abbreviation of a function type"
    | Ttyp_tuple l ->
      n "abbreviation of a tuple type";
      if List.exists (fun (l, _) -> l <> None) l
      then n "abbreviation of a tuple type with labels"
    | _ -> ())
  | Ttype_variant cds, m ->
    n "variant";
    if List.exists (fun cd -> cd.cd_res <> None) cds then n "variant: a GADT";
    if
      List.exists
        (fun cd -> match cd.cd_args with Cstr_record _ -> true | _ -> false)
        cds
    then n "variant with an inline record";
    if d.typ_private = Private then n "variant, private";
    if m <> None then n "variant given again from another type (= M.t = ..)"
  | Ttype_record lds, m ->
    n "record";
    if List.exists (fun ld -> ld.ld_mutable = Asttypes.Mutable) lds
    then n "record with a mutable field";
    if List.exists (fun ld -> ld.ld_atomic = Asttypes.Atomic) lds
    then n "record with an atomic field";
    if d.typ_private = Private then n "record, private";
    if m <> None then n "record given again from another type (= M.t = ..)"
  | Ttype_open, _ -> n "extensible (..)");
  if d.typ_params <> [] then n "with type parameters";
  if d.typ_cstrs <> [] then n "with constraints";
  Tast_iterator.default_iterator.type_declaration it d

let type_declarations (it : Tast_iterator.iterator)
    ((rf, l) : Asttypes.rec_flag * type_declaration list) =
  (match l with
  | d :: _ :: _ ->
    note ~loc:d.typ_loc "type declaration"
      "group of types defined together (type .. and ..)"
  | _ -> ());
  (match rf, l with
  | Nonrecursive, d :: _ -> note ~loc:d.typ_loc "type declaration" "type nonrec"
  | _ -> ());
  Tast_iterator.default_iterator.type_declarations it (rf, l)

let typ (it : Tast_iterator.iterator) (t : core_type) =
  attributes "a type expression" t.ctyp_attributes;
  let n = note ~loc:t.ctyp_loc "type expression" in
  (match t.ctyp_desc with
  | Ttyp_any -> n "_"
  | Ttyp_var _ -> n "variable ('a)"
  | Ttyp_arrow (Nolabel, _, _) -> n "function type"
  | Ttyp_arrow (Labelled _, _, _) -> n "function type with a label"
  | Ttyp_arrow (Optional _, _, _) -> n "function type with an optional argument"
  | Ttyp_tuple l ->
    n "tuple type";
    if List.exists (fun (l, _) -> l <> None) l then n "tuple type with labels"
  | Ttyp_constr _ -> n "type constructor (t, 'a t, M.t)"
  | Ttyp_object _ -> n "object type"
  | Ttyp_class _ -> n "class type (#c)"
  | Ttyp_alias _ -> n "alias (t as 'a)"
  | Ttyp_variant _ -> n "polymorphic variant type"
  | Ttyp_poly (_ :: _, _) -> n "polymorphic type ('a. t)"
  | Ttyp_poly ([], _) -> ()
  | Ttyp_package _ -> n "first-class module type ((module S))"
  | Ttyp_open _ -> n "local open (M.(t))");
  Tast_iterator.default_iterator.typ it t

let rec module_expr_kind (m : module_expr) =
  match m.mod_desc with
  | Tmod_ident _ -> "a name"
  | Tmod_structure _ -> "a structure (struct .. end)"
  | Tmod_functor _ -> "a functor"
  | Tmod_apply _ -> "the application of a functor"
  | Tmod_apply_unit _ -> "the application of a functor to ()"
  | Tmod_constraint (m, _, Tmodtype_implicit, _) -> module_expr_kind m
  | Tmod_constraint (m, _, Tmodtype_explicit _, _) ->
    module_expr_kind m ^ ", with a signature (M : S)"
  | Tmod_unpack _ -> "a first-class module unpacked ((val e))"

let module_expr (it : Tast_iterator.iterator) (m : module_expr) =
  attributes "a module expression" m.mod_attributes;
  let n = note ~loc:m.mod_loc "module expression" in
  match m.mod_desc with
  | Tmod_ident _ ->
    n "name";
    Tast_iterator.default_iterator.module_expr it m
  | Tmod_structure _ ->
    n "structure (struct .. end)";
    incr module_depth;
    Tast_iterator.default_iterator.module_expr it m;
    decr module_depth
  | Tmod_functor (param, _) ->
    n "functor";
    (match param with Unit -> n "functor of ()" | Named _ -> ());
    incr functor_depth;
    Tast_iterator.default_iterator.module_expr it m;
    decr functor_depth
  | Tmod_apply (_, arg, _) ->
    n "application of a functor";
    (match arg.mod_desc with
    | Tmod_ident _ -> ()
    | Tmod_structure _ -> n "application of a functor to a structure in place"
    | _ -> n "application of a functor to another module expression");
    Tast_iterator.default_iterator.module_expr it m
  | Tmod_apply_unit _ ->
    n "application of a functor to ()";
    Tast_iterator.default_iterator.module_expr it m
  | Tmod_constraint (_, _, Tmodtype_explicit _, _) ->
    n "module with a signature (M : S)";
    Tast_iterator.default_iterator.module_expr it m
  | Tmod_constraint (_, _, Tmodtype_implicit, _) ->
    Tast_iterator.default_iterator.module_expr it m
  | Tmod_unpack _ ->
    n "first-class module unpacked ((val e))";
    Tast_iterator.default_iterator.module_expr it m

let module_type (it : Tast_iterator.iterator) (m : module_type) =
  let n = note ~loc:m.mty_loc "module type" in
  (match m.mty_desc with
  | Tmty_ident _ -> n "name"
  | Tmty_signature _ -> n "signature (sig .. end)"
  | Tmty_functor _ -> n "functor type"
  | Tmty_with _ -> n "with constraints (S with type t = ..)"
  | Tmty_typeof _ -> n "module type of"
  | Tmty_alias _ -> n "alias");
  Tast_iterator.default_iterator.module_type it m

let structure_item (it : Tast_iterator.iterator) (si : structure_item) =
  let loc = si.str_loc in
  let n = note ~loc "structure item" in
  (match si.str_desc with
  | Tstr_eval _ -> n "expression alone"
  | Tstr_value (rf, vbs) ->
    n (match rf with Recursive -> "let rec" | Nonrecursive -> "let");
    if List.length vbs > 1
    then
      n
        (match rf with
        | Recursive -> "let rec .. and .."
        | Nonrecursive -> "let .. and ..");
    List.iter
      (fun (vb : value_binding) ->
        attributes "a definition" vb.vb_attributes;
        definition ~loc:vb.vb_loc vb)
      vbs
  | Tstr_primitive v ->
    attributes "an external" v.val_attributes;
    n "external"
  | Tstr_type _ -> n "type"
  | Tstr_typext _ -> n "type extension (t += ..)"
  | Tstr_exception _ -> n "exception"
  | Tstr_module mb ->
    attributes "a module" mb.mb_attributes;
    n ("module = " ^ module_expr_kind mb.mb_expr)
  | Tstr_recmodule _ -> n "module rec"
  | Tstr_modtype _ -> n "module type"
  | Tstr_open od -> (
    match od.open_expr.mod_desc with
    | Tmod_ident _ -> n "open M"
    | _ -> n "open of a module expression")
  | Tstr_class _ -> n "class"
  | Tstr_class_type _ -> n "class type"
  | Tstr_include i -> n ("include of " ^ module_expr_kind i.incl_mod)
  | Tstr_attribute a ->
    attributes "nothing (alone: [@@@a])" [a];
    n "attribute alone ([@@@a])");
  Tast_iterator.default_iterator.structure_item it si

let iterator =
  { Tast_iterator.default_iterator with
    expr;
    pat;
    type_declaration;
    type_declarations;
    typ;
    module_expr;
    module_type;
    structure_item
  }

(* ---- the files ------------------------------------------------------ *)

let rec walk dir acc =
  Array.fold_left
    (fun acc f ->
      let p = Filename.concat dir f in
      if Sys.is_directory p
      then walk p acc
      else if Filename.check_suffix f ".cmt"
      then p :: acc
      else acc)
    acc
    (try Sys.readdir dir with Sys_error _ -> [||])

let fix_dir d =
  if d = ""
  then !build_root
  else if Filename.is_relative d
  then Filename.concat !build_root d
  else d

let prefix = "middle_end/flambda2/"

(* The directory of a source under middle_end/flambda2/: its first folder, or
   [(top)] for a file of the folder itself. *)
let directory_of rel =
  let rest =
    String.sub rel (String.length prefix)
      (String.length rel - String.length prefix)
  in
  match String.index_opt rest '/' with
  | Some i -> String.sub rest 0 i
  | None -> "(top)"

let files_rows : string list ref = ref []

let read_one path =
  let row source dir status =
    files_rows
      := Printf.sprintf "%s\t%s\t%s\t%s" path source dir status :: !files_rows
  in
  match Cmt_format.read_cmt path with
  | exception _ -> row "-" "-" "not read: no typed tree of this OCaml"
  | cmt -> (
    match cmt.cmt_annots, cmt.cmt_sourcefile with
    | Implementation str, Some source when starts_with ~prefix source ->
      let dir = directory_of source in
      if dir = "tests" || dir = "rocq"
      then row source dir "left out: a test or a file of the Rocq work"
      else if Filename.check_suffix source ".ml-gen"
      then row source dir "left out: the list of the modules of a library"
      else
        let in_tree = Filename.concat !source_root source in
        let same =
          Sys.file_exists in_tree
          &&
          match cmt.cmt_source_digest with
          | Some d -> Digest.file in_tree = d
          | None -> false
        in
        let dir =
          if Sys.file_exists in_tree then dir else dir ^ " (generated)"
        in
        if Sys.file_exists in_tree && not same
        then row source dir "left out: not compiled from the file of the tree"
        else (
          Load_path.init ~auto_include:Load_path.no_auto_include
            ~visible:(List.map fix_dir cmt.cmt_loadpath.visible)
            ~hidden:(List.map fix_dir cmt.cmt_loadpath.hidden);
          Envaux.reset_cache ();
          env_cache := [];
          cur_dir := dir;
          cur_file := source;
          generated := not (Sys.file_exists in_tree);
          functor_depth := 0;
          module_depth := 0;
          note "files" "implementations read";
          if Sys.file_exists in_tree
          then (
            let ic = open_in_bin in_tree in
            let n = in_channel_length ic in
            let text = really_input_string ic n in
            close_in ic;
            String.iter
              (fun c -> if c = '\n' then note "files" "lines of source")
              text);
          iterator.structure iterator str;
          row source dir
            (if same
             then "counted"
             else "counted: made by the build (no such file in the tree)"))
    | Implementation _, Some source ->
      row source "-" "left out: not of flambda2"
    | Implementation _, None -> row "-" "-" "left out: no source named"
    | _ -> row "-" "-" "left out: not an implementation")

(* ---- the output ----------------------------------------------------- *)

let write path lines =
  let oc = open_out_bin path in
  List.iter
    (fun l ->
      output_string oc l;
      output_char oc '\n')
    lines;
  close_out oc

(* The groups in the order of the document. *)
let groups =
  [ "files";
    "structure item";
    "definition (let at the top of a structure)";
    "module expression";
    "module type";
    "type declaration";
    "type expression";
    "expression";
    "local let";
    "parameter of a function";
    "argument of an application";
    "pattern";
    "binding operator, by name";
    "attribute, by name and place";
    "primitive (external), by name";
    "comparison primitives, by the type compared";
    "Stdlib (the initial module)";
    "standard library, by module" ]

let () =
  if Array.length Sys.argv <> 4
  then (
    prerr_endline "usage: census BUILD_ROOT SOURCE_ROOT OUT_DIR";
    exit 2);
  build_root := Sys.argv.(1);
  source_root := Sys.argv.(2);
  let out = Sys.argv.(3) in
  let cmts =
    List.sort compare
      (walk (Filename.concat !build_root "middle_end/flambda2") [])
  in
  List.iter read_one cmts;
  let rows =
    List.sort compare
      (Hashtbl.fold (fun (d, g, n) c acc -> (g, n, d, !c) :: acc) counts [])
  in
  write
    (Filename.concat out "census.tsv")
    (List.map
       (fun (g, n, d, c) -> Printf.sprintf "%s\t%s\t%s\t%d" d g n c)
       rows);
  write
    (Filename.concat out "census-by-file.tsv")
    (List.sort compare
       (Hashtbl.fold
          (fun (f, g, n) c acc ->
            Printf.sprintf "%s\t%s\t%s\t%d" f g n !c :: acc)
          by_file []));
  write
    (Filename.concat out "census-places.tsv")
    (List.sort compare
       (Hashtbl.fold
          (fun (g, n) files acc ->
            let where =
              match Hashtbl.find_opt places (g, n) with
              | Some r -> String.concat " " (List.rev !r)
              | None -> ""
            in
            Printf.sprintf "%s\t%s\t%d\t%s" g n (SS.cardinal !files) where
            :: acc)
          in_files []));
  write (Filename.concat out "census-files.tsv") (List.sort compare !files_rows);
  (* the document: simplify beside the other directories *)
  let total g n pred =
    List.fold_left
      (fun acc (g', n', d, c) ->
        if g = g' && n = n' && pred d then acc + c else acc)
      0 rows
  in
  let dirs_of g n =
    List.length
      (List.sort_uniq compare
         (List.filter_map
            (fun (g', n', d, _) ->
              if g = g' && n = n' && not (Filename.check_suffix d "(generated)")
              then Some d
              else None)
            rows))
  in
  let names g =
    List.sort_uniq compare
      (List.filter_map
         (fun (g', n, d, _) ->
           if g = g' && not (Filename.check_suffix d "(generated)")
           then Some n
           else None)
         rows)
  in
  let b = Buffer.create 65536 in
  let line s =
    Buffer.add_string b s;
    Buffer.add_char b '\n'
  in
  line "# The constructs of OCaml in the files of middle_end/flambda2/";
  line "";
  line "Made by `tools/portgen/census` from the typed trees of a build; do not";
  line "edit. One table for each group of constructs. `simplify`: the count in";
  line "the files of `simplify/`; `others`: in every other directory (tests and";
  line "the Rocq work left out); `files`: the files that have the construct;";
  line "`dirs`: the directories that have it; then one place.";
  line "`census.tsv` beside this file has the counts directory by directory.";
  line "The files that the build makes (the parser that menhir and ocamllex";
  line "write; the copies of files of `external/js_of_ocaml` under `to_jsir/`)";
  line "are counted in `census.tsv` only, under directories marked";
  line "`(generated)`; they are in no table here.";
  line "";
  List.iter
    (fun g ->
      line ("## " ^ g);
      line "";
      line "| construct | simplify | others | files | dirs | a place |";
      line "|---|---:|---:|---:|---:|---|";
      List.iter
        (fun n ->
          let s = total g n (fun d -> d = "simplify") in
          let o =
            total g n (fun d ->
                d <> "simplify" && not (Filename.check_suffix d "(generated)"))
          in
          let files =
            match Hashtbl.find_opt in_files (g, n) with
            | Some r -> SS.cardinal !r
            | None -> 0
          in
          let where =
            match Hashtbl.find_opt places (g, n) with
            | Some r -> (
              match List.rev !r with
              | p :: _ ->
                if starts_with ~prefix p
                then
                  String.sub p (String.length prefix)
                    (String.length p - String.length prefix)
                else p
              | [] -> "")
            | None -> ""
          in
          line
            (Printf.sprintf "| %s | %d | %d | %d | %d | %s |" n s o files
               (dirs_of g n) where))
        (names g);
      line "")
    groups;
  write (Filename.concat out "CENSUS.md") [Buffer.contents b];
  let counted =
    List.length
      (List.filter
         (fun r ->
           match String.split_on_char '\t' r with
           | [_; _; _; s] -> starts_with ~prefix:"counted" s
           | _ -> false)
         !files_rows)
  in
  Printf.printf "%d typed trees found, %d counted\n" (List.length cmts) counted
