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

(* It takes from tools/declgen, among them: the bookkeeping of the names that an
   include brings, after uses.ml. *)

(* From a typed tree to the tree of donor.ml. This is the only file of the tool
   that names the types of the compiler's library, and it reads the typed tree
   that the OCaml of the machine writes when it compiles the first stage of the
   build (the one that tools/declgen reads). A name is resolved as the generator
   of decl/ resolves it (tools/declgen/common.ml, which is compiled into the
   tool). This file follows no file of the compiler. *)

open Typedtree
open Donor

let loc (l : Location.t) : loc =
  { line = l.loc_start.pos_lnum;
    last_line = l.loc_end.pos_lnum;
    start_char = l.loc_start.pos_cnum;
    end_char = l.loc_end.pos_cnum;
    ghost = l.loc_ghost
  }

let label (l : Asttypes.arg_label) : label =
  match l with
  | Nolabel -> Nolabel
  | Labelled s -> Labelled s
  | Optional s -> Optional s

let env_of = Common.env_of

(* ---- names --------------------------------------------------------- *)

let rec in_file_modules (p : Path.t) =
  match p with
  | Pident id -> [Ident.unique_name id]
  | Pdot (p, s) -> in_file_modules p @ [s]
  | Papply _ -> ["(the application of a functor)"]
  | Pextra_ty (p, _) -> in_file_modules p

(* The modules that the file makes at its top with an [include] of a module of
   another unit ([module List = struct include List .. end]): the module, the
   module that it includes, and the names that its own items define. A name of
   such a module that its own items do not define is the included module's. *)
let including : (Ident.t * (string list * string list)) list ref = ref []

let of_comps (p : Path.t) : resolved =
  match p with
  | Pident id when Ident.is_predef id -> Predef (Ident.name id)
  | Pdot (Pident id, s)
    when match List.find_opt (fun (i, _) -> Ident.same i id) !including with
         | Some (_, (_, own)) -> not (List.mem s own)
         | None -> false ->
    let _, (comps, _) = List.find (fun (i, _) -> Ident.same i id) !including in
    Global (comps @ [s])
  | _ -> (
    match Common.comps_of_path p with
    | Some comps -> Global comps
    | None -> (
      match p with
      | Pident id -> Local (Ident.name id, Ident.unique_name id)
      | Pdot (m, s) -> In_file (in_file_modules m, s)
      | Pextra_ty (p, _) -> In_file (in_file_modules p, "(an inline record)")
      | Papply _ -> In_file ([], "(the application of a functor)")))

(* A value, a type, a constructor's type: the module before it is brought to the
   name that the sources give it. *)
let resolve env (p : Path.t) : resolved = of_comps (Common.source_path env p)

let resolve_module env (p : Path.t) : resolved =
  of_comps (Common.source_module env p)

let name env (lid : Longident.t) (p : Path.t) : name =
  { written = (try Longident.flatten lid with _ -> []);
    resolved = resolve env p
  }

(* ---- types --------------------------------------------------------- *)

let expand env (t : Types.type_expr) = try Ctype.expand_head env t with _ -> t

let rec arrows env (t : Types.type_expr) =
  match Types.get_desc (expand env t) with
  | Tarrow (_, _, r, _) -> 1 + arrows env r
  | Tpoly (t, _) -> arrows env t
  | _ -> 0

(* A type with every abbreviation expanded. *)
let rec canonical env depth (t : Types.type_expr) : shape =
  if depth > 40
  then Shape ("(a type that is too deep)", [])
  else
    let c = canonical env (depth + 1) in
    match Types.get_desc (expand env t) with
    | Tvar _ | Tunivar _ -> Any
    | Tarrow (l, a, b, _) ->
      let label =
        match l with
        | Nolabel -> ""
        | Labelled s -> s ^ ":"
        | Optional s -> "?" ^ s ^ ":"
      in
      Shape (label ^ "->", [c a; c b])
    | Ttuple l ->
      Shape
        ( String.concat "*"
            (List.map
               (fun (label, _) -> match label with Some s -> s | None -> "")
               l),
          List.map (fun (_, t) -> c t) l )
    | Tconstr (p, args, _) -> Shape (Path.name p, List.map c args)
    | Tpoly (t, _) -> c t
    | Tvariant _ -> Shape ("(a polymorphic variant)", [])
    | Tobject _ | Tfield _ | Tnil | Tpackage _ | Tlink _ | Tsubst _ ->
      Shape ("(another type)", [])

let rec parameter_arrows env (t : Types.type_expr) =
  match Types.get_desc (expand env t) with
  | Tarrow (_, a, r, _) -> arrows env a :: parameter_arrows env r
  | Tpoly (t, _) -> parameter_arrows env t
  | _ -> []

let first_argument_is_int env (t : Types.type_expr) =
  match Types.get_desc (expand env t) with
  | Tarrow (_, a, _, _) -> (
    match Types.get_desc (expand env a) with
    | Tconstr (p, [], _) -> Path.same p Predef.path_int
    | _ -> false)
  | _ -> false

let rec ty env depth (t : Types.type_expr) : ty =
  if depth > 100
  then Tother "a type that is too deep"
  else
    let ty = ty env (depth + 1) in
    match Types.get_desc t with
    | Tvar name | Tunivar name -> Tvar (Types.get_id t, name)
    | Tarrow (l, a, b, _) -> Tarrow (label l, ty a, ty b)
    | Ttuple l -> Ttuple (List.map (fun (l, t) -> l, ty t) l)
    | Tconstr (p, args, _) ->
      let n = { written = []; resolved = resolve env p } in
      if arrows env t > 0
      then Tabbreviation_of_function (n, List.map ty args, ty (expand env t))
      else Tconstr (n, List.map ty args)
    | Tpoly (t, []) -> ty t
    | Tpoly _ -> Tother "a polymorphic type ('a. t)"
    | Tvariant row ->
      let fields = Types.row_fields row in
      let constant =
        List.for_all
          (fun (_, f) ->
            match Types.row_field_repr f with
            | Rpresent None -> true
            | _ -> false)
          fields
      in
      if constant && Types.row_closed row
      then Tvariant (List.map fst fields)
      else
        Tother
          ("a polymorphic variant with the tags "
          ^ String.concat ", " (List.sort compare (List.map fst fields)))
    | Tobject _ | Tfield _ | Tnil -> Tother "an object type"
    | Tpackage _ -> Tother "a first-class module"
    | Tlink _ | Tsubst _ -> Tother "an inner node of a type"

let ty env t = ty env 0 t

(* A type that the source writes: the names as written. *)
let rec core (c : core_type) : ty =
  let env = env_of c.ctyp_env in
  match c.ctyp_desc with
  | Ttyp_arrow (Optional l, a, b) ->
    Tarrow
      ( Optional l,
        Tconstr ({ written = []; resolved = Predef "option" }, [core a]),
        core b )
  | Ttyp_arrow (l, a, b) -> Tarrow (label l, core a, core b)
  | Ttyp_tuple l -> Ttuple (List.map (fun (l, c) -> l, core c) l)
  | Ttyp_constr (p, lid, args) ->
    if arrows env c.ctyp_type > 0
    then
      Tabbreviation_of_function
        (name env lid.txt p, List.map core args, ty env (expand env c.ctyp_type))
    else Tconstr (name env lid.txt p, List.map core args)
  | Ttyp_alias (c, _) | Ttyp_poly ([], c) -> core c
  | Ttyp_any | Ttyp_var _ | Ttyp_object _ | Ttyp_class _ | Ttyp_variant _
  | Ttyp_poly _ | Ttyp_package _ | Ttyp_open _ ->
    ty env c.ctyp_type

(* ---- constructors and fields --------------------------------------- *)

let place_of (l : Location.t) =
  Printf.sprintf "%s:%d"
    (Filename.basename l.loc_start.pos_fname)
    l.loc_start.pos_lnum

let constant (c : Asttypes.constant) : constant =
  match c with
  | Const_int n -> Int n
  | Const_char c -> Char c
  | Const_string (s, _, _) -> String s
  | Const_float s -> Float s
  | Const_int32 _ -> Other_number "int32"
  | Const_int64 _ -> Other_number "int64"
  | Const_nativeint _ -> Other_number "nativeint"

(* A type of the file that is defined again, equal to another type ([type t =
   decisions = { .. }]): the type that it is equal to. The constructors and the
   fields of such a type are those of the other. *)
let rec original env (p : Path.t) : Path.t =
  match resolve env p with
  | Local _ | In_file _ -> (
    match Env.find_type p env with
    | { type_kind = Type_record _ | Type_variant _; type_manifest = Some t; _ }
      -> (
      match Types.get_desc t with
      | Tconstr (p', _, _) when not (Path.same p p') -> original env p'
      | _ -> p)
    | _ -> p
    | exception _ -> p)
  | _ -> p

let constructor env (lid : Longident.t)
    (cd : Data_types.constructor_description) : constructor =
  let type_path = original env (Data_types.cstr_res_type_path cd) in
  let decl = try Some (Env.find_type type_path env) with _ -> None in
  { c_name = cd.cstr_name;
    c_written = (try Longident.flatten lid with _ -> []);
    c_type = { written = []; resolved = resolve env type_path };
    c_type_place =
      (match decl with Some d -> place_of d.type_loc | None -> "?");
    c_type_origin =
      (match decl with
      | Some { type_kind = Type_variant _; type_manifest = Some t; _ } -> (
        match Types.get_desc t with
        | Tconstr (p, _, _) -> (
          match Env.find_type p env with
          | d -> place_of d.type_loc
          | exception _ -> "")
        | _ -> "")
      | _ -> "");
    c_arity = cd.cstr_arity;
    c_inline =
      (match cd.cstr_inlined with
      | Some { type_kind = Type_record (lds, _); _ } ->
        Some
          (List.map
             (fun (ld : Types.label_declaration) -> Ident.name ld.ld_id)
             lds)
      | _ -> None);
    c_inline_mutable =
      (match cd.cstr_inlined with
      | Some { type_kind = Type_record (lds, _); _ } ->
        List.exists
          (fun (ld : Types.label_declaration) -> ld.ld_mutable = Mutable)
          lds
      | _ -> false);
    c_gadt = cd.cstr_generalized;
    c_exception =
      (match cd.cstr_tag with
      | Cstr_extension (p, _) ->
        Some
          { written = (try Longident.flatten lid with _ -> []);
            resolved = resolve env p
          }
      | _ -> None);
    c_all =
      (match decl with
      | Some { type_kind = Type_variant (cds, _); _ } ->
        List.map
          (fun (cd : Types.constructor_declaration) -> Ident.name cd.cd_id)
          cds
      | _ -> [])
  }

let field env (written : string list) (ld : Data_types.label_description) :
    field =
  let type_path = original env (Data_types.lbl_res_type_path ld) in
  { f_name = ld.lbl_name;
    f_written = written;
    f_type = { written = []; resolved = resolve env type_path };
    f_type_place = place_of ld.lbl_loc;
    f_pos = ld.lbl_pos;
    f_all =
      Array.to_list
        (Array.map
           (fun (l : Data_types.label_description) -> l.lbl_name)
           ld.lbl_all);
    f_mutable = ld.lbl_mut = Mutable
  }

let flatten (lid : Longident.t) = try Longident.flatten lid with _ -> []

(* ---- patterns ------------------------------------------------------ *)

let attribute_names (l : attributes) =
  List.map (fun (a : attribute) -> a.attr_name.txt) l

let rec pattern : type k. k general_pattern -> pattern =
 fun p ->
  let env = env_of p.pat_env in
  let constraint_of extra =
    List.find_map
      (fun (x, _, _) ->
        match x with Tpat_constraint c -> Some (core c) | _ -> None)
      extra
  in
  let constraint_ =
    match constraint_of p.pat_extra, p.pat_desc with
    | Some c, _ -> Some c
    | None, Tpat_alias ({ pat_desc = Tpat_any; pat_extra; _ }, _, _, _, _) ->
      constraint_of pat_extra
    | None, _ -> None
  in
  let other_extra =
    List.find_map
      (fun (x, _, _) ->
        match x with
        | Tpat_unpack -> Some "a first-class module ((module M))"
        | Tpat_type _ -> Some "a pattern #t"
        | Tpat_constraint _ | Tpat_open _ -> None)
      p.pat_extra
  in
  let make desc =
    { p_desc = desc;
      p_loc = loc p.pat_loc;
      p_type = ty env p.pat_type;
      p_constraint = constraint_;
      p_attributes = attribute_names p.pat_attributes
    }
  in
  match other_extra with
  | Some what -> make (Pother what)
  | None -> (
    match p.pat_desc with
    | Tpat_value v -> pattern (v :> value general_pattern)
    | Tpat_any -> make Pany
    | Tpat_var (id, _, _) -> make (Pvar (Ident.name id, Ident.unique_name id))
    | Tpat_alias ({ pat_desc = Tpat_any; _ }, id, _, _, _) ->
      (* [(x : t)] is [(_ : t) as x] in the typed tree *)
      make (Pvar (Ident.name id, Ident.unique_name id))
    | Tpat_alias (q, id, _, _, _) ->
      make (Palias (pattern q, Ident.name id, Ident.unique_name id))
    | Tpat_constant c -> make (Pconstant (constant c))
    | Tpat_tuple l -> make (Ptuple (List.map (fun (l, q) -> l, pattern q) l))
    | Tpat_construct (_, _, _, Some (_ :: _, _)) ->
      make (Pother "a constructor with (type a)")
    | Tpat_construct (lid, cd, args, _) ->
      make (Pconstruct (constructor env lid.txt cd, List.map pattern args))
    | Tpat_variant _ -> make (Pother "a polymorphic variant")
    | Tpat_record (fields, closed) ->
      make
        (Precord
           ( List.map
               (fun ((lid : Longident.t Location.loc), ld, q) ->
                 field env (flatten lid.txt) ld, pattern q)
               fields,
             closed = Closed ))
    | Tpat_array _ -> make (Pother "an array pattern")
    | Tpat_lazy _ -> make (Pother "a lazy pattern")
    | Tpat_exception q -> make (Pexception (pattern q))
    | Tpat_or (a, b, _) -> make (Por (pattern a, pattern b)))

(* ---- expressions --------------------------------------------------- *)

let is_format env (t : Types.type_expr) =
  match Types.get_desc (expand env t) with
  | Tconstr (p, _, _) -> Path.name p = "CamlinternalFormatBasics.format6"
  | _ -> false

let rec expression (e : Typedtree.expression) : expression =
  let env = env_of e.exp_env in
  let constraint_ =
    List.find_map
      (fun (x, _, _) ->
        match x with Texp_constraint c -> Some (core c) | _ -> None)
      e.exp_extra
  in
  let coercion =
    List.find_map
      (fun (x, _, _) ->
        match x with Texp_coerce (_, c) -> Some (core c) | _ -> None)
      e.exp_extra
  in
  let attributes =
    attribute_names e.exp_attributes
    @ List.concat_map (fun (_, _, a) -> attribute_names a) e.exp_extra
  in
  let make ?(constraint_ = constraint_) ?(t = ty env e.exp_type) desc =
    { e_desc = desc;
      e_loc = loc e.exp_loc;
      e_type = t;
      e_constraint = constraint_;
      e_attributes = attributes;
      e_arrows = arrows env e.exp_type
    }
  in
  let desc : expression_desc =
    match e.exp_desc with
    | Texp_ident (p, lid, vd) ->
      Ident
        ( name env lid.txt p,
          { primitive =
              (match vd.val_kind with
              | Val_prim d -> Some d.prim_name
              | _ -> None);
            arrows = arrows env vd.val_type;
            first_argument_is_int = first_argument_is_int env e.exp_type;
            instance = canonical env 0 e.exp_type;
            parameter_arrows = parameter_arrows env vd.val_type
          } )
    | Texp_constant c -> Constant (constant c)
    | Texp_let (rf, vbs, body) ->
      Let (rf = Recursive, List.map binding vbs, expression body)
    | Texp_function (params, body) ->
      Function
        ( List.map parameter params,
          match body with
          | Tfunction_body b -> Body (expression b)
          | Tfunction_cases { cases; partial; loc = l; _ } ->
            Cases (List.map case cases, partial = Total, loc l) )
    | Texp_apply (f, args) ->
      Apply
        ( expression f,
          List.map
            (fun (l, (a : apply_arg)) ->
              ( label l,
                match a with Arg a -> Some (expression a) | Omitted () -> None ))
            args )
    | Texp_match (s, cases, [], partial) ->
      Match (expression s, List.map case cases, partial = Total)
    | Texp_match (_, _, _ :: _, _) -> Other "a match with an effect case"
    | Texp_try (b, cases, []) -> Try (expression b, List.map case cases)
    | Texp_try (_, _, _ :: _) -> Other "a try with an effect case"
    | Texp_tuple l -> Tuple (List.map (fun (l, e) -> l, expression e) l)
    | Texp_construct
        ( _,
          { cstr_name = "Format"; _ },
          [_; { exp_desc = Texp_constant (Const_string (s, _, _)); _ }] )
      when is_format env e.exp_type ->
      Format_string s
    | Texp_construct (lid, cd, args) ->
      Construct (constructor env lid.txt cd, List.map expression args)
    | Texp_variant _ -> Other "a polymorphic variant"
    | Texp_record { fields; extended_expression; _ } ->
      Record
        ( Array.to_list
            (Array.map
               (fun (ld, (d : record_label_definition)) ->
                 match d with
                 | Kept _ -> field env [] ld, None
                 | Overridden (lid, e) ->
                   field env (flatten lid.txt) ld, Some (expression e))
               fields),
          Option.map expression extended_expression )
    | Texp_field (r, lid, ld) ->
      Field (expression r, field env (flatten lid.txt) ld)
    | Texp_setfield (r, lid, ld, v) ->
      Setfield (expression r, field env (flatten lid.txt) ld, expression v)
    | Texp_array (_, l) -> Array (List.map expression l)
    | Texp_ifthenelse (c, a, b) ->
      Ifthenelse (expression c, expression a, Option.map expression b)
    | Texp_sequence (a, b) -> Sequence (expression a, expression b)
    | Texp_while (c, b) -> While (expression c, expression b)
    | Texp_assert (c, _) -> Assert (expression c)
    | Texp_lazy b -> Lazy (expression b)
    | Texp_open (_, b) -> Open (expression b)
    | Texp_for _ -> Other "a for loop"
    | Texp_letmodule (_, name, _, { mod_desc = Tmod_ident _; _ }, body) ->
      Let_module (Option.value ~default:"_" name.txt, expression body)
    | Texp_letmodule _ -> Other "a local module that is no abbreviation"
    | Texp_letexception _ -> Other "a local exception (let exception)"
    | Texp_pack _ -> Other "a first-class module ((module M))"
    | Texp_letop { let_; ands = []; body; _ } ->
      (* [let* p = e in k] is the operator applied to [e] and to [fun p -> k] *)
      let op_type = let_.bop_op_val.val_type in
      let operator : Donor.expression =
        { e_desc =
            Ident
              ( { written = []; resolved = resolve env let_.bop_op_path },
                { primitive = None;
                  arrows = arrows env op_type;
                  first_argument_is_int = false;
                  instance = Any;
                  parameter_arrows = parameter_arrows env op_type
                } );
          e_loc = loc let_.bop_loc;
          e_type = ty env let_.bop_op_type;
          e_constraint = None;
          e_attributes = [];
          e_arrows = arrows env let_.bop_op_type
        }
      in
      let continuation : Donor.expression =
        { e_desc =
            Function
              ( [ { a_label = Nolabel;
                    a_pattern = pattern body.c_lhs;
                    a_default = None;
                    a_loc = loc body.c_lhs.pat_loc
                  } ],
                Body (expression body.c_rhs) );
          e_loc = loc body.c_rhs.exp_loc;
          e_type = Tother "the function of a binding operator";
          e_constraint = None;
          e_attributes = [];
          e_arrows = 1
        }
      in
      Apply
        ( operator,
          [Nolabel, Some (expression let_.bop_exp); Nolabel, Some continuation]
        )
    | Texp_letop _ -> Other "a binding operator with and (let* .. and* ..)"
    | Texp_unreachable -> Other "an unreachable case"
    | Texp_extension_constructor _ -> Other "[%extension_constructor]"
    | Texp_atomic_loc _ -> Other "an atomic location"
    | Texp_send _ | Texp_new _ | Texp_instvar _ | Texp_setinstvar _
    | Texp_override _ | Texp_object _ ->
      Other "an object"
  in
  match coercion with
  | None -> make desc
  | Some target ->
    (* the typed tree keeps the type that the coercion gives; of what is coerced
       it keeps the type only when that is a name *)
    let inner_type =
      match e.exp_desc with
      | Texp_ident (_, _, vd) -> ty env vd.val_type
      | _ ->
        Tother "the type of what is coerced (the typed tree has not got it)"
    in
    make (Coerce (make ~constraint_:None ~t:inner_type desc, target))

and binding (vb : value_binding) : binding =
  { b_pattern = pattern vb.vb_pat;
    b_expression = expression vb.vb_expr;
    b_loc = loc vb.vb_loc;
    b_attributes = attribute_names vb.vb_attributes
  }

and parameter (p : function_param) : parameter =
  let a_pattern, a_default =
    match p.fp_kind with
    | Tparam_pat q -> pattern q, None
    | Tparam_optional_default (q, d) -> pattern q, Some (expression d)
  in
  { a_label = label p.fp_arg_label; a_pattern; a_default; a_loc = loc p.fp_loc }

and case : type k. k Typedtree.case -> Donor.case =
 fun c ->
  { c_pattern = pattern c.c_lhs;
    c_guard = Option.map expression c.c_guard;
    c_body = expression c.c_rhs
  }

(* ---- the attributes of the file ------------------------------------ *)

(* Every attribute of a structure that is no documentation comment, with the
   place of what has it. The port has a rule for the attributes of the forms
   that it knows; this list is what it holds its marks against, so that an
   attribute at a place that no rule looks at is not dropped in silence. *)
let attributes_of (str : structure) : (string * Donor.loc) list =
  let found = ref [] in
  (* the typed tree has the attributes of a pattern with a type written for it
     twice (on the pattern and on what it keeps of the type): one attribute of
     the source is counted once, by its own place *)
  let seen = Hashtbl.create 16 in
  let add (place : Location.t) (l : attributes) =
    List.iter
      (fun (a : attribute) ->
        let n = a.attr_name.txt in
        if
          n <> "ocaml.doc" && n <> "ocaml.text"
          && not (Hashtbl.mem seen (n, a.attr_loc))
        then (
          Hashtbl.add seen (n, a.attr_loc) ();
          found := (n, loc place) :: !found))
      l
  in
  let d = Tast_iterator.default_iterator in
  let fields =
    List.iter (fun (ld : label_declaration) -> add ld.ld_loc ld.ld_attributes)
  in
  let iterator =
    { d with
      expr =
        (fun sub e ->
          add e.exp_loc e.exp_attributes;
          List.iter (fun (_, _, a) -> add e.exp_loc a) e.exp_extra;
          d.expr sub e);
      pat =
        (fun sub p ->
          add p.pat_loc p.pat_attributes;
          List.iter (fun (_, _, a) -> add p.pat_loc a) p.pat_extra;
          d.pat sub p);
      value_binding =
        (fun sub vb ->
          add vb.vb_loc vb.vb_attributes;
          d.value_binding sub vb);
      typ =
        (fun sub t ->
          add t.ctyp_loc t.ctyp_attributes;
          d.typ sub t);
      type_declaration =
        (fun sub td ->
          add td.typ_loc td.typ_attributes;
          (match td.typ_kind with
          | Ttype_record lds -> fields lds
          | Ttype_variant cds ->
            List.iter
              (fun (cd : Typedtree.constructor_declaration) ->
                add cd.cd_loc cd.cd_attributes;
                match cd.cd_args with
                | Cstr_record lds -> fields lds
                | Cstr_tuple _ -> ())
              cds
          | Ttype_abstract | Ttype_open -> ());
          d.type_declaration sub td);
      module_binding =
        (fun sub mb ->
          add mb.mb_loc mb.mb_attributes;
          d.module_binding sub mb);
      module_expr =
        (fun sub me ->
          add me.mod_loc me.mod_attributes;
          d.module_expr sub me);
      module_type =
        (fun sub mt ->
          add mt.mty_loc mt.mty_attributes;
          d.module_type sub mt);
      module_type_declaration =
        (fun sub mtd ->
          add mtd.mtd_loc mtd.mtd_attributes;
          d.module_type_declaration sub mtd);
      module_declaration =
        (fun sub md ->
          add md.md_loc md.md_attributes;
          d.module_declaration sub md);
      value_description =
        (fun sub vd ->
          add vd.val_loc vd.val_attributes;
          d.value_description sub vd);
      extension_constructor =
        (fun sub ec ->
          add ec.ext_loc ec.ext_attributes;
          d.extension_constructor sub ec);
      signature_item =
        (fun sub si ->
          (match si.sig_desc with
          | Tsig_attribute a -> add si.sig_loc [a]
          | Tsig_open o -> add si.sig_loc o.open_attributes
          | Tsig_include i -> add si.sig_loc i.incl_attributes
          | Tsig_exception e -> add si.sig_loc e.tyexn_attributes
          | _ -> ());
          d.signature_item sub si);
      structure_item =
        (fun sub si ->
          (match si.str_desc with
          | Tstr_attribute a -> add si.str_loc [a]
          | Tstr_eval (_, a) -> add si.str_loc a
          | Tstr_open o -> add si.str_loc o.open_attributes
          | Tstr_include i -> add si.str_loc i.incl_attributes
          | Tstr_exception e -> add si.str_loc e.tyexn_attributes
          | Tstr_primitive v -> add si.str_loc v.val_attributes
          | Tstr_typext t -> add si.str_loc t.tyext_attributes
          | _ -> ());
          d.structure_item sub si)
    }
  in
  iterator.structure iterator str;
  List.rev !found

(* ---- items --------------------------------------------------------- *)

let field_declaration (ld : label_declaration) : field_declaration =
  { fd_name = ld.ld_name.txt;
    fd_mutable = ld.ld_mutable = Mutable;
    fd_type = core ld.ld_type;
    fd_loc = loc ld.ld_loc
  }

let constructor_declaration (cd : Typedtree.constructor_declaration) :
    Donor.constructor_declaration =
  let cd_arguments, cd_inline =
    match cd.cd_args with
    | Cstr_tuple l -> List.map core l, None
    | Cstr_record lds -> [], Some (List.map field_declaration lds)
  in
  { cd_name = cd.cd_name.txt;
    cd_arguments;
    cd_inline;
    cd_result = Option.map core cd.cd_res;
    cd_loc = loc cd.cd_loc
  }

let type_declaration (d : Typedtree.type_declaration) : Donor.type_declaration =
  { td_name = d.typ_name.txt;
    td_key = Ident.unique_name d.typ_id;
    td_parameters = List.map (fun (c, _) -> core c) d.typ_params;
    td_kind =
      (match d.typ_kind with
      | Ttype_abstract -> Abstract
      | Ttype_variant cds -> Variant (List.map constructor_declaration cds)
      | Ttype_record lds -> Record (List.map field_declaration lds)
      | Ttype_open -> Open_type);
    td_manifest = Option.map core d.typ_manifest;
    td_private = d.typ_private = Private;
    td_loc = loc d.typ_loc;
    td_attributes = attribute_names d.typ_attributes;
    td_inner_attributes =
      (let found = ref [] in
       let add l = found := !found @ attribute_names l in
       let fields =
         List.iter (fun (ld : label_declaration) -> add ld.ld_attributes)
       in
       (match d.typ_kind with
       | Ttype_record lds -> fields lds
       | Ttype_variant cds ->
         List.iter
           (fun (cd : Typedtree.constructor_declaration) ->
             add cd.cd_attributes;
             match cd.cd_args with
             | Cstr_record lds -> fields lds
             | Cstr_tuple _ -> ())
           cds
       | Ttype_abstract | Ttype_open -> ());
       let iterator =
         { Tast_iterator.default_iterator with
           typ =
             (fun sub (t : core_type) ->
               add t.ctyp_attributes;
               Tast_iterator.default_iterator.typ sub t)
         }
       in
       iterator.type_declaration iterator d;
       !found)
  }

(* The module that an [include] names, if it names one. *)
let rec included (m : module_expr) : (Path.t * Longident.t Location.loc) option
    =
  match m.mod_desc with
  | Tmod_ident (p, lid) -> Some (p, lid)
  | Tmod_constraint (m, _, Tmodtype_implicit, _) -> included m
  | _ -> None

(* Does a structure include the result of a functor? Such a module is not
   translated: its text is the compiler's, and decl/ declares what the file uses
   of it under FILE__local (the hand port's form,
   Common_subexpression_elimination.v, the module [Rhs_kind]). *)
let includes_application (s : structure) : bool =
  let rec applied (m : module_expr) =
    match m.mod_desc with
    | Tmod_apply _ | Tmod_apply_unit _ -> true
    | Tmod_constraint (m, _, _, _) -> applied m
    | _ -> false
  in
  List.exists
    (fun (si : structure_item) ->
      match si.str_desc with
      | Tstr_include { incl_mod; _ } -> applied incl_mod
      | _ -> false)
    s.str_items

let rec module_expression (m : module_expr) : module_expression =
  match m.mod_desc with
  | Tmod_ident (p, lid) ->
    Alias
      { written = flatten lid.txt;
        resolved = resolve_module (env_of m.mod_env) p
      }
  | Tmod_structure s when includes_application s -> Functor_application
  | Tmod_structure s -> Structure (List.map item s.str_items, false)
  | Tmod_constraint (m, _, Tmodtype_implicit, _) -> module_expression m
  | Tmod_constraint
      ({ mod_desc = Tmod_structure s; _ }, _, Tmodtype_explicit _, _)
    when includes_application s ->
    Functor_application
  | Tmod_constraint
      ({ mod_desc = Tmod_structure s; _ }, _, Tmodtype_explicit _, _) ->
    Structure (List.map item s.str_items, true)
  | Tmod_constraint (_, _, Tmodtype_explicit _, _) ->
    Other_module "a module with a signature (M : S) that is no structure"
  | Tmod_functor _ -> Other_module "a functor"
  | Tmod_apply _ | Tmod_apply_unit _ -> Functor_application
  | Tmod_unpack _ -> Other_module "a first-class module unpacked"

and item (si : structure_item) : item =
  let env = env_of si.str_env in
  (* what an include brings: the kind, the name and the key of each thing *)
  let brought (sg : Types.signature) =
    List.filter_map
      (fun (i : Types.signature_item) ->
        match i with
        | Sig_value (id, _, _) ->
          Some ("value", Ident.name id, Ident.unique_name id)
        | Sig_type (id, _, _, _) ->
          Some ("type", Ident.name id, Ident.unique_name id)
        | Sig_module (id, _, _, _, _) ->
          Some ("module", Ident.name id, Ident.unique_name id)
        | Sig_typext (id, _, _, _) ->
          Some ("exception", Ident.name id, Ident.unique_name id)
        | _ -> None)
      sg
  in
  let desc =
    match si.str_desc with
    | Tstr_value (rf, vbs) -> Value (rf = Recursive, List.map binding vbs)
    | Tstr_type (_, ds) -> Type (List.map type_declaration ds)
    | Tstr_exception
        { tyexn_constructor =
            { ext_id;
              ext_name;
              ext_kind = Text_decl (_, Cstr_tuple args, None);
              _
            };
          _
        } ->
      Exception (ext_name.txt, Ident.unique_name ext_id, List.map core args)
    | Tstr_exception _ -> Other_item "an exception that is not a plain one"
    | Tstr_module { mb_id = Some id; mb_expr; _ } ->
      Module (Ident.name id, Ident.unique_name id, module_expression mb_expr)
    | Tstr_module { mb_id = None; _ } -> Other_item "a module without a name"
    | Tstr_open
        { open_expr = { mod_desc = Tmod_ident (p, lid); _ }; open_override; _ }
      ->
      Open_module
        ( { written = flatten lid.txt; resolved = resolve_module env p },
          open_override = Override )
    | Tstr_open _ -> Other_item "the open of a module expression"
    | Tstr_eval _ -> Other_item "an expression alone"
    | Tstr_primitive _ -> Other_item "an external"
    | Tstr_typext _ -> Other_item "a type extension"
    | Tstr_recmodule _ -> Other_item "recursive modules"
    | Tstr_modtype
        { mtd_id; mtd_type = Some { mty_desc = Tmty_signature sg; _ }; _ } ->
      Module_type
        ( Ident.name mtd_id,
          Ident.unique_name mtd_id,
          List.map
            (fun (si : Typedtree.signature_item) : Donor.signature_item ->
              let env = env_of si.sig_env in
              match si.sig_desc with
              | Tsig_value vd ->
                Sig_value
                  (vd.val_name.txt, ty env vd.val_val.val_type, loc si.sig_loc)
              | Tsig_type
                  ( _,
                    [ { typ_id;
                        typ_manifest = None;
                        typ_kind = Ttype_abstract;
                        typ_params = [];
                        _
                      } ] ) ->
                Sig_abstract_type
                  (Ident.name typ_id, Ident.unique_name typ_id, loc si.sig_loc)
              | _ ->
                Sig_other
                  ( "an item of a module type that is no value and no abstract \
                     type",
                    loc si.sig_loc ))
            sg.sig_items )
    | Tstr_modtype _ -> Other_item "a module type that is no signature"
    | Tstr_class _ | Tstr_class_type _ -> Other_item "a class"
    | Tstr_include { incl_mod; incl_type; _ } -> (
      match included incl_mod with
      | Some (p, lid) -> (
        match resolve_module env p with
        | Global _ as resolved ->
          Include ({ written = flatten lid.txt; resolved }, [])
        | Local _ as resolved ->
          Include ({ written = flatten lid.txt; resolved }, brought incl_type)
        | _ -> Other_item "an include of a module of a module of the file")
      | None -> (
        (* the result of a functor of another unit, given modules by their
           names: the keys of those that are modules of the file *)
        let rec argument (m : module_expr) : string list option =
          match m.mod_desc with
          | Tmod_ident (Pident id, _) ->
            if Ident.global id then Some [] else Some [Ident.unique_name id]
          | Tmod_ident (_, _) -> Some []
          | Tmod_constraint (m, _, _, _) -> argument m
          | _ -> None
        in
        let rec application (m : module_expr) : string list option =
          match m.mod_desc with
          | Tmod_constraint (m, _, _, _) -> application m
          | Tmod_apply (f, a, _) -> (
            match functor_ f, argument a with
            | Some l, Some l' -> Some (l @ l')
            | _ -> None)
          | _ -> None
        and functor_ (m : module_expr) : string list option =
          match m.mod_desc with
          | Tmod_constraint (m, _, _, _) -> functor_ m
          | Tmod_ident (p, _) -> (
            match resolve_module env p with Global _ -> Some [] | _ -> None)
          | _ -> application m
        in
        match application incl_mod with
        | Some keys -> Include_application (keys, brought incl_type)
        | None -> Other_item "an include"))
    | Tstr_attribute a -> Attribute_item a.attr_name.txt
  in
  { i_desc = desc; i_loc = loc si.str_loc }

(* The abbreviations of modules that a module has at its top ([module DA =
   Downwards_acc] in [Simplify_import]): each name, and the module that it
   names, as the sources name it. *)
let abbreviations_of env (p : Path.t) =
  (* the module itself may be reached through an alias (the list of the modules
     of its library) *)
  let rec signature (p : Path.t) depth =
    if depth > 20
    then []
    else
      match (Env.find_module p env).md_type with
      | Mty_alias target -> signature target (depth + 1)
      | mty -> (
        match Mtype.scrape env mty with Mty_signature items -> items | _ -> [])
      | exception _ -> []
  in
  List.filter_map
    (fun (i : Types.signature_item) ->
      match i with
      | Sig_module (id, _, { md_type = Mty_alias target; _ }, _, _) -> (
        match resolve_module env target with
        | Global comps -> Some (Ident.name id, comps)
        | _ -> None)
      | _ -> None)
    (signature p 0)

(* The names of the values that a module has (one that the file opens), those of
   its constructors and exceptions, and those of its modules: nothing where its
   signature cannot be read. *)
let names_of_module env (p : Path.t) :
    (string list * string list * string list) option =
  let rec signature (p : Path.t) depth =
    if depth > 20
    then None
    else
      match (Env.find_module p env).md_type with
      | Mty_alias target -> signature target (depth + 1)
      | mty -> (
        match Mtype.scrape env mty with
        | Mty_signature items -> Some items
        | _ -> None)
      | exception _ -> None
  in
  match signature p 0 with
  | None -> None
  | Some items ->
    Some
      ( List.filter_map
          (fun (i : Types.signature_item) ->
            match i with
            | Sig_value (id, _, _) -> Some (Ident.name id)
            | _ -> None)
          items,
        List.concat_map
          (fun (i : Types.signature_item) ->
            match i with
            | Sig_type
                (_, { type_kind = Type_variant (constructors, _); _ }, _, _) ->
              List.map
                (fun (c : Types.constructor_declaration) -> Ident.name c.cd_id)
                constructors
            | Sig_typext (id, _, _, _) -> [Ident.name id]
            | _ -> [])
          items,
        List.filter_map
          (fun (i : Types.signature_item) ->
            match i with
            | Sig_module (id, _, _, _, _) -> Some (Ident.name id)
            | _ -> None)
          items )

(* The modules that the interface of the file has: those of the compiled
   interface that stands beside the typed tree. *)
let exported_modules cmt_file =
  let cmi = Filename.remove_extension cmt_file ^ ".cmi" in
  match Cmi_format.read_cmi cmi with
  | exception _ -> []
  | infos ->
    List.filter_map
      (fun (i : Types.signature_item) ->
        match i with
        | Sig_module (id, _, _, _, _) -> Some (Ident.name id)
        | _ -> None)
      infos.cmi_sign

(* The values that the interface of the file has, also those of its modules. *)
let exported_values cmt_file =
  let cmi = Filename.remove_extension cmt_file ^ ".cmi" in
  match Cmi_format.read_cmi cmi with
  | exception _ -> [["*"]]
  | infos ->
    let rec values prefix (items : Types.signature) =
      List.concat_map
        (fun (i : Types.signature_item) ->
          match i with
          | Sig_value (id, _, _) -> [prefix @ [Ident.name id]]
          | Sig_typext (id, _, _, _) ->
            (* an exception: its name is no name of a value *)
            [prefix @ [Ident.name id]]
          | Sig_module (id, _, { md_type = Mty_signature items; _ }, _, _) ->
            values (prefix @ [Ident.name id]) items
          | Sig_module (id, _, _, _, _) -> [prefix @ [Ident.name id; "*"]]
          | _ -> [])
        items
    in
    values [] infos.cmi_sign

(* THE NAMES THAT THE TOOL MAKES FOR THE STRINGS OF A TYPE BEGIN WITH [port__]
   ([Port.made_name]). Where a made name is not in scope OCaml must stop, so no
   type that the compilation of the file can see may have a name that begins so:
   OCaml would take it. The types (a class is one) with such a name: those that
   the file declares, ANYWHERE in it (in a signature or a local module too), and
   those that a compiled interface on the load path of the file declares, AT ANY
   DEPTH (in a module type, in the parameter or the result of a functor too).
   That is every interface that an [open], an [include], a functor or the
   command line can bring into scope; the tool does not ask which of them the
   file uses. A directory that the typed tree names from where it stood is
   looked for under the build root that the tool was given and under the
   directory where the compiler ran. A directory that is in neither place, and
   an interface that cannot be read, are in the list too, with words that say
   so. *)
let reserved_types (cmt : Cmt_format.cmt_infos) (str : structure) =
  let found = ref [] in
  let note where name =
    if String.starts_with ~prefix:"port__" name
    then found := (name ^ ", declared in " ^ where) :: !found
  in
  let default = Tast_iterator.default_iterator in
  let class_ next sub (c : _ class_infos) =
    note "the file" c.ci_id_name.txt;
    next sub c
  in
  let it =
    { default with
      type_declaration =
        (fun sub d ->
          note "the file" d.typ_name.txt;
          default.type_declaration sub d);
      class_declaration = class_ default.class_declaration;
      class_description = class_ default.class_description;
      class_type_declaration = class_ default.class_type_declaration
    }
  in
  it.structure it str;
  let rec signature where (s : Types.signature) = List.iter (item where) s
  and item where (i : Types.signature_item) =
    match i with
    | Sig_value _ | Sig_typext _ -> ()
    | Sig_type (id, _, _, _)
    | Sig_class (id, _, _, _)
    | Sig_class_type (id, _, _, _) ->
      note where (Ident.name id)
    | Sig_module (_, _, md, _, _) -> module_type where md.md_type
    | Sig_modtype (_, mtd, _) -> Option.iter (module_type where) mtd.mtd_type
  and module_type where (m : Types.module_type) =
    match m with
    | Mty_ident _ | Mty_alias _ -> ()
    | Mty_signature s -> signature where s
    | Mty_functor (parameter, result) ->
      (match parameter with Unit -> () | Named (_, m) -> module_type where m);
      module_type where result
  in
  let interfaces dir =
    match Sys.readdir dir with
    | exception _ -> false
    | names ->
      Array.sort compare names;
      Array.iter
        (fun name ->
          if Filename.check_suffix name ".cmi"
          then
            let file = Filename.concat dir name in
            match Cmi_format.read_cmi file with
            | exception _ ->
              found
                := ("the interface " ^ file ^ ", which cannot be read")
                   :: !found
            | cmi -> signature file cmi.cmi_sign)
        names;
      true
  in
  List.iter
    (fun dir ->
      let places =
        if Filename.is_relative dir
        then
          List.sort_uniq compare
            [ Filename.concat !Common.build_root dir;
              Filename.concat cmt.cmt_builddir dir ]
        else [dir]
      in
      if not (List.exists Fun.id (List.map interfaces places))
      then
        found
          := ("the directory " ^ dir ^ " of the load path, which cannot be read")
             :: !found)
    (cmt.cmt_loadpath.visible @ cmt.cmt_loadpath.hidden);
  List.rev !found

(* [read BUILD_ROOT SOURCE_ROOT FILE.cmt] *)
let read ~build_root ~source_root cmt_file : (file, string) result =
  Common.build_root := build_root;
  Common.source_root := source_root;
  match Cmt_format.read_cmt cmt_file with
  | exception _ -> Error "the typed tree could not be read by this OCaml"
  | cmt -> (
    match cmt.cmt_annots, cmt.cmt_sourcefile with
    | Implementation str, Some source ->
      let in_tree = Filename.concat source_root source in
      if not (Sys.file_exists in_tree)
      then Error ("the tree has no file " ^ source)
      else if
        match cmt.cmt_source_digest with
        | Some d -> Digest.file in_tree <> d
        | None -> true
      then
        Error
          ("the typed tree was not made from the file of the tree, " ^ source)
      else (
        Common.init_load_path cmt;
        Envaux.reset_cache ();
        (* a module that the file makes at its top with a functor of outside:
           decl/ declares what the file uses of it under the unit FILE__local
           (decl/README.md), and its names are resolved to that unit *)
        (let rec applications (items : structure_item list) =
           List.concat_map
             (fun (si : structure_item) ->
               match si.str_desc with
               | Tstr_module { mb_id = Some id; mb_expr; _ } ->
                 let rec of_module (m : module_expr) =
                   match m.mod_desc with
                   | Tmod_apply _ | Tmod_apply_unit _ ->
                     [ ( id,
                         [ Common.short_unit cmt.cmt_modname ^ "__local";
                           Ident.name id ] ) ]
                   | Tmod_structure inner when includes_application inner ->
                     [ ( id,
                         [ Common.short_unit cmt.cmt_modname ^ "__local";
                           Ident.name id ] ) ]
                   | Tmod_structure inner ->
                     (* a module of the file may make one too: decl/ has it by
                        its own name *)
                     applications inner.str_items
                   | Tmod_constraint (m, _, _, _) -> of_module m
                   | _ -> []
                 in
                 of_module mb_expr
               | _ -> [])
             items
         in
         Common.local_idents := applications str.str_items);
        (* what such an include brings into the module (its values, types and
           modules) is, inside the module, a name of the module that is
           included *)
        List.iter
          (fun (si : structure_item) ->
            match si.str_desc with
            | Tstr_module
                { mb_expr = { mod_desc = Tmod_structure inner; _ }; _ } ->
              List.iter
                (fun (si : structure_item) ->
                  match si.str_desc with
                  | Tstr_include { incl_mod; incl_type; _ } -> (
                    match included incl_mod with
                    | Some (p, _) -> (
                      match
                        Common.comps_of_path
                          (Common.source_module (env_of si.str_env) p)
                      with
                      | Some comps ->
                        List.iter
                          (fun (i : Types.signature_item) ->
                            match i with
                            | Sig_value (id, _, _)
                            | Sig_type (id, _, _, _)
                            | Sig_module (id, _, _, _, _)
                            | Sig_typext (id, _, _, _) ->
                              Common.local_idents
                                := (id, comps @ [Ident.name id])
                                   :: !Common.local_idents
                            | _ -> ())
                          incl_type
                      | None -> ())
                    | None -> ())
                  | _ -> ())
                inner.str_items
            | _ -> ())
          str.str_items;
        including
          := List.filter_map
               (fun (si : structure_item) ->
                 match si.str_desc with
                 | Tstr_module
                     { mb_id = Some id;
                       mb_expr = { mod_desc = Tmod_structure inner; _ };
                       _
                     } -> (
                   let included =
                     List.filter_map
                       (fun (si : structure_item) ->
                         match si.str_desc with
                         | Tstr_include { incl_mod; _ } -> (
                           match included incl_mod with
                           | Some (p, _) ->
                             Common.comps_of_path
                               (Common.source_module (env_of si.str_env) p)
                           | None -> None)
                         | _ -> None)
                       inner.str_items
                   in
                   let own =
                     List.concat_map
                       (fun (si : structure_item) ->
                         match si.str_desc with
                         | Tstr_value (_, vbs) ->
                           List.concat_map
                             (fun (vb : value_binding) ->
                               List.map Ident.name (pat_bound_idents vb.vb_pat))
                             vbs
                         | Tstr_type (_, ds) ->
                           List.map
                             (fun (d : Typedtree.type_declaration) ->
                               Ident.name d.typ_id)
                             ds
                         | Tstr_exception
                             { tyexn_constructor = { ext_id; _ }; _ } ->
                           [Ident.name ext_id]
                         | Tstr_module { mb_id = Some id; _ } -> [Ident.name id]
                         | _ -> [])
                       inner.str_items
                   in
                   match included with
                   | [comps] -> Some (id, (comps, own))
                   | _ -> None)
                 | _ -> None)
               str.str_items;
        let items = List.map item str.str_items in
        let imported =
          List.concat_map
            (fun (si : structure_item) ->
              match si.str_desc with
              | Tstr_open
                  { open_expr = { mod_desc = Tmod_ident (p, lid); _ }; _ } ->
                let env = env_of si.str_env in
                List.map
                  (fun (a, target) -> flatten lid.txt, a, target)
                  (abbreviations_of env p)
              | _ -> [])
            str.str_items
        in
        let opened =
          List.filter_map
            (fun (si : structure_item) ->
              match si.str_desc with
              | Tstr_open { open_expr = { mod_desc = Tmod_ident (p, _); _ }; _ }
                ->
                Some (names_of_module (env_of si.str_env) p)
              | Tstr_open _ -> Some None
              | _ -> None)
            str.str_items
        in
        let opened_unreadable = List.exists Option.is_none opened in
        let opened = List.filter_map Fun.id opened in
        let opened_values = List.concat_map (fun (v, _, _) -> v) opened in
        let opened_constructors = List.concat_map (fun (_, c, _) -> c) opened in
        let opened_modules = List.concat_map (fun (_, _, m) -> m) opened in
        Ok
          { source;
            unit_name = Common.short_unit cmt.cmt_modname;
            items;
            comments = List.map (fun (s, l) -> s, loc l) cmt.cmt_comments;
            attributes = attributes_of str;
            imported_abbreviations = imported;
            opened_values;
            opened_constructors;
            opened_modules;
            opened_unreadable;
            reserved_types = reserved_types cmt str;
            exported_modules = exported_modules cmt_file;
            exported_values = exported_values cmt_file
          })
    | Implementation _, None -> Error "the typed tree names no source"
    | _ -> Error "not the typed tree of an implementation")
