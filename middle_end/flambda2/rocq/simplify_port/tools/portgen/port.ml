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

(* It takes from tools/declgen, among them: reserved and module_rocq word for
   word, is_prefix, and the names of the signs in operator_name, from sigs.ml;
   split_last from print.ml; components, adapted, from walk.ml. *)

(* From the tree of the donor (donor.ml) to the port tree (rocq.ml), by the
   rules of GUIDE.md. A construct that has no rule here raises [Unported] (its
   definition is then left as the guide's marked gap) or [Refused] (the file
   cannot be written: a type or a module of it has no form); nothing is guessed.
   This file follows no file of the compiler. *)

open Donor
module R = Rocq
module SS = Set.Make (String)

exception Unported of string * loc

exception Refused of string

let unported loc what = raise (Unported (what, loc))

(* ---- what is kept of a run ------------------------------------------ *)

(* The kept list: each construct that was marked, left or refused: what it is,
   the line, and the outcome. *)
let kept : (string * int * string) list ref = ref []

let keep what (l : loc) outcome =
  if not (List.mem (what, l.line, outcome) !kept)
  then kept := (what, l.line, outcome) :: !kept

(* ---- the file that is being written --------------------------------- *)

(* A reserved word of Rocq or a name of the kit: a name of the donor that is one
   of them takes [_] (as tools/declgen does). *)
let reserved =
  [ "at";
    "as";
    "by";
    "is";
    "cofix";
    "else";
    "end";
    "exists";
    "exists2";
    "fix";
    "for";
    "forall";
    "fun";
    "if";
    "in";
    "let";
    "match";
    "Prop";
    "return";
    "SProp";
    "then";
    "Type";
    "using";
    "where";
    "with";
    "Set";
    "Variable";
    "Parameter";
    "Definition";
    "Axiom";
    "Theorem";
    "Fixpoint";
    "Eval";
    "IF";
    "mod";
    "Hypothesis";
    "CoFixpoint";
    "lazymatch";
    "multimatch";
    "discriminated";
    "M";
    "int";
    "bool";
    "unit";
    "string";
    "list";
    "option";
    "ref";
    "lazy_t";
    "exn";
    "exception";
    "tuple3";
    "tuple4";
    "tuple5";
    "tuple6";
    "fmt_args";
    "prod";
    "Z";
    "nat";
    "decl" ]

(* Names of the kit that a variable of the donor must not hide where the tool
   writes them. *)
let kit_names =
  [ "ret";
    "fuel";
    "get";
    "set";
    "force";
    "ignore";
    "seq";
    "bind";
    "negb";
    "fst";
    "snd";
    "papp1";
    "papp2";
    "papp3";
    "papp4";
    "mk_ref";
    "lazy_";
    "assert_";
    "assert_false";
    "raise_";
    "raise_exn";
    "try_with";
    "try_with_any";
    "match_exn";
    "while_";
    "or_else";
    "and_then";
    "poly_equal";
    "poly_not_equal";
    "poly_compare";
    "phys_equal";
    "phys_not_equal";
    "int_div";
    "int_mod";
    "fatal_error";
    "exn_make";
    "array_empty";
    "array_singleton";
    "tt";
    "true";
    "false";
    "nil";
    "cons";
    "Some";
    "None";
    "pair";
    "T3";
    "T4";
    "T5";
    "T6" ]
  @ List.init 17 (Printf.sprintf "fatal_errorf%d")

(* More names of the kit that the tool writes bare and that a constructor or an
   exception of the file could have: the monad, and the exceptions of OCaml that
   the kit has. A file with such a constructor or exception is refused. *)
let kit_capitals =
  [ "M";
    "Not_found";
    "Division_by_zero";
    "Fatal_error";
    (* and the words of Rocq that are no names at all *)
    "Type";
    "Prop";
    "SProp";
    "Set";
    "IF" ]

(* The name of an operator that the file defines ([( let$ )]): the letters,
   [_op_] and the names of the signs ([let_op_dollar], the hand port's name in
   Simplify_switch_expr.v). Two operators never get one name: each sign has a
   name of its own. *)
let operator_name s =
  let is_letter c =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_' || c = '\''
  in
  let sign = function
    | '$' -> "dollar"
    | '*' -> "star"
    | '+' -> "plus"
    | '-' -> "minus"
    | '/' -> "slash"
    | '&' -> "amp"
    | '|' -> "bar"
    | '@' -> "at"
    | '^' -> "hat"
    | '>' -> "gt"
    | '<' -> "lt"
    | '=' -> "eq"
    | '%' -> "percent"
    | '!' -> "bang"
    | '?' -> "question"
    | ':' -> "colon"
    | '.' -> "dot"
    | '~' -> "tilde"
    | '#' -> "hash"
    | '[' -> "lbracket"
    | ']' -> "rbracket"
    | '(' -> "lparen"
    | ')' -> "rparen"
    | '{' -> "lbrace"
    | '}' -> "rbrace"
    | ';' -> "semi"
    | ',' -> "comma"
    | c -> Printf.sprintf "sign%d" (Char.code c)
  in
  if String.for_all is_letter s
  then s
  else
    let letters = ref "" in
    let signs = ref [] in
    String.iter
      (fun c ->
        if is_letter c && !signs = []
        then letters := !letters ^ String.make 1 c
        else
          signs := !signs @ [(if is_letter c then String.make 1 c else sign c)])
      s;
    String.concat "_"
      ((if !letters = "" then ["op"] else [!letters; "op"]) @ !signs)

(* [tmp1], [tmp2], ..: the names of the temporaries of [let!] (GUIDE.md). A name
   of the donor that is one of them takes [_]. *)
let is_temporary_name s =
  let n = String.length s in
  n > 3
  && String.sub s 0 3 = "tmp"
  &&
  let rec digits i =
    i = n || (s.[i] >= '0' && s.[i] <= '9' && digits (i + 1))
  in
  digits 3

(* Is the word one of the words of the file's source? (Set below, where the text
   of the file is known.) *)
let is_source_word : (string -> bool) ref = ref (fun _ -> false)

(* The name in Rocq of a name of the donor. One that Rocq or the kit has, or
   that is the name of a temporary, takes [_]: as many as it needs to be none of
   the words of the file, so that it is not the name of another variable of the
   file ([get] and [get_]). The name of an operator ([op_plus_bang] for [+!]) is
   made up too, and takes [_] where the file has that word. *)
(* A NAME THAT IS MADE ANEW IS MADE ONCE FOR EACH STRING OF THE DONOR. The
   reader gives ONE string to the binders and the uses of one variable (an
   or-pattern binds it in each alternative), and the tool knows a variable by
   the identity of its string ([captured_global]): so one string of the donor
   must give one string here, not a new one at each call. *)
let renamed : (string * string) list ref = ref []

let once (s : string) (make : unit -> string) : string =
  match List.find_opt (fun (x, _) -> x == s) !renamed with
  | Some (_, y) -> y
  | None ->
    let y = make () in
    renamed := (s, y) :: !renamed;
    y

let sanitize s =
  let name = operator_name s in
  let rec free x = if !is_source_word x then free (x ^ "_") else x in
  if name <> s
  then once s (fun () -> free name)
  else if List.mem s reserved || List.mem s kit_names || is_temporary_name s
  then once s (fun () -> free (s ^ "_"))
  else s

(* The names that Rocq does not read as a variable IN A PATTERN, in a file that
   imports the kit, and that are not above: the constructors of Rocq's own
   library whose name a variable of OCaml can have, and the old names that the
   library keeps for some ([left] and [right] of [sumbool], [inl], [conj],
   [eq_refl] ..). In a pattern Rocq reads such a name as the constructor, so a
   variable of a pattern of the donor that has one of these names takes [_].
   Where a name is bound otherwise (a parameter, a [let] of one name) Rocq reads
   a variable, and the name stays. The list was made by asking Rocq of every
   word with a small first letter of the sources of its library, of the kit, of
   decl/ and of the ported files (18806 words), in a file with every import that
   a file of the tool has, whether a pattern of that one word is a variable; the
   two builds of the port answer the same. An import that is added later can
   bring another constructor into scope: this list does not know it, and Rocq
   then decides. *)
let pattern_constructors =
  [ "bet_S";
    "bet_emp";
    "conj";
    "eq_refl";
    "ex_intro";
    "ex_intro2";
    "exist";
    "exist2";
    "existT";
    "existT2";
    "exists_S";
    "exists_le";
    "identity_refl";
    "inhabits";
    "inl";
    "inleft";
    "inr";
    "inright";
    "is_eq_true";
    "le_S";
    "le_n";
    "left";
    "mkRmorph";
    "mk_art";
    "mk_reqe";
    "mk_rt";
    "mk_seqe";
    "mk_srt";
    "mkdiv_th";
    "mkhypo";
    "mkmorph";
    "mkpow_th";
    "mksign_th";
    "nth_O";
    "nth_S";
    "or_introl";
    "or_intror";
    "pairT";
    "refl_equal";
    "refl_id";
    "right";
    "xH";
    "xI";
    "xO" ]

(* The name of the donor for a variable of a pattern, as [sanitize] is to take
   it. *)
let pattern_variable s =
  let rec free x = if !is_source_word x then free (x ^ "_") else x in
  if List.mem s pattern_constructors
  then once s (fun () -> free (s ^ "_"))
  else s

(* The functions of the file whose definition in Rocq has type variables: the
   name in Rocq, the type of the function in the donor, and its variables (their
   identities and their names in Rocq). *)
let schemes : (string * (ty * (int * string) list)) list ref = ref []

(* The tool is writing the arguments of a function of formats: nothing there
   tells Rocq the types at which a function of the file is taken. *)
let in_format_arguments = ref false

(* What each variable of [scheme] is in [use], an instance of it. *)
let rec instance_of (scheme : ty) (use : ty) (acc : (int * ty) list) :
    (int * ty) list =
  match scheme, use with
  | Tvar (id, _), _ -> if List.mem_assoc id acc then acc else (id, use) :: acc
  | Tarrow (_, a, b), Tarrow (_, a', b') ->
    instance_of b b' (instance_of a a' acc)
  | Ttuple l, Ttuple l' when List.length l = List.length l' ->
    List.fold_left2 (fun acc (_, a) (_, a') -> instance_of a a' acc) acc l l'
  | Tconstr (_, l), Tconstr (_, l') when List.length l = List.length l' ->
    List.fold_left2 (fun acc a a' -> instance_of a a' acc) acc l l'
  | Tabbreviation_of_function (_, l, e), Tabbreviation_of_function (_, l', e')
    when List.length l = List.length l' ->
    instance_of e e'
      (List.fold_left2 (fun acc a a' -> instance_of a a' acc) acc l l')
  | Tabbreviation_of_function (_, _, e), _ -> instance_of e use acc
  | _, Tabbreviation_of_function (_, _, e') -> instance_of scheme e' acc
  | _ -> acc

let module_rocq s =
  if List.mem s reserved || s = "Import" || s = "Export" then s ^ "_" else s

(* What the tool knows of a name that the file binds. *)
type kind =
  | Variable
  | Function of
      { parameters : int;  (** those of its Rocq definition, the fuel not *)
        fuel : bool
      }
  | Pure_value  (** a value of the file that is not a function *)
  | Projection
      (** a function of the file that is the projection of a field of a record
          of the file: [rocq] is the field *)
  | Given of Rocq.term
      (** no name of the donor: a value that is already there (an argument that
          was evaluated before the function that holds it) *)
  | Inline_record of (string * string) list
      (** the inline record of a constructor, which a pattern binds as a whole:
          its fields are bound by place, each under a variable of Rocq (the
          field, the variable) *)

type bound =
  { rocq : string;
    kind : kind
  }

type context =
  { bound : (string * bound) list;  (** by the key of the binding *)
    names : SS.t;  (** the variables in scope, as Rocq has them *)
    type_variables : (int * string) list ref;
        (** those of the definition that is being written *)
    loose : (int * string) list ref;
        (** what the definition does not keep: the line and the words *)
    uses_fuel : bool ref;
        (** the definition gives [fuel] to something and has none of its own *)
    has_fuel : bool;  (** [fuel] is a parameter here *)
    in_body : bool ref
        (** the binders and the result of the definition are written: a type
            variable that they do not have is left to Rocq ([_]) *)
  }

type state =
  { file : file;
    source_text : string;
    mutable requires : SS.t;  (** the units of decl/ that the text names *)
    mutable imports_simplify_import : bool;
    mutable module_path : string list;
        (** the modules of the file that are open where the tool writes *)
    mutable rocq_module_path : string list;  (** their names in Rocq *)
    mutable homes : (string * string) list;
        (** for a type of the file, by its key: the file and the modules where
            it is defined, as the text before its name ([Foo.M.]) *)
    mutable in_file_values : ((string list * string) * (string * string)) list;
        (** a value of a module of the file as it is named from outside that
            module: its key, and the text of the modules before its name *)
    mutable in_file_types : ((string list * string) * (string * string)) list;
    mutable in_file_exceptions :
      ((string list * string) * (string * string)) list;
    mutable imports_local : bool;
        (** the file makes a module with a functor of another unit: it imports
            the unit FILE__local of decl/ *)
    mutable to_come : (string * int) list;
        (** the names of values that the items which are being written define
            later, again: the name, and how many times *)
    mutable own_tuples : string list;
        (** the tuples with labels that the file has a type for: the types *)
    mutable opens : string list list;
        (** the modules that the file opens, and that Rocq imports *)
    mutable comments : (string * loc) list;
        (** the comments of the donor that are not written yet, in the order of
            the text *)
    mutable abbreviations : (string * string list) list;
        (** the abbreviations of modules that Rocq has for this file: the name,
            and the module that it names *)
    mutable own_abbreviations : (string * string list * loc) list;
        (** those that the file makes itself *)
    mutable library_abbreviations : (string * loc) list;
        (** those of them that stand in the file's library of abbreviations *)
    mutable types : (string * string) list;
        (** the types of the file: the key, the name in Rocq *)
    mutable constructors : (string * string) list;
        (** constructors of the file's types: [key of the type, C] and the name
            in Rocq *)
    mutable fields : (string * string) list;
    mutable shadowed : string list;
        (** fields of a record of the file whose name a definition of the module
            that is being written has too: they are written with the name of the
            file *)
    mutable top_names : SS.t;  (** every name at the top of the Rocq file *)
    mutable level_values : SS.t;
        (** the names of the values that the items which are being written
            define at their level, those to come too *)
    mutable file_modules : SS.t;
        (** the names in Rocq of the modules that the file defines, at any
            depth: those that are written and those that are being written *)
    mutable module_names : SS.t;
        (** the modules of the file there: a module may have the name of a
            constructor *)
    mutable every_module : SS.t;
        (** the names of all the modules, the module types and the abbreviations
            of modules that the file has made so far, at any depth *)
    mutable visible_modules : SS.t;
        (** the names in Rocq of the modules of the file that are whole and that
            a name written here could begin with: those of this level and of the
            levels around it *)
    mutable constructor_uses : (string * bool * string) list;
        (** for a declared type: the name of the type in Rocq, and whether the
            constructor was written without a module *)
    mutable constants : (string * string * string) list;
        (** named integers: the name, the value in Rocq, the text of OCaml *)
    mutable list_scope : bool;
    mutable exceptions : (string * string) list;
        (** the exceptions of the file: the key, the name in Rocq *)
    mutable records : (string * type_declaration) list;
        (** the record types of the file, by key *)
    mutable mutable_records : (string * (string * string list)) list;
        (** the records of the file that have a mutable field, which are
            abstract in Rocq: the key of the type, its maker and its mutable
            fields (the getter of [f] is [get_f], its setter [set_f]) *)
    mutable abstract_records : (string * (string * string)) list;
        (** the records of the file that are abstract in Rocq because they are
            defined together with other types: the key of the type, its maker
            and its eliminator *)
    mutable setters : (string * string list * string) list;
        (** the setters of record updates that are written: the key of the type,
            the fields in the order of the text, the name *)
    mutable type_texts : (string * (int * int) option * string) list;
        (** the types whose definition in the compiler's file is the text of a
            directive [Extract Constant], in the order of the file: the name of
            the constant, the lines of that text in the compiler's file (if the
            type is defined alone), and what the text is *)
    mutable pending : R.item list;
        (** what must stand before the definition that is being written *)
    mutable abstract_types : (string * string) list;
        (** the types that the tool has no form for and that a function that is
            not ported has in its type: what each is, and the abstract type of
            Rocq that stands for it *)
    mutable updates : (string * string list * loc) list;
        (** every record update of the file: the key of the type, the fields in
            the order of the text, the place *)
    prefix_uses : (string, (string, int) Hashtbl.t) Hashtbl.t
        (** for a module of the sources: how often the file writes it by each
            name *)
  }

let state : state option ref = ref None

let st () = match !state with Some s -> s | None -> failwith "no file"

(* The units of which a thing was named, since the definition began, where a
   module of the file has the name of the unit (see [note_hidden_unit]). *)
let hidden_units : string list ref = ref []

let require unit =
  let s = st () in
  if SS.mem unit s.visible_modules then hidden_units := unit :: !hidden_units;
  s.requires <- SS.add unit s.requires

(* ---- names ---------------------------------------------------------- *)

let split_last l =
  match List.rev l with
  | last :: rest -> List.rev rest, last
  | [] -> invalid_arg "split_last"

let rec is_prefix p l =
  match p, l with
  | [], _ -> true
  | x :: p, y :: l -> x = y && is_prefix p l
  | _ :: _, [] -> false

let rec drop n l =
  if n <= 0 then l else match l with [] -> [] | _ :: l -> drop (n - 1) l

(* The name of the sources for a list of components: the unit as it is written
   there. *)
let source_comps comps =
  match comps with
  | u :: rest when Common.is_local_unit u -> u :: rest
  | u :: rest -> Common.short_unit u :: rest
  | [] -> []

(* A THING OF ANOTHER UNIT WHERE A MODULE OF THE FILE HAS THE NAME OF THAT UNIT.
   The extracted OCaml names the thing by its unit ([List.length]), and there a
   module [List] of the file that is whole and in scope is taken for the unit
   (the compiler's file can write [Stdlib.List.length], or name the function
   before the module is made). The units that were so written since the
   definition began: such a definition is not ported ([whole_term_checks]). *)
(* The values that are bound when the definition that is being written begins:
   those of the top of the file and of its modules. *)
let bound_at_the_top : (string * bound) list ref = ref []

(* A THING OF ANOTHER UNIT THAT IS WRITTEN BARE (the unit is open, or it is of
   the standard library: [incr]) where the file has made a thing of that name at
   its top: Rocq would take the thing of the file for it, and so would the
   extracted OCaml (the compiler's file wrote [Stdlib.incr]). The names that
   were so written since the definition began: such a definition is not ported
   ([whole_term_checks]). *)
let hidden_bare : string list ref = ref []

let note_hidden_bare text =
  (if not (String.contains text '.')
   then
     let s = st () in
     if
       SS.mem text s.top_names
       || List.exists
            (fun ((_, b) : string * bound) -> b.rocq = text)
            !bound_at_the_top
     then hidden_bare := text :: !hidden_bare);
  text

let note_hidden_unit (row : Tables.row) =
  match String.split_on_char '.' row.rocq with
  | u :: _ :: _ when SS.mem u (st ()).visible_modules ->
    hidden_units := u :: !hidden_units
  | _ -> ()

(* The whole name of a declared thing: its unit is required; and where the file
   has an abbreviation of a module with the name of that unit, or the text is in
   a module of the file of that name, the unit is written [decl.Unit] (Rocq
   would take the abbreviation, or the module itself where it has a thing of the
   same name). *)
let whole_name (row : Tables.row) : string =
  note_hidden_unit row;
  let s = st () in
  match String.split_on_char '.' row.rocq with
  | u :: next :: _ -> (
    require u;
    (* the text is in a module of the file that has the name of the unit: the
       module that is being written, where it has a thing of that name so far;
       or a module around it *)
    let in_its_namesake =
      match List.rev s.rocq_module_path with
      | innermost :: around ->
        innermost = u
        && (SS.mem next s.top_names || SS.mem next s.module_names)
        || List.mem u around
      | [] -> false
    in
    match List.assoc_opt u s.abbreviations with
    | Some target when source_comps target <> [u] -> "decl." ^ row.rocq
    | _ when in_its_namesake -> "decl." ^ row.rocq
    | _ -> row.rocq)
  | _ -> row.rocq

(* The text in Rocq of a declared thing whose row of INDEX.tsv is [row], and
   which the file writes [written] (with its modules): the modules as the file
   writes them where they begin with an abbreviation that Rocq has and name the
   module of the row; else the row's own name, whose unit the file then
   requires. *)
let rocq_name ~(written : string list) ~(comps : string list) (row : Tables.row)
    : string =
  note_hidden_unit row;
  let s = st () in
  let rocq_comps = String.split_on_char '.' row.rocq in
  let whole () = whole_name row in
  (* a name whose first module has the name of a module of the file: Rocq would
     take it for that module (inside the module itself too). The whole name. *)
  let not_hidden text =
    match String.split_on_char '.' text with
    | first :: _ :: _ when SS.mem first s.file_modules -> whole ()
    | _ -> text
  in
  note_hidden_bare @@ not_hidden
  @@
  let item_modules, _ = split_last comps in
  let same_length = List.length rocq_comps = List.length comps in
  (* the thing is reached through a module that the file opens *)
  let through_open written_modules =
    if not same_length
    then None
    else List.find_opt (fun o -> o @ written_modules = item_modules) s.opens
  in
  match written with
  | [] | [_] -> (
    match through_open [] with
    | Some _ -> snd (split_last rocq_comps)
    | None -> whole ())
  | head :: _ -> (
    let written_modules, _ = split_last written in
    match List.assoc_opt head s.abbreviations with
    | Some target
      when same_length
           && is_prefix target item_modules
           && List.length item_modules - List.length target
              = List.length written_modules - 1 ->
      (* [DA.denv]: the abbreviation, then what the row has after the module
         that it names *)
      String.concat "." (head :: drop (List.length target) rocq_comps)
    | _ -> (
      match through_open written_modules with
      | Some o -> String.concat "." (drop (List.length o) rocq_comps)
      | None -> whole ()))

(* The name by which the file writes a module of the sources most often, if Rocq
   has that name as an abbreviation; for a thing that the source does not write
   (the type of a binder). *)
let preferred_prefix (item_modules : string list) : string option =
  let s = st () in
  match Hashtbl.find_opt s.prefix_uses (String.concat "." item_modules) with
  | None -> None
  | Some uses -> (
    let candidates =
      Hashtbl.fold
        (fun prefix n acc ->
          match List.assoc_opt prefix s.abbreviations with
          | Some target when target = item_modules -> (prefix, n) :: acc
          | _ -> acc)
        uses []
    in
    let best =
      List.sort
        (fun (a, n) (b, m) ->
          if n <> m
          then compare m n
          else if String.length a <> String.length b
          then compare (String.length a) (String.length b)
          else compare a b)
        candidates
    in
    match best with (p, _) :: _ -> Some p | [] -> None)

let rocq_name_unwritten ~(comps : string list) (row : Tables.row) : string =
  note_hidden_unit row;
  let item_modules, _ = split_last comps in
  let rocq_comps = String.split_on_char '.' row.rocq in
  let not_hidden text =
    match String.split_on_char '.' text with
    | first :: _ :: _ when SS.mem first (st ()).file_modules -> whole_name row
    | _ -> text
  in
  note_hidden_bare @@ not_hidden
  @@
  match preferred_prefix item_modules with
  | Some p when List.length rocq_comps = List.length comps ->
    String.concat "." (p :: drop (List.length item_modules) rocq_comps)
  | _ -> (
    let opened =
      if List.length rocq_comps <> List.length comps
      then None
      else
        List.find_opt
          (fun o -> is_prefix o item_modules)
          (List.sort
             (fun a b -> compare (List.length b) (List.length a))
             (st ()).opens)
    in
    match opened with
    | Some o -> String.concat "." (drop (List.length o) rocq_comps)
    | None -> whole_name row)

(* The text before the name of a type or a field of the file where it must be
   told from a variable of its name: the file and the modules where it is
   defined. *)
let home key =
  match List.assoc_opt key (st ()).homes with
  | Some h -> h
  | None -> (st ()).file.unit_name ^ "."

let set_home key =
  let s = st () in
  s.homes
    <- (key, String.concat "." (s.file.unit_name :: s.rocq_module_path) ^ ".")
       :: List.remove_assoc key s.homes

(* ---- types ---------------------------------------------------------- *)

let type_variable (ctx : context) id (name : string option) =
  match List.assoc_opt id !(ctx.type_variables) with
  | Some s -> s
  | None when !(ctx.in_body) -> "_"
  | None ->
    let given =
      match name with
      | Some s when s <> "_" ->
        let s = String.capitalize_ascii s in
        if List.mem s reserved || List.mem s kit_names then s ^ "_" else s
      | _ -> "A"
    in
    (* not the name of another type variable, and not a name that the text can
       write bare for another thing: a constructor or an exception of the file
       ([{A : Type}] would be taken for the constructor [A] wherever a value of
       any type is wanted) *)
    let taken s =
      List.exists (fun (_, s') -> s = s') !(ctx.type_variables)
      || List.exists (fun (_, r) -> r = s) (st ()).constructors
      || List.exists (fun (_, r) -> r = s) (st ()).exceptions
    in
    let rec fresh i =
      let s = if i = 0 then given else Printf.sprintf "%s%d" given i in
      if taken s then fresh (i + 1) else s
    in
    let s = fresh 0 in
    ctx.type_variables := !(ctx.type_variables) @ [id, s];
    s

let m ty = R.Ty ("M", [ty])

(* Is a type that the tool has no form for written as an abstract type of Rocq?
   Only in the type of a function that is not ported. *)
let unwritable_is_abstract = ref false

let rec has_variable (t : ty) =
  match t with
  | Tvar _ | Tother _ | Tvariant _ -> true
  | Tarrow (_, a, b) -> has_variable a || has_variable b
  | Ttuple l -> List.exists (fun (_, t) -> has_variable t) l
  | Tconstr (_, args) | Tabbreviation_of_function (_, args, _) ->
    List.exists has_variable args

(* The arrows of a type whose head is a name: 0 unless it is an abbreviation of
   a function type. *)
let rec result_is_function (t : ty) =
  match t with Tabbreviation_of_function _ -> true | _ -> false

and rocq_type (ctx : context) (l : loc) (t : ty) : R.ty =
  match t with
  | Tvar (id, name) -> R.Ty (type_variable ctx id name, [])
  | Tarrow _ ->
    let rec chain t acc =
      match t with
      | Tarrow (_, a, b) -> chain b (a :: acc)
      | _ -> List.rev acc, t
    in
    let args, result = chain t [] in
    let result' = rocq_type ctx l result in
    R.Arrow
      ( List.map (rocq_type ctx l) args,
        if result_is_function result then result' else m result' )
  | Ttuple parts when List.exists (fun (label, _) -> label <> None) parts ->
    let type_name, _ =
      labelled_tuple l (List.map fst parts) (fun () ->
          List.map (fun (_, t) -> rocq_type ctx l t) parts)
    in
    R.Ty (type_name, [])
  | Ttuple parts -> (
    match List.map (fun (_, t) -> rocq_type ctx l t) parts with
    | [a; b] -> R.Product (a, b)
    | parts when List.length parts <= 6 ->
      R.Ty (Printf.sprintf "tuple%d" (List.length parts), parts)
    | _ -> unported l "a tuple of more than six")
  | Tabbreviation_of_function (n, donor_args, _) | Tconstr (n, donor_args) -> (
    let args () = List.map (rocq_type ctx l) donor_args in
    match n.resolved with
    | Predef
        (( "int" | "bool" | "unit" | "string" | "list" | "option" | "exn"
         | "array" ) as s) ->
      R.Ty (s, args ())
    | Predef "lazy_t" -> R.Ty ("lazy_t", args ())
    | Predef s -> global_type ctx l n ["Stdlib"; s] donor_args
    | Global ["Stdlib"; "ref"] -> R.Ty ("ref", args ())
    | Global (["Stdlib__Lazy"; "t"] | ["CamlinternalLazy"; "t"]) ->
      R.Ty ("lazy_t", args ())
    | Global comps -> global_type ctx l n comps donor_args
    | Local (name, key) -> (
      match List.assoc_opt key (st ()).types with
      | Some rocq ->
        (* a type of the file: by the file's name where a variable has the name
           of the type, and where a type of a module between its home and this
           place has its name ([type nonrec t = { x : t }] in a module: in Rocq
           a type is known while it is defined) *)
        let s = st () in
        let hidden =
          let here =
            String.concat "." (s.file.unit_name :: s.rocq_module_path) ^ "."
          in
          let h = home key in
          List.exists
            (fun (k, r) ->
              k <> key && r = rocq
              &&
              match List.assoc_opt k s.homes with
              | Some h' ->
                String.length h' > String.length h
                && String.length h' <= String.length here
                && String.sub here 0 (String.length h') = h'
              | None -> false)
            s.types
        in
        let rocq =
          if SS.mem rocq ctx.names || hidden then home key ^ rocq else rocq
        in
        R.Ty (rocq, args ())
      | None ->
        unported l
          ("the type " ^ name ^ ", which the file does not define at its top"))
    | In_file (path, name) -> (
      let s = st () in
      match List.assoc_opt (path, name) s.in_file_types with
      | Some (key, qualifier) -> (
        match List.assoc_opt key s.types with
        | Some rocq -> R.Ty (qualifier ^ rocq, args ())
        | None -> unported l ("the type " ^ name ^ " of a module of the file"))
      | None -> unported l ("the type " ^ name ^ " of a module of the file")))
  | (Tvariant _ | Tother _) when !unwritable_is_abstract ->
    (* in the type of a function that is not ported: an abstract type of Rocq,
       one for each kind of type that has no form *)
    let what =
      match t with
      | Tvariant tags ->
        "a polymorphic variant with the tags " ^ String.concat ", " tags
      | Tother what -> what
      | _ -> assert false
    in
    let s = st () in
    let name =
      match List.assoc_opt what s.abstract_types with
      | Some name -> name
      | None ->
        let rec free i =
          let name = Printf.sprintf "type_without_form%d" i in
          if SS.mem name s.top_names then free (i + 1) else name
        in
        let name = free (List.length s.abstract_types + 1) in
        s.abstract_types <- (what, name) :: s.abstract_types;
        s.top_names <- SS.add name s.top_names;
        name
    in
    R.Ty (name, [])
  | Tvariant _ -> unported l "a polymorphic variant"
  | Tother what -> unported l what

(* A tuple with labels: the type of one constructor that decl/ has for it, and
   that constructor. In the file whose interface writes the tuple, the type is
   the file's own, with the strings of decl/ (Rocq has no label in a tuple): it
   is defined before the first definition that needs it. *)
and labelled_tuple l (labels : string option list)
    (arguments : unit -> R.ty list) : string * string =
  let s = st () in
  match Tables.labelled_tuple labels with
  | None ->
    unported l "a tuple with labels for which decl/ has no type of its own"
  | Some (t, c) -> (
    match String.split_on_char '.' t.rocq, String.split_on_char '.' c.rocq with
    | [unit; type_name], [_; constructor] when unit = s.file.unit_name ->
      if not (List.mem type_name s.own_tuples)
      then (
        if SS.mem type_name s.top_names || SS.mem constructor s.top_names
        then
          unported l ("a tuple with labels: the name " ^ type_name ^ " is taken");
        let arguments = arguments () in
        let xs = List.mapi (fun i _ -> Printf.sprintf "x__%d" (i + 1)) labels in
        let labelled =
          String.concat ", "
            (List.map2
               (fun label x ->
                 match label with Some l -> "~" ^ l ^ ":" ^ x | None -> x)
               labels xs)
        in
        s.own_tuples <- type_name :: s.own_tuples;
        s.top_names <- SS.add type_name (SS.add constructor s.top_names);
        s.pending
          <- s.pending
             @ [ R.Together
                   [ R.Comment
                       (Printf.sprintf
                          "(* PORT-GAP(type): the tuple with labels of line %d \
                           is a type of\n\
                          \   one constructor, as in decl/: Rocq has no label \
                           in a tuple, and the\n\
                          \   strings are written out. *)"
                          l.line);
                     R.Inductive
                       { i_name = type_name;
                         i_parameters = [];
                         i_constructors = [constructor, arguments];
                         i_note = ""
                       };
                     R.Sentence
                       (Printf.sprintf "Extract Inductive %s => %s [ %s ] %s."
                          type_name (R.quote t.ocaml)
                          (R.quote
                             (Printf.sprintf "(fun (%s) -> (%s))"
                                (String.concat ", " xs) labelled))
                          (R.quote
                             (Printf.sprintf
                                "(fun f__1 x__0 -> let (%s) = x__0 in f__1 %s)"
                                labelled (String.concat " " xs)))) ] ]);
      type_name, constructor
    | _ -> whole_name t, whole_name c)

and global_type ctx l (n : name) comps (args : ty list) =
  let named rocq comps =
    let row : Tables.row =
      { ocaml = ""; rocq; kind = "type"; arguments = 0; place = "" }
    in
    if n.written = []
    then rocq_name_unwritten ~comps row
    else rocq_name ~written:n.written ~comps row
  in
  let instance =
    (* an instance by a polymorphic variant, which decl/ names *)
    match args with
    | [Tvariant tags] -> Tables.find_type_instance ~tags comps
    | _ -> None
  in
  match instance with
  | Some row ->
    let modules, _ = split_last comps in
    let _, last = split_last (String.split_on_char '.' row.rocq) in
    R.Ty (named row.rocq (modules @ [last]), [])
  | None -> (
    match Tables.find_type comps with
    | Some rocq ->
      let args =
        match Tables.type_arity rocq with
        | Some 0 when args <> [] ->
          (* decl/ has the type without its parameter (an index that is a
             polymorphic variant: decl/README.md) *)
          []
        | Some arity when arity <> List.length args ->
          unported l
            ("the type " ^ Tables.ocaml_name comps
           ^ ", which has other parameters in decl/")
        | _ -> List.map (rocq_type ctx l) args
      in
      R.Ty (named rocq comps, args)
    | None ->
      unported l
        ("the type " ^ Tables.ocaml_name comps
       ^ ", which decl/ does not declare"))

(* ---- constructors and fields ---------------------------------------- *)

type constructor_form =
  | Builtin of string  (** [tt], [true], [Some]: of Rocq itself *)
  | Constructor of string  (** a constructor of an inductive type, by name *)
  | Maker of string  (** a declared function that builds it (decl/: [mk_C]) *)

let constructor_form l (c : constructor) : constructor_form =
  let s = st () in
  match c.c_type.resolved, c.c_name with
  | Predef "unit", "()" -> Builtin "tt"
  | Predef "bool", ("true" | "false") -> Builtin c.c_name
  | Predef "list", "[]" -> Builtin "[]"
  | Predef "list", "::" -> Builtin "::"
  | Predef "option", ("Some" | "None") -> Builtin c.c_name
  (* the list and the option of the standard library under the names that its
     modules give them again ([List.t], [Option.t]) *)
  | Global (["Stdlib__List"; "t"] | ["Stdlib"; "List"; "t"]), ("[]" | "::") ->
    Builtin c.c_name
  | ( Global (["Stdlib__Option"; "t"] | ["Stdlib"; "Option"; "t"]),
      ("Some" | "None") ) ->
    Builtin c.c_name
  | Local (_, key), _ -> (
    match List.assoc_opt (key ^ "." ^ c.c_name) s.constructors with
    | Some rocq ->
      (* where another type of the file has a constructor of this name (a module
         of the file can: Rocq then takes the bare name for the one that was
         defined last, and OCaml chooses by the type), the name is written with
         the file and the modules of its type *)
      if
        (not (String.contains rocq '.'))
        && List.exists
             (fun (k, r) -> r = rocq && k <> key ^ "." ^ c.c_name)
             s.constructors
      then Constructor (home key ^ rocq)
      else Constructor rocq
    | None ->
      unported l
        ("the constructor " ^ c.c_name
       ^ " of a type that the tool did not write"))
  | Global type_comps, _ -> (
    let modules, _ = split_last type_comps in
    let comps = modules @ [c.c_name] in
    let bare = match c.c_written with [_] | [] -> true | _ -> false in
    let name row =
      let text =
        if bare
        then rocq_name_unwritten ~comps row
        else rocq_name ~written:c.c_written ~comps row
      in
      (* a constructor of another unit that the text would write bare (the file
         opens the unit), where the file has made a constructor of that name:
         OCaml chooses by the type, and Rocq would take the one of the file.
         With its unit. *)
      if
        (not (String.contains text '.'))
        && List.exists (fun (_, r) -> r = text) s.constructors
      then
        let whole = whole_name row in
        if String.contains whole '.'
        then (
          (* (the bare name is not written: no need to refuse it) *)
          hidden_bare := List.filter (fun x -> x <> text) !hidden_bare;
          whole)
        else
          unported l
            ("the constructor " ^ c.c_name
           ^ " of another unit, where the file has a constructor of that name")
      else text
    in
    let rows = Tables.find "constructor" comps in
    let row =
      match rows with
      | [] -> (
        (* a type that an interface gives again from another unit: decl/ has the
           constructor where the type is defined *)
        match Tables.constructor_at ~name:c.c_name ~place:c.c_type_place with
        | Some r -> Some (`Elsewhere r)
        | None -> None)
      | [r] -> Some (`Here r)
      | several -> (
        match
          List.find_opt
            (fun (r : Tables.row) -> r.place = c.c_type_place)
            several
        with
        | Some r -> Some (`Here r)
        | None ->
          unported l
            ("the constructor " ^ c.c_name
           ^ ", which decl/ has for several types, none declared at "
           ^ c.c_type_place))
    in
    match row with
    | Some (`Here row) ->
      (match Tables.find_type type_comps with
      | Some t ->
        s.constructor_uses <- (t, bare, c.c_name) :: s.constructor_uses
      | None -> ());
      Constructor (name row)
    | Some (`Elsewhere row) -> Constructor (whole_name row)
    | None -> (
      (* a type that decl/ keeps abstract has a maker for each constructor *)
      let maker =
        String.concat "." (source_comps modules @ ["mk_" ^ c.c_name])
      in
      match Tables.find_rocq maker with
      | Some row -> Maker (whole_name row)
      | None ->
        unported l
          ("the constructor " ^ c.c_name ^ " of "
          ^ Tables.ocaml_name type_comps
          ^ ", which decl/ does not declare")))
  | In_file (path, type_name), _ -> (
    match List.assoc_opt (path, type_name) s.in_file_types with
    | Some (key, qualifier) -> (
      match List.assoc_opt (key ^ "." ^ c.c_name) s.constructors with
      | Some rocq -> Constructor (qualifier ^ rocq)
      | None ->
        unported l
          ("the constructor " ^ c.c_name
         ^ " of a type that the tool did not write"))
    | None ->
      unported l
        ("the constructor " ^ c.c_name ^ " of a type of a module of the file"))
  | _, _ ->
    unported l ("the constructor " ^ c.c_name ^ ", whose type has no name here")

(* A VALUE THAT [record_values] BINDS UNDER THE NAME OF A FIELD ([let* f := ..],
   the hand port's form) is used once, by the record that follows. In its scope
   nothing else may be written [f]: not the field ([x.(f)], Rocq would take the
   value for it), and not another thing of that name (a value of the top of the
   file, a function of that name that reads a field of a record with a mutable
   field): the rules that write those look at the names in scope when they are
   called, and a part of the term that stands after the binding can be written
   before the binding is made. So the term is held against the rule when it is
   whole: the name of the binder that is used otherwise, if there is one. *)
let field_binder_misused (binders : string list) (t : R.term) : string option =
  let found = ref None in
  let rec names x (t : R.term) : int =
    let go = names x in
    let sum l = List.fold_left (fun n a -> n + go a) 0 l in
    match t with
    | R.Name y -> if y = x then 1 else 0
    | R.Tmp _ | R.Literal _ | R.String _ -> 0
    | R.Field (a, f) ->
      if f = x then found := Some x;
      go a
    | R.App (f, args) -> go f + sum (List.map snd args)
    | R.Infix (_, a, b) | R.Seq (a, b) -> go a + go b
    | R.Fun (_, b)
    | R.Ret b
    | R.Typed (b, _)
    | R.Let_fuel b
    | R.Recursive b
    | R.Marked (_, b) ->
      go b
    | R.Let_star (_, a, b)
    | R.Let_amp (_, a, b)
    | R.Let_bang (_, a, b)
    | R.Let_fix (_, _, _, a, b) ->
      go a + go b
    | R.If (a, b, c) -> go a + go b + go c
    | R.Match (ts, cases) -> sum ts + sum (List.map snd cases)
    | R.Tuple l | R.List l -> sum l
    | R.Record l -> sum (List.map snd l)
  in
  let rec go (t : R.term) =
    match t with
    | R.Name _ | R.Tmp _ | R.Literal _ | R.String _ -> ()
    | R.Field (a, _) -> go a
    | R.Let_star (R.Pvar x, c, k) when List.mem x binders ->
      if names x k <> 1 then found := Some x;
      go c;
      go k
    | R.App (f, args) ->
      go f;
      List.iter (fun (_, a) -> go a) args
    | R.Infix (_, a, b) | R.Seq (a, b) ->
      go a;
      go b
    | R.Fun (_, b)
    | R.Ret b
    | R.Typed (b, _)
    | R.Let_fuel b
    | R.Recursive b
    | R.Marked (_, b) ->
      go b
    | R.Let_star (_, a, b)
    | R.Let_amp (_, a, b)
    | R.Let_bang (_, a, b)
    | R.Let_fix (_, _, _, a, b) ->
      go a;
      go b
    | R.If (a, b, c) ->
      go a;
      go b;
      go c
    | R.Match (ts, cases) ->
      List.iter go ts;
      List.iter (fun (_, b) -> go b) cases
    | R.Tuple l | R.List l -> List.iter go l
    | R.Record l -> List.iter (fun (_, a) -> go a) l
  in
  go t;
  !found

(* THE BARE NAMES THAT THE TOOL WRITES FOR THINGS THAT ARE NO VARIABLES of the
   definition: a value of the top of the file, a name of another file, a number,
   a function that the tool defines for a record, a field that is read. Each
   rule that writes one looks at the names that may be bound where it is called
   ([may_be_bound]); but a binder can come to stand around a text that was
   written before the binder was made (the parts of an application are written
   in the order of the source and run in another; a rule can add a parameter to
   a function that is written). So each such name is written as a string OF ITS
   OWN ([global]), by which [captured_global] knows it in the term when the
   definition is whole: under a binder of the same name, Rocq would take the
   binder for it, and the definition is not ported. *)
let globals_written : string list ref = ref []

let global name =
  if String.contains name '.'
  then name
  else
    let own = String.init (String.length name) (String.get name) in
    globals_written := own :: !globals_written;
    own

(* THE OCAML TEXTS OF THE KIT AND OF decl/Stdlib_.v ARE WRITTEN WITH [Stdlib.]
   ([Z.succ] is [Stdlib.succ] in the extracted text, [Z.add] is [Stdlib.( + )]:
   GUIDE.md, section 7, problem 11). So a binder of the definition, a definition
   of the file or a value of a module that the file opens cannot take the place
   of such a function there, whatever its name. What can: a module of the name
   [Stdlib] (or [Misc], [Port_monad], which the texts of the kit name too). A
   module of the file with such a name is refused where its name is taken; so is
   a file that opens a module which has a module of such a name ([translate]).
   The exceptions of decl/Stdlib_.v have [Stdlib.] in their texts too. (The
   types that OCaml defines before any module keep their bare names in the
   texts: a type of the file with such a name is refused where it is
   defined.) *)
let text_modules = ["Stdlib"; "Misc"; "Port_monad"]

(* The two operators that are left without a path in the extracted text: Rocq's
   own [andb] and [orb] are [(&&)] and [(||)] there. A module that the file
   opens at its top and that has a value of such a name would be taken for it:
   such a file is refused. *)
let realized_operators = ["||"; "&&"]

let captured_global ?(type_variables = []) (parameters : string list)
    (t : R.term) : string option =
  let found = ref None in
  (* a constructor in a pattern that has the name of a type variable of the
     definition *)
  let rec pattern_constructors (p : R.pattern) =
    match p with
    | R.Pany | R.Pliteral _ | R.Pvar _ -> ()
    | R.Pconstr (c, l) ->
      if List.mem c type_variables then found := Some c;
      List.iter pattern_constructors l
    | R.Por l -> List.iter pattern_constructors l
    | R.Pinfix (_, a, b) | R.Ppair (a, b) ->
      pattern_constructors a;
      pattern_constructors b
    | R.Precord l -> List.iter (fun (_, p) -> pattern_constructors p) l
    | R.Palias (p, _) | R.Ptyped (p, _) -> pattern_constructors p
  in
  let rec names_of (p : R.pattern) : string list =
    match p with
    | R.Pany | R.Pliteral _ -> []
    | R.Pvar x -> [x]
    | R.Pconstr (_, l) | R.Por l -> List.concat_map names_of l
    | R.Pinfix (_, a, b) | R.Ppair (a, b) -> names_of a @ names_of b
    | R.Precord l -> List.concat_map (fun (_, p) -> names_of p) l
    | R.Palias (p, x) -> x :: names_of p
    | R.Ptyped (p, _) -> names_of p
  in
  let of_binders (l : R.binder list) =
    List.concat_map (fun (b : R.binder) -> names_of b.b_pattern) l
  in
  (* A VARIABLE TOO IS KNOWN BY THE IDENTITY OF ITS STRING: the name of a binder
     and the uses of what it binds are one string (the tool keeps the name with
     the binding and writes it from there). So a use whose string is that of ONE
     binder of the term, and that stands under ANOTHER binder of the same name,
     would be taken by Rocq for that other one: the tool has moved a text of the
     file under a binder that the file does not have there (the default of an
     optional parameter, which OCaml evaluates before the parameter is bound,
     stands under the parameter in Rocq). *)
  let binders = ref parameters in
  let rec collect (t : R.term) =
    match t with
    | R.Name _ | R.Tmp _ | R.Literal _ | R.String _ -> ()
    | R.Field (a, _)
    | R.Ret a
    | R.Typed (a, _)
    | R.Let_fuel a
    | R.Recursive a
    | R.Marked (_, a) ->
      collect a
    | R.App (f, args) ->
      collect f;
      List.iter (fun (_, a) -> collect a) args
    | R.Infix (_, a, b) | R.Seq (a, b) | R.Let_bang (_, a, b) ->
      collect a;
      collect b
    | R.Fun (l, b) ->
      binders := of_binders l @ !binders;
      collect b
    | R.Let_star (p, a, b) ->
      binders := names_of p @ !binders;
      collect a;
      collect b
    | R.Let_amp (x, a, b) ->
      binders := x :: !binders;
      collect a;
      collect b
    | R.Let_fix (n, l, _, a, b) ->
      binders := (n :: of_binders l) @ !binders;
      collect a;
      collect b
    | R.If (a, b, c) ->
      collect a;
      collect b;
      collect c
    | R.Match (ts, cases) ->
      List.iter collect ts;
      List.iter
        (fun (ps, b) ->
          binders := List.concat_map names_of ps @ !binders;
          collect b)
        cases
    | R.Tuple l | R.List l -> List.iter collect l
    | R.Record l -> List.iter (fun (_, a) -> collect a) l
  in
  collect t;
  let rec go (scope : string list) (t : R.term) =
    let here = go scope in
    match t with
    | R.Name x -> (
      (* a type variable of the definition has this name: Rocq would take the
         type for it (a constructor of another unit that is written bare) *)
      if List.mem x type_variables then found := Some x;
      match List.find_opt (fun b -> String.equal b x) scope with
      | Some b ->
        if List.memq x !globals_written || (b != x && List.memq x !binders)
        then found := Some x
      | None ->
        (* a use of what a binder of the term binds, where no binder of that
           name is in scope: Rocq would take a thing of the file for it, or
           refuse the text *)
        if List.memq x !binders then found := Some x)
    | R.Tmp _ | R.Literal _ | R.String _ -> ()
    | R.Field (a, f) ->
      if (not (String.contains f '.')) && List.mem f scope then found := Some f;
      here a
    | R.App (f, args) ->
      here f;
      List.iter (fun (_, a) -> here a) args
    | R.Infix (_, a, b) | R.Seq (a, b) ->
      here a;
      here b
    | R.Fun (l, b) ->
      List.iter (fun (b : R.binder) -> pattern_constructors b.b_pattern) l;
      go (of_binders l @ scope) b
    | R.Ret b | R.Typed (b, _) | R.Let_fuel b | R.Recursive b | R.Marked (_, b)
      ->
      here b
    | R.Let_star (p, a, b) ->
      pattern_constructors p;
      here a;
      go (names_of p @ scope) b
    | R.Let_amp (x, a, b) ->
      here a;
      go (x :: scope) b
    | R.Let_bang (_, a, b) ->
      here a;
      here b
    | R.Let_fix (n, l, _, a, b) ->
      go ((n :: of_binders l) @ scope) a;
      go (n :: scope) b
    | R.If (a, b, c) ->
      here a;
      here b;
      here c
    | R.Match (ts, cases) ->
      List.iter here ts;
      List.iter
        (fun (ps, b) ->
          List.iter pattern_constructors ps;
          go (List.concat_map names_of ps @ scope) b)
        cases
    | R.Tuple l | R.List l -> List.iter here l
    | R.Record l -> List.iter (fun (_, a) -> here a) l
  in
  go parameters t;
  !found

(* The names of fields under which [record_values] has bound a value in the
   definition that is being written: a field of that name that is read after it
   would be taken for that value. *)
let field_binders : string list ref = ref []

(* The name in Rocq of a field of a record, and whether the record is one of the
   file. A field of a declared record is written with the module's own name
   (GUIDE.md, section 4). *)
let field_rocq ?(read = false) (ctx : context) l (f : field) : string =
  let s = st () in
  match f.f_type.resolved with
  | Local (_, key) -> (
    match List.assoc_opt (key ^ "." ^ f.f_name) s.fields with
    | Some rocq ->
      (* where a field is read, a variable of its name would be taken for it;
         and so would, anywhere, a definition of its name in a module of the
         file *)
      if
        (read && (SS.mem rocq ctx.names || List.mem rocq !field_binders))
        || List.mem rocq s.shadowed
        (* another record of the file that has EVERY field of this one under the
           same names (a module of the file can have one): Rocq takes the bare
           names for the record that was defined last, and OCaml chooses by the
           type. (With some of the names only, Rocq refuses a record that is
           written with the fields of two types.) *)
        ||
        let mine =
          List.filter_map
            (fun n -> List.assoc_opt (key ^ "." ^ n) s.fields)
            f.f_all
        in
        let type_of k =
          match String.rindex_opt k '.' with
          | Some i -> String.sub k 0 i
          | None -> k
        in
        List.exists
          (fun (k, _) ->
            let other = type_of k in
            other <> key
            && List.for_all
                 (fun r ->
                   List.exists
                     (fun (k', r') -> r' = r && type_of k' = other)
                     s.fields)
                 mine)
          s.fields
      then home key ^ rocq
      else if read
      then global rocq
      else rocq
    | None ->
      unported l
        ("the field " ^ f.f_name ^ " of a type that the tool did not write"))
  | Global type_comps -> (
    let modules, _ = split_last type_comps in
    match Tables.find "field" (modules @ [f.f_name]) with
    | row :: _ ->
      (* (with [decl.] where the text is in a module of the file that has the
         name of the unit and a field of that name) *)
      whole_name row
    | [] ->
      unported l
        ("the field " ^ f.f_name ^ " of "
        ^ Tables.ocaml_name type_comps
        ^ ", which decl/ does not have as a field"))
  | In_file (path, type_name) -> (
    match List.assoc_opt (path, type_name) s.in_file_types with
    | Some (key, qualifier) -> (
      match List.assoc_opt (key ^ "." ^ f.f_name) s.fields with
      | Some rocq -> qualifier ^ rocq
      | None ->
        unported l
          ("the field " ^ f.f_name ^ " of a type that the tool did not write"))
    | None ->
      unported l ("the field " ^ f.f_name ^ " of a type of a module of the file")
    )
  | _ -> unported l ("the field " ^ f.f_name ^ " of an inline record")

(* A field of a record type that decl/ keeps abstract: the eliminator of the
   type, which stands for the compiler's reads of the fields and for its record
   patterns (the hand port's form, unboxing/Build_unboxing_denv.v). *)
let eliminator_of (f : field) : string option =
  let s = st () in
  match f.f_type.resolved with
  | Global type_comps -> (
    match Tables.eliminator type_comps with
    | Some row -> Some (whole_name row)
    | None -> None)
  | Local (_, key) ->
    (* a record of the file that is abstract in Rocq (it is defined together
       with other types) *)
    Option.map snd (List.assoc_opt key s.abstract_records)
  | In_file (path, type_name) -> (
    match List.assoc_opt (path, type_name) s.in_file_types with
    | Some (key, qualifier) ->
      Option.map
        (fun (_, eliminator) -> qualifier ^ eliminator)
        (List.assoc_opt key s.abstract_records)
    | None -> None)
  | Predef _ -> None

(* The maker of a record of the file that is abstract in Rocq, as the place of
   the use names it. *)
let abstract_maker (f : field) : string option =
  let s = st () in
  match f.f_type.resolved with
  | Local (_, key) -> Option.map fst (List.assoc_opt key s.abstract_records)
  | In_file (path, type_name) -> (
    match List.assoc_opt (path, type_name) s.in_file_types with
    | Some (key, qualifier) ->
      Option.map
        (fun (maker, _) -> qualifier ^ maker)
        (List.assoc_opt key s.abstract_records)
    | None -> None)
  | _ -> None

(* A record pattern of such a type: the eliminator, and the patterns of the
   fields in the order of the type. *)
let eliminated (p : pattern) : (string * pattern list) option =
  match p.p_desc with
  | Precord ((((f : field), _) :: _ as given), _) -> (
    match eliminator_of f with
    | Some eliminator ->
      Some
        ( eliminator,
          List.map
            (fun name ->
              match
                List.find_opt (fun ((g : field), _) -> g.f_name = name) given
              with
              | Some (_, q) -> q
              | None -> { p with p_desc = Pany; p_constraint = None })
            f.f_all )
    | None -> None)
  | _ -> None

(* A field of a record of the file that has a mutable field: the maker of the
   type and its mutable fields, and the text before the names of its functions
   as the place of the use names them. *)
let mutable_record (f : field) : (string * string list * string) option =
  let s = st () in
  match f.f_type.resolved with
  | Local (_, key) ->
    Option.map
      (fun (maker, fields) -> maker, fields, "")
      (List.assoc_opt key s.mutable_records)
  | In_file (path, type_name) -> (
    match List.assoc_opt (path, type_name) s.in_file_types with
    | Some (key, qualifier) ->
      Option.map
        (fun (maker, fields) -> maker, fields, qualifier)
        (List.assoc_opt key s.mutable_records)
    | None -> None)
  | _ -> None

(* ---- patterns ------------------------------------------------------- *)

let bind (ctx : context) key name kind : context * string =
  let rocq = sanitize name in
  ( { ctx with
      bound = (key, { rocq; kind }) :: ctx.bound;
      names = SS.add rocq ctx.names
    },
    rocq )

let loose (ctx : context) (l : loc) words =
  keep words l "loose";
  if not (List.mem (l.line, words) !(ctx.loose))
  then ctx.loose := (l.line, words) :: !(ctx.loose)

(* The names under which the fields of an inline record are bound, where a
   pattern binds the record as a whole: [t_f] for the field [f]; with a number
   where a name in scope is the same, or the file has that word (a variable of
   the case could have it), or it is the name of another field of the pattern.
   [wanted] says which fields get a name. *)
let field_variables (ctx : context) name (fields : string list)
    ~(wanted : string -> bool) : (string * string) list =
  let bases = List.map (fun f -> name ^ "_" ^ f) fields in
  let taken = ref [] in
  List.filter_map
    (fun f ->
      if not (wanted f)
      then None
      else
        let base = name ^ "_" ^ f in
        let rec free i =
          let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
          if
            SS.mem x ctx.names || !is_source_word x || List.mem x !taken
            || (i > 0 && List.mem x bases)
          then free (i + 1)
          else x
        in
        let x = free 0 in
        taken := x :: !taken;
        Some (f, x))
    fields

(* [binder]: the pattern is a parameter of a function. One that is a single name
   is written as a binder of Rocq, where Rocq reads a variable whatever the name
   is: the name stays as [sanitize] has it. *)
let rec pattern ?(binder = false) (ctx : context) (p : pattern) :
    context * R.pattern =
  let l = p.p_loc in
  List.iter
    (fun a -> loose ctx l (Printf.sprintf "the attribute [@%s] is not kept" a))
    p.p_attributes;
  match p.p_desc with
  | Pany -> ctx, R.Pany
  | Pvar (name, key) ->
    let ctx, rocq =
      bind ctx key (if binder then name else pattern_variable name) Variable
    in
    ctx, R.Pvar rocq
  | Palias (q, name, key) ->
    let ctx, q = pattern ctx q in
    let ctx, rocq = bind ctx key (pattern_variable name) Variable in
    ctx, R.Palias (q, rocq)
  | Pconstant (Int n) when n >= 0 -> ctx, R.Pliteral (string_of_int n)
  | Pconstant _ ->
    unported l "a constant in a pattern that is no natural number"
  | Ptuple parts when List.exists (fun (label, _) -> label <> None) parts ->
    let _, constructor =
      labelled_tuple l (List.map fst parts) (fun () ->
          List.map
            (fun (_, (q : pattern)) -> rocq_type ctx q.p_loc q.p_type)
            parts)
    in
    let ctx, parts = patterns ctx (List.map snd parts) in
    ctx, R.Pconstr (constructor, parts)
  | Ptuple parts -> (
    let ctx, parts = patterns ctx (List.map snd parts) in
    match parts with
    | [a; b] -> ctx, R.Ppair (a, b)
    | _ when List.length parts <= 6 ->
      ctx, R.Pconstr (Printf.sprintf "T%d" (List.length parts), parts)
    | _ -> unported l "a tuple of more than six")
  | Pconstruct (c, args) -> (
    if c.c_exception <> None
    then unported l "an exception in a pattern that is no handler";
    (* A PATTERN THAT TAKES APART AN INLINE RECORD WITH A MUTABLE FIELD reads
       the field where the match is evaluated. In Rocq the pattern is no step:
       the real build would read the field after the steps that the text puts
       before the match (a call that changes the field), where OCaml reads it
       first. *)
    (match c.c_inline, args with
    | Some _, [{ p_desc = Pany; _ }] | None, _ -> ()
    | Some _, _ ->
      if c.c_inline_mutable
      then
        unported l "a pattern that reads an inline record with a mutable field");
    (* the fields of an inline record, by place *)
    let args =
      match c.c_inline, args with
      | None, _ -> args
      | Some fields, [{ p_desc = Precord (given, _); _ }] ->
        List.map
          (fun name ->
            match
              List.find_opt (fun ((f : field), _) -> f.f_name = name) given
            with
            | Some (_, q) -> q
            | None -> { p with p_desc = Pany })
          fields
      | Some fields, [{ p_desc = Pany; _ }] ->
        List.map (fun _ -> { p with p_desc = Pany }) fields
      | Some fields, [{ p_desc = Pvar (name, key); _ }] ->
        (* the record as a whole: each field under a name of its own *)
        let names = field_variables ctx name fields ~wanted:(fun _ -> true) in
        List.map
          (fun f ->
            { p with
              p_desc = Pvar (List.assoc f names, key ^ " field " ^ f);
              p_constraint = None
            })
          fields
      | ( Some fields,
          [ { p_desc = Palias ({ p_desc = Precord (given, _); _ }, name, key);
              _
            } ] ) ->
        (* [({ f; g = y; _ } as t)]: the fields that the pattern names keep
           their names, the others get one *)
        let names =
          field_variables ctx name fields ~wanted:(fun f ->
              match
                List.find_opt (fun ((g : field), _) -> g.f_name = f) given
              with
              | Some (_, { p_desc = Pvar _; _ }) -> false
              | _ -> true)
        in
        List.map
          (fun f ->
            match
              List.find_opt (fun ((g : field), _) -> g.f_name = f) given
            with
            | Some (_, ({ p_desc = Pvar _; _ } as q)) -> q
            | Some (_, { p_desc = Pany; _ }) | None ->
              { p with
                p_desc = Pvar (List.assoc f names, key ^ " field " ^ f);
                p_constraint = None
              }
            | Some _ ->
              unported l
                "an inline record that is matched as a whole and taken apart")
          fields
      | Some _, _ -> unported l "an inline record that is matched as a whole"
    in
    let whole =
      (* the name that the pattern gives the record as a whole *)
      match c.c_inline, p.p_desc with
      | ( Some fields,
          Pconstruct
            ( _,
              [ { p_desc =
                    ( Pvar (name, key)
                    | Palias ({ p_desc = Precord _; _ }, name, key) );
                  _
                } ] ) ) ->
        Some (name, key, fields)
      | _ -> None
    in
    let ctx, args = patterns ctx args in
    let ctx =
      match whole with
      | None -> ctx
      | Some (name, key, fields) ->
        (* the fields are bound when the record is matched: one that is mutable
           would be read then, and the compiler reads it where the name is
           used *)
        if c.c_inline_mutable
        then
          unported l
            "an inline record with a mutable field that is matched as a whole";
        let variables =
          List.map2
            (fun f (a : R.pattern) ->
              match a with
              | R.Pvar x -> f, x
              | _ ->
                unported l
                  "an inline record that is matched as a whole and taken apart")
            fields args
        in
        let words =
          Printf.sprintf
            "the compiler binds the inline record of [%s] as [%s] and reads \
             its fields; here the fields are bound by place, under the names \
             %s"
            c.c_name name
            (String.concat ", "
               (List.map (fun (_, x) -> "[" ^ x ^ "]") variables))
        in
        keep words l "loose";
        if not (List.mem (l.line, words) !(ctx.loose))
        then ctx.loose := (l.line, words) :: !(ctx.loose);
        { ctx with
          bound =
            (key, { rocq = name; kind = Inline_record variables }) :: ctx.bound
        }
    in
    match constructor_form l c, args with
    | Builtin "::", [a; b] -> ctx, R.Pinfix ("::", a, b)
    | Builtin s, [] -> ctx, R.Pliteral s
    | Builtin s, args -> ctx, R.Pconstr (s, args)
    | Constructor s, args -> ctx, R.Pconstr (s, args)
    | Maker _, _ ->
      unported l
        ("a match on the constructor " ^ c.c_name
       ^ " of a type that decl/ keeps abstract"))
  | Precord (given, _) -> (
    match given with
    | [] -> unported l "an empty record pattern"
    | (first, _) :: _ ->
      if mutable_record first <> None
      then unported l "a record pattern of a record with a mutable field";
      (* (also a record of another unit: the pattern would read the field as a
         value, and in the real build after the steps that the text puts before
         the match) *)
      if List.exists (fun ((f : field), _) -> f.f_mutable) given
      then unported l "a record pattern that reads a mutable field";
      (* every field of the type, in its order; [_] for one that the pattern
         does not name *)
      let ctx = ref ctx in
      let fields =
        List.map
          (fun name ->
            match
              List.find_opt (fun ((f : field), _) -> f.f_name = name) given
            with
            | Some (f, q) ->
              let rocq = field_rocq !ctx l f in
              let c, q = pattern !ctx q in
              ctx := c;
              rocq, q
            | None -> field_rocq !ctx l { first with f_name = name }, R.Pany)
          first.f_all
      in
      !ctx, R.Precord fields)
  | Por (a, b) ->
    let ctx, a = pattern ctx a in
    let ctx, b = pattern ctx b in
    let flat = function R.Por l -> l | p -> [p] in
    ctx, R.Por (flat a @ flat b)
  | Pexception _ -> unported l "an exception in a pattern that is no handler"
  | Pother what -> unported l what

and patterns ctx l =
  List.fold_left
    (fun (ctx, acc) p ->
      let ctx, p = pattern ctx p in
      ctx, acc @ [p])
    (ctx, []) l

(* Words as a comment of several lines, 79 columns wide, where the comment will
   stand [indent] columns from the margin. *)
let comment_fill_at (indent : int) (words : string) : string =
  let b = Buffer.create 256 in
  let column = ref indent in
  List.iteri
    (fun i w ->
      if i = 0
      then (
        Buffer.add_string b w;
        column := indent + String.length w)
      else if !column + 1 + String.length w <= R.width
      then (
        Buffer.add_char b ' ';
        Buffer.add_string b w;
        column := !column + 1 + String.length w)
      else (
        Buffer.add_string b "\n   ";
        Buffer.add_string b w;
        column := indent + 3 + String.length w))
    (List.filter (fun w -> w <> "") (String.split_on_char ' ' words));
  Buffer.contents b

let comment_fill = comment_fill_at 0

let rec iter_ty (f : name -> unit) (t : ty) =
  match t with
  | Tvar _ | Tother _ | Tvariant _ -> ()
  | Tarrow (_, a, b) ->
    iter_ty f a;
    iter_ty f b
  | Ttuple l -> List.iter (fun (_, t) -> iter_ty f t) l
  | Tconstr (n, args) | Tabbreviation_of_function (n, args, _) ->
    f n;
    List.iter (iter_ty f) args

let rec iter_pattern (f : pattern -> unit) (p : pattern) =
  f p;
  match p.p_desc with
  | Pany | Pvar _ | Pconstant _ | Pother _ -> ()
  | Palias (q, _, _) | Pexception q -> iter_pattern f q
  | Ptuple l -> List.iter (fun (_, q) -> iter_pattern f q) l
  | Pconstruct (_, l) -> List.iter (iter_pattern f) l
  | Precord (l, _) -> List.iter (fun (_, q) -> iter_pattern f q) l
  | Por (a, b) ->
    iter_pattern f a;
    iter_pattern f b

let rec iter_expression ~(pat : pattern -> unit) ~(exp : expression -> unit)
    (e : expression) =
  let go = iter_expression ~pat ~exp in
  let case (c : case) =
    iter_pattern pat c.c_pattern;
    Option.iter go c.c_guard;
    go c.c_body
  in
  exp e;
  match e.e_desc with
  | Ident _ | Constant _ | Format_string _ | Other _ -> ()
  | Let (_, bindings, body) ->
    List.iter
      (fun (b : binding) ->
        iter_pattern pat b.b_pattern;
        go b.b_expression)
      bindings;
    go body
  | Function (parameters, body) -> (
    List.iter
      (fun (p : parameter) ->
        iter_pattern pat p.a_pattern;
        Option.iter go p.a_default)
      parameters;
    match body with
    | Body b -> go b
    | Cases (cases, _, _) -> List.iter case cases)
  | Apply (f, args) ->
    go f;
    List.iter (fun (_, a) -> Option.iter go a) args
  | Match (s, cases, _) | Try (s, cases) ->
    go s;
    List.iter case cases
  | Tuple l -> List.iter (fun (_, e) -> go e) l
  | Construct (_, l) | Array l -> List.iter go l
  | Record (fields, base) ->
    List.iter (fun (_, e) -> Option.iter go e) fields;
    Option.iter go base
  | Field (r, _) -> go r
  | Setfield (r, _, v) ->
    go r;
    go v
  | Ifthenelse (c, a, b) ->
    go c;
    go a;
    Option.iter go b
  | Sequence (a, b) | While (a, b) ->
    go a;
    go b
  | Assert a | Lazy a | Open a | Coerce (a, _) | Let_module (_, a) -> go a

(* Can two instances of a type be one type (a variable of the one for anything
   of the other)? *)
let rec compatible (a : shape) (b : shape) : bool =
  match a, b with
  | Any, _ | _, Any -> true
  | Shape (h, l), Shape (k, m) ->
    h = k && List.length l = List.length m && List.for_all2 compatible l m

(* ---- expressions ----------------------------------------------------- *)

(* What is written before a term: the temporaries of the calls inside it ([let!
   tmpN := c in]), in the order in which OCaml evaluates them; a call that must
   stay where it is ([let* x := c in]); a mark. *)
type before =
  | Bang of int * R.term
  | Star of string * R.term
  | Amp of string * R.term  (** [let& x := v in], for a value used twice *)
  | Mark of string

type body =
  | Value of R.term  (** a value form: a term of type [T] *)
  | Computation of R.term  (** a term of type [M T] *)

type result =
  { before : before list;
    body : body
  }

let counter = ref 0

let fresh () =
  incr counter;
  !counter

let value v = { before = []; body = Value v }

let computation c = { before = []; body = Computation c }

(* [in_place]: see below, where it is defined (it makes up names). *)
let in_place_of : (R.term -> R.term) ref = ref (fun t -> t)

let wrap (before : before list) (k : R.term) : R.term =
  !in_place_of
    (List.fold_right
       (fun b k ->
         match b with
         | Bang (id, c) -> R.Let_bang (id, c, k)
         | Star (x, c) -> R.Let_star (R.Pvar x, c, k)
         | Amp (x, v) -> R.Let_amp (x, v, k)
         | Mark c -> R.Marked (c, k))
       before k)

(* A value at the end of a computation is [ret v] (GUIDE.md, section 2). Where
   the value is an [if] or a [match], which is the source's own choice of what
   the function answers, the [ret] stands at the end of each branch, [if c then
   ret a else ret b], and not around the whole: the text keeps the branches of
   the source. An [if] or a [match] that is a part of a value (an argument, an
   operand) stays where it is. *)
let rec ret_at_the_ends (v : R.term) : R.term =
  match v with
  | R.If (c, a, b) -> R.If (c, ret_at_the_ends a, ret_at_the_ends b)
  | R.Match (ts, cases) ->
    R.Match (ts, List.map (fun (p, b) -> p, ret_at_the_ends b) cases)
  | _ -> R.Ret v

(* The computation that a result is. *)
let finish (r : result) : R.term =
  wrap r.before
    (match r.body with Value v -> ret_at_the_ends v | Computation c -> c)

(* The result as a value: a call gets a temporary. *)
let as_value (r : result) : before list * R.term =
  match r.body with
  | Value v -> r.before, v
  | Computation c ->
    let id = fresh () in
    r.before @ [Bang (id, c)], R.Tmp id

(* A term with a name in the place of a temporary. *)
let rec rename_tmp (id : int) (x : string) (t : R.term) : R.term =
  let go = rename_tmp id x in
  match t with
  | R.Tmp i when i = id -> R.Name x
  | R.Tmp _ | R.Name _ | R.Literal _ | R.String _ -> t
  | R.App (f, args) -> R.App (go f, List.map (fun (l, a) -> l, go a) args)
  | R.Infix (op, a, b) -> R.Infix (op, go a, go b)
  | R.Fun (binders, b) -> R.Fun (binders, go b)
  | R.Ret a -> R.Ret (go a)
  | R.Let_star (p, a, b) -> R.Let_star (p, go a, go b)
  | R.Let_amp (n, a, b) -> R.Let_amp (n, go a, go b)
  | R.Let_bang (i, a, b) -> R.Let_bang (i, go a, go b)
  | R.Seq (a, b) -> R.Seq (go a, go b)
  | R.If (a, b, c) -> R.If (go a, go b, go c)
  | R.Match (ts, cases) ->
    R.Match (List.map go ts, List.map (fun (ps, b) -> ps, go b) cases)
  | R.Tuple l -> R.Tuple (List.map go l)
  | R.Record l -> R.Record (List.map (fun (f, a) -> f, go a) l)
  | R.Field (a, f) -> R.Field (go a, f)
  | R.List l -> R.List (List.map go l)
  | R.Typed (a, ty) -> R.Typed (go a, ty)
  | R.Let_fix (n, binders, ty, a, b) -> R.Let_fix (n, binders, ty, go a, go b)
  | R.Let_fuel a -> R.Let_fuel (go a)
  | R.Recursive a -> R.Recursive (go a)
  | R.Marked (m, a) -> R.Marked (m, go a)

(* The names that a pattern of Rocq binds. *)
let rec names_of_pattern (p : R.pattern) : string list =
  match p with
  | R.Pany | R.Pliteral _ -> []
  | R.Pvar x -> [x]
  | R.Pconstr (_, l) -> List.concat_map names_of_pattern l
  | R.Pinfix (_, a, b) | R.Ppair (a, b) ->
    names_of_pattern a @ names_of_pattern b
  | R.Precord l -> List.concat_map (fun (_, p) -> names_of_pattern p) l
  | R.Palias (p, x) -> x :: names_of_pattern p
  | R.Por l -> List.concat_map names_of_pattern l
  | R.Ptyped (p, _) -> names_of_pattern p

(* A term with a temporary in the place of a name, where the name is free: not
   under a binder of that name. *)
let rec rename_name (x : string) (id : int) (t : R.term) : R.term =
  let go = rename_name x id in
  let binds (p : R.pattern) = List.mem x (names_of_pattern p) in
  let under (binders : R.binder list) =
    List.exists (fun (b : R.binder) -> binds b.b_pattern) binders
  in
  match t with
  | R.Name y when y = x -> R.Tmp id
  | R.Tmp _ | R.Name _ | R.Literal _ | R.String _ -> t
  | R.App (f, args) -> R.App (go f, List.map (fun (l, a) -> l, go a) args)
  | R.Infix (op, a, b) -> R.Infix (op, go a, go b)
  | R.Fun (binders, b) -> if under binders then t else R.Fun (binders, go b)
  | R.Ret a -> R.Ret (go a)
  | R.Let_star (p, a, b) -> R.Let_star (p, go a, if binds p then b else go b)
  | R.Let_amp (n, a, b) -> R.Let_amp (n, go a, if n = x then b else go b)
  | R.Let_bang (i, a, b) -> R.Let_bang (i, go a, go b)
  | R.Seq (a, b) -> R.Seq (go a, go b)
  | R.If (a, b, c) -> R.If (go a, go b, go c)
  | R.Match (ts, cases) ->
    R.Match
      ( List.map go ts,
        List.map
          (fun (ps, b) -> ps, if List.exists binds ps then b else go b)
          cases )
  | R.Tuple l -> R.Tuple (List.map go l)
  | R.Record l -> R.Record (List.map (fun (f, a) -> f, go a) l)
  | R.Field (a, f) -> R.Field (go a, f)
  | R.List l -> R.List (List.map go l)
  | R.Typed (a, ty) -> R.Typed (go a, ty)
  | R.Let_fix (n, binders, ty, a, b) ->
    if n = x
    then t
    else R.Let_fix (n, binders, ty, (if under binders then a else go a), go b)
  | R.Let_fuel a -> R.Let_fuel (go a)
  | R.Recursive a -> R.Recursive (go a)
  | R.Marked (m, a) -> R.Marked (m, go a)

(* The names that [held] has given in the definition that is being written. *)
let held_names : string list ref = ref []

(* The words of the file's source that can be names. A name that the tool makes
   up and that is none of them cannot hide a name of the file (a variable, a
   value of the top of the file, a name of another file that it uses), nor be
   hidden by one. *)
let source_words_of : (string * SS.t) option ref = ref None

(* The words of a text that can be names. *)
let words_of (text : string) : SS.t =
  let words = ref SS.empty in
  let n = String.length text in
  let is_word c =
    match c with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
    | _ -> false
  in
  let i = ref 0 in
  while !i < n do
    if is_word text.[!i]
    then (
      let j = ref !i in
      while !j < n && is_word text.[!j] do
        incr j
      done;
      words := SS.add (String.sub text !i (!j - !i)) !words;
      i := !j)
    else incr i
  done;
  !words

let source_words () : SS.t =
  let text = (st ()).source_text in
  match !source_words_of with
  | Some (t, words) when t == text -> words
  | _ ->
    let words = words_of text in
    source_words_of := Some (text, words);
    words

let () = is_source_word := fun x -> SS.mem x (source_words ())

(* A name that the tool makes up for a value of its own ([given], [matched]):
   new among the names in scope, the names that it has made up before in the
   definition that is being written, and the words of the file. *)
let made_names : string list ref = ref []

(* The names of the binders that the tool has made up in the definition that is
   being written ([free_name]). *)
let binder_names_made : string list ref = ref []

let made_up (taken : SS.t) base =
  let words = source_words () in
  let rec free i =
    let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
    if
      SS.mem x taken || List.mem x !held_names || List.mem x !made_names
      || List.mem x !binder_names_made
      || SS.mem x words
    then free (i + 1)
    else x
  in
  let x = free 0 in
  made_names := x :: !made_names;
  x

(* How often a term has a temporary. *)
let rec tmp_count (id : int) (t : R.term) : int =
  let go = tmp_count id in
  let sum l = List.fold_left (fun n a -> n + go a) 0 l in
  match t with
  | R.Tmp i -> if i = id then 1 else 0
  | R.Name _ | R.Literal _ | R.String _ -> 0
  | R.App (f, args) -> go f + sum (List.map snd args)
  | R.Infix (_, a, b) | R.Seq (a, b) -> go a + go b
  | R.Fun (_, b)
  | R.Ret b
  | R.Typed (b, _)
  | R.Let_fuel b
  | R.Recursive b
  | R.Marked (_, b) ->
    go b
  | R.Let_star (_, a, b)
  | R.Let_amp (_, a, b)
  | R.Let_bang (_, a, b)
  | R.Let_fix (_, _, _, a, b) ->
    go a + go b
  | R.If (a, b, c) -> go a + go b + go c
  | R.Match (ts, cases) -> sum ts + sum (List.map snd cases)
  | R.Tuple l | R.List l -> sum l
  | R.Record l -> sum (List.map snd l)
  | R.Field (a, _) -> go a

(* How many times a term has a name (a binder of the same name inside the term
   is not looked at: the count may be too large, not too small). *)
let rec name_count (x : string) (t : R.term) : int =
  let go = name_count x in
  let sum l = List.fold_left (fun n a -> n + go a) 0 l in
  match t with
  | R.Name y -> if y = x then 1 else 0
  | R.Tmp _ | R.Literal _ | R.String _ -> 0
  | R.App (f, args) -> go f + sum (List.map snd args)
  | R.Infix (_, a, b) | R.Seq (a, b) -> go a + go b
  | R.Fun (_, b)
  | R.Ret b
  | R.Typed (b, _)
  | R.Let_fuel b
  | R.Recursive b
  | R.Marked (_, b) ->
    go b
  | R.Let_star (_, a, b)
  | R.Let_amp (_, a, b)
  | R.Let_bang (_, a, b)
  | R.Let_fix (_, _, _, a, b) ->
    go a + go b
  | R.If (a, b, c) -> go a + go b + go c
  | R.Match (ts, cases) -> sum ts + sum (List.map snd cases)
  | R.Tuple l | R.List l -> sum l
  | R.Record l -> sum (List.map snd l)
  | R.Field (a, _) -> go a

(* The local functions that stand for a case which two places reach (the
   function [share] of [cases_] makes them): their names. *)
let shared_functions : SS.t ref = ref SS.empty

(* Such a function is written before the match. It runs nothing where it is
   written, so it stands before what binds the value that is matched, and no
   [let&] stands between a [let!] of that value and the match that uses it: a
   [tmpN] is used by the expression that follows its [let!] directly (GUIDE.md,
   section 2). It is put first only if it names nothing that those bindings
   bind. *)
let functions_first (before : before list) : before list =
  let is_function = function
    | Amp (x, R.Fun _) -> SS.mem x !shared_functions
    | _ -> false
  in
  let functions, others = List.partition is_function before in
  let independent =
    List.for_all
      (function
        | Amp (_, f) ->
          List.for_all
            (function
              | Bang (id, _) -> tmp_count id f = 0
              | Star (x, _) | Amp (x, _) -> name_count x f = 0
              | Mark _ -> true)
            others
        | _ -> true)
      functions
  in
  if functions <> [] && independent then functions @ others else before

(* A CALL THAT [let!] BINDS RUNS WHERE ITS TEMPORARY IS USED: Rocq's extraction
   puts it there, and where the temporary is not used the call is gone
   (GUIDE.md, section 7, problem 1: "a [tmpN] is used exactly once, by the
   expression that follows its [let!] directly"). So a [let!] is right only
   where what follows it BEGINS with the use of its temporary, once, at a place
   that OCaml evaluates there and on every path: - no step that stays and runs
   something (a [let*], a [e ;;]) stands between the [let!] and the use: in the
   extracted OCaml that step would run BEFORE the call, and in the real monad
   after it; - the use is under no [fun] (the call would run at each call of the
   function, or never), in no branch (it would run on that path only), not the
   argument of a function that is written out and applied (the extraction drops
   an argument that such a function does not use), not the second part of [&&]
   and [||]; - where the use is what a match looks at, Rocq's match must look at
   it FIRST: it is the first of the values that are matched, and one case at
   least has a pattern for it that is no variable and no [_]. (Rocq compiles a
   match on several values column by column from the first; a value whose
   patterns are all variables is not looked at, and one that is not the first is
   looked at only on some paths.) Every other [let!] becomes a [let*] under a
   name, which stays in place in both builds and runs the call there. The steps
   after it are looked at first: one of them that becomes a [let*] can overtake
   this one. *)
let rec in_place (t : R.term) : R.term =
  let uses id (u : R.term) = tmp_count id u > 0 in
  (* does a step that stays stand between the [let!] of [id] and its use? *)
  let rec overtaken id (k : R.term) =
    match k with
    | R.Let_bang (_, c, k) -> (not (uses id c)) && overtaken id k
    | R.Let_amp (_, v, k) -> (not (uses id v)) && overtaken id k
    | R.Marked (_, k) -> overtaken id k
    | R.Let_star (_, c, _) | R.Seq (c, _) -> not (uses id c)
    | _ -> false
  in
  let consumed id (k : R.term) : bool =
    let uses = uses id in
    (* a term that OCaml evaluates whole where it stands, with the temporary
       under no [fun], no branch and no step *)
    let rec plain (u : R.term) : bool =
      match u with
      | R.Tmp _ | R.Name _ | R.Literal _ | R.String _ -> true
      | R.App (R.Fun ([{ R.b_pattern = R.Pvar x; _ }], body), [(_, R.Tmp i)])
        when i = id ->
        (* a function that is written out and applied to the temporary: the
           extraction puts the argument where the body uses the parameter, so
           the body must begin with that use: no other call of the body may run
           before it *)
        first_step (rename_name x id body)
      | R.App (R.Fun _, _) -> not (uses u)
      | R.App (R.Name ("or_else" | "and_then"), [(_, a); (_, b)]) ->
        plain a && not (uses b)
      | R.App (f, args) -> plain f && List.for_all (fun (_, a) -> plain a) args
      | R.Infix (("&&" | "||"), a, b) -> plain a && not (uses b)
      | R.Infix (_, a, b) -> plain a && plain b
      | R.Ret a | R.Typed (a, _) | R.Field (a, _) -> plain a
      | R.Tuple l | R.List l -> List.for_all plain l
      | R.Record l -> List.for_all (fun (_, a) -> plain a) l
      | R.If (c, a, b) -> plain c && (not (uses a)) && not (uses b)
      | R.Match (ts, cases) -> (
        (not (uses u))
        ||
        match ts with
        | t :: rest ->
          plain t
          && (not (List.exists uses rest))
          && (not (List.exists (fun (_, b) -> uses b) cases))
          && List.exists
               (fun (ps, _) -> match ps with p :: _ -> looks p | [] -> false)
               cases
        | [] -> false)
      | R.Fun _ | R.Let_star _ | R.Let_amp _ | R.Let_bang _ | R.Seq _
      | R.Let_fix _ | R.Let_fuel _ | R.Recursive _ | R.Marked _ ->
        not (uses u)
    (* does Rocq's match look at a value that has this pattern? *)
    and looks (p : R.pattern) =
      match p with
      | R.Pany | R.Pvar _ -> false
      | R.Palias (p, _) | R.Ptyped (p, _) -> looks p
      | R.Por l -> List.exists looks l
      | R.Pconstr _ | R.Pinfix _ | R.Ppair _ | R.Precord _ | R.Pliteral _ ->
        true
    and whole u = tmp_count id u = 1 && plain u
    and first_step (k : R.term) : bool =
      match k with
      | R.Let_bang (_, c, k') -> uses c && at_head c && not (uses k')
      | R.Let_amp (_, v, k') ->
        if uses v then whole v && not (uses k') else first_step k'
      | R.Marked (_, k') | R.Typed (k', _) | R.Let_fuel k' | R.Recursive k' ->
        first_step k'
      | _ -> at_head k
    and at_head (k : R.term) : bool =
      match k with
      | R.Let_bang (_, c, k') ->
        if uses c then at_head c && not (uses k') else at_head k'
      | R.Let_amp (_, v, k') ->
        if uses v then whole v && not (uses k') else at_head k'
      | R.Let_star (_, c, k') | R.Seq (c, k') -> at_head c && not (uses k')
      | R.Marked (_, k') | R.Let_fuel k' | R.Recursive k' | R.Typed (k', _) ->
        at_head k'
      | R.Fun _ -> false
      | R.Let_fix (_, _, _, a, b) -> (not (uses a)) && at_head b
      | R.If _ | R.Match _ | R.App _ | R.Infix _ | R.Ret _ | R.Tuple _
      | R.Record _ | R.Field _ | R.List _ | R.Tmp _ | R.Name _ | R.Literal _
      | R.String _ ->
        whole k
    in
    at_head k
  in
  (* THE ORDER. The calls of the [let!] steps that stay run, in the extracted
     OCaml, in the order in which OCaml evaluates the places of their
     temporaries; in the real monad they run in the order of the steps. The
     rules that write the steps put them in OCaml's order. That is held here
     against the term itself: the temporaries of [u] in the order in which OCaml
     evaluates them (the arguments of an application, the parts of a tuple, of a
     list, of a record and of an operator: the last first; the value of a match,
     the test of an [if]), a temporary that a [let!] of [u] binds after what its
     own call evaluates. A [let!] whose call is not the first of these, among
     its own and those of the steps after it, becomes a [let*] too. *)
  let rec order (inner : (int * int list) list) (u : R.term) : int list =
    let go = order inner in
    let last_first l = List.concat_map go (List.rev l) in
    match u with
    | R.Tmp i -> (
      match List.assoc_opt i inner with
      | Some before -> before @ [i]
      | None -> [i])
    | R.Name _ | R.Literal _ | R.String _ | R.Fun _ | R.Match ([], _) -> []
    | R.App (R.Name ("or_else" | "and_then"), (_, a) :: _) -> go a
    | R.App (f, args) -> last_first (List.map snd args) @ go f
    | R.Infix (("&&" | "||"), a, _) -> go a
    | R.Infix (_, a, b) -> go b @ go a
    | R.Tuple l | R.List l -> last_first l
    | R.Record l -> last_first (List.map snd l)
    | R.Ret a
    | R.Typed (a, _)
    | R.Field (a, _)
    | R.Marked (_, a)
    | R.Let_fuel a
    | R.Recursive a ->
      go a
    | R.If (c, _, _) -> go c
    | R.Match (t :: _, _) -> go t
    | R.Let_bang (j, c, k) -> order ((j, go c) :: inner) k
    | R.Let_amp (_, v, k) -> go v @ go k
    | R.Let_star (_, c, _) | R.Seq (c, _) -> go c
    | R.Let_fix (_, _, _, _, b) -> go b
  in
  (* the temporaries that the [let!] steps of a term bind *)
  let rec bound (u : R.term) : int list =
    let all l = List.concat_map bound l in
    match u with
    | R.Let_bang (j, c, k) -> (j :: bound c) @ bound k
    | R.Tmp _ | R.Name _ | R.Literal _ | R.String _ -> []
    | R.App (f, args) -> bound f @ all (List.map snd args)
    | R.Infix (_, a, b) | R.Seq (a, b) -> bound a @ bound b
    | R.Fun (_, b)
    | R.Ret b
    | R.Typed (b, _)
    | R.Let_fuel b
    | R.Recursive b
    | R.Marked (_, b)
    | R.Field (b, _) ->
      bound b
    | R.Let_star (_, a, b) | R.Let_amp (_, a, b) | R.Let_fix (_, _, _, a, b) ->
      bound a @ bound b
    | R.If (a, b, c) -> bound a @ bound b @ bound c
    | R.Match (ts, cases) -> all ts @ all (List.map snd cases)
    | R.Tuple l | R.List l -> all l
    | R.Record l -> all (List.map snd l)
  in
  let first id (k : R.term) : bool =
    let after = bound k in
    match List.filter (fun i -> i = id || List.mem i after) (order [] k) with
    | i :: _ -> i = id
    | [] -> false
  in
  match t with
  | R.Let_bang (id, c, k) ->
    let k = in_place k in
    if overtaken id k || (not (consumed id k)) || not (first id k)
    then
      let x = made_up SS.empty "early" in
      R.Let_star (R.Pvar x, c, rename_tmp id x k)
    else R.Let_bang (id, c, k)
  | R.Let_star (p, c, k) -> R.Let_star (p, c, in_place k)
  | R.Let_amp (n, v, k) -> R.Let_amp (n, v, in_place k)
  | R.Seq (a, b) -> R.Seq (a, in_place b)
  | R.Marked (m, k) -> R.Marked (m, in_place k)
  | _ -> t

let () = in_place_of := in_place

(* Values that a [fun] of Rocq then holds (the arguments that a call gives where
   it leaves others out). A call among them runs once, where the function is
   made, and its result has a NAME, by [let*]: a temporary of [let!] would let
   Rocq's extraction put the call back inside the function, where it would run
   each time the function is called (GUIDE.md, section 7, problem 1). [taken]:
   the names in use. (Where the function that holds them becomes the body of the
   function around it, [answered] makes them temporaries again: there the call
   and its use stand in one function.) *)
let held (taken : SS.t) ((before, vs) : before list * R.term list) :
    before list * R.term list =
  let used = ref taken in
  List.fold_left
    (fun (before, vs) (item : before) ->
      match item with
      | Bang (id, t) when List.exists (fun v -> rename_tmp id "" v <> v) vs ->
        (* a name that nothing in scope has, that [held] has not given before in
           this definition (two functions that are made side by side each hold
           their own), and that the file does not have anywhere: [answered] then
           puts a temporary in its place without looking at the binders *)
        let x = made_up !used "given" in
        used := SS.add x !used;
        held_names := x :: !held_names;
        before @ [Star (x, t)], List.map (rename_tmp id x) vs
      | _ -> before @ [item], vs)
    ([], vs) before

let is_plain_value (r : result) =
  r.before = [] && match r.body with Value _ -> true | Computation _ -> false

let plain_value (r : result) =
  match r.body with Value v -> v | Computation _ -> assert false

let use_fuel (ctx : context) = if not ctx.has_fuel then ctx.uses_fuel := true

let lines_of_loc (l : loc) =
  if l.line = l.last_line
  then string_of_int l.line
  else Printf.sprintf "%d-%d" l.line l.last_line

let no_label v : label * R.term = Nolabel, v

let call name (args : R.term list) = R.App (R.Name name, List.map no_label args)

let fun_unit body =
  R.Fun ([{ R.b_pattern = R.Pany; b_type = None; b_label = Nolabel }], body)

let source_text (l : loc) =
  let s = (st ()).source_text in
  if
    l.start_char >= 0
    && l.end_char <= String.length s
    && l.start_char <= l.end_char
  then String.sub s l.start_char (l.end_char - l.start_char)
  else ""

(* THE TOKENS OF THE SOURCE. Where the tool must read the text of the source
   (the typed tree does not have what it needs: an operator that the type
   checker has taken away, the brace and the [with] of a record update, the [=]
   of a type's definition), it reads it through the compiler's own lexer, the
   lexer of the OCaml whose typed tree it reads: the whole file once, from its
   first byte, and then the tokens by the places of their bytes. No comment is a
   token. The tool has no reading of OCaml's text of its own: a comment, a
   string, a character or a quoted string is what the lexer says it is. A file
   that the lexer refuses is refused. *)
type token =
  { t_start : int;  (** the place of its first byte *)
    t_end : int;  (** the place after its last byte *)
    t_token : Parser.token
  }

let lex_source (text : string) : token array =
  let lexbuf = Lexing.from_string text in
  let warnings = !Lexer.print_warnings in
  Lexer.print_warnings := false;
  Lexer.init ();
  let rec go acc =
    match Lexer.token_with_comments lexbuf with
    | Parser.EOF -> List.rev acc
    (* a comment is no token here, nor is the end of a line *)
    | Parser.COMMENT _ | Parser.DOCSTRING _ | Parser.EOL -> go acc
    | t ->
      go
        ({ t_start = lexbuf.Lexing.lex_start_p.Lexing.pos_cnum;
           t_end = lexbuf.Lexing.lex_curr_p.Lexing.pos_cnum;
           t_token = t
         }
        :: acc)
  in
  match go [] with
  | l ->
    Lexer.print_warnings := warnings;
    let tokens = Array.of_list l in
    (* the tokens are in the order of the file and none is inside another *)
    Array.iteri
      (fun i t ->
        if
          t.t_start < 0
          || t.t_end > String.length text
          || t.t_start >= t.t_end
          || (i > 0 && tokens.(i - 1).t_end > t.t_start)
        then
          raise
            (Refused
               "the compiler's lexer gives tokens of the file that are not in \
                the order of its bytes"))
      tokens;
    tokens
  | exception _ ->
    Lexer.print_warnings := warnings;
    raise (Refused "the compiler's lexer does not read the file")

let source_tokens_of : (string * token array) option ref = ref None

let source_tokens () : token array =
  let text = (st ()).source_text in
  match !source_tokens_of with
  | Some (t, tokens) when t == text -> tokens
  | _ ->
    let tokens = lex_source text in
    source_tokens_of := Some (text, tokens);
    tokens

(* The tokens that stand, whole, between two places of the source. *)
let tokens_between (first : int) (second : int) : token list =
  let tokens = source_tokens () in
  let n = Array.length tokens in
  (* the first token that begins at [first] or after it *)
  let rec search a b =
    if a >= b
    then a
    else
      let m = (a + b) / 2 in
      if tokens.(m).t_start < first then search (m + 1) b else search a m
  in
  let rec take i acc =
    if i < n && tokens.(i).t_end <= second
    then take (i + 1) (tokens.(i) :: acc)
    else List.rev acc
  in
  take (search 0 n) []

let token_text (t : token) : string =
  String.sub (st ()).source_text t.t_start (t.t_end - t.t_start)

(* A comment of the donor as it stands in the Rocq file: the donor's characters;
   the lines after the first lose the indentation that the comment has in the
   donor. A comment that begins CR is left out (GUIDE.md, section 1). *)
let comment_rocq (l : loc) : string option =
  let text = source_text l in
  let n = String.length text in
  if n < 4
  then None
  else
    let inner = String.trim (String.sub text 2 (n - 4)) in
    let rec skip i =
      if i < String.length inner && (inner.[i] = '*' || inner.[i] = ' ')
      then skip (i + 1)
      else i
    in
    let i = skip 0 in
    let begins w =
      let k = String.length w in
      String.length inner >= i + k
      && String.sub inner i k = w
      && (String.length inner = i + k
         ||
         match inner.[i + k] with
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> false
         | _ -> true)
    in
    if begins "CR" || begins "XCR"
    then None
    else
      let source = (st ()).source_text in
      let column =
        match String.rindex_from_opt source (max 0 (l.start_char - 1)) '\n' with
        | Some i when l.start_char > 0 -> l.start_char - i - 1
        | _ -> l.start_char
      in
      let lines = String.split_on_char '\n' text in
      let strip line =
        let rec go i =
          if i < column && i < String.length line && line.[i] = ' '
          then go (i + 1)
          else i
        in
        let i = go 0 in
        String.sub line i (String.length line - i)
      in
      match lines with
      | [] -> None
      | first :: rest ->
        Some (String.concat "\n" (first :: List.map strip rest))

(* The comments of the donor that end before the character [upto] and are not
   written yet: they are taken off the list. *)
let take_comments (upto : int) : string list =
  let s = st () in
  let taken, rest =
    List.partition (fun (_, (l : loc)) -> l.end_char <= upto) s.comments
  in
  s.comments <- rest;
  List.filter_map (fun (_, l) -> comment_rocq l) taken

let marks_before (l : loc) : before list =
  List.map (fun c -> Mark c) (take_comments l.start_char)

let with_marks (marks : before list) (r : result) : result =
  if marks = [] then r else { r with before = marks @ r.before }

(* An integer literal: 0 and 1 as they are, the kit's [i2] .. [i16], else a
   named constant of the file with the compiler's own text (GUIDE.md, section
   2). *)
let integer ~(taken : string -> bool) (l : loc) (n : int) : R.term =
  (* the number is written as a NAME: not where something of the file has that
     name. [taken]: a name of the definition, or a value of the file that is in
     scope there (of this level or of one around it: a module of the file does
     not hide the values before it). *)
  let hidden name =
    unported l
      (Printf.sprintf
         "the number %d, which is written %s, where the file has that name" n
         name)
  in
  match n with
  | 0 | 1 -> R.Literal (string_of_int n)
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 16 ->
    let name = Printf.sprintf "i%d" n in
    if taken name || SS.mem name (st ()).top_names then hidden name;
    R.Name name
  | _ ->
    let s = st () in
    let text =
      let t = String.trim (source_text l) in
      if try int_of_string t = n with _ -> false then t else string_of_int n
    in
    let name =
      "i"
      ^ String.concat ""
          (List.map
             (fun c ->
               match c with
               | '-' -> "m"
               | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> String.make 1 c
               | _ -> "")
             (List.init (String.length text) (String.get text)))
    in
    let ocaml = if n < 0 then "(" ^ text ^ ")" else text in
    let rocq = if n < 0 then Printf.sprintf "(%d)" n else string_of_int n in
    if taken name then hidden name;
    if not (List.exists (fun (x, _, _) -> x = name) s.constants)
    then (
      if SS.mem name s.top_names then hidden name;
      s.constants <- s.constants @ [name, rocq, ocaml];
      s.top_names <- SS.add name s.top_names;
      s.pending
        <- s.pending
           @ [ R.Sentence
                 (Printf.sprintf
                    "Definition %s : int := %s.\n\
                     Extract Inlined Constant %s => %s."
                    name rocq name (R.quote ocaml)) ]);
    R.Name name

let kit_operators =
  [ "+";
    "-";
    "*";
    "~-";
    "succ";
    "pred";
    "min";
    "max";
    "=";
    "<>";
    "<";
    "<=";
    ">";
    ">=";
    "compare";
    "==";
    "!=";
    "not";
    "&&";
    "||";
    "fst";
    "snd";
    "@";
    "ref";
    "!";
    ":=";
    "ignore";
    "raise";
    "/";
    "mod";
    "|>";
    "@@";
    "^" ]

let exception_rocq l (n : name) : string =
  match n.resolved with
  | Predef (("Not_found" | "Division_by_zero") as s)
  | Global ["Stdlib"; (("Not_found" | "Division_by_zero") as s)] ->
    (* the kit has them *)
    s
  | Global ["Misc"; "Fatal_error"] -> "Fatal_error"
  | Predef s -> (
    match Tables.find "exception" ["Stdlib"; s] with
    | row :: _ -> rocq_name ~written:n.written ~comps:["Stdlib"; s] row
    | [] -> unported l ("the exception " ^ s ^ ", which decl/ does not declare")
    )
  | Global comps -> (
    match Tables.find "exception" comps with
    | row :: _ -> rocq_name ~written:n.written ~comps row
    | [] ->
      unported l
        ("the exception " ^ Tables.ocaml_name comps
       ^ ", which decl/ does not declare"))
  | Local (name, key) -> (
    match List.assoc_opt key (st ()).exceptions with
    | Some rocq -> rocq
    | None -> unported l ("the exception " ^ name ^ " of the file"))
  | In_file (path, name) -> (
    let s = st () in
    match List.assoc_opt (path, name) s.in_file_exceptions with
    | Some (key, qualifier) -> (
      match List.assoc_opt key s.exceptions with
      | Some rocq -> qualifier ^ rocq
      | None -> unported l ("the exception " ^ name ^ " of a module of the file")
      )
    | None -> unported l ("the exception " ^ name ^ " of a module of the file"))

(* The type of a function after [n] of its arguments. *)
(* ---- which values the cases of a match take ---------------------------- *)

(* A pattern that the test below cannot read. *)
exception Not_read

(* The head of a pattern: nothing (it takes every value), two alternatives, or a
   constructor (its key, the patterns of its parts, and every key of its type if
   they are known). *)
type pattern_head =
  | Every
  | Either of pattern * pattern
  | Head of string * pattern list * string list option

let any_pattern (like : pattern) : pattern = { like with p_desc = Pany }

let rec pattern_head (p : pattern) : pattern_head =
  match p.p_desc with
  | Pany | Pvar _ -> Every
  | Palias (p, _, _) -> pattern_head p
  | Por (a, b) -> Either (a, b)
  | Pconstruct (c, args) -> Head (c.c_name, args, Some c.c_all)
  | Ptuple parts -> Head ("(tuple)", List.map snd parts, Some ["(tuple)"])
  | Precord ((((f : field), _) :: _ as fields), _) ->
    Head
      ( "(record)",
        List.map
          (fun name ->
            match
              List.find_opt (fun ((f : field), _) -> f.f_name = name) fields
            with
            | Some (_, p) -> p
            | None -> any_pattern p)
          f.f_all,
        Some ["(record)"] )
  | Pconstant (Int n) -> Head ("int " ^ string_of_int n, [], None)
  | Pconstant (Char c) -> Head ("char " ^ String.make 1 c, [], None)
  | Pconstant (String s) -> Head ("string " ^ s, [], None)
  | Pconstant (Float s) -> Head ("float " ^ s, [], None)
  | Precord ([], _) | Pconstant (Other_number _) | Pexception _ | Pother _ ->
    raise Not_read

(* The rows whose first pattern can have the constructor [key], without it. *)
let rec rows_of_head key arity (rows : pattern list list) : pattern list list =
  List.concat_map
    (fun (row : pattern list) ->
      match row with
      | [] -> []
      | p :: rest -> (
        match pattern_head p with
        | Every -> [List.init arity (fun _ -> any_pattern p) @ rest]
        | Either (a, b) -> rows_of_head key arity [a :: rest; b :: rest]
        | Head (k, args, _) ->
          if String.equal k key && List.length args = arity
          then [args @ rest]
          else []))
    rows

(* The rows whose first pattern takes every value, without it. *)
let rec rows_of_every (rows : pattern list list) : pattern list list =
  List.concat_map
    (fun (row : pattern list) ->
      match row with
      | [] -> []
      | p :: rest -> (
        match pattern_head p with
        | Every -> [rest]
        | Either (a, b) -> rows_of_every [a :: rest; b :: rest]
        | Head _ -> []))
    rows

(* The constructors at the head of the first patterns of the rows. *)
let rec heads_of_rows (rows : pattern list list) :
    (string * int * string list option) list =
  List.concat_map
    (fun (row : pattern list) ->
      match row with
      | [] -> []
      | p :: rest -> (
        match pattern_head p with
        | Every -> []
        | Either (a, b) -> heads_of_rows [a :: rest; b :: rest]
        | Head (k, args, all) -> [k, List.length args, all]))
    rows

(* Is there a value that the patterns [q] take and that no row takes? (The usual
   test of whether a pattern is useful: the algorithm of Maranget's "Warnings for
   pattern matching", which typing/parmatch.ml also follows; a comparison found
   no matching implementation text in typing/parmatch.ml.) *)
(* CR mshinwell: the writer of this test does not remember whether typing/parmatch.ml or the paper was open when it was written. A comparison of lines of 22 or more characters and of function names found nothing shared with parmatch.ml; that does not show where the code came from. Is the notice above right for it? *)
let rec useful (rows : pattern list list) (q : pattern list) : bool =
  match q with
  | [] -> rows = []
  | q1 :: qs -> (
    match pattern_head q1 with
    | Either (a, b) -> useful rows (a :: qs) || useful rows (b :: qs)
    | Head (key, args, _) ->
      useful (rows_of_head key (List.length args) rows) (args @ qs)
    | Every ->
      let heads = heads_of_rows rows in
      let complete =
        List.exists
          (fun (_, _, all) ->
            match all with
            | Some all ->
              List.for_all
                (fun k ->
                  List.exists (fun (k', _, _) -> String.equal k k') heads)
                all
            | None -> false)
          heads
      in
      if complete
      then
        List.exists
          (fun (key, arity, _) ->
            useful
              (rows_of_head key arity rows)
              (List.init arity (fun _ -> any_pattern q1) @ qs))
          (List.sort_uniq compare
             (List.map (fun (k, n, _) -> k, n, None) heads))
      else useful (rows_of_every rows) qs)

(* What is left of a pattern after the rows: the alternatives of its top that
   take a value which no row and no alternative before takes. *)
let pattern_after (rows : pattern list list) (p : pattern) : pattern option =
  let rec alternatives (p : pattern) =
    match p.p_desc with
    | Por (a, b) -> alternatives a @ alternatives b
    | _ -> [p]
  in
  let all = alternatives p in
  let _, kept =
    List.fold_left
      (fun (rows, kept) a ->
        if useful rows [a] then rows @ [[a]], kept @ [a] else rows, kept)
      (rows, []) all
  in
  if List.length kept = List.length all
  then Some p
  else
    match kept with
    | [] -> None
    | first :: more ->
      Some
        (List.fold_left
           (fun acc a -> { p with p_desc = Por (acc, a) })
           first more)

let rec peel n (t : ty) l : ty =
  if n = 0
  then t
  else
    match t with
    | Tarrow (_, _, b) -> peel (n - 1) b l
    | Tabbreviation_of_function (_, _, expansion) -> peel n expansion l
    | _ -> unported l "a function with more parameters than its type has arrows"

(* The parameters that a function literal has in Rocq (function_parts). *)
let rec count_parameters (e : expression) =
  match e.e_desc with
  | Function (ps, Body ({ e_desc = Function _; e_attributes = []; _ } as inner))
    ->
    List.length ps + count_parameters inner
  | Function (ps, Body _) -> List.length ps
  | Function (ps, Cases _) -> List.length ps + 1
  | _ -> 0

(* A name that no variable in scope has. *)
(* A name for a binder that the tool makes up (the parameter that a
   [function] has no name for, the argument that a call leaves out): new among
   the names in scope, the names that the tool has made up in the definition,
   and [also]. A value of the top of the file, or a name of another file that
   the file writes bare, is not among the names in scope: [ident] refuses to
   write such a name bare where a name in scope is the same ([visible]), and a
   binder whose scope is written BEFORE its name is chosen takes [also] the
   names of that text ([names_in]). *)
let free_name ?(also = []) (ctx : context) base =
  let rec free i =
    let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
    if
      SS.mem x ctx.names || List.mem x !held_names || List.mem x !made_names
      || List.mem x also
    then free (i + 1)
    else x
  in
  let x = free 0 in
  binder_names_made := x :: !binder_names_made;
  x

(* The names that a term of Rocq has: each name, its first part before a dot,
   and the fields that it reads. *)
let names_in (terms : R.term list) : string list =
  let found = ref [] in
  let add name =
    found := name :: !found;
    match String.index_opt name '.' with
    | Some i -> found := String.sub name 0 i :: !found
    | None -> ()
  in
  let rec go (t : R.term) =
    match t with
    | R.Name x -> add x
    | R.Tmp _ | R.Literal _ | R.String _ -> ()
    | R.App (f, args) ->
      go f;
      List.iter (fun (_, a) -> go a) args
    | R.Infix (_, a, b) | R.Seq (a, b) ->
      go a;
      go b
    | R.Fun (_, b)
    | R.Ret b
    | R.Typed (b, _)
    | R.Let_fuel b
    | R.Recursive b
    | R.Marked (_, b) ->
      go b
    | R.Let_star (_, a, b) | R.Let_amp (_, a, b) | R.Let_bang (_, a, b) ->
      go a;
      go b
    | R.If (a, b, c) ->
      go a;
      go b;
      go c
    | R.Match (ts, cases) ->
      List.iter go ts;
      List.iter (fun (_, b) -> go b) cases
    | R.Tuple l | R.List l -> List.iter go l
    | R.Record l -> List.iter (fun (_, a) -> go a) l
    | R.Field (a, f) ->
      go a;
      add f
    | R.Let_fix (_, _, _, a, b) ->
      go a;
      go b
  in
  List.iter go terms;
  !found

(* May a binder in scope have this name? A name of the definition (a variable of
   the file, a binder that the tool made up and gave to the scope), a name under
   which [record_values] bound a value, or any name that the tool has made up
   for a binder of the definition that is being written: for these two the scope
   is not known here, so the answer is yes for the whole definition. A bare name
   that the tool writes for something else (a value of the top of the file, a
   name of another file, a number, a function that the tool defines for a
   record) is refused where this says yes. *)
let may_be_bound (ctx : context) x =
  SS.mem x ctx.names || List.mem x !field_binders
  || List.mem x !binder_names_made

(* The bare name of a value of the file, where it is used. A name in scope in
   the definition (a variable, or a binder that the tool made up) that is the
   same would be taken for it in Rocq: the tool has no other way to write the
   value, and does not port the place. *)
let visible (ctx : context) l key rocq =
  if
    may_be_bound ctx rocq
    && (not (String.contains rocq '.'))
    && List.mem_assoc key !bound_at_the_top
  then
    unported l
      (Printf.sprintf
         "the value %s of the file, where a name of the definition is the same"
         rocq)
  else if List.mem_assoc key !bound_at_the_top
  then global rocq
  else rocq

(* A function that the tool defines at the top of the Rocq file for a record of
   the file (its maker, the getter and the setter of a mutable field), where it
   is called by its bare name: a name of the definition that is the same would
   be taken for it. *)
let helper (ctx : context) l name =
  if
    (not (String.contains name '.'))
    && (may_be_bound ctx name
       (* a value of the file that is in scope, of this level or of one around
          it or of a module of the file: a module of the file can define a value
          of this name after the tool's function *)
       || List.exists
            (fun ((_, b) : string * bound) -> b.rocq = name)
            !bound_at_the_top)
  then
    unported l
      (Printf.sprintf
         "%s, which the tool defines for a record of the file, where the file \
          or the definition has that name"
         name)
  else global name

(* A name of another file that the file writes bare (the file opens its module),
   as a value or at the head of an application: not where a name of the
   definition is the same. *)
let bare_global (ctx : context) l name =
  if (not (String.contains name '.')) && may_be_bound ctx name
  then
    unported l
      (Printf.sprintf
         "the value %s of another file, where a name of the definition is the \
          same"
         name)
  else global name

let key_counter = ref 0

(* The key of a binding that the donor does not have. *)
let fresh_key () =
  incr key_counter;
  Printf.sprintf "(the tool's binding %d)" !key_counter

(* The field that a projection of the file reads: by the file's name where a
   variable has the name of the field. *)
let projection_field (ctx : context) rocq =
  if String.contains rocq '.'
  then rocq
  else if SS.mem rocq ctx.names || List.mem rocq !field_binders
  then
    match List.find_opt (fun (_, r) -> r = rocq) (st ()).fields with
    | Some (key_and_field, _) -> (
      match String.rindex_opt key_and_field '.' with
      | Some i -> home (String.sub key_and_field 0 i) ^ rocq
      | None -> rocq)
    | None -> rocq
  else global rocq

(* The values of the file that are copied as the compiler's text (computed when
   the module starts) and that have a label in their type: the compiler's text
   takes its arguments under their labels, and a Rocq text gives them by place.
   A definition that names one is not ported. With the line of each. *)
let labelled_inits : (string * loc) list ref = ref []

let rec has_label (t : ty) =
  match t with
  | Tarrow (label, a, b) -> label <> Nolabel || has_label a || has_label b
  | Ttuple ts -> List.exists (fun (_, t) -> has_label t) ts
  | Tconstr (_, ts) -> List.exists has_label ts
  | Tabbreviation_of_function (_, ts, t) ->
    List.exists has_label ts || has_label t
  | Tvar _ | Tvariant _ | Tother _ -> false

let not_a_labelled_init key =
  match List.assoc_opt key !labelled_inits with
  | Some l ->
    unported l
      "a value that the compiler computes when the module starts and that \
       takes arguments under labels"
  | None -> ()

(* What the file binds to a name of its own, or of a module of its own: for the
   second, [rocq] has the modules before the name. *)
let lookup_bound (ctx : context) (r : resolved) : bound option =
  match r with
  | Local (_, key) ->
    not_a_labelled_init key;
    List.assoc_opt key ctx.bound
  | In_file (path, name) -> (
    match List.assoc_opt (path, name) (st ()).in_file_values with
    | Some (key, qualifier) ->
      not_a_labelled_init key;
      Option.map
        (fun (b : bound) -> { b with rocq = qualifier ^ b.rocq })
        (List.assoc_opt key ctx.bound)
    | None -> None)
  | Global _ | Predef _ -> None

(* Whether the binders of a function have their types written: those of a
   definition at the top always (a type that has no form leaves the definition
   as a gap); those of a function inside a definition where the type has a form.
   Rocq cannot always find them itself: a format string does not tie the type of
   an argument to its printer. *)
type annotate =
  | Always
  | If_it_can_be_written

(* Whether OCaml makes no suspension for [lazy e]. The compiler asks the node of
   the typed tree ([typing/typeopt.ml], [classify_lazy_argument]), and a
   coercion is no node of its own there: [lazy (x :> t)] is [lazy x] to it. *)
let rec lazy_without_suspension (e : expression) : bool =
  match e.e_desc with
  | Ident _ | Constant _ | Function _ | Construct (_, []) -> true
  | Coerce (inner, _) -> lazy_without_suspension inner
  | _ -> false

let rec expression (ctx : context) (e : expression) : result =
  let l = e.e_loc in
  List.iter
    (fun a -> loose ctx l (Printf.sprintf "the attribute [@%s] is not kept" a))
    e.e_attributes;
  match e.e_desc with
  | Ident (n, _) -> ident ctx l n
  | Constant (Int n) ->
    let v =
      integer
        ~taken:(fun x ->
          may_be_bound ctx x
          || List.exists
               (fun ((_, b) : string * bound) -> b.rocq = x)
               !bound_at_the_top)
        l n
    in
    value (match v with R.Name x -> R.Name (global x) | v -> v)
  | Constant (String s) -> value (R.String s)
  | Constant (Char _) -> unported l "a character constant"
  | Constant (Float _) -> unported l "a float constant"
  | Constant (Other_number k) -> unported l ("a constant of type " ^ k)
  | Format_string _ ->
    unported l "a format that is not given to a function of formats"
  | Let (false, [b], body) -> let_ ctx l b body
  | Let (false, _, _) -> unported l "let .. and .. in"
  | Let (true, [b], body) -> let_rec ctx l b body
  | Let (true, _, _) ->
    unported l "local functions that are defined together (let rec .. and ..)"
  | Function _ -> value (lambda ctx ~annotate:If_it_can_be_written e)
  | Apply (f, args) -> apply ctx e f args
  | Match (s, cases, _) -> match_ ctx l s cases
  | Try (b, cases) -> try_ ctx l b cases
  | Tuple parts when List.exists (fun (label, _) -> label <> None) parts ->
    let _, constructor =
      labelled_tuple l (List.map fst parts) (fun () ->
          List.map
            (fun (_, (e : expression)) -> rocq_type ctx e.e_loc e.e_type)
            parts)
    in
    let before, vs = values ctx (List.map snd parts) in
    { before; body = Value (call constructor vs) }
  | Tuple parts ->
    if List.length parts > 6 then unported l "a tuple of more than six";
    let before, vs = values ctx (List.map snd parts) in
    { before; body = Value (R.Tuple vs) }
  | Construct (c, args) -> construct ctx l c args
  | Record (fields, None) -> record ctx l fields
  | Record (fields, Some base) -> update ctx l fields base
  | Field (r, f) when f.f_mutable -> (
    (* the read of a mutable field of a record of the file: its getter, a
       computation *)
    match mutable_record f with
    | Some (_, _, qualifier) ->
      let before, v = as_value (expression ctx r) in
      { before;
        body =
          Computation (call (helper ctx l (qualifier ^ "get_" ^ f.f_name)) [v])
      }
    | None -> unported l "the read of a mutable field")
  | Setfield (r, f, v) -> (
    match mutable_record f with
    | Some (_, _, qualifier) ->
      (* OCaml evaluates the new value, then the record *)
      let before, vs = values ctx [r; v] in
      { before;
        body =
          Computation (call (helper ctx l (qualifier ^ "set_" ^ f.f_name)) vs)
      }
    | None -> unported l "the write of a field (r.f <- v)")
  | Field (r, f) -> (
    let whole =
      (* a field of an inline record that a pattern bound as a whole *)
      match r.e_desc with
      | Ident ({ resolved = Local _ as key; _ }, _) -> (
        match lookup_bound ctx key with
        | Some { kind = Inline_record variables; _ } ->
          Some (List.assoc_opt f.f_name variables)
        | _ -> None)
      | _ -> None
    in
    match whole, eliminator_of f with
    | Some (Some x), _ -> value (R.Name x)
    | Some None, _ -> unported l "a field that the inline record has not"
    | None, Some eliminator ->
      (* the type is abstract in decl/: the eliminator gives the field *)
      let before, v = as_value (expression ctx r) in
      let x = free_name ctx (sanitize f.f_name) in
      loose ctx l
        (Printf.sprintf
           "the type of the record is abstract in Rocq: its eliminator [%s] \
            stands for the reading of the field [%s]"
           eliminator f.f_name);
      { before;
        body =
          Computation
            (R.App
               ( R.Name (helper ctx l eliminator),
                 [ no_label v;
                   no_label
                     (R.Fun
                        ( List.map
                            (fun name ->
                              { R.b_pattern =
                                  (if name = f.f_name then R.Pvar x else R.Pany);
                                b_type = None;
                                b_label = Nolabel
                              })
                            f.f_all,
                          R.Ret (R.Name x) )) ] ))
      }
    | None, None -> (
      let before, v = as_value (expression ctx r) in
      match mutable_record f with
      | Some _ ->
        (* a field that does not change, of a record that has a mutable field:
           the record is abstract in Rocq, and the field is read by a function
           of its name, which is no projection *)
        { before; body = Value (call (field_rocq ~read:true ctx l f) [v]) }
      | None ->
        { before; body = Value (R.Field (v, field_rocq ~read:true ctx l f)) }))
  | Array [] -> value (R.Name "array_empty")
  | Array [x] ->
    let before, v = as_value (expression ctx x) in
    { before; body = Computation (call "array_singleton" [v]) }
  | Array _ -> unported l "an array literal of more than one element"
  | Ifthenelse (c, a, b) ->
    let before, vc = as_value (expression ctx c) in
    let marks = marks_before a.e_loc in
    let ra = with_marks marks (expression ctx a) in
    let rb =
      match b with
      | Some b ->
        let marks = marks_before b.e_loc in
        with_marks marks (expression ctx b)
      | None -> computation (R.Ret (R.Literal "tt"))
    in
    if is_plain_value ra && is_plain_value rb
    then { before; body = Value (R.If (vc, plain_value ra, plain_value rb)) }
    else { before; body = Computation (R.If (vc, finish ra, finish rb)) }
  | Sequence (a, b) ->
    let marks = marks_before l in
    (* [a; b] where the type of [a] is a variable (OCaml wants [unit] only where
       it knows the type): the kit's sequence is for [unit], so the result of
       [a] is bound and not looked at, which is the same thing *)
    let any = match a.e_type with Tvar _ -> true | _ -> false in
    let a = finish (expression ctx a) in
    let marks_b = marks_before b.e_loc in
    let b = finish (with_marks marks_b (expression ctx b)) in
    with_marks marks
      (computation (if any then R.Let_star (R.Pany, a, b) else R.Seq (a, b)))
  | While (c, b) ->
    computation
      (call "while_"
         [ fun_unit (finish (expression ctx c));
           fun_unit (finish (expression ctx b)) ])
  | Assert
      { e_desc =
          Construct
            ( { c_name = "false"; c_type = { resolved = Predef "bool"; _ }; _ },
              [] );
        _
      } ->
    computation (R.Name "assert_false")
  | Assert c ->
    let before, v = as_value (expression ctx c) in
    { before; body = Computation (call "assert_" [v]) }
  | Lazy b when lazy_without_suspension b ->
    (* OCaml makes no suspension for these ([lambda/translcore.ml], the case
       [Texp_lazy]): the value is its own lazy value, forced already, and
       comparison, hashing, [==] and [Lazy.is_val] see the value. The kit's
       [lazy_] is [Lazy.from_fun], which makes a suspension. *)
    unported l
      "[lazy] of a constant, a name or a function, for which the compiler \
       makes no suspension and the kit would make one"
  | Lazy b -> computation (call "lazy_" [fun_unit (finish (expression ctx b))])
  | Coerce (inner, target) -> coercion ctx l inner target
  | Open b ->
    loose ctx l "the local open is not kept";
    expression ctx b
  | Let_module (name, b) ->
    loose ctx l
      (Printf.sprintf
         "the local abbreviation [%s] of a module is not kept: the names are \
          written whole"
         name);
    expression ctx b
  | Other what -> unported l what

(* The values of expressions that OCaml evaluates from the last to the first:
   what is written before them, in that order, and the values in the order of
   the text. *)
and values (ctx : context) (es : expression list) : before list * R.term list =
  let rs = List.map (fun e -> as_value (expression ctx e)) es in
  List.concat_map fst (List.rev rs), List.map snd rs

(* The arguments of a function whose type is known: [declared] has, for each
   argument, the arrows that the function's own type gives it. A function
   literal with other parameters than that is written to that number: the
   declarations give every function of n arrows n arguments and then [M]. *)
and arguments (ctx : context) (declared : int list) (es : expression list) :
    before list * R.term list =
  let rs =
    List.mapi
      (fun i (e : expression) ->
        let d = match List.nth_opt declared i with Some d -> d | None -> 0 in
        let r =
          match e.e_desc with
          | Function _ when d >= 1 && count_parameters e <> d ->
            List.iter
              (fun a ->
                loose ctx e.e_loc
                  (Printf.sprintf "the attribute [@%s] is not kept" a))
              e.e_attributes;
            value (lambda_of_arity ctx d e)
          | _ -> expression ctx e
        in
        as_value r)
      es
  in
  List.concat_map fst (List.rev rs), List.map snd rs

and lambda_of_arity (ctx : context) (d : int) (e : expression) : R.term =
  let ctx', binders, body =
    function_parts ctx ~annotate:If_it_can_be_written e
  in
  let n = List.length binders in
  if n > d
  then
    (* [fun a b -> e] where the function's type has one arrow there (its result
       is a variable): [fun a => ret (fun b => e)] *)
    let first = List.filteri (fun i _ -> i < d) binders in
    let rest = List.filteri (fun i _ -> i >= d) binders in
    R.Fun (first, R.Ret (R.Fun (rest, body ctx')))
  else
    match extended ctx d n e with
    | Some e' -> lambda ctx ~annotate:If_it_can_be_written e'
    | None ->
      (* [fun a -> e] where the type has two arrows there, so [e] answers a
         function: that function is named and applied to the argument that is
         left *)
      let rec labels k (t : ty) =
        if k = 0
        then []
        else
          match t with
          | Tarrow (label, _, rest) -> label :: labels (k - 1) rest
          | Tabbreviation_of_function (_, _, expansion) -> labels k expansion
          | _ ->
            unported e.e_loc "a function with fewer arrows than it is given"
      in
      let extra = labels (d - n) (peel n e.e_type e.e_loc) in
      let ctx', names =
        List.fold_left
          (fun (ctx, acc) (label : label) ->
            let base =
              match label with
              | Labelled s | Optional s -> sanitize s
              | Nolabel -> "x"
            in
            let x = free_name ctx base in
            { ctx with names = SS.add x ctx.names }, acc @ [x, label])
          (ctx', []) extra
      in
      let f =
        free_name ctx'
          (match names with (x, _) :: _ -> "of_" ^ x | [] -> "of_x")
      in
      loose ctx e.e_loc
        "the function that the body of the fun answers is named and applied to \
         the argument of the fun's type that the compiler's fun does not write";
      R.Fun
        ( binders
          @ List.map
              (fun (x, label) ->
                { R.b_pattern = R.Pvar x; b_type = None; b_label = label })
              names,
          R.Let_star
            ( R.Pvar f,
              body ctx',
              R.App
                (R.Name f, List.map (fun (x, label) -> label, R.Name x) names)
            ) )

and ident (ctx : context) l (n : name) : result =
  let visible rocq =
    match n.resolved with
    | Local (_, key) -> visible ctx l key rocq
    | In_file _ | Global _ | Predef _ -> rocq
  in
  match n.resolved with
  | Local (name, _) | In_file (_, name) -> (
    match lookup_bound ctx n.resolved with
    | Some { rocq; kind = Variable | Pure_value } ->
      value (R.Name (visible rocq))
    | Some { kind = Given v; _ } -> value v
    | Some { kind = Inline_record _; _ } ->
      unported l "an inline record that is used as a whole"
    | Some { rocq; kind = Function { fuel = false; _ } } ->
      value (R.Name (visible rocq))
    | Some { rocq; kind = Function { fuel = true; _ } } ->
      (* a recursive function of the file as a value: [papp1 f fuel] *)
      use_fuel ctx;
      computation (call "papp1" [R.Name (visible rocq); R.Name "fuel"])
    | Some { rocq; kind = Projection } ->
      (* the projection of a field as a function in [M] *)
      let x = free_name ~also:[rocq] ctx "x" in
      value
        (R.Fun
           ( [{ R.b_pattern = R.Pvar x; b_type = None; b_label = Nolabel }],
             R.Ret (R.Field (R.Name x, projection_field ctx rocq)) ))
    | None ->
      unported l ("the name " ^ name ^ ", which the tool did not see bound"))
  | Global ["Stdlib"; (("fst" | "snd" | "not" | "succ" | "pred") as op)] ->
    (* an operator of one argument as a value: the [fun] of it *)
    let x = free_name ctx "x" in
    let v =
      match op with
      | "not" -> call "negb" [R.Name x]
      | "succ" -> call "Z.succ" [R.Name x]
      | "pred" -> call "Z.pred" [R.Name x]
      | op -> call op [R.Name x]
    in
    value
      (R.Fun
         ( [{ R.b_pattern = R.Pvar x; b_type = None; b_label = Nolabel }],
           R.Ret v ))
  | Global ["Stdlib"; op] when List.mem op kit_operators ->
    unported l ("the operator " ^ op ^ " as a value")
  | Global comps -> (
    match Tables.find "value" comps with
    | [row] ->
      value
        (R.Name (bare_global ctx l (rocq_name ~written:n.written ~comps row)))
    | _ :: _ :: _ ->
      unported l
        ("the function of formats " ^ Tables.ocaml_name comps ^ " as a value")
    | [] ->
      unported l
        ("the value " ^ Tables.ocaml_name comps
       ^ ", which decl/ does not declare"))
  | Predef s -> unported l ("the value " ^ s)

(* [let p = e in k]: [let&] for a value form, [let*] for a computation or a
   pattern. *)
and let_ (ctx : context) l (b : binding) (k : expression) : result =
  let marks = marks_before l in
  with_marks marks (let_after_marks ctx b k)

and let_after_marks (ctx : context) (b : binding) (k : expression) : result =
  let continuation ctx =
    let marks = marks_before k.e_loc in
    finish (with_marks marks (expression ctx k))
  in
  List.iter
    (fun a ->
      loose ctx b.b_loc (Printf.sprintf "the attribute [@%s] is not kept" a))
    b.b_attributes;
  match b.b_pattern.p_desc, b.b_expression.e_desc with
  | Pvar (name, key), Function _ ->
    (* a local function. Rocq gives it one type: one that the compiler uses at
       two types has no form here (the hand port mends such a place by hand) *)
    let instances = ref [] in
    iter_expression ~pat:ignore
      ~exp:(fun (e : expression) ->
        match e.e_desc with
        | Ident ({ resolved = Local (_, k); _ }, info) when k = key ->
          instances := info.instance :: !instances
        | _ -> ())
      k;
    (match !instances with
    | instances
      when List.exists
             (fun a -> List.exists (fun b -> not (compatible a b)) instances)
             instances ->
      unported b.b_loc
        ("the local function " ^ name ^ ", which is used at two types")
    | _ -> ());
    let f = lambda ctx ~annotate:If_it_can_be_written b.b_expression in
    (* [let f x = g a] where [g a] is a function of the arguments that are left:
       the local function takes them too, as the hand port writes it (a function
       has all the arguments of its type, then [M]) *)
    let rec merged (t : R.term) =
      match t with
      | R.Fun (binders, body) -> (
        match answered body with
        | Some (more, body) ->
          loose ctx b.b_loc
            (Printf.sprintf
               "the local function [%s] answers a function: here it takes the \
                arguments of that function too"
               name);
          merged (R.Fun (binders @ more, body))
        | None -> t)
      | t -> t
    in
    let f = merged f in
    let parameters =
      match f with R.Fun (binders, _) -> List.length binders | _ -> 0
    in
    let ctx, rocq = bind ctx key name (Function { parameters; fuel = false }) in
    computation (R.Let_amp (rocq, f, continuation ctx))
  | Pvar (name, key), _ ->
    let r = expression ctx b.b_expression in
    let ctx, rocq = bind ctx key name Variable in
    let k = continuation ctx in
    if is_plain_value r
    then computation (R.Let_amp (rocq, plain_value r, k))
    else computation (R.Let_star (R.Pvar rocq, finish r, k))
  | ( Pconstruct
        ({ c_name = "()"; c_type = { resolved = Predef "unit"; _ }; _ }, []),
      _ ) ->
    (* [let () = e in k] is [e; k] *)
    let r = expression ctx b.b_expression in
    computation (R.Seq (finish r, continuation ctx))
  | _, _ when eliminated b.b_pattern <> None -> (
    match eliminated b.b_pattern with
    | Some (eliminator, parts) ->
      (* a record pattern of a type that is abstract in decl/ *)
      let before, v = as_value (expression ctx b.b_expression) in
      let ctx, ps = patterns ctx parts in
      loose ctx b.b_loc
        (Printf.sprintf
           "the type of the record is abstract in Rocq: its eliminator [%s] \
            stands for the record pattern"
           eliminator);
      { before;
        body =
          Computation
            (R.App
               ( R.Name (helper ctx b.b_loc eliminator),
                 [ no_label v;
                   no_label
                     (R.Fun
                        ( List.map
                            (fun p ->
                              { R.b_pattern = p;
                                b_type = None;
                                b_label = Nolabel
                              })
                            ps,
                          continuation ctx )) ] ))
      }
    | None -> assert false)
  | _, _ -> (
    let r = expression ctx b.b_expression in
    let ctx, p = pattern ctx b.b_pattern in
    let nested p =
      if has_alias p
      then
        loose ctx b.b_loc
          "an alias inside a pattern: Rocq builds its value again from the \
           names of the pattern"
    in
    match p with
    | R.Palias (q, x) ->
      (* [let (p as x) = e]: [x] is the value itself, then it is taken apart *)
      nested q;
      let k = R.Let_star (q, R.Ret (R.Name x), continuation ctx) in
      if is_plain_value r
      then computation (R.Let_amp (x, plain_value r, k))
      else computation (R.Let_star (R.Pvar x, finish r, k))
    | _ ->
      nested p;
      computation (R.Let_star (p, finish r, continuation ctx)))

(* The type of a binder, if it is written. *)
and annotation (annotate : annotate) (ctx : context) l (t : ty) : R.ty option =
  match annotate with
  | Always -> Some (rocq_type ctx l t)
  | If_it_can_be_written -> (
    try Some (rocq_type ctx l t) with Unported _ -> None)

(* A function literal as a value of Rocq: its binders and its body, a
   computation. *)
and lambda (ctx : context) ~annotate (e : expression) : R.term =
  let ctx, binders, body = function_parts ctx ~annotate e in
  R.Fun (binders, body ctx)

(* The binders of a function literal and, given the context in which they are
   bound, its body. A function that is the whole body of another gives its
   parameters to the same list. *)
and function_parts (ctx : context) ~annotate (e : expression) :
    context * R.binder list * (context -> R.term) =
  let ctx, binders, body = function_parts_as_written ctx ~annotate e in
  (* A parameter that is a pattern and is not the last: Rocq would print the
     parameters after it as a function inside the match of the pattern. It gets
     a name, and the body begins by taking it apart (as the hand port does:
     [let* 'p := ret t in]). *)
  let count = List.length binders in
  let ctx, binders, taken_apart =
    List.fold_left
      (fun (ctx, acc, taken) (i, (b : R.binder)) ->
        match b.b_pattern with
        | R.Pvar _ | R.Pany -> ctx, acc @ [b], taken
        | R.Palias (p, x) ->
          (* [(p as x)]: the parameter is [x] itself, and the body takes it
             apart. (Written as an alias, Rocq would build the value of [x]
             again from the names of [p] wherever the pattern is not that of a
             [fun].) *)
          if has_alias p
          then
            loose ctx e.e_loc
              "an alias inside a pattern: Rocq builds its value again from the \
               names of the pattern";
          ctx, acc @ [{ b with b_pattern = R.Pvar x }], taken @ [p, x]
        | p when i = count - 1 ->
          if has_alias p
          then
            loose ctx e.e_loc
              "an alias inside a pattern: Rocq builds its value again from the \
               names of the pattern";
          ctx, acc @ [b], taken
        | p ->
          if has_alias p
          then
            loose ctx e.e_loc
              "an alias inside a pattern: Rocq builds its value again from the \
               names of the pattern";
          let base =
            match b.b_type with
            | Some (R.Ty (name, _)) -> (
              match List.rev (String.split_on_char '.' name) with
              | last :: _ -> sanitize last
              | [] -> "x")
            | _ -> "x"
          in
          let types = List.map snd (st ()).types in
          let x = free_name ~also:types ctx base in
          ( { ctx with names = SS.add x ctx.names },
            acc @ [{ b with b_pattern = R.Pvar x }],
            taken @ [p, x] ))
      (ctx, [], [])
      (List.mapi (fun i b -> i, b) binders)
  in
  ( ctx,
    binders,
    fun ctx ->
      List.fold_right
        (fun (p, x) k -> R.Let_star (p, R.Ret (R.Name x), k))
        taken_apart (body ctx) )

and function_parts_as_written (ctx : context) ~annotate (e : expression) :
    context * R.binder list * (context -> R.term) =
  (* an attribute of the function itself ([(fun x -> ..) [@inline]]) *)
  List.iter
    (fun a ->
      loose ctx e.e_loc (Printf.sprintf "the attribute [@%s] is not kept" a))
    e.e_attributes;
  match e.e_desc with
  | Function (parameters, fbody) -> (
    (* [defaults]: for each optional parameter with a default, what the body
       begins with *)
    let ctx, binders, defaults =
      List.fold_left
        (fun (ctx, acc, defaults) (p : parameter) ->
          let written =
            (* the type as the parameter writes it, if that is whole *)
            match p.a_pattern.p_constraint with
            | Some c when not (has_variable c) -> c
            | _ -> p.a_pattern.p_type
          in
          match p.a_default with
          | Some default -> (
            (* [?(x = d)]: the parameter is an option, and the body begins with
               the match that OCaml makes *)
            match p.a_pattern.p_desc with
            | Pvar (name, key) ->
              let octx, option = bind ctx key name Variable in
              let b_type =
                Option.map
                  (fun t -> R.Ty ("option", [t]))
                  (annotation annotate octx p.a_loc written)
              in
              let r = expression octx default in
              let ctx, rocq = bind octx key name Variable in
              (* the variable of the case [Some x] is a variable of a pattern:
                 one that Rocq would read as a constructor there takes [_] (it
                 is bound for the one use of the case only; the parameter and
                 the binder after the match keep the name) *)
              let inner = pattern_variable rocq in
              let some = R.Pconstr ("Some", [R.Pvar inner]) in
              let none = R.Pliteral "None" in
              let wrapper k =
                if is_plain_value r
                then
                  R.Let_amp
                    ( rocq,
                      R.Match
                        ( [R.Name option],
                          [[some], R.Name inner; [none], plain_value r] ),
                      k )
                else
                  R.Let_star
                    ( R.Pvar rocq,
                      R.Match
                        ( [R.Name option],
                          [[some], R.Ret (R.Name inner); [none], finish r] ),
                      k )
              in
              ( ctx,
                acc
                @ [{ R.b_pattern = R.Pvar option; b_type; b_label = p.a_label }],
                defaults @ [wrapper] )
            | _ ->
              unported p.a_loc
                "an optional parameter with a default that is a pattern")
          | None
            when match p.a_pattern.p_desc with
                 | Precord ((f, _) :: _, _) -> mutable_record f <> None
                 | _ -> false -> (
            (* a record pattern of a record with a mutable field: the parameter
               has a name, and the body begins with the reads of the fields that
               the pattern names (the hand port's form,
               Rebuilt_static_const.v) *)
            match p.a_pattern.p_desc with
            | Precord ((((first : field), _) :: _ as given), _) ->
              let _, mutable_fields, qualifier =
                Option.get (mutable_record first)
              in
              let base =
                match first.f_type.resolved with
                | Local (name, _) | In_file (_, name) -> sanitize name
                | _ -> "x"
              in
              let x = free_name ctx base in
              let ctx = { ctx with names = SS.add x ctx.names } in
              let b_type = annotation annotate ctx p.a_loc written in
              loose ctx p.a_loc
                "the record pattern of the parameter is the reading of its \
                 fields";
              let ctx, wrappers =
                List.fold_left
                  (fun (ctx, acc) ((f : field), (q : pattern)) ->
                    match q.p_desc with
                    | Pany -> ctx, acc
                    | Pvar (name, key) ->
                      let ctx, rocq = bind ctx key name Variable in
                      let wrapper k =
                        if List.mem f.f_name mutable_fields
                        then
                          R.Let_star
                            ( R.Pvar rocq,
                              call
                                (helper ctx p.a_loc
                                   (qualifier ^ "get_" ^ f.f_name))
                                [R.Name x],
                              k )
                        else
                          (* the function of the field, which is no
                             projection *)
                          R.Let_amp
                            (rocq, call (field_rocq ctx p.a_loc f) [R.Name x], k)
                      in
                      ctx, acc @ [wrapper]
                    | _ ->
                      unported p.a_loc
                        "a record pattern of a record with a mutable field \
                         that takes a field apart")
                  (ctx, []) given
              in
              ( ctx,
                acc @ [{ R.b_pattern = R.Pvar x; b_type; b_label = p.a_label }],
                defaults @ wrappers )
            | _ -> assert false)
          | None when eliminated p.a_pattern <> None -> (
            match eliminated p.a_pattern with
            | Some (eliminator, parts) ->
              (* a record pattern of a type that is abstract in decl/: the
                 parameter has a name, and the body is what the eliminator does
                 with the fields *)
              let base =
                match p.a_pattern.p_type with
                | Tconstr ({ resolved = Global comps; _ }, _) ->
                  sanitize (snd (split_last comps))
                | _ -> "x"
              in
              let x = free_name ctx base in
              let ctx = { ctx with names = SS.add x ctx.names } in
              let b_type = annotation annotate ctx p.a_loc written in
              let ctx, ps = patterns ctx parts in
              loose ctx p.a_loc
                (Printf.sprintf
                   "the type of the record is abstract in Rocq: its eliminator \
                    [%s] stands for the record pattern"
                   eliminator);
              let wrapper k =
                R.App
                  ( R.Name (helper ctx p.a_loc eliminator),
                    [ no_label (R.Name x);
                      no_label
                        (R.Fun
                           ( List.map
                               (fun p ->
                                 { R.b_pattern = p;
                                   b_type = None;
                                   b_label = Nolabel
                                 })
                               ps,
                             k )) ] )
              in
              ( ctx,
                acc @ [{ R.b_pattern = R.Pvar x; b_type; b_label = p.a_label }],
                defaults @ [wrapper] )
            | None -> assert false)
          | None ->
            let unit_parameter =
              match p.a_pattern.p_desc with
              | Pconstruct ({ c_name = "()"; _ }, []) -> true
              | _ -> false
            in
            let ctx, b_pattern =
              match p.a_pattern.p_desc with
              | Pconstruct ({ c_name = "()"; _ }, []) -> ctx, R.Pany
              | Pvar _ | Pany | Ptuple _ | Precord _ | Palias _ ->
                pattern ~binder:true ctx p.a_pattern
              | _ -> unported p.a_loc "a parameter that is a pattern with cases"
            in
            (* the type is written where the names of the parameter are bound: a
               parameter [t] has the type [Foo.t] *)
            let b_type =
              if unit_parameter
              then Some (R.Ty ("unit", []))
              else annotation annotate ctx p.a_loc written
            in
            ctx, acc @ [{ R.b_pattern; b_type; b_label = p.a_label }], defaults)
        (ctx, [], []) parameters
    in
    let with_defaults (body : context -> R.term) ctx =
      List.fold_right (fun wrapper k -> wrapper k) defaults (body ctx)
    in
    match fbody with
    | Body ({ e_desc = Function _; e_attributes = []; _ } as inner) ->
      (* [fun ?(x = d) a -> fun b -> ..]: OCaml computes [d] when the function
         has [a]; here the function takes [b] too, and computes [d] then *)
      if defaults <> []
      then
        loose ctx e.e_loc
          "the default of a parameter is computed when the function has the \
           arguments of the function that it answers too";
      let ctx, more, body = function_parts_as_written ctx ~annotate inner in
      ctx, binders @ more, with_defaults body
    | Body body ->
      ( ctx,
        binders,
        with_defaults (fun ctx ->
            let marks = marks_before body.e_loc in
            finish (with_marks marks (expression ctx body))) )
    | Cases (cases, _, l) ->
      (* [function ..]: one more parameter, named after its type *)
      let matched =
        match cases with
        | c :: _ -> c.c_pattern.p_type
        | [] -> unported l "a function with no case"
      in
      let base =
        match matched with
        | Tconstr ({ resolved = Local (name, _) | In_file (_, name); _ }, _) ->
          name
        | Tconstr ({ resolved = Global comps; _ }, _) -> snd (split_last comps)
        | _ -> "x"
      in
      let base = sanitize base in
      let x = free_name ctx base in
      let ctx = { ctx with names = SS.add x ctx.names } in
      let b_type = annotation annotate ctx l matched in
      ( ctx,
        binders @ [{ R.b_pattern = R.Pvar x; b_type; b_label = Nolabel }],
        with_defaults (fun ctx ->
            finish
              (cases_ ctx l { before = []; body = Value (R.Name x) } None cases))
      ))
  | _ -> unported e.e_loc "a function that is not written as one"

(* The names that a pattern of Rocq binds. *)
and pattern_names (p : R.pattern) : string list =
  match p with
  | R.Pany | R.Pliteral _ -> []
  | R.Pvar x -> [x]
  | R.Pconstr (_, l) -> List.concat_map pattern_names l
  | R.Pinfix (_, a, b) | R.Ppair (a, b) -> pattern_names a @ pattern_names b
  | R.Precord l -> List.concat_map (fun (_, p) -> pattern_names p) l
  | R.Palias (p, x) -> x :: pattern_names p
  | R.Por [] -> []
  | R.Por (p :: _) -> pattern_names p
  | R.Ptyped (p, _) -> pattern_names p

(* Does a pattern of Rocq name a part that it also takes apart? *)
and has_alias (p : R.pattern) : bool =
  match p with
  | R.Pany | R.Pliteral _ | R.Pvar _ -> false
  | R.Palias _ -> true
  | R.Pconstr (_, l) | R.Por l -> List.exists has_alias l
  | R.Pinfix (_, a, b) | R.Ppair (a, b) -> has_alias a || has_alias b
  | R.Precord l -> List.exists (fun (_, p) -> has_alias p) l
  | R.Ptyped (p, _) -> has_alias p

(* The function that a body answers after it has bound some values: its binders,
   and the body with the body of that function at its end. The names that the
   body binds on the way are not those of the binders. *)
and answered (t : R.term) : (R.binder list * R.term) option =
  let binder_names (l : R.binder list) =
    List.concat_map (fun (b : R.binder) -> pattern_names b.b_pattern) l
  in
  let under names k rebuild =
    match answered k with
    | Some (more, body)
      when not (List.exists (fun x -> List.mem x (binder_names more)) names) ->
      Some (more, rebuild body)
    | _ -> None
  in
  match t with
  | R.Ret (R.Fun (more, body)) -> Some (more, body)
  | R.Let_star (R.Pvar x, rhs, k) when List.mem x !held_names -> (
    (* a value that the function held: the call and its use now stand in one
       function, and the call is a temporary again *)
    match answered k with
    | Some (more, body) when not (List.mem x (binder_names more)) ->
      let id = fresh () in
      Some (more, R.Let_bang (id, rhs, rename_name x id body))
    | _ -> None)
  | R.Let_bang (id, rhs, k) ->
    under [] k (fun body -> R.Let_bang (id, rhs, body))
  | R.Let_star (p, rhs, k) ->
    under (pattern_names p) k (fun body -> R.Let_star (p, rhs, body))
  | R.Let_amp (x, rhs, k) -> under [x] k (fun body -> R.Let_amp (x, rhs, body))
  | _ -> None

(* [wider] takes every value that [p] takes. A [false] says nothing. *)
and pattern_covers (wider : R.pattern) (p : R.pattern) : bool =
  wider = p
  ||
  match wider, p with
  | (R.Pany | R.Pvar _), _ -> true
  | R.Por l, _ -> List.exists (fun w -> pattern_covers w p) l
  | R.Pconstr (c, l), R.Pconstr (c', l') ->
    String.equal c c'
    && List.length l = List.length l'
    && List.for_all2 pattern_covers l l'
  | R.Ppair (a, b), R.Ppair (a', b') ->
    pattern_covers a a' && pattern_covers b b'
  | R.Pinfix (o, a, b), R.Pinfix (o', a', b') ->
    String.equal o o' && pattern_covers a a' && pattern_covers b b'
  | R.Ptyped (w, _), _ -> pattern_covers w p
  | _, R.Ptyped (p, _) -> pattern_covers wider p
  | _, R.Palias (p, _) -> pattern_covers wider p
  | _ -> false

(* No value is taken by both. A [false] says nothing. *)
and pattern_apart (a : R.pattern) (b : R.pattern) : bool =
  match a, b with
  | R.Por l, _ -> List.for_all (fun a -> pattern_apart a b) l
  | _, R.Por l -> List.for_all (fun b -> pattern_apart a b) l
  | R.Pconstr (c, l), R.Pconstr (c', l') ->
    (not (String.equal c c'))
    || (List.length l = List.length l' && List.exists2 pattern_apart l l')
  | R.Ppair (a, b), R.Ppair (a', b') -> pattern_apart a a' || pattern_apart b b'
  | R.Pliteral x, R.Pliteral y -> not (String.equal x y)
  | (R.Ptyped (a, _) | R.Palias (a, _)), _ -> pattern_apart a b
  | _, (R.Ptyped (b, _) | R.Palias (b, _)) -> pattern_apart a b
  | _ -> false

(* A match on a value that is already there ([scrutinee]: what is before it and
   the value), or on several values (a tuple written in place). *)
and cases_ (ctx : context) l (scrutinee : result) (several : R.term list option)
    (cases : case list) : result =
  (* A string in a pattern: Rocq has no pattern for it. Where it is the whole
     pattern of a value that is matched, the pattern is [_] and the value is
     compared with the string where a guard stands (the hand port's form,
     Simplify_extcall.v). For each such case: the place of the value among those
     that are matched, and the strings that it may be. *)
  let rec strings_of (p : pattern) : string list option =
    match p.p_desc with
    | Pconstant (String s) -> Some [s]
    | Por (a, b) -> (
      match strings_of a, strings_of b with
      | Some x, Some y -> Some (x @ y)
      | _ -> None)
    | _ -> None
  in
  (* A record pattern of a type that is abstract in decl/, inside the pattern of
     a case: a name in its place, and the case is what the eliminator of the
     type does with the fields of that name (the hand port's form,
     Simplify_expr.v). By the place of the body of the case: the name, its key,
     the eliminator, the patterns of the fields. *)
  let eliminations :
      (int * (string * string * string * pattern list) list) list ref =
    ref []
  in
  let cases =
    List.map
      (fun (c : case) ->
        let found = ref [] in
        let taken =
          ref
            (SS.union ctx.names
               (words_of
                  (source_text
                     { c.c_pattern.p_loc with
                       end_char = c.c_body.e_loc.end_char
                     })))
        in
        let rec rewrite (p : pattern) : pattern =
          match eliminated p with
          | Some (eliminator, parts) ->
            let name =
              (* none of the names in scope, none of the words of the case (the
                 variables of its pattern, the names that its guard and its body
                 use), and not the name of another one of the case *)
              let base =
                match p.p_type with
                | Tconstr ({ resolved = Global comps; _ }, _) ->
                  sanitize (snd (split_last comps))
                | _ -> "x"
              in
              let rec free i =
                let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
                if SS.mem x !taken then free (i + 1) else x
              in
              let x = free 0 in
              taken := SS.add x !taken;
              x
            in
            let key = fresh_key () in
            found := !found @ [name, key, eliminator, parts];
            { p with p_desc = Pvar (name, key); p_constraint = None }
          | None -> (
            match p.p_desc with
            | Ptuple parts ->
              { p with
                p_desc = Ptuple (List.map (fun (l, q) -> l, rewrite q) parts)
              }
            | Pconstruct (c, args) ->
              { p with p_desc = Pconstruct (c, List.map rewrite args) }
            | Palias (q, n, k) -> { p with p_desc = Palias (rewrite q, n, k) }
            | Precord (fields, closed) ->
              { p with
                p_desc =
                  Precord (List.map (fun (f, q) -> f, rewrite q) fields, closed)
              }
            | _ -> p)
        in
        let p = rewrite c.c_pattern in
        if !found = []
        then c
        else (
          eliminations := (c.c_body.e_loc.start_char, !found) :: !eliminations;
          { c with c_pattern = p }))
      cases
  in
  let width = match several with Some vs -> List.length vs | None -> 1 in
  let string_tests : (case * (int * string list) list) list ref = ref [] in
  let cases =
    List.map
      (fun (c : case) ->
        let parts =
          match c.c_pattern.p_desc with
          | Ptuple parts when width > 1 && List.length parts = width ->
            Some parts
          | _ when width = 1 -> Some [None, c.c_pattern]
          | _ -> None
        in
        match parts with
        | None -> c
        | Some parts ->
          let tests =
            List.concat
              (List.mapi
                 (fun i (_, (q : pattern)) ->
                   match strings_of q with Some l -> [i, l] | None -> [])
                 parts)
          in
          if tests = []
          then c
          else
            let parts =
              List.map
                (fun (label, (q : pattern)) ->
                  ( label,
                    if strings_of q <> None then { q with p_desc = Pany } else q
                  ))
                parts
            in
            let c =
              { c with
                c_pattern =
                  (match parts with
                  | [(_, q)] when width = 1 -> q
                  | _ -> { c.c_pattern with p_desc = Ptuple parts })
              }
            in
            string_tests := (c, tests) :: !string_tests;
            c)
      cases
  in
  let tests_of (c : case) =
    match List.assq_opt c !string_tests with Some t -> t | None -> []
  in
  let guards =
    List.length
      (List.filter
         (fun (c : case) -> c.c_guard <> None || tests_of c <> [])
         cases)
  in
  let before, scrutinees =
    match several with
    | Some vs -> scrutinee.before, vs
    | None -> (
      (* the names that the cases give to the whole value ([p as x]) *)
      let alias_names =
        List.sort_uniq compare
          (List.filter_map
             (fun (c : case) ->
               match snd (pattern ctx c.c_pattern) with
               | R.Palias (_, x) -> Some x
               | _ -> None)
             cases)
      in
      if guards = 0 && alias_names = []
      then
        let before, v = as_value scrutinee in
        before, [v]
      else
        (* where a guard fails, the cases after it look at the value again: it
           has a name, and a call is bound where it stands *)
        (* a name that a pattern of the match gives to something else is
           hidden where the cases after a guard look at the value again *)
        let hidden x =
          List.exists
            (fun (c : case) ->
              match pattern ctx c.c_pattern with
              | _, p -> List.mem x (pattern_names p))
            cases
        in
        match scrutinee.body with
        | Computation c ->
          let x =
            match alias_names with
            | [x]
              when guards = 0
                   && (not (SS.mem x ctx.names))
                   && List.for_all
                        (fun (c : case) ->
                          match snd (pattern ctx c.c_pattern) with
                          | R.Palias (q, _) ->
                            not (List.mem x (pattern_names q))
                          | q -> not (List.mem x (pattern_names q)))
                        cases ->
              (* the one name that the cases give to the value, and no other
                 case can see a variable of that name: the call is bound under
                 it (the hand port's form, Simplify_rec_info_expr.v) *)
              loose ctx l
                (Printf.sprintf
                   "the compiler matches the call, and a case is [.. as %s]: \
                    here the result of the call is bound under that name, then \
                    matched"
                   x);
              x
            | _ -> made_up ctx.names "matched"
          in
          scrutinee.before @ [Star (x, c)], [R.Name x]
        | Value (R.Name x as v) when not (hidden x) -> scrutinee.before, [v]
        | Value ((R.Literal _ | R.Field (R.Name _, _)) as v) ->
          scrutinee.before, [v]
        | Value v ->
          let x = made_up ctx.names "matched" in
          scrutinee.before @ [Amp (x, v)], [R.Name x])
  in
  let ctx =
    List.fold_left
      (fun ctx v ->
        match v with
        | R.Name x -> { ctx with names = SS.add x ctx.names }
        | _ -> ctx)
      ctx scrutinees
  in
  let n = List.length scrutinees in
  let match_on scrutinees (results : (R.pattern list * result) list) : result =
    if List.for_all (fun (_, r) -> is_plain_value r) results
    then
      value
        (R.Match (scrutinees, List.map (fun (p, r) -> p, plain_value r) results))
    else
      computation
        (R.Match (scrutinees, List.map (fun (p, r) -> p, finish r) results))
  in
  (* the cases after a guard look at the value again somewhere *)
  let again = ref false in
  let match_of results =
    again := true;
    match_on scrutinees results
  in
  let without_aliases (ps : R.pattern list) :
      R.pattern list * (string * R.term) list =
    let parts =
      List.map2
        (fun (p : R.pattern) (v : R.term) ->
          match p with
          | R.Palias (q, x) when v = R.Name x -> q, []
          | R.Palias (q, x) -> q, [x, v]
          | _ -> p, [])
        ps scrutinees
    in
    List.map fst parts, List.concat_map snd parts
  in
  let translate (ctx : context) (p : pattern) : context * R.pattern list =
    if n = 1
    then
      let ctx, p = pattern ctx p in
      ctx, [p]
    else
      match p.p_desc with
      | Ptuple parts when List.length parts = n ->
        patterns ctx (List.map snd parts)
      | Pany -> ctx, List.init n (fun _ -> R.Pany)
      | _ -> unported l "a match on several values with a case that is no tuple"
  in
  (* Rocq has no guard: [p when c -> e] is the pattern, then [if c then e else]
     what the cases after it do with a value of that form (GUIDE.md, section 2).
     So in Rocq the case takes every value of its pattern, and a case after it,
     or an alternative of one, that only takes such values is taken off the
     match: Rocq refuses a case that no value reaches.

     Each case: its patterns as the compiler writes them, what is left of them
     in the match of Rocq (if anything), and what it does. *)
  let matches_again = ref 0 in
  (* A case that two places reach (its own pattern, and a guard before it that
     fails) and that is a computation is a local function, written once before
     the match: by the place of the body of the case, its name and its body. *)
  let shared : (int * (string * R.term)) list ref = ref [] in
  let share (c' : case) (r' : result) : result =
    if is_plain_value r'
    then r'
    else
      let key = c'.c_body.e_loc.start_char in
      let name =
        match List.assoc_opt key !shared with
        | Some (name, _) -> name
        | None ->
          (* a name that no pattern of the match binds *)
          let taken =
            List.concat_map
              (fun (c : case) ->
                List.concat_map pattern_names (snd (translate ctx c.c_pattern)))
              cases
            @ List.map (fun (_, (name, _)) -> name) !shared
          in
          (* the cases that call it are written before it has its name: it takes
             none of the words of the file *)
          let name =
            free_name
              ~also:(taken @ SS.elements (source_words ()))
              ctx "other_cases"
          in
          loose ctx c'.c_body.e_loc
            (Printf.sprintf
               "the case is reached from two places (its own pattern, and a \
                guard before it that fails): it is the local function [%s], \
                written before the match"
               name);
          shared := (key, (name, finish r')) :: !shared;
          shared_functions := SS.add name !shared_functions;
          name
      in
      computation (R.App (R.Name name, [no_label (R.Literal "tt")]))
  in
  let rec build (rows : pattern list list) (cases : case list) :
      (R.pattern list * R.pattern list option * result * int) list =
    match cases with
    | [] -> []
    | c :: rest ->
      let ctx', ps = translate ctx c.c_pattern in
      (* [(p as x)] at the top of a case: [x] is the value that is matched,
         bound in the case. (Written as an alias, Rocq would build it again from
         the names of [p] where the value is no variable.) *)
      let ps, aliases = without_aliases ps in
      if aliases <> [] then again := true;
      if List.exists has_alias ps
      then
        loose ctx c.c_pattern.p_loc
          "an alias inside a pattern: Rocq builds its value again from the \
           names of the pattern";
      let left =
        if guards = 0
        then Some ps
        else
          match pattern_after rows c.c_pattern with
          | None -> None
          | Some p when p == c.c_pattern -> Some ps
          | Some p -> Some (fst (without_aliases (snd (translate ctx p))))
          | exception Not_read -> Some ps
      in
      let ctx', wrappers =
        match List.assoc_opt c.c_body.e_loc.start_char !eliminations with
        | None -> ctx', []
        | Some found ->
          if c.c_guard <> None
          then
            unported l
              "a guard (when) on a case with a record pattern of a type that \
               is abstract in decl/";
          List.fold_left
            (fun (ctx', acc) (name, key, eliminator, parts) ->
              let x =
                match lookup_bound ctx' (Local (name, key)) with
                | Some { rocq; _ } -> rocq
                | None -> name
              in
              let ctx', sub = patterns ctx' parts in
              loose ctx c.c_pattern.p_loc
                (Printf.sprintf
                   "the type of the record is abstract in Rocq: its eliminator \
                    [%s] stands for the record pattern"
                   eliminator);
              ( ctx',
                acc
                @ [ (fun k ->
                      R.App
                        ( R.Name (helper ctx' c.c_pattern.p_loc eliminator),
                          [ no_label (R.Name x);
                            no_label
                              (R.Fun
                                 ( List.map
                                     (fun p ->
                                       { R.b_pattern = p;
                                         b_type = None;
                                         b_label = Nolabel
                                       })
                                     sub,
                                   k )) ] )) ] ))
            (ctx', []) found
      in
      let guard = Option.map (expression ctx') c.c_guard in
      let guard =
        (* the strings of the pattern are compared before the guard is looked
           at *)
        match tests_of c with
        | [] -> guard
        | tests -> (
          if several = None then again := true;
          let one (i, strings) =
            let v = List.nth scrutinees i in
            let equal s =
              R.App (R.Name "String.eqb", [no_label v; no_label (R.String s)])
            in
            match strings with
            | [] -> R.Literal "true"
            | first :: more ->
              List.fold_left
                (fun acc s -> R.Infix ("||", acc, equal s))
                (equal first) more
          in
          let test =
            match List.map one tests with
            | [] -> R.Literal "true"
            | first :: more ->
              List.fold_left (fun acc t -> R.Infix ("&&", acc, t)) first more
          in
          loose ctx c.c_pattern.p_loc
            "a string in a pattern: the value is compared with it where a \
             guard stands";
          match guard with
          | None -> Some (value test)
          | Some g when is_plain_value g ->
            Some (value (R.Infix ("&&", test, plain_value g)))
          | Some _ ->
            unported l "a string in a pattern with a guard that is a call")
      in
      let marks = marks_before c.c_body.e_loc in
      let body = with_marks marks (expression ctx' c.c_body) in
      let body =
        if wrappers = []
        then body
        else
          computation
            (List.fold_right
               (fun wrapper k -> wrapper k)
               wrappers (finish body))
      in
      let following = build (rows @ [[c.c_pattern]]) rest in
      let r =
        match guard with
        | None -> body
        | Some guard ->
          if rest = [] then unported l "a guard (when) on the last case";
          (* the value has the form of [ps]. A case after this one that takes
             every such value, with no guard and no name of its own (or the same
             pattern), is the one that runs, if no case before it can take such
             a value; otherwise the cases after are a match again *)
          let hides (c' : case) =
            (* the case uses a name that the pattern of the guard hides *)
            let names = List.concat_map pattern_names ps in
            let found = ref false in
            iter_expression ~pat:ignore
              ~exp:(fun (e : expression) ->
                match e.e_desc with
                | Ident ({ resolved = (Local _ | In_file _) as r; _ }, _) -> (
                  match lookup_bound ctx r with
                  | Some { rocq; _ } when List.mem rocq names -> found := true
                  | _ -> ())
                | _ -> ())
              c'.c_body;
            !found
          in
          let rec the_one (rest : case list)
              (following :
                (R.pattern list * R.pattern list option * result * int) list) =
            match rest, following with
            | c' :: rest', (ps', left', r', _) :: following' ->
              if c'.c_guard = None && List.for_all2 pattern_covers ps' ps
              then
                if ps' = ps
                then Some r'
                else if List.concat_map pattern_names ps' = [] && not (hides c')
                then
                  (* if the case stays in the match, two places reach it *)
                  Some (if left' = None then r' else share c' r')
                else None
              else if List.exists2 pattern_apart ps' ps
              then the_one rest' following'
              else None
            | _ -> None
          in
          let others =
            match the_one rest following with
            | Some r -> r
            | None ->
              (match
                 useful
                   (List.map (fun (c : case) -> [c.c_pattern]) rest)
                   [any_pattern c.c_pattern]
               with
              | true ->
                unported l
                  "a guard (when) where the cases after it do not take every \
                   value of the type"
              | false | (exception Not_read) -> ());
              incr matches_again;
              if !matches_again > 8
              then
                unported l
                  "a match whose guards (when) need more than eight matches \
                   again";
              match_of (alone rest)
          in
          if
            is_plain_value guard && is_plain_value body && is_plain_value others
          then
            value
              (R.If (plain_value guard, plain_value body, plain_value others))
          else
            let before, vg = as_value guard in
            { before;
              body = Computation (R.If (vg, finish body, finish others))
            }
      in
      let r =
        { r with
          before = List.map (fun (x, v) -> Amp (x, v)) aliases @ r.before
        }
      in
      (ps, left, r, c.c_body.e_loc.start_char) :: following
  (* the cases as a match of their own *)
  and alone (cases : case list) : (R.pattern list * result) list =
    List.filter_map
      (fun (_, left, r, key) ->
        Option.map
          (fun ps ->
            ( ps,
              match List.assoc_opt key !shared with
              | Some (name, _) ->
                computation (R.App (R.Name name, [no_label (R.Literal "tt")]))
              | None -> r ))
          left)
      (build [] cases)
  in
  let results = alone cases in
  let with_shared (before : before list) =
    before
    @ List.rev_map
        (fun (_, (name, body)) ->
          Amp
            ( name,
              R.Fun
                ( [ { R.b_pattern = R.Pany;
                      b_type = Some (R.Ty ("unit", []));
                      b_label = Nolabel
                    } ],
                  body ) ))
        !shared
  in
  if guards > 0 && several = None && not !again
  then
    (* no case looks at the value again: it needs no name. (A [let!], which
       [in_place] keeps only where Rocq's match looks at the value.) *)
    let before, v = as_value scrutinee in
    { (match_on [v] results) with before = with_shared before }
  else { (match_on scrutinees results) with before = with_shared before }

(* [let rec f x = .. in k]: Rocq's own [let] of a [fix] on the fuel (GUIDE.md,
   section 3). *)
and let_rec (ctx : context) l (b : binding) (k : expression) : result =
  let marks = marks_before l in
  match b.b_pattern.p_desc, b.b_expression.e_desc with
  | Pvar (name, key), Function _ ->
    let parameters = count_parameters b.b_expression in
    let ctx, rocq = bind ctx key name (Function { parameters; fuel = true }) in
    let inside = { ctx with has_fuel = true } in
    let inside, binders, body =
      function_parts inside ~annotate:If_it_can_be_written b.b_expression
    in
    let result =
      m (rocq_type inside l (peel parameters b.b_expression.e_type l))
    in
    let body = body inside in
    let marks_k = marks_before k.e_loc in
    let k = finish (with_marks marks_k (expression ctx k)) in
    with_marks marks (computation (R.Let_fix (rocq, binders, result, body, k)))
  | _ -> unported l "a local recursive definition that is no one function"

(* [f ~b:v], where the type of [f] has an argument before [b]: OCaml evaluates
   what is given and makes the function of the arguments that are left out; so
   does the port, with a [fun] (GUIDE.md, section 2). *)
(* Does the function, given its first [given] arguments only, run nothing?
   (The rule of a partial application: GUIDE.md, section 2.) *)
and runs_nothing_with (ctx : context) (f : expression) ~given : bool =
  match f.e_desc with
  | Ident ({ resolved = Global comps; _ }, _) -> (
    match Tables.find "value" comps with
    | (row : Tables.row) :: _ ->
      Tables.partial_application_runs_nothing row.rocq ~given
    | [] -> false)
  | Ident ({ resolved = (Local _ | In_file _) as r; _ }, _) -> (
    match lookup_bound ctx r with
    | Some { kind = Function { parameters; _ }; _ } -> parameters > given
    | _ -> false)
  | _ -> false

(* [fun a -> f x y], a function literal with [n] parameters whose body is the
   application of a named function to its first arguments, where the type gives
   the literal [d] parameters: the literal with the parameters that are left,
   given to the function ([fun a b -> f x y b]), as the hand port writes it;
   only if the function runs nothing with its first arguments. *)
and extended (ctx : context) (d : int) (n : int) (e : expression) :
    expression option =
  let rec body_of (e : expression) =
    match e.e_desc with
    | Function (_, Body ({ e_desc = Function _; e_attributes = []; _ } as inner))
      ->
      body_of inner
    | Function (_, Body b) -> Some b
    | _ -> None
  in
  let rec arrows_of (t : ty) =
    match t with
    | Tarrow (_, _, r) -> 1 + arrows_of r
    | Tabbreviation_of_function (_, _, expansion) -> arrows_of expansion
    | _ -> 0
  in
  let rec left m (t : ty) : (label * ty) list option =
    if m = 0
    then Some []
    else
      match t with
      | Tarrow (label, a, rest) ->
        Option.map (fun l -> (label, a) :: l) (left (m - 1) rest)
      | Tabbreviation_of_function (_, _, expansion) -> left m expansion
      | _ -> None
  in
  match body_of e with
  | Some ({ e_desc = Apply (f, given); _ } as app)
    when List.for_all (fun (_, a) -> a <> None) given
         && runs_nothing_with ctx f ~given:(List.length given) -> (
    match left (d - n) app.e_type with
    | None -> None
    | Some extras ->
      (* the name of a parameter that is added: none of the names in scope, none
         of the words of the function that is written (its own parameters, the
         names that its body uses), and not the name of another parameter that
         is added *)
      let taken = ref (SS.union ctx.names (words_of (source_text e.e_loc))) in
      let new_name base =
        let rec free i =
          let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
          if SS.mem x !taken || List.mem x !held_names || List.mem x !made_names
          then free (i + 1)
          else x
        in
        let x = free 0 in
        taken := SS.add x !taken;
        x
      in
      let more =
        List.map
          (fun ((label : label), (t : ty)) ->
            let key = fresh_key () in
            let name =
              new_name
                (match label with
                | Labelled s | Optional s -> s
                | Nolabel -> "x")
            in
            let a_pattern : pattern =
              { p_desc = Pvar (name, key);
                p_loc = app.e_loc;
                p_type = t;
                p_constraint = None;
                p_attributes = []
              }
            in
            let ident : expression =
              { e_desc =
                  Ident
                    ( { written = []; resolved = Local (name, key) },
                      { primitive = None;
                        arrows = arrows_of t;
                        first_argument_is_int = false;
                        instance = Any;
                        parameter_arrows = []
                      } );
                e_loc = app.e_loc;
                e_type = t;
                e_constraint = None;
                e_attributes = [];
                e_arrows = arrows_of t
              }
            in
            ( { a_label = label; a_pattern; a_default = None; a_loc = app.e_loc },
              (label, Some ident) ))
          extras
      in
      let app' =
        { app with
          e_desc = Apply (f, given @ List.map snd more);
          e_type = peel (d - n) app.e_type app.e_loc;
          e_arrows = max 0 (app.e_arrows - (d - n))
        }
      in
      let rec rebuild (e : expression) : expression =
        match e.e_desc with
        | Function
            (ps, Body ({ e_desc = Function _; e_attributes = []; _ } as inner))
          ->
          { e with e_desc = Function (ps, Body (rebuild inner)) }
        | Function (ps, Body _) ->
          { e with e_desc = Function (ps @ List.map fst more, Body app') }
        | _ -> e
      in
      Some (rebuild e))
  | _ -> None

and left_out (ctx : context) (e : expression) (f : expression)
    (args : (label * expression option) list) : result =
  (* OCaml applies the function at once to the arguments that stand before the
     first one that is left out, and the result waits for that one. Here the
     function waits with none applied: the same, if the function runs nothing
     with those first arguments (the rule of a partial application) *)
  let first =
    let rec count = function
      | (_, Some _) :: rest -> 1 + count rest
      | (_, None) :: _ | [] -> 0
    in
    count args
  in
  if first > 0
  then
    if not (runs_nothing_with ctx f ~given:first)
    then
      loose ctx e.e_loc
        (Printf.sprintf
           "the compiler applies the function to its first %s at once and the \
            result waits for the argument that the call leaves out; here the \
            function is applied when that argument comes, and its definition \
            is not known to run nothing before"
           (if first = 1 then "argument" else string_of_int first ^ " arguments"));
  (* The application may still want arguments after those that it lists
     ([Dot.print ~doms] of a function of five parameters). A function has all
     the arguments of its type, then [M] (the guide): the function that is
     written here takes those too, if the function that is called runs nothing
     before it has them. *)
  let args =
    match f.e_desc with
    | Ident (_, info)
      when info.arrows > List.length args
           && runs_nothing_with ctx f ~given:(List.length args) -> (
      let rec labels k (t : ty) =
        if k = 0
        then []
        else
          match t with
          | Tarrow (label, _, rest) -> label :: labels (k - 1) rest
          | Tabbreviation_of_function (_, _, expansion) -> labels k expansion
          | _ -> []
      in
      let left = List.length (List.filter (fun (_, a) -> a = None) args) in
      match peel left e.e_type e.e_loc with
      | rest ->
        args
        @ List.map
            (fun label -> label, None)
            (labels (info.arrows - List.length args) rest)
      | exception Unported _ -> args)
    | _ -> args
  in
  (* the function itself is not evaluated here but where the function that waits
     is called: right only for a name, or a field of one *)
  (match f.e_desc with
  | Ident _ -> ()
  | Field ({ e_desc = Ident _; _ }, field) when not field.f_mutable -> ()
  | _ ->
    unported e.e_loc
      "a function that is computed, in a call that leaves an argument out");
  let before, vs = held ctx.names (values ctx (List.filter_map snd args)) in
  (* the values that the function holds are written already: its parameters do
     not take a name that these values have *)
  let given_values = vs in
  (* the parameters of the function that waits do not take a name that [held]
     has given *)
  let ctx = { ctx with names = SS.union ctx.names (SS.of_list !held_names) } in
  let synthetic key : expression =
    { e with
      e_desc =
        Ident
          ( { written = []; resolved = Local ("", key) },
            { primitive = None;
              arrows = 0;
              first_argument_is_int = false;
              instance = Any;
              parameter_arrows = []
            } );
      e_attributes = [];
      e_constraint = None;
      e_arrows = 0
    }
  in
  let ctx, binders, args, _ =
    List.fold_left
      (fun (ctx, binders, acc, vs) (label, a) ->
        let key = fresh_key () in
        match a with
        | Some _ ->
          let v, vs = match vs with v :: vs -> v, vs | [] -> assert false in
          ( { ctx with
              bound = (key, { rocq = ""; kind = Given v }) :: ctx.bound
            },
            binders,
            acc @ [label, Some (synthetic key)],
            vs )
        | None ->
          let base =
            match label with
            | Labelled s | Optional s -> sanitize s
            | Nolabel -> "x"
          in
          let x = free_name ~also:(names_in given_values) ctx base in
          ( { ctx with
              bound = (key, { rocq = x; kind = Variable }) :: ctx.bound;
              names = SS.add x ctx.names
            },
            binders
            @ [{ R.b_pattern = R.Pvar x; b_type = None; b_label = label }],
            acc @ [label, Some (synthetic key)],
            vs ))
      (ctx, [], [], vs) args
  in
  { before; body = Value (R.Fun (binders, finish (apply ctx e f args))) }

and match_ (ctx : context) l (s : expression) (cases : case list) : result =
  let rec has_exception (p : pattern) =
    match p.p_desc with
    | Pexception _ -> true
    | Por (a, b) -> has_exception a || has_exception b
    | _ -> false
  in
  let exceptions, others =
    List.partition (fun (c : case) -> has_exception c.c_pattern) cases
  in
  (* THE PARTS OF A MATCHED TUPLE. For [match e1, e2 with ..] with no exception
     case OCaml binds the parts in the order in which they are written, the
     FIRST first (both compilers, tested; it is the one construct that does not
     evaluate the last first, and with an exception case it does not either).
     Each part is translated here, once. Where two parts or more run something
     (a call, a read of a mutable field, anything that is no plain value), each
     of them is bound in the order of the source by [let*] under a name: a
     [let!] would be put back into the match by the extraction, after the calls
     that follow it. Where one part only runs something, no order is at stake: a
     call that is the first of the values is a [let!], which [in_place] keeps
     only where Rocq's match looks at it first (a case has a pattern for it);
     one that is not the first may not be looked at, and stays where it is by a
     [let*] (GUIDE.md, section 7, problem 1), whether the match is written on
     several values or on the tuple as one value. What comes after matches the
     names. *)
  let first, ctx, s =
    match exceptions, s.e_desc with
    | [], Tuple parts when List.length parts >= 2 ->
      let guarded = List.exists (fun (c : case) -> c.c_guard <> None) others in
      (* is the match written below as a match on several values (every case a
         tuple or [_]), or on the tuple as one value? *)
      let on_several =
        List.for_all (fun (label, _) -> label = None) parts
        && List.for_all
             (fun (c : case) ->
               match c.c_pattern.p_desc with
               | Ptuple ps -> List.length ps = List.length parts
               | Pany -> true
               | _ -> false)
             others
      in
      let stands_for key (part : expression) : expression =
        { part with
          e_desc =
            Ident
              ( { written = []; resolved = Local ("", key) },
                { primitive = None;
                  arrows = 0;
                  first_argument_is_int = false;
                  instance = Any;
                  parameter_arrows = []
                } );
          e_attributes = [];
          e_constraint = None;
          e_arrows = 0
        }
      in
      let translated =
        List.map
          (fun (label, part) -> label, part, fresh_key (), expression ctx part)
          parts
      in
      let running =
        List.length
          (List.filter (fun (_, _, _, r) -> not (is_plain_value r)) translated)
      in
      let first, ctx, parts =
        List.fold_left
          (fun (first, ctx, acc) (label, part, key, (r : result)) ->
            let i = List.length acc in
            let named c =
              let x = made_up ctx.names (Printf.sprintf "matched%d" (i + 1)) in
              ( first @ r.before @ [Star (x, c)],
                { ctx with
                  bound = (key, { rocq = x; kind = Variable }) :: ctx.bound;
                  names = SS.add x ctx.names
                } )
            in
            let given before v =
              ( first @ before,
                { ctx with
                  bound = (key, { rocq = ""; kind = Given v }) :: ctx.bound
                } )
            in
            let first, ctx =
              if is_plain_value r
              then given [] (plain_value r)
              else if running >= 2
              then
                match r.body with
                | Computation c -> named c
                | Value v -> named (R.Ret v)
              else
                match r.body with
                | Computation c when i > 0 || (on_several && guarded) -> named c
                | _ ->
                  let before, v = as_value r in
                  given before v
            in
            first, ctx, acc @ [label, stands_for key part])
          ([], ctx, []) translated
      in
      first, ctx, { s with e_desc = Tuple parts }
    | _ -> [], ctx, s
  in
  (fun (r : result) -> { r with before = functions_first (first @ r.before) })
  @@
  match exceptions, others with
  | [], [{ c_pattern = p; c_guard = None; c_body }] when eliminated p <> None ->
    (* one case, a record pattern of a type that is abstract in decl/ *)
    let_ ctx l
      { b_pattern = p; b_expression = s; b_loc = l; b_attributes = [] }
      c_body
  | ( [],
      [ { c_pattern = { p_desc = Pvar _ | Pany; _ } as p;
          c_guard = None;
          c_body
        } ] ) ->
    (* one case that takes every value: a [let] *)
    let_ ctx l
      { b_pattern = p; b_expression = s; b_loc = l; b_attributes = [] }
      c_body
  | [], _ -> (
    let several =
      (* a tuple written in place, every case a tuple or [_] *)
      match s.e_desc with
      | Tuple parts
        when List.for_all (fun (label, _) -> label = None) parts
             && List.for_all
                  (fun (c : case) ->
                    match c.c_pattern.p_desc with
                    | Ptuple ps -> List.length ps = List.length parts
                    | Pany -> true
                    | _ -> false)
                  others ->
        Some (List.map snd parts)
      | _ -> None
    in
    let guarded = List.exists (fun (c : case) -> c.c_guard <> None) others in
    match several with
    | None -> cases_ ctx l (expression ctx s) None others
    | Some parts ->
      (* At most one of the parts runs a call here (two or more are bound above,
         the first first). A call that is the first of the matched values is
         looked at by every case that Rocq makes, so it is a [let!]; one that is
         not the first may not be looked at, and stays where it is by a [let*]
         (GUIDE.md, section 7, problem 1). *)
      let rs =
        List.mapi
          (fun i part ->
            let r = expression ctx part in
            match r.body with
            | Computation c when i > 0 || guarded ->
              let x = made_up ctx.names (Printf.sprintf "matched%d" (i + 1)) in
              r.before @ [Star (x, c)], R.Name x
            | _ -> as_value r)
          parts
      in
      cases_ ctx l
        { before = List.concat_map fst (List.rev rs);
          body = Value (R.Literal "tt")
        }
        (Some (List.map snd rs))
        others)
  | [ec], _ -> (
    (* [match e with exception E p -> h | x -> k]: [match_exn] *)
    if ec.c_guard <> None then unported l "a guard (when) on an exception case";
    match ec.c_pattern.p_desc with
    | Pexception { p_desc = Pconstruct (c, args); _ } when c.c_exception <> None
      ->
      let exn = exception_rocq l (Option.get c.c_exception) in
      let hctx, binder =
        match args with
        | [] -> ctx, { R.b_pattern = R.Pany; b_type = None; b_label = Nolabel }
        | [p] ->
          let hctx, p = pattern ctx p in
          hctx, { R.b_pattern = p; b_type = None; b_label = Nolabel }
        | _ -> unported l "an exception with several arguments in a handler"
      in
      let handler = R.Fun ([binder], finish (expression hctx ec.c_body)) in
      let free (_ : int) = free_name ctx "result" in
      let continue_ =
        match others with
        | [ { c_pattern = { p_desc = Pvar (name, key); _ };
              c_guard = None;
              c_body
            } ] ->
          let kctx, x = bind ctx key name Variable in
          R.Fun
            ( [{ R.b_pattern = R.Pvar x; b_type = None; b_label = Nolabel }],
              finish (expression kctx c_body) )
        | _ ->
          let x = free 0 in
          let kctx = { ctx with names = SS.add x ctx.names } in
          R.Fun
            ( [{ R.b_pattern = R.Pvar x; b_type = None; b_label = Nolabel }],
              finish (cases_ kctx l (value (R.Name x)) None others) )
      in
      computation
        (call "match_exn"
           [fun_unit (finish (expression ctx s)); R.Name exn; handler; continue_])
    | _ -> unported l "an exception case that names no one exception")
  | _ :: _ :: _, _ -> unported l "a match with several exception cases"

and try_ (ctx : context) l (b : expression) (cases : case list) : result =
  match cases with
  | [{ c_pattern; c_guard = None; c_body }] -> (
    match c_pattern.p_desc with
    | Pconstruct (c, args) when c.c_exception <> None ->
      let exn = exception_rocq l (Option.get c.c_exception) in
      let hctx, binder =
        match args with
        | [] -> ctx, { R.b_pattern = R.Pany; b_type = None; b_label = Nolabel }
        | [p] ->
          let hctx, p = pattern ctx p in
          hctx, { R.b_pattern = p; b_type = None; b_label = Nolabel }
        | _ -> unported l "an exception with several arguments in a handler"
      in
      computation
        (call "try_with"
           [ fun_unit (finish (expression ctx b));
             R.Name exn;
             R.Fun ([binder], finish (expression hctx c_body)) ])
    | Pvar _ | Pany ->
      let hctx, p = pattern ctx c_pattern in
      computation
        (call "try_with_any"
           [ fun_unit (finish (expression ctx b));
             R.Fun
               ( [{ R.b_pattern = p; b_type = None; b_label = Nolabel }],
                 finish (expression hctx c_body) ) ])
    | _ -> unported l "a handler that names no one exception")
  | _ -> unported l "a try with several handlers, or with a guard"

and construct (ctx : context) l (c : constructor) (args : expression list) :
    result =
  match c.c_exception with
  | Some n ->
    (* [E v] as a value *)
    let before, vs = values ctx args in
    let payload =
      match vs with
      | [] -> R.Literal "tt"
      | [v] -> v
      | _ -> unported l "an exception with several arguments as a value"
    in
    { before;
      body = Value (call "exn_make" [R.Name (exception_rocq l n); payload])
    }
  | None ->
    let ctx, args, in_record =
      match c.c_inline, args with
      | None, _ -> ctx, args, false
      | Some names, [{ e_desc = Record (given, None); _ }] ->
        (* the fields by place, in the order of the type *)
        ( ctx,
          List.map
            (fun name ->
              match
                List.find_opt (fun ((f : field), _) -> f.f_name = name) given
              with
              | Some (_, Some e) -> e
              | _ ->
                unported l "an inline record with a field that is not given")
            names,
          true )
      | Some names, [{ e_desc = Record (given, Some base); _ }] -> (
        (* [C { t with f = v }], [t] the inline record that a pattern bound as a
           whole: the fields that are kept are the variables of the pattern *)
        match base.e_desc with
        | Ident ({ resolved = Local _ as key; _ }, info) -> (
          match lookup_bound ctx key with
          | Some { kind = Inline_record variables; _ } ->
            let ctx, args =
              List.fold_left
                (fun (ctx, acc) name ->
                  match
                    List.find_opt
                      (fun ((f : field), _) -> f.f_name = name)
                      given
                  with
                  | Some (_, Some e) -> ctx, acc @ [e]
                  | _ -> (
                    match List.assoc_opt name variables with
                    | Some x ->
                      (* the variable of the pattern, as a value that is already
                         there *)
                      let k = fresh_key () in
                      ( { ctx with
                          bound =
                            (k, { rocq = ""; kind = Given (R.Name x) })
                            :: ctx.bound
                        },
                        acc
                        @ [ { base with
                              e_desc =
                                Ident
                                  ( { written = []; resolved = Local ("", k) },
                                    info )
                            } ] )
                    | None ->
                      unported l
                        "an inline record with a field that is not given"))
                (ctx, []) names
            in
            ctx, args, true
          | _ -> unported l "an inline record that is not written in place")
        | _ -> unported l "an inline record that is not written in place")
      | Some _, _ -> unported l "an inline record that is not written in place"
    in
    let before, vs =
      if in_record
      then
        record_values ctx l
          (List.map2
             (fun name e -> Some name, e)
             (Option.value ~default:[] c.c_inline)
             args)
      else values ctx args
    in
    let v =
      match constructor_form l c, vs with
      | Builtin "::", [a; R.List tail] -> R.List (a :: tail)
      | Builtin "::", [a; b] -> R.Infix ("::", a, b)
      | Builtin "[]", [] -> R.List []
      | Builtin s, [] -> R.Literal s
      | Builtin s, vs -> call s vs
      | (Constructor s | Maker s), [] -> R.Name s
      | (Constructor s | Maker s), vs -> call s vs
    in
    { before; body = Value v }

(* The values of the fields of a record. OCaml does not fix the order in which
   it evaluates them: with calls in more than one field the port takes the
   fields in the order of the type, the last first, binds each call by [let*]
   and marks the place (GUIDE.md, section 2). *)
and record_values (ctx : context) l (fields : (string option * expression) list)
    : before list * R.term list =
  let rs = List.map (fun (_, e) -> expression ctx e) fields in
  let work = List.length (List.filter (fun r -> not (is_plain_value r)) rs) in
  if work <= 1
  then
    let vs = List.map as_value rs in
    List.concat_map fst (List.rev vs), List.map snd vs
  else
    (* each field that is not a plain value is bound by [let*], under the name
       of the field, the last field of the type first *)
    let number =
      match work with
      | 2 -> "two"
      | 3 -> "three"
      | 4 -> "four"
      | 5 -> "five"
      | 6 -> "six"
      | n -> string_of_int n
    in
    let mark =
      Mark
        (comment_fill_at 5
           (Printf.sprintf
              "(* PORT-GAP(record-order): %s, %s fields of the record are \
               calls: each is bound before the record, in the order of the \
               type, the last field first. *)"
              (lines_of_loc l) number))
    in
    keep "a record with calls in more than one field" l "record-order";
    let names = ref ctx.names in
    let bound =
      List.rev_map
        (fun ((name, _), r) ->
          if is_plain_value r
          then [], plain_value r
          else
            let base =
              match name with Some n -> sanitize n | None -> "field"
            in
            let rec free i =
              let x = if i = 0 then base else Printf.sprintf "%s%d" base i in
              if SS.mem x !names then free (i + 1) else x
            in
            let x = free 0 in
            names := SS.add x !names;
            field_binders := x :: !field_binders;
            [Star (x, finish r)], R.Name x)
        (List.combine fields rs)
    in
    (* [bound] is from the last field to the first *)
    mark :: List.concat_map fst bound, List.rev_map snd bound

and record (ctx : context) l (fields : (field * expression option) list) :
    result =
  let given =
    List.map
      (fun (f, e) ->
        match e with
        | Some e -> f, e
        | None -> unported l "a record with a field that is not given")
      fields
  in
  let before, vs =
    record_values ctx l (List.map (fun (f, e) -> Some f.f_name, e) given)
  in
  match
    ( (match given with (f, _) :: _ -> mutable_record f | [] -> None),
      match given with (f, _) :: _ -> abstract_maker f | [] -> None )
  with
  | Some (maker, _, qualifier), _ ->
    (* a record with a mutable field has a state: its maker, a computation *)
    { before; body = Computation (call (helper ctx l (qualifier ^ maker)) vs) }
  | None, Some maker ->
    (* a record of the file that is abstract in Rocq: its maker, a value *)
    { before; body = Value (call (helper ctx l maker) vs) }
  | None, None -> (
    match List.map (fun (f, _) -> field_rocq ctx l f) given with
    | names -> { before; body = Value (R.Record (List.combine names vs)) }
    | exception (Unported _ as original) -> (
      (* a record type that decl/ keeps abstract has a maker *)
      match given with
      | ({ f_type = { resolved = Global type_comps; _ }; _ }, _) :: _ -> (
        match Tables.find "type" type_comps with
        | t :: _ -> (
          let modules, name = split_last (String.split_on_char '.' t.rocq) in
          let maker = String.concat "." (modules @ ["mk_" ^ name]) in
          match Tables.find_rocq maker with
          | Some row -> { before; body = Value (call (whole_name row) vs) }
          | None -> raise original)
        | [] -> raise original)
      | _ -> raise original))

(* [{ e with f = v }]: a setter of the file, a value (GUIDE.md, section 4). *)
and update (ctx : context) l (fields : (field * expression option) list)
    (base : expression) : result =
  (match fields with
  | (f, _) :: _ when mutable_record f <> None ->
    unported l "the update of a record with a mutable field"
  | _ -> ());
  let in_text = fields_in_text fields in
  let setter = setter_for ctx l fields in_text in
  (* OCaml evaluates the record that is updated, then the new values *)
  let rbase = expression ctx base in
  let rs = List.map (fun (_, e) -> expression ctx e) in_text in
  let work = List.length (List.filter (fun r -> not (is_plain_value r)) rs) in
  if work > 1
  then
    unported l
      "a record update with calls in more than one field (record-order)";
  let before_base, vbase =
    if work = 1 && not (is_plain_value rbase)
    then
      (* both the record and a new value are calls: the record first *)
      (* the new values of the fields are written already: none of the words of
         the file *)
      let x = free_name ~also:(SS.elements (source_words ())) ctx "updated" in
      rbase.before @ [Star (x, finish { rbase with before = [] })], R.Name x
    else as_value rbase
  in
  let vs = List.map as_value rs in
  { before = before_base @ List.concat_map fst (List.rev vs);
    body = Value (call setter (vbase :: List.map snd vs))
  }

(* The fields that a record update gives, in the order of the text. *)
and fields_in_text (fields : (field * expression option) list) =
  List.sort
    (fun (_, (a : expression)) (_, (b : expression)) ->
      compare a.e_loc.start_char b.e_loc.start_char)
    (List.filter_map (fun (f, e) -> Option.map (fun e -> f, e) e) fields)

(* The key of a record type in the lists of the file's updates and setters. *)
and record_key (f : field) : string =
  match f.f_type.resolved with
  | Local (_, key) -> key
  | Global comps -> "the type " ^ String.concat "." comps
  | Predef s -> "the type " ^ s
  | In_file (modules, name) -> String.concat "." (modules @ [name])

(* The setter of the file for these fields of this record type: defined once,
   before the first definition that uses it, with the note of every place of the
   file where a record of the type is updated in exactly these fields. *)
and setter_for (ctx : context) l (fields : (field * expression option) list)
    (in_text : (field * expression) list) : string =
  let s = st () in
  let first =
    match fields with
    | (f, _) :: _ -> f
    | [] -> unported l "a record update without fields"
  in
  let key = record_key first in
  let names = List.map (fun ((f : field), _) -> f.f_name) in_text in
  match List.find_opt (fun (k, n, _) -> k = key && n = names) s.setters with
  | Some (_, _, name) -> helper ctx l name
  | None ->
    let sctx =
      { bound = [];
        names = SS.of_list ("t" :: names);
        type_variables = ref [];
        loose = ref [];
        uses_fuel = ref false;
        has_fuel = false;
        in_body = ref false
      }
    in
    (* the type of the record, the name in Rocq of each field of the type in its
       order, the type of each field that is given, and how OCaml names the
       first field *)
    let record_type, rocq_fields, given_types, first_field =
      match first.f_type.resolved with
      | Local (_, key) ->
        let decl =
          match List.assoc_opt key s.records with
          | Some d -> d
          | None ->
            unported l "an update of a record that the tool did not write"
        in
        let all =
          match decl.td_kind with
          | Record fields -> fields
          | _ -> unported l "an update of a type that is no record"
        in
        let type_name =
          match List.assoc_opt key s.types with
          | Some t -> home key ^ t
          | None ->
            unported l "an update of a record that the tool did not write"
        in
        let rocq_field n =
          match List.assoc_opt (key ^ "." ^ n) s.fields with
          | Some r when List.mem r s.shadowed ->
            unported l
              ("an update of a record whose field " ^ n
             ^ " has the name of a definition of the module")
          | Some r -> r
          | None -> unported l ("no field " ^ n)
        in
        ( R.Ty (type_name, []),
          List.map
            (fun (f : field_declaration) -> f.fd_name, rocq_field f.fd_name)
            all,
          List.map
            (fun n ->
              match
                List.find_opt (fun (f : field_declaration) -> f.fd_name = n) all
              with
              | Some f -> rocq_type sctx f.fd_loc f.fd_type
              | None -> unported l ("no field " ^ n))
            names,
          List.hd names )
      | Global type_comps ->
        let modules, _ = split_last type_comps in
        let record_type =
          rocq_type sctx l
            (Tconstr ({ written = []; resolved = first.f_type.resolved }, []))
        in
        ( record_type,
          List.map
            (fun n -> n, field_rocq sctx l { first with f_name = n })
            first.f_all,
          List.map
            (fun (_, (e : expression)) -> rocq_type sctx l e.e_type)
            in_text,
          Tables.ocaml_name (modules @ [List.hd names]) )
      | _ -> unported l "an update of a record of a module of the file"
    in
    if !(sctx.type_variables) <> []
    then unported l "an update of a record whose type has parameters";
    (* the name of the setter; with [_] where a definition of the file or
       another setter has it (the hand port's form, Simplified_named.v:
       [update_cost_metrics_] beside the compiler's [update_cost_metrics]) *)
    let name =
      let rec free name =
        if
          List.exists (fun (_, _, n) -> n = name) s.setters
          || SS.mem name s.top_names || SS.mem name s.level_values
        then free (name ^ "_")
        else name
      in
      helper ctx l (free ("update_" ^ String.concat "_" names))
    in
    let binder x ty =
      { R.b_pattern = R.Pvar x; b_type = Some ty; b_label = Nolabel }
    in
    (* (a field named [t]: the record under another name) *)
    let record_binder =
      (* not the name of a field of the record, given or left as it is (the
         projection of a field that is left stands under the binder) *)
      let rec free x =
        if
          List.mem x names
          || List.mem x (List.map sanitize names)
          || List.exists (fun (n, r) -> n = x || r = x) rocq_fields
        then free (x ^ "_")
        else x
      in
      free "t"
    in
    (* the binder of a field that is given: its name, as Rocq can write it ([at]
       is a word of Rocq) *)
    let given n = sanitize n in
    let body =
      R.Record
        (List.map
           (fun (n, rocq) ->
             ( rocq,
               if List.mem n names
               then R.Name (given n)
               else R.Field (R.Name record_binder, rocq) ))
           rocq_fields)
    in
    let places =
      List.filter_map
        (fun (k, n, (pl : loc)) ->
          if k = key && n = names then Some (lines_of_loc pl) else None)
        (List.sort
           (fun (_, _, (a : loc)) (_, _, (b : loc)) -> compare a.line b.line)
           s.updates)
    in
    let rec english = function
      | [] -> ""
      | [a] -> a
      | [a; b] -> a ^ " and " ^ b
      | a :: rest -> a ^ ", " ^ english rest
    in
    let note =
      Printf.sprintf "(* %s. [{ t with %s }]. *)" (english places)
        (String.concat "; " names)
    in
    let directive =
      R.fill ~ind:2 ~col:0
        [ "Extract Inlined Constant";
          name;
          "=>";
          R.quote
            (let t = record_binder in
             Printf.sprintf "(fun %s %s -> { %s with %s })" t
               (String.concat " " names) t
               (String.concat "; "
                  (List.mapi
                     (fun i n -> (if i = 0 then first_field else n) ^ " = " ^ n)
                     names)))
          ^ "." ]
    in
    s.pending
      <- s.pending
         @ [ R.Together
               [ R.Definition
                   { name;
                     type_variables = [];
                     binders =
                       binder record_binder record_type
                       :: List.map2
                            (fun n ty -> binder (given n) ty)
                            names given_types;
                     fuel = false;
                     structural = None;
                     result = record_type;
                     body;
                     note
                   };
                 R.Sentence directive ] ];
    s.setters <- (key, names, name) :: s.setters;
    s.top_names <- SS.add name s.top_names;
    name

and coercion (ctx : context) l (inner : expression) (target : ty) : result =
  (* [(x :> int)], [x] of a private type that decl/ declares: the function that
     decl/ has for that coercion, which runs nothing (the hand port's form,
     flow/Control_flow_graph.v) *)
  match inner.e_type, target with
  | ( Tconstr ({ resolved = Global comps; _ }, []),
      Tconstr ({ resolved = Predef "int"; _ }, []) ) -> (
    match Tables.coercion_to_int comps with
    | Some row ->
      let name = whole_name row in
      let before, v = as_value (expression ctx inner) in
      { before; body = Value (call name [v]) }
    | None ->
      unported l
        ("a coercion to int of " ^ Tables.ocaml_name comps
       ^ ", which decl/ does not declare"))
  | _ -> unported l "a coercion (e :> t)"

and apply (ctx : context) (e : expression) (f : expression)
    (args : (label * expression option) list) : result =
  let l = e.e_loc in
  (* [a |> g] and [g @@ a], [g] itself an application ([x |> f ~l:v]). OxCaml
     types each as ONE application, [a] the next argument without a label of
     [g]'s function, and so evaluates the arguments right to left in the order
     of the parameters: [v], then [x], where [~l] stands after the piped
     parameter. OCaml 5.4.1, whose typed tree the tool reads, types them as [g]
     applied to [a] (the operator is gone from the tree) and evaluates [a]
     first. The compiler is compiled by OxCaml, and the guide's order is
     OxCaml's ("[a |> f b] is [f b a]"): the tool writes the one application.
     The tree does not say that the source had the operator: the text of the
     source does, between the two parts ([a |> g]) or before them ([( |> ) a g],
     [Stdlib.( |> ) a g]). *)
  let operator_between first second =
    if first > second
    then ""
    else
      (* the tokens between the two places, but for the brackets, with nothing
         between them: no comment is a token *)
      String.concat ""
        (List.filter_map
           (fun t ->
             match t.t_token with
             | Parser.LPAREN | Parser.RPAREN -> None
             | _ -> Some (token_text t))
           (tokens_between first second))
  in
  let one_application =
    (* the one argument that the source gives: the tree may have with it the
       optional arguments that the application leaves out, and the arguments
       with a label that it leaves for later *)
    let piped =
      match
        List.filter_map
          (fun (label, a) ->
            match label, a with Nolabel, Some a -> Some a | _ -> None)
          args
      with
      | [a] -> Some a
      | _ -> None
    in
    (* Is the application a pipe of the source? [before]: the argument stands
       before the function side. An argument can stand before its function only
       by an operator: if that is not the pipe that the tool knows (an operator
       that the file defines by the same primitive), the tool does not know the
       order. *)
    let is_pipe (a : expression) =
      let before = a.e_loc.end_char <= f.e_loc.start_char in
      let pre =
        operator_between l.start_char
          (if before then a.e_loc.start_char else f.e_loc.start_char)
      in
      let mid =
        if before
        then operator_between a.e_loc.end_char f.e_loc.start_char
        else operator_between f.e_loc.end_char a.e_loc.start_char
      in
      let op = if before then "|>" else "@@" in
      if
        (mid = op && pre = "")
        || (mid = "" && (pre = op || pre = "Stdlib." ^ op))
      then true
      else if before
      then
        unported l
          "an application whose argument stands before its function, by an \
           operator that is not [|>]"
      else
        (* the function side, then the argument, and no pipe that the tool
           reads: an application as it is written ([(f a) x]). If the text has
           the operator all the same, the tool has not understood it. *)
        let has_operator text =
          let k = String.length text in
          let rec at i =
            i + 1 < k && ((text.[i] = '@' && text.[i + 1] = '@') || at (i + 1))
          in
          at 0
        in
        if has_operator pre || has_operator mid
        then unported l "an application with [@@] that the tool cannot read";
        (* OxCaml knows the pipe by its primitive, not by its name: a file may
           give it another ([external forward : .. = "%apply"]). So an
           application as it is written has nothing before its function side,
           and between that and the argument only arguments with a label. *)
        if pre <> ""
        then
          unported l
            "an application whose function side does not stand first in its \
             text";
        (if mid <> ""
         then
           let labelled_between =
             List.exists
               (fun (label, x) ->
                 match label, x with
                 | (Labelled _ | Optional _), Some (x : expression) ->
                   x.e_loc.start_char >= f.e_loc.end_char
                   && x.e_loc.end_char <= a.e_loc.start_char
                 | _ -> false)
               args
           in
           if not labelled_between
           then
             unported l
               "an application with a text between its function side and its \
                argument that the tool cannot read");
        false
    in
    match f.e_desc, piped with
    | Apply (h, given), Some a
      when f.e_constraint = None
           (* [x |> (g : t)]: OxCaml makes one application only where the
              function side is an application as it is WRITTEN; with a
              constraint around it the two compilers agree on the tree *)
           && is_pipe a ->
      List.iter
        (fun a ->
          loose ctx f.e_loc (Printf.sprintf "the attribute [@%s] is not kept" a))
        f.e_attributes;
      (* The arguments of [g] stand in the order of the parameters, those that
         it leaves out too; the arguments of the outer application are those of
         the parameters that are left, in their order. Each place that [g]
         leaves out takes the next argument of the outer application, which has
         its label; the others follow. *)
      let rec merge given outer =
        match given, outer with
        | (label, None) :: given, (label', a) :: outer ->
          if label <> label'
          then
            unported l
              "a pipe whose arguments are not in the order of the parameters";
          (label, a) :: merge given outer
        | x :: given, outer -> x :: merge given outer
        | [], outer -> outer
      in
      Some { e with e_desc = Apply (h, merge given args) }
    | _ -> None
  in
  (* an attribute of the function that is called ([(f [@inlined hint]) a]) *)
  (match f.e_desc with
  | Ident _ ->
    List.iter
      (fun a ->
        loose ctx f.e_loc (Printf.sprintf "the attribute [@%s] is not kept" a))
      f.e_attributes
  | _ -> ());
  match one_application with
  | Some e' -> expression ctx e'
  | None -> (
    if List.exists (fun (_, a) -> a = None) args
    then left_out ctx e f args
    else
      let given =
        List.map
          (fun (label, a) ->
            match a with Some a -> label, a | None -> assert false)
          args
      in
      let k = List.length given in
      let with_labels vs = List.map2 (fun (label, _) v -> label, v) given vs in
      (* the function with all the arguments of its type: a call *)
      let over_or_call ~before ~head ~arrows ~(extra : (label * R.term) list) vs
          =
        let args = extra @ with_labels vs in
        if k = arrows
        then { before; body = Computation (R.App (head, args)) }
        else if k > arrows && arrows > 0
        then
          (* [f a b c] where [f a b] is a call that gives a function *)
          let rec split n l =
            if n = 0
            then [], l
            else
              match l with
              | x :: l ->
                let a, b = split (n - 1) l in
                x :: a, b
              | [] -> [], []
          in
          let first, rest = split (arrows + List.length extra) args in
          let id = fresh () in
          { before = before @ [Bang (id, R.App (head, first))];
            body = Computation (R.App (R.Tmp id, rest))
          }
        else unported l "an application that the tool cannot count"
      in
      match f.e_desc with
      | Ident ({ resolved = Global ["Stdlib"; op]; _ }, info)
        when List.mem op kit_operators ->
        operator ctx e op info (List.map snd given)
      | Ident ({ resolved = Global ["Misc"; "fatal_error"]; _ }, _) when k = 1
        ->
        let before, vs = values ctx (List.map snd given) in
        { before; body = Computation (call "fatal_error" vs) }
      | Ident ({ resolved = Global ["Misc"; "fatal_errorf"]; _ }, _) -> (
        match given with
        | (_, { e_desc = Format_string s; _ }) :: rest ->
          let n = List.length rest in
          if n > 16 then unported l "a fatal error with more than 16 arguments";
          let before, vs = values ctx (List.map snd rest) in
          { before;
            body =
              Computation
                (call (Printf.sprintf "fatal_errorf%d" n) (R.String s :: vs))
          }
        | _ -> unported l "a fatal error whose format is not a literal")
      | Ident
          ( { resolved =
                Global
                  (["Stdlib__Lazy"; "force"] | ["CamlinternalLazy"; "force"]);
              _
            },
            _ )
        when k = 1 ->
        let before, vs = values ctx (List.map snd given) in
        { before; body = Computation (call "force" vs) }
      | Ident
          ( { resolved = (Local (name, _) | In_file (_, name)) as bound_name; _ },
            info ) -> (
        let before, vs =
          arguments ctx info.parameter_arrows (List.map snd given)
        in
        let found =
          (* the head is written bare, as [ident] writes a name: not where a
             name of the definition is the same *)
          match lookup_bound ctx bound_name, bound_name with
          | ( Some ({ rocq; kind = Function _ | Variable | Pure_value } as b),
              Local (_, key) ) ->
            Some { b with rocq = visible ctx l key rocq }
          | found, _ -> found
        in
        match found with
        | Some { rocq; kind = Function { parameters; fuel } } ->
          let extra =
            if fuel
            then (
              use_fuel ctx;
              [no_label (R.Name "fuel")])
            else []
          in
          if k >= parameters
          then
            over_or_call ~before ~head:(R.Name rocq) ~arrows:parameters ~extra
              vs
          else if fuel
          then
            (* a recursive function of the file with its first arguments only: a
               value, as one that is not recursive (the hand port's form,
               Simplify_let_cont_expr.v) *)
            { before;
              body = Value (R.App (R.Name rocq, extra @ with_labels vs))
            }
          else
            (* a function of the file with its first arguments only: a value.
               Among the arguments of a function of formats, the types at which
               it is taken are written *)
            let head =
              match List.assoc_opt rocq !schemes with
              | Some (scheme, variables) when !in_format_arguments -> (
                let instance = instance_of scheme f.e_type [] in
                try
                  rocq
                  ^ String.concat ""
                      (List.map
                         (fun (id, x) ->
                           match List.assoc_opt id instance with
                           | Some (Tvar _) | None -> raise Not_found
                           | Some t ->
                             Printf.sprintf " (%s:=%s)" x
                               (R.ty_text 0 (rocq_type ctx l t)))
                         variables)
                with Not_found | Unported _ -> rocq)
              | _ -> rocq
            in
            { before; body = Value (R.App (R.Name head, with_labels vs)) }
        | Some { kind = Given _ | Inline_record _; _ } ->
          unported l "the application of a value that is no name"
        | Some { rocq; kind = Projection } -> (
          match vs with
          | [v] ->
            { before; body = Value (R.Field (v, projection_field ctx rocq)) }
          | _ ->
            unported l "a projection of the file with more than one argument")
        | Some { rocq; kind = Variable | Pure_value } ->
          if k = f.e_arrows
          then
            { before; body = Computation (R.App (R.Name rocq, with_labels vs)) }
          else if k < f.e_arrows && k <= 4
          then (
            (* a variable with its first arguments only: nothing is known of
               it *)
            keep ("a variable with its first arguments only: " ^ rocq) l "papp";
            { before =
                before
                @ [ Mark
                      (Printf.sprintf
                         "(* PORT-GAP(papp): [%s] is a variable: what it runs \
                          when it has %d argument%s is not known. *)"
                         rocq k
                         (if k = 1 then "" else "s")) ];
              body =
                Computation
                  (R.App
                     ( R.Name (Printf.sprintf "papp%d" k),
                       no_label (R.Name rocq) :: with_labels vs ))
            })
          else unported l "an application that the tool cannot count"
        | None ->
          unported l ("the name " ^ name ^ ", which the tool did not see bound")
        )
      | Ident (({ resolved = Global comps; _ } as n), info) -> (
        let rows = Tables.find "value" comps in
        if rows = []
        then
          unported l
            ("the function " ^ Tables.ocaml_name comps
           ^ ", which decl/ does not declare");
        (* a function of formats: one declaration for each number of arguments
           after the format *)
        let rec format_at i = function
          | (_, { e_desc = Format_string s; _ }) :: _ -> Some (i, s)
          | _ :: rest -> format_at (i + 1) rest
          | [] -> None
        in
        match format_at 0 given with
        | Some (i, _) -> (
          let after = k - i - 1 in
          let wanted =
            List.find_opt
              (fun (r : Tables.row) ->
                r.arguments = k
                &&
                let suffix = string_of_int after in
                let n = String.length r.rocq and m = String.length suffix in
                n > m
                && String.sub r.rocq (n - m) m = suffix
                && not
                     (match r.rocq.[n - m - 1] with
                     | '0' .. '9' -> true
                     | _ -> false))
              rows
          in
          match wanted with
          | None ->
            unported l
              (Printf.sprintf "%s with %d arguments after its format"
                 (Tables.ocaml_name comps) after)
          | Some row ->
            let before, vs = values_with_formats ctx (List.map snd given) in
            { before;
              body =
                Computation
                  (R.App
                     ( R.Name
                         (bare_global ctx l
                            (rocq_name ~written:n.written ~comps row)),
                       with_labels vs ))
            })
        | None ->
          let row = List.hd rows in
          let head =
            R.Name (bare_global ctx l (rocq_name ~written:n.written ~comps row))
          in
          let before, vs =
            arguments ctx info.parameter_arrows (List.map snd given)
          in
          let arrows = info.arrows in
          if k >= arrows
          then over_or_call ~before ~head ~arrows ~extra:[] vs
          else if
            (* a declared function with its first arguments only: [pappN] *)
            k > 4
          then
            if not (Tables.partial_application_runs_nothing row.rocq ~given:k)
            then
              unported l
                "a partial application of more than 4 arguments of a function \
                 whose definition is not known to have more parameters"
            else
              (* the kit has no [papp5]: the [fun] of the arguments that are
                 left; the function runs nothing before it has them *)
              let rec left n (t : ty) =
                if n = 0
                then []
                else
                  match t with
                  | Tarrow (label, _, rest) -> label :: left (n - 1) rest
                  | Tabbreviation_of_function (_, _, expansion) ->
                    left n expansion
                  | _ -> unported l "an application that the tool cannot count"
              in
              let ctx', names =
                List.fold_left
                  (fun (ctx, acc) (label : label) ->
                    let base =
                      match label with
                      | Labelled s | Optional s -> sanitize s
                      | Nolabel -> "x"
                    in
                    let x = free_name ~also:(names_in (head :: vs)) ctx base in
                    { ctx with names = SS.add x ctx.names }, acc @ [x, label])
                  (ctx, [])
                  (left (arrows - k) e.e_type)
              in
              let before, vs = held ctx'.names (before, vs) in
              { before;
                body =
                  Value
                    (R.Fun
                       ( List.map
                           (fun (x, label) ->
                             { R.b_pattern = R.Pvar x;
                               b_type = None;
                               b_label = label
                             })
                           names,
                         R.App
                           ( head,
                             with_labels vs
                             @ List.map
                                 (fun (x, label) -> label, R.Name x)
                                 names ) ))
              }
          else
            let mark =
              if Tables.partial_application_runs_nothing row.rocq ~given:k
              then []
              else (
                keep
                  ("a declared function with its first arguments only: "
                 ^ row.rocq)
                  l "papp";
                [ Mark
                    (Printf.sprintf
                       "(* PORT-GAP(papp): [%s] is given %d argument%s; \
                        decl/ARITIES.tsv does not show that its definition has \
                        more parameters, so what runs here is not known. *)"
                       (match head with R.Name s -> s | _ -> "?")
                       k
                       (if k = 1 then "" else "s")) ])
            in
            { before = before @ mark;
              body =
                Computation
                  (R.App
                     ( R.Name (Printf.sprintf "papp%d" k),
                       no_label head :: with_labels vs ))
            })
      | Ident ({ resolved = Predef _; _ }, _) ->
        unported l "the application of a name that the tool cannot write"
      | _ ->
        (* the function is an expression: OCaml evaluates it after the
           arguments *)
        let before, vs = values ctx (List.map snd given) in
        let before_head, head = as_value (expression ctx f) in
        if k = f.e_arrows
        then
          { before = before @ before_head;
            body = Computation (R.App (head, with_labels vs))
          }
        else unported l "a partial application of a function that is no name")

(* The arguments of a function of formats: the format is its string. *)
and values_with_formats (ctx : context) (es : expression list) :
    before list * R.term list =
  let outside = !in_format_arguments in
  in_format_arguments := true;
  let rs =
    Fun.protect
      ~finally:(fun () -> in_format_arguments := outside)
      (fun () ->
        List.map
          (fun (e : expression) ->
            match e.e_desc with
            | Format_string s -> [], R.String s
            | _ -> as_value (expression ctx e))
          es)
  in
  List.concat_map fst (List.rev rs), List.map snd rs

(* An operator of the standard library that the kit or Rocq has. *)
and operator (ctx : context) (e : expression) op (info : value_info)
    (args : expression list) : result =
  let l = e.e_loc in
  let pure2 f =
    match args with
    | [_; _] -> (
      let before, vs = values ctx args in
      match vs with
      | [a; b] -> { before; body = Value (f a b) }
      | _ -> assert false)
    | _ -> unported l ("the operator " ^ op ^ " without its two arguments")
  in
  let pure1 f =
    match args with
    | [_] -> (
      let before, vs = values ctx args in
      match vs with [a] -> { before; body = Value (f a) } | _ -> assert false)
    | _ -> unported l ("the operator " ^ op ^ " without its argument")
  in
  let call2 name =
    match args with
    | [_; _] ->
      let before, vs = values ctx args in
      { before; body = Computation (call name vs) }
    | _ -> unported l ("the operator " ^ op ^ " without its two arguments")
  in
  let call1 name =
    match args with
    | [_] ->
      let before, vs = values ctx args in
      { before; body = Computation (call name vs) }
    | _ -> unported l ("the operator " ^ op ^ " without its argument")
  in
  let at_int = info.first_argument_is_int in
  match op with
  | "+" | "-" | "*" -> pure2 (fun a b -> R.Infix (op, a, b))
  | "~-" -> pure1 (fun a -> call "Z.opp" [a])
  | "succ" -> pure1 (fun a -> call "Z.succ" [a])
  | "pred" -> pure1 (fun a -> call "Z.pred" [a])
  | ("min" | "max") when at_int -> pure2 (fun a b -> call ("Z." ^ op) [a; b])
  | "=" when at_int -> pure2 (fun a b -> R.Infix ("=?", a, b))
  | "<>" when at_int -> pure2 (fun a b -> R.Infix ("<>?", a, b))
  | ("<" | "<=" | ">" | ">=") when at_int ->
    pure2 (fun a b -> R.Infix (op ^ "?", a, b))
  | "=" -> call2 "poly_equal"
  | "<>" -> call2 "poly_not_equal"
  | "compare" -> call2 "poly_compare"
  | "==" -> call2 "phys_equal"
  | "!=" -> call2 "phys_not_equal"
  | "not" -> pure1 (fun a -> call "negb" [a])
  | "fst" | "snd" -> pure1 (fun a -> call op [a])
  | "^" -> pure2 (fun a b -> call "String.append" [a; b])
  | "@" ->
    (st ()).list_scope <- true;
    pure2 (fun a b -> R.Infix ("++", a, b))
  | "ref" -> call1 "mk_ref"
  | "!" -> call1 "get"
  | ":=" -> call2 "set"
  | "ignore" -> call1 "ignore"
  | "/" -> call2 "int_div"
  | "mod" -> call2 "int_mod"
  | "&&" | "||" -> (
    match args with
    | [a; b] ->
      (* the second is not run when the first decides *)
      let before, va = as_value (expression ctx a) in
      let rb = expression ctx b in
      if is_plain_value rb
      then { before; body = Value (R.Infix (op, va, plain_value rb)) }
      else
        { before;
          body =
            Computation
              (call
                 (if op = "&&" then "and_then" else "or_else")
                 [va; finish rb])
        }
    | _ -> unported l ("the operator " ^ op ^ " without its two arguments"))
  | "raise" -> (
    match args with
    | [{ e_desc = Construct (({ c_exception = Some n; _ } as c), payload); _ }]
      ->
      ignore c;
      let before, vs = values ctx payload in
      let payload =
        match vs with
        | [] -> R.Literal "tt"
        | [v] -> v
        | _ -> unported l "an exception with several arguments"
      in
      { before;
        body =
          Computation (call "raise_" [R.Name (exception_rocq l n); payload])
      }
    | [_] -> call1 "raise_exn"
    | _ -> unported l "raise without its argument")
  | "|>" -> (
    (* [a |> f b] is [f b a] *)
    match args with
    | [a; g] -> expression ctx (applied_to e g a)
    | _ -> unported l "the operator |> without its two arguments")
  | "@@" -> (
    match args with
    | [g; a] -> expression ctx (applied_to e g a)
    | _ -> unported l "the operator @@ without its two arguments")
  | _ -> unported l ("the operator " ^ op ^ " at a type that is not int")

(* [g] applied to one more argument, [a]: where [g] is itself a function with
   its first arguments, [a] is the next one. *)
and applied_to (e : expression) (g : expression) (a : expression) : expression =
  match g.e_desc with
  | Apply (h, given) when g.e_arrows > 0 && g.e_attributes = [] ->
    (* [a] is the first argument without a label that [g] leaves out ([x |> f
       ~l:v]: the typed tree has [f] with its first argument left out), or the
       one after those that it gives *)
    let rec fill = function
      | (Nolabel, None) :: rest -> (Nolabel, Some a) :: rest
      | x :: rest -> x :: fill rest
      | [] -> [Nolabel, Some a]
    in
    { e with e_desc = Apply (h, fill given) }
  | _ -> { e with e_desc = Apply (g, [Nolabel, Some a]) }

(* ---- the definitions --------------------------------------------------- *)

(* What became of each definition of the donor: its name, its line, and one of
   [ported] (whole), [marked] (ported, with marks), [projection], [init],
   [unported]; then words. *)
let definitions : (string * int * string * string) list ref = ref []

let record_definition name (l : loc) outcome words =
  definitions := (name, l.line, outcome, words) :: !definitions

let lines_of (first : int) (last : int) =
  if first = last
  then string_of_int first
  else Printf.sprintf "%d-%d" first last

let note_of (first : int) (last : int) = "(* " ^ lines_of first last ^ " *)"

(* The attributes in the lines of an item of the file that are in none of the
   items under it: a mark for each. For the items that have no rule for their
   attributes: a module of the file, the abbreviation of a module. (No rule
   marks such an attribute: the rules mark the attributes of the items under it,
   and of other items. A row of another item for an attribute of the same name
   on the same line says nothing about these.) *)
let unmarked_attributes (i : item) ~(under : item list) : R.item list =
  let inside (a : loc) (l : loc) =
    a.start_char >= l.start_char && a.end_char <= l.end_char
  in
  let of_what =
    match i.i_desc with
    | Module (name, _, _) -> " of the module " ^ name
    | Module_type (name, _, _) -> " of the module type " ^ name
    | _ -> ""
  in
  let own =
    List.filter
      (fun ((a, l) : string * loc) ->
        ignore a;
        inside l i.i_loc
        && not (List.exists (fun (sub : item) -> inside l sub.i_loc) under))
      (st ()).file.attributes
  in
  (* one mark for the attributes of one name on one line, which says how many
     they are *)
  let places =
    List.sort_uniq compare
      (List.map (fun ((a, l) : string * loc) -> l.line, a) own)
  in
  List.map
    (fun (line, a) ->
      let those =
        List.filter
          (fun ((a', l) : string * loc) -> a' = a && l.line = line)
          own
      in
      let n = List.length those in
      let words =
        if n = 1
        then Printf.sprintf "the attribute [@%s]%s is not kept" a of_what
        else Printf.sprintf "%d attributes [@%s]%s are not kept" n a of_what
      in
      keep words (snd (List.hd those)) "loose";
      R.Comment
        (comment_fill
           (Printf.sprintf "(* PORT-GAP(loose): line %d, %s. *)" line words)))
    places

let fresh_context (top : context) ~has_fuel : context =
  held_names := [];
  made_names := [];
  binder_names_made := [];
  field_binders := [];
  globals_written := [];
  hidden_units := [];
  hidden_bare := [];
  bound_at_the_top := top.bound;
  { bound = top.bound;
    names = SS.empty;
    type_variables = ref [];
    loose = ref [];
    uses_fuel = ref false;
    has_fuel;
    in_body = ref false
  }

(* THE ATTRIBUTES THAT NO RULE LOOKED AT. Each rule marks the attributes of the
   form that it writes (an expression, a pattern, a binding). The typed tree has
   attributes at other places too (a pattern that the tool writes without
   reading it, the type of a constraint). For the part of the source that a
   definition is written from ([l]), every attribute that the reader found there
   has its mark: where the rules have marked fewer attributes of one name than
   the source has, the others are marked here, at the place of what has them.
   [l] is the whole binding: its left side (a pattern, the type that is written
   for it) can have attributes too. *)
let account_for_attributes (ctx : context) (l : loc) =
  let inside =
    List.filter
      (fun ((_, a) : string * loc) ->
        a.start_char >= l.start_char && a.end_char <= l.end_char)
      (st ()).file.attributes
  in
  let names = List.sort_uniq compare (List.map fst inside) in
  List.iter
    (fun name ->
      let words = Printf.sprintf "the attribute [@%s] is not kept" name in
      let marked () =
        List.filter (fun (_, w) -> w = words) !(ctx.loose) |> List.map fst
      in
      let places =
        List.filter_map
          (fun ((n, a) : string * loc) -> if n = name then Some a else None)
          inside
      in
      (* the marks that there must be: one for each attribute in [l] (those of
         the binding itself, which the rule of the binding has marked, are among
         them) *)
      let wanted = List.length places in
      List.iter
        (fun (a : loc) ->
          let lines = marked () in
          if List.length lines < wanted && not (List.mem a.line lines)
          then loose ctx a words)
        places;
      (* the attributes that are left (several of one name on one line have one
         mark): one mark that says how many *)
      let left = wanted - List.length (marked ()) in
      match places with
      | a :: _ when left > 0 ->
        loose ctx a
          (Printf.sprintf "%d more attribute%s [@%s] %s not kept" left
             (if left = 1 then "" else "s")
             name
             (if left = 1 then "is" else "are"))
      | _ -> ())
    names

let loose_mark (ctx : context) : string list =
  match List.sort compare !(ctx.loose) with
  | [] -> []
  | l ->
    [ comment_fill
        ("(* PORT-GAP(loose): "
        ^ String.concat "; "
            (List.map
               (fun (line, words) -> Printf.sprintf "line %d, %s" line words)
               l)
        ^ ". *)") ]

(* THE CHECKS OF A DEFINITION WHEN ITS TERM IS WHOLE (every definition that is
   ported goes through them: a function, a value): the names ([captured_global])
   and the values that are bound under the name of a field
   ([field_binder_misused]). The definition is not ported where one fails. *)
let whole_term_checks ?(type_variables = []) ~(binders : R.binder list)
    (l : loc) (body : R.term) =
  (match !hidden_units with
  | u :: _ ->
    unported l
      (Printf.sprintf
         "a thing of the unit %s is named where the module %s of the file \
          would be taken for the unit"
         u u)
  | [] -> ());
  (match !hidden_bare with
  | x :: _ ->
    unported l
      (Printf.sprintf
         "%s of another unit is written bare where the file has made a thing \
          of that name"
         x)
  | [] -> ());
  (match
     captured_global ~type_variables
       (List.concat_map
          (fun (b : R.binder) -> names_of_pattern b.b_pattern)
          binders)
       body
   with
  | Some x ->
    unported l
      (Printf.sprintf
         "the name %s is written for one thing and stands where a binder of \
          that name is another"
         x)
  | None -> ());
  match field_binder_misused !field_binders body with
  | Some f ->
    unported l
      (Printf.sprintf
         "a value of a record is bound under the name of its field %s, and \
          that name is used for another thing after it"
         f)
  | None -> ()

(* One function of the top of the file as a clause of Rocq. *)
let function_clause (top : context) ~has_fuel ~rocq ~note ~(upto : int)
    ?(attributes = []) ~(binding : loc) (e : expression) : R.clause * int * bool
    =
  let ctx = fresh_context top ~has_fuel in
  List.iter
    (fun a ->
      loose ctx e.e_loc (Printf.sprintf "the attribute [@%s] is not kept" a))
    attributes;
  let ctx', binders, body = function_parts ctx ~annotate:Always e in
  let parameters = List.length binders in
  let result = m (rocq_type ctx' e.e_loc (peel parameters e.e_type e.e_loc)) in
  let type_variables = List.map snd !(ctx.type_variables) in
  if type_variables <> []
  then schemes := (rocq, (e.e_type, !(ctx.type_variables))) :: !schemes;
  ctx.in_body := true;
  let body = body ctx' in
  (* a function that answers a function takes the arguments of that function
     too, as the hand port writes it (a function has all the arguments of its
     type, then [M]) *)
  let rec merged binders body =
    match answered body with
    | Some (more, body) -> merged (binders @ more) body
    | None -> binders, body
  in
  let binders, body, result =
    match merged binders body with
    | binders', body' when List.length binders' > parameters -> (
      (* the type of each such argument is that of its place in the type of the
         function *)
      let argument i =
        match peel i e.e_type e.e_loc with
        | Tarrow (_, a, _) -> a
        | Tabbreviation_of_function (_, _, Tarrow (_, a, _)) -> a
        | _ -> unported e.e_loc "a function with fewer arrows than parameters"
      in
      match
        ( List.mapi
            (fun i (b : R.binder) ->
              if i < parameters || b.b_type <> None
              then b
              else
                { b with b_type = Some (rocq_type ctx' e.e_loc (argument i)) })
            binders',
          m
            (rocq_type ctx' e.e_loc
               (peel (List.length binders') e.e_type e.e_loc)) )
      with
      | binders', result ->
        let more = List.length binders' - parameters in
        loose ctx e.e_loc
          (Printf.sprintf
             "the function answers a function: here it takes the argument%s of \
              that function too"
             (if more = 1 then "" else "s"));
        binders', body', result
      | exception Unported _ -> binders, body, result)
    | _ -> binders, body, result
  in
  let parameters = List.length binders in
  let body = in_place body in
  whole_term_checks ~type_variables ~binders e.e_loc body;
  let body = if !(ctx.uses_fuel) then R.Let_fuel body else body in
  account_for_attributes ctx binding;
  let marks = loose_mark ctx in
  let comments = take_comments upto in
  ( { R.name = rocq;
      type_variables;
      binders;
      fuel = has_fuel;
      structural = None;
      result;
      body;
      note = String.concat "\n" ((note :: marks) @ comments)
    },
    parameters,
    marks <> [] )

(* The type of a function of the file as that of a parameter of Rocq: the text,
   and the number of its arguments. *)
let parameter_type (top : context) (e : expression) : string * int =
  let ctx = fresh_context top ~has_fuel:false in
  let t =
    match e.e_type with
    | Tabbreviation_of_function (_, _, expansion) -> expansion
    | t -> t
  in
  let ty = rocq_type ctx e.e_loc t in
  let arguments =
    match ty with R.Arrow (args, _) -> List.length args | _ -> 0
  in
  let ty = match ty with R.Arrow _ -> ty | _ -> m ty in
  let variables =
    match List.map snd !(ctx.type_variables) with
    | [] -> ""
    | l -> "forall {" ^ String.concat " " l ^ " : Type}, "
  in
  variables ^ R.ty_text 0 ty, arguments

(* The guide's form for a function that is not ported: the mark, a parameter,
   and a text that fails if it is ever called. *)
let unported_function (top : context) ~rocq ~note ?(comments = []) (b : binding)
    what (where : loc) : R.item list * int =
  let ty, arguments =
    try parameter_type top b.b_expression
    with Unported _ -> (
      (* a type that has no form is abstract here: the function is not ported,
         and Rocq does nothing with a value of that type *)
      let s = st () in
      let before = s.abstract_types in
      let declare () =
        List.iter
          (fun (what, name) ->
            if not (List.mem_assoc what before)
            then
              s.pending
                <- s.pending
                   @ [ R.Sentence
                         (String.concat "\n"
                            [ comment_fill
                                (Printf.sprintf
                                   "(* PORT-GAP(unported): the tool has no \
                                    form for %s: [%s] stands for that type in \
                                    the types of the functions that are not \
                                    ported. Nothing of Rocq makes or reads a \
                                    value of it, and OCaml does not see its \
                                    name. *)"
                                   what name);
                              Printf.sprintf "Parameter %s : Type." name;
                              Printf.sprintf
                                "Extract Inlined Constant %s => \"Obj.t\"." name
                            ]) ])
          (List.rev s.abstract_types)
      in
      unwritable_is_abstract := true;
      match parameter_type top b.b_expression with
      | r ->
        unwritable_is_abstract := false;
        declare ();
        r
      | exception Unported (why, _) ->
        unwritable_is_abstract := false;
        raise
          (Refused
             (Printf.sprintf
                "line %d: the function %s is not ported (%s) and its type \
                 cannot be written (%s)"
                b.b_loc.line rocq what why)))
  in
  keep what where ("unported: " ^ rocq);
  ( [ R.Sentence
        (String.concat "\n"
           ([ note;
              comment_fill
                (Printf.sprintf
                   "(* PORT-GAP(unported): the tool has no form for %s (line \
                    %d). *)"
                   what where.line) ]
           @ comments
           @ [ R.fill ~ind:2 ~col:0 ["Parameter"; rocq; ": " ^ ty ^ "."];
               Printf.sprintf
                 "Extract Constant %s =>\n\
                 \  \"fun _ -> Misc.fatal_error \"\"PORT-GAP(unported): \
                  %s\"\"\"."
                 rocq rocq ])) ],
    arguments )

(* The guide's form for a value that the compiler computes when the module
   starts: a parameter, and the compiler's text. *)
(* The compiler's text of an expression, with each call of a function of the
   file BY PLACE: the ported function has no label, an optional argument is an
   option, and the compiler's text of such a call would not be taken (the hand
   port's form, Rebuilt_expr.v, [term_not_rebuilt]). The second part of the
   result: was a call written so? If a call leaves an argument out, the text is
   the compiler's as it stands. *)
let by_place_text (top : context) (e : expression) : string * bool =
  let changed = ref false in
  let file_function (x : expression) : string option =
    match x.e_desc with
    | Apply
        ( { e_desc = Ident ({ resolved = (Local _ | In_file _) as r; _ }, _); _ },
          _ ) -> (
      match lookup_bound top r with
      | Some { rocq; kind = Function _ } -> Some rocq
      | _ -> None)
    | _ -> None
  in
  let inside (y : expression) (z : expression) =
    z.e_loc.start_char <= y.e_loc.start_char
    && y.e_loc.end_char <= z.e_loc.end_char
    && (z.e_loc.start_char < y.e_loc.start_char
       || y.e_loc.end_char < z.e_loc.end_char)
  in
  (* a text as an argument: in brackets unless it is one word or has them *)
  let bracketed t =
    let t = String.trim t in
    let word =
      String.for_all
        (fun c ->
          (c >= 'a' && c <= 'z')
          || (c >= 'A' && c <= 'Z')
          || (c >= '0' && c <= '9')
          || c = '_' || c = '.' || c = '\'')
        t
    in
    let whole =
      (* one pair of brackets holds it all *)
      String.length t >= 2
      && t.[0] = '('
      &&
      let depth = ref 0 in
      let closes_at_end = ref true in
      String.iteri
        (fun i c ->
          if c = '(' then incr depth;
          if c = ')' then decr depth;
          if !depth = 0 && i < String.length t - 1 then closes_at_end := false)
        t;
      !closes_at_end
    in
    if word || whole then t else "(" ^ t ^ ")"
  in
  let rec text (x : expression) : string =
    match x.e_desc, file_function x with
    | Apply (_, args), Some rocq ->
      changed := true;
      String.concat " "
        (rocq
        :: List.map
             (fun (_, a) ->
               match a with None -> raise Exit | Some a -> argument a)
             args)
    | _ -> spliced x
  and argument (a : expression) : string =
    match a.e_desc with
    | Construct ({ c_name = "None"; _ }, []) when a.e_loc.ghost ->
      (* an optional argument that the call does not give *)
      "None"
    | Construct ({ c_name = "Some"; _ }, [v])
      when v.e_loc.start_char = a.e_loc.start_char
           && v.e_loc.end_char = a.e_loc.end_char ->
      (* an optional argument that the call gives with [~x:v] *)
      "(Some " ^ argument v ^ ")"
    | _ -> bracketed (text a)
  and spliced (x : expression) : string =
    (* the text of [x]; inside it, each outermost call of a function of the file
       by place *)
    let calls = ref [] in
    iter_expression ~pat:ignore
      ~exp:(fun (y : expression) ->
        if
          y != x && file_function y <> None && (not y.e_loc.ghost) && inside y x
        then calls := y :: !calls)
      x;
    let outer =
      List.sort
        (fun (a : expression) (b : expression) ->
          compare a.e_loc.start_char b.e_loc.start_char)
        (List.filter
           (fun (y : expression) ->
             not (List.exists (fun z -> z != y && inside y z) !calls))
           !calls)
    in
    let source = source_text x.e_loc in
    let base = x.e_loc.start_char in
    let b = Buffer.create 256 in
    let position = ref 0 in
    List.iter
      (fun (y : expression) ->
        let first = y.e_loc.start_char - base in
        if first >= !position
        then (
          Buffer.add_string b (String.sub source !position (first - !position));
          Buffer.add_string b ("(" ^ text y ^ ")");
          position := y.e_loc.end_char - base))
      outer;
    Buffer.add_string b
      (String.sub source !position (String.length source - !position));
    Buffer.contents b
  in
  match text e with
  | t -> t, !changed
  | exception Exit -> source_text e.e_loc, false

let init_value (top : context) ~rocq ~note ?(comments = []) (b : binding) why :
    R.item list =
  let ctx = fresh_context top ~has_fuel:false in
  let text, by_place = by_place_text top b.b_expression in
  (* A NAME OF THE FILE IN THE COPIED TEXT THAT HAS ANOTHER NAME IN THE ROCQ
     FILE, and so in the extracted file (a value that is defined again later, a
     name that Rocq or the kit has, an operator): the copied text would name
     another thing there, or nothing ([max_int] of the standard library for a
     [max_int] of the file). The calls that [by_place_text] has written again
     have the name of Rocq. *)
  (let bound_name (r : resolved) : (string * bound) option =
     match r with
     | Local (name, key) ->
       Option.map (fun b -> name, b) (List.assoc_opt key top.bound)
     | In_file (path, name) -> (
       match List.assoc_opt (path, name) (st ()).in_file_values with
       | Some (key, _) ->
         Option.map (fun b -> name, b) (List.assoc_opt key top.bound)
       | None -> None)
     | Global _ | Predef _ -> None
   in
   (* a part of the text that the tool cannot read (a [for] loop, an object):
      what it names cannot be held against the names of the Rocq file *)
   iter_expression ~pat:ignore
     ~exp:(fun (y : expression) ->
       match y.e_desc with
       | Other what ->
         raise
           (Refused
              (Printf.sprintf
                 "line %d: the value %s is copied as the compiler's text, and \
                  the tool cannot read a part of it (line %d: %s), so that it \
                  cannot tell what that part names"
                 b.b_loc.line rocq y.e_loc.line what))
       | Let_module (name, _) ->
         raise
           (Refused
              (Printf.sprintf
                 "line %d: the value %s is copied as the compiler's text, \
                  which makes a module (%s): the tool does not read what the \
                  module names"
                 b.b_loc.line rocq name))
       | _ -> ())
     b.b_expression;
   let heads = ref [] in
   iter_expression ~pat:ignore
     ~exp:(fun (y : expression) ->
       match y.e_desc with
       | Apply (({ e_desc = Ident ({ resolved; _ }, _); _ } as head), _) -> (
         match bound_name resolved with
         | Some (_, { kind = Function _; _ }) -> heads := head :: !heads
         | _ -> ())
       | _ -> ())
     b.b_expression;
   iter_expression ~pat:ignore
     ~exp:(fun (y : expression) ->
       match y.e_desc with
       | Ident ({ resolved; _ }, _) when not (by_place && List.memq y !heads)
         -> (
         match bound_name resolved with
         | Some (name, { rocq = written; _ }) when written <> name ->
           raise
             (Refused
                (Printf.sprintf
                   "line %d: the value %s is copied as the compiler's text, \
                    which names %s, and that is %s in the Rocq file"
                   b.b_loc.line rocq name written))
         | Some (name, _) when has_label y.e_type ->
           (* a function of the file with a label (or a value of the file that
              is one), as a value: in the extracted file it takes its arguments
              by place *)
           raise
             (Refused
                (Printf.sprintf
                   "line %d: the value %s is copied as the compiler's text, \
                    which names the function %s as a value, and that takes its \
                    arguments by place in the Rocq file"
                   b.b_loc.line rocq name))
         | _ -> ())
       | _ -> ())
     b.b_expression;
   (* A PART OF THE COPIED TEXT WHOSE TYPE HAS A LABEL and that names a thing of
      the file (a field of a record of the file that holds a function with a
      label, a call that leaves labelled arguments out): in the extracted file
      the things of this file take their arguments by place, and OCaml would
      read the text otherwise. *)
   let names_the_file (y : expression) =
     match y.e_desc with
     | Function _ ->
       (* (a function that is written there has the labels that it writes) *)
       false
     | _ ->
       (* (not what stands in a function that is written inside it: its labels
          are that function's own) *)
       let in_functions = ref [] in
       iter_expression ~pat:ignore
         ~exp:(fun (f : expression) ->
           match f.e_desc with
           | Function _ ->
             iter_expression ~pat:ignore
               ~exp:(fun (z : expression) -> in_functions := z :: !in_functions)
               f
           | _ -> ())
         y;
       let found = ref false in
       iter_expression ~pat:ignore
         ~exp:(fun (z : expression) ->
           match z.e_desc with
           | Ident ({ resolved; _ }, _)
             when bound_name resolved <> None && not (List.memq z !in_functions)
             ->
             (* (also the head of a call that is written again by place: a call
                that leaves labelled arguments out answers a function that takes
                them by place) *)
             found := true
           | _ -> ())
         y;
       !found
   in
   iter_expression ~pat:ignore
     ~exp:(fun (y : expression) ->
       if
         has_label y.e_type
         && (not (by_place && List.memq y !heads))
         && names_the_file y
       then
         raise
           (Refused
              (Printf.sprintf
                 "line %d: the value %s is copied as the compiler's text, and \
                  a part of that text (line %d) names a thing of the file and \
                  has a label in its type: in the Rocq file the things of the \
                  file take their arguments by place"
                 b.b_loc.line rocq y.e_loc.line)))
     b.b_expression);
  let ty =
    try R.ty_text 0 (rocq_type ctx b.b_loc b.b_expression.e_type)
    with Unported (why, _) ->
      raise
        (Refused
           (Printf.sprintf
              "line %d: the type of the value %s cannot be written (%s)"
              b.b_loc.line rocq why))
  in
  if !(ctx.type_variables) <> []
  then
    raise
      (Refused
         (Printf.sprintf "line %d: the value %s has a type with variables"
            b.b_loc.line rocq));
  [ R.Sentence
      (String.concat "\n"
         ([ note;
            comment_fill
              ("(* PORT-GAP(init): " ^ why
              ^
              if by_place
              then
                "; its text is the compiler's, with the arguments of the \
                 functions of this file by place. *)"
              else "; its text is the compiler's. *)") ]
         @ comments
         @ [ R.fill ~ind:2 ~col:0 ["Parameter"; rocq; ": " ^ ty ^ "."];
             Printf.sprintf "Extract Constant %s =>\n  %s." rocq (R.quote text)
           ])) ]

(* Is this function the projection of a field of a record of the file that has
   its name? *)
let projection_shape name (e : expression) : string option =
  (* the key of the record type, if the function reads the field of its name of
     its one parameter *)
  match e.e_desc with
  | Function
      ( [{ a_pattern = { p_desc = Pvar (_, key); _ }; a_default = None; _ }],
        Body
          { e_desc =
              Field
                ( { e_desc = Ident ({ resolved = Local (_, key'); _ }, _); _ },
                  { f_name; f_type = { resolved = Local (_, type_key); _ }; _ }
                );
            _
          } )
    when key = key' && f_name = name ->
    Some type_key
  | Function
      ( [ { a_pattern =
              { p_desc =
                  Precord
                    ( [ ( { f_name;
                            f_type = { resolved = Local (_, type_key); _ };
                            _
                          },
                          { p_desc = Pvar (_, key); _ } ) ],
                      _ );
                _
              };
            a_default = None;
            _
          } ],
        Body { e_desc = Ident ({ resolved = Local (_, key'); _ }, _); _ } )
    when key = key' && f_name = name ->
    Some type_key
  | _ -> None

let is_projection name (e : expression) : bool =
  match projection_shape name e with
  | Some type_key ->
    List.assoc_opt (type_key ^ "." ^ name) (st ()).fields = Some name
  | None -> false

(* What the tool has written for the file so far, to take back what a definition
   added when the definition turns out to have no form: the sentences that wait
   for their place (a setter, a number, a tuple with labels), their names, and
   the comments that are not written yet. *)
let save_state () : unit -> unit =
  let s = st () in
  let pending = s.pending
  and setters = s.setters
  and constants = s.constants
  and own_tuples = s.own_tuples
  and top_names = s.top_names
  and comments = s.comments in
  fun () ->
    s.pending <- pending;
    s.setters <- setters;
    s.constants <- constants;
    s.own_tuples <- own_tuples;
    s.top_names <- top_names;
    s.comments <- comments

let pending () =
  let s = st () in
  let p = s.pending in
  s.pending <- [];
  p

let top_name (l : loc) name =
  let s = st () in
  let rocq = sanitize name in
  (* a word of Rocq or of the kit takes [_], as in the hand port ([return_]):
     the extracted definition then has that name too *)
  if rocq <> name
  then
    keep
      (Printf.sprintf
         "the definition %s has a name of Rocq or of the kit: it is %s here \
          and in the extracted file"
         name rocq)
      l "loose";
  (* a name that the file defines again later: this definition takes [_] for
     each definition that follows, and the last one keeps the name (it is the
     one that the file gives to others) *)
  let rocq =
    match List.assoc_opt name s.to_come with
    | Some n when n > 0 ->
      s.to_come <- (name, n - 1) :: List.remove_assoc name s.to_come;
      let rec free name =
        if SS.mem name s.top_names then free (name ^ "_") else name
      in
      let renamed = free (rocq ^ String.make n '_') in
      keep
        (Printf.sprintf
           "the compiler defines %s again later in the file: this definition \
            is %s here and in the extracted file"
           name renamed)
        l "loose";
      renamed
    | _ -> rocq
  in
  if SS.mem rocq s.top_names
  then
    raise
      (Refused
         (Printf.sprintf "line %d: the file defines the name %s twice" l.line
            name));
  s.top_names <- SS.add rocq s.top_names;
  rocq

(* Is the value [name] of the modules that are open here in the interface of the
   file? *)
let is_exported name =
  let s = st () in
  let values = s.file.exported_values in
  let rec opaque (path : string list) (prefix : string list) =
    List.mem (prefix @ ["*"]) values
    || match path with [] -> false | m :: rest -> opaque rest (prefix @ [m])
  in
  List.mem (s.module_path @ [name]) values || opaque s.module_path []

(* The wrapper that gives a function its optional arguments (GUIDE.md, section
   4). At the top of the file it stands at the end of the extracted file. In a
   module of the file ([inner]: the name of the ported function there, which
   takes them by place) it is the text of a directive, as the hand port has it,
   and only for a function that the interface of the file has. *)
let optional_wrapper ?inner ~rocq (e : expression) : R.item list =
  let rec parameters (e : expression) =
    match e.e_desc with
    | Function
        (ps, Body ({ e_desc = Function _; e_attributes = []; _ } as inner)) ->
      List.map (fun (p : parameter) -> Some p) ps @ parameters inner
    | Function (ps, Body _) -> List.map (fun (p : parameter) -> Some p) ps
    | Function (ps, Cases _) ->
      List.map (fun (p : parameter) -> Some p) ps @ [None]
    | _ -> []
  in
  let ps = parameters e in
  let optional =
    List.filter_map
      (fun p ->
        match p with Some { a_label = Optional l; _ } -> Some l | _ -> None)
      ps
  in
  if optional = []
  then []
  else
    let callee = Option.value inner ~default:rocq in
    let names =
      List.mapi
        (fun i p ->
          (* (not the name of an optional argument of the function, nor that of
             the function that the wrapper calls) *)
          let rec free x =
            if List.mem x optional || x = callee || x = rocq
            then free (x ^ "_")
            else x
          in
          let positional = free (Printf.sprintf "x__%d" (i + 1)) in
          match p with
          | Some { a_label = Optional l; _ }
            when List.length (List.filter (fun l' -> l' = l) optional) > 1
                 || l = callee || l = rocq ->
            (* a label that the function has twice, or that is the name of the
               function: under a name of its own *)
            Printf.sprintf "?%s:%s" l positional, positional
          | Some { a_label = Optional l; _ } -> "?" ^ l, l
          | _ -> positional, positional)
        ps
    in
    let rec english = function
      | [] -> ""
      | [a] -> a
      | [a; b] -> a ^ " and " ^ b
      | a :: rest -> a ^ ", " ^ english rest
    in
    let mark =
      comment_fill
        (Printf.sprintf
           "(* PORT-GAP(verbatim): the wrapper that gives [%s] its optional \
            argument%s %s. *)"
           rocq
           (if List.length optional = 1 then "" else "s")
           (english (List.map (fun l -> "[?" ^ l ^ "]") optional)))
    in
    match inner with
    | None ->
      [ R.Ocaml_block
          { at_end = true;
            text =
              [ Printf.sprintf "let %s %s =" rocq
                  (String.concat " " (List.map fst names));
                Printf.sprintf "  %s %s" rocq
                  (String.concat " " (List.map snd names)) ];
            o_note = mark
          } ]
    | Some inner ->
      [ R.Sentence
          (String.concat "\n"
             [ mark;
               Printf.sprintf "Definition %s := %s." rocq inner;
               Printf.sprintf "Extract Constant %s =>\n  %s." rocq
                 (R.quote
                    (Printf.sprintf "fun %s -> %s %s"
                       (String.concat " " (List.map fst names))
                       inner
                       (String.concat " " (List.map snd names)))) ]) ]

(* One definition that is not recursive. *)
let value_binding (top : context ref) (item : item) (b : binding) : R.item list
    =
  let l = b.b_loc in
  let name, key =
    match b.b_pattern.p_desc with
    | Pvar (name, key) -> name, key
    | _ ->
      raise
        (Refused
           (Printf.sprintf "line %d: a definition whose left side is a pattern"
              l.line))
  in
  let note = note_of item.i_loc.line l.last_line in
  let bind_top rocq kind =
    top := { !top with bound = (key, { rocq; kind }) :: !top.bound }
  in
  let e = b.b_expression in
  let is_function = match e.e_desc with Function _ -> true | _ -> false in
  if is_function && is_projection name e
  then (
    (* Rocq has the projection under this name from the record *)
    bind_top name Projection;
    record_definition name l "projection" "";
    let comments = List.map (fun c -> R.Comment c) (take_comments l.end_char) in
    comments
    @ [ R.Comment
          (comment_fill
             (Printf.sprintf
                "(* PORT-GAP(loose): %s: the compiler's function [%s] reads \
                 the field of its name: it is the projection of the record, \
                 which Rocq prints after the type and not at this line; and in \
                 Rocq its result is not in [M]. *)"
                (lines_of item.i_loc.line l.last_line)
                name)) ])
  else
    let here_before = SS.mem (sanitize name) (st ()).top_names in
    let rocq = top_name l name in
    (let s = st () in
     if List.exists (fun (_, f) -> f = rocq) s.fields
     then
       if s.module_path <> [] && not here_before
       then
         (* in a module of the file, the name of a field of a record that is
            defined outside it: from here to the end of the module the field is
            written with the name of the file (the hand port's form,
            unboxing/Unboxers.v) *)
         s.shadowed <- rocq :: s.shadowed
       else
         raise
           (Refused
              (Printf.sprintf
                 "line %d: %s has the name of a field of a record of the file \
                  and is not its projection"
                 l.line name)));
    if is_function
    then (
      (* in a module of the file, a function with optional parameters: the
         ported function has another name if the interface has the function, and
         the wrapper has the compiler's name; else there is no wrapper *)
      let s = st () in
      let in_module = s.module_path <> [] in
      let wrapped = optional_wrapper ~rocq e <> [] in
      let public = rocq in
      let rocq, wrapper =
        if not (in_module && wrapped)
        then rocq, fun () -> optional_wrapper ~rocq e
        else if not (is_exported name)
        then rocq, fun () -> []
        else
          let rec free name =
            if SS.mem name s.top_names then free (name ^ "_") else name
          in
          let inner = free (rocq ^ "_") in
          s.top_names <- SS.add inner s.top_names;
          inner, fun () -> optional_wrapper ~inner ~rocq:public e
      in
      let take_back = save_state () in
      match
        function_clause !top ~has_fuel:false ~rocq ~note ~upto:l.end_char
          ~attributes:b.b_attributes ~binding:b.b_loc e
      with
      | clause, parameters, marked ->
        bind_top rocq (Function { parameters; fuel = false });
        record_definition name l (if marked then "marked" else "ported") "";
        [R.Definition clause] @ wrapper ()
      | exception Unported (what, where) ->
        take_back ();
        let comments = take_comments l.end_char in
        let items, parameters =
          unported_function !top ~rocq ~note ~comments b what where
        in
        bind_top rocq (Function { parameters; fuel = false });
        record_definition name l "unported" what;
        items @ wrapper ())
    else
      let ctx = fresh_context !top ~has_fuel:false in
      let take_back = save_state () in
      let translated =
        try
          let r = expression ctx e in
          let checked v =
            let ty = rocq_type ctx e.e_loc e.e_type in
            whole_term_checks
              ~type_variables:(List.map snd !(ctx.type_variables))
              ~binders:[] e.e_loc v;
            Ok (v, ty)
          in
          if is_plain_value r && not !(ctx.uses_fuel)
          then checked (plain_value r)
          else
            match r with
            | { before = [];
                body =
                  Computation
                    (R.App
                       ( R.Name ("papp1" | "papp2" | "papp3" | "papp4"),
                         (_, (R.Name _ as head)) :: args ))
              }
              when not !(ctx.uses_fuel) ->
              (* a declared function with its first arguments only, each at rest
                 and with no mark ([decl/ARITIES.tsv] shows that its definition
                 has more parameters, so nothing runs when the module starts):
                 the definition is the application itself (GUIDE.md, section 2,
                 PARTIAL APPLICATION, "a definition that is one"; the lint
                 judges it as a [pappN]) *)
              checked (R.App (head, args))
            | _ ->
              Error
                "a value that the compiler computes by a call when the module \
                 starts"
        with Unported (what, _) ->
          Error
            ("a value that the compiler computes when the module starts, and \
              for which the tool has no form (" ^ what ^ ")")
      in
      match translated with
      | Ok (v, ty) ->
        account_for_attributes ctx b.b_loc;
        let marks = loose_mark ctx in
        let comments = take_comments l.end_char in
        bind_top rocq Pure_value;
        record_definition name l (if marks <> [] then "marked" else "ported") "";
        [ R.Definition
            { R.name = rocq;
              type_variables = List.map snd !(ctx.type_variables);
              binders = [];
              fuel = false;
              structural = None;
              result = ty;
              body = v;
              note = String.concat "\n" ((note :: marks) @ comments)
            } ]
      | Error why ->
        take_back ();
        let comments = take_comments l.end_char in
        let items = init_value !top ~rocq ~note ~comments b why in
        if has_label e.e_type then labelled_inits := (key, l) :: !labelled_inits;
        bind_top rocq Pure_value;
        keep why l ("init: " ^ rocq);
        record_definition name l "init" why;
        items

(* Functions that are defined together: a Fixpoint on the fuel. A function of
   the group that has no form is a parameter before the Fixpoint, and the others
   are written again with that in view. *)
let recursive_group (top : context ref) (item : item) (bindings : binding list)
    : R.item list =
  let members =
    List.mapi
      (fun i (b : binding) ->
        match b.b_pattern.p_desc, b.b_expression.e_desc with
        | Pvar (name, key), Function _ ->
          let first = if i = 0 then item.i_loc.line else b.b_loc.line in
          name, key, b, note_of first b.b_loc.last_line
        | _ ->
          raise
            (Refused
               (Printf.sprintf
                  "line %d: a recursive definition that is no function"
                  b.b_loc.line)))
      bindings
  in
  let names =
    List.map
      (fun (name, _, (b : binding), _) -> name, top_name b.b_loc name)
      members
  in
  let take_back = save_state () in
  let rec attempt (left : (string * string * loc) list) =
    (* [left]: the members that are not ported: the name, why, where *)
    take_back ();
    let parameters =
      List.filter_map
        (fun (name, _, (b : binding), note) ->
          match List.find_opt (fun (n, _, _) -> n = name) left with
          | Some (_, what, where) ->
            let rocq = List.assoc name names in
            Some (name, unported_function !top ~rocq ~note b what where)
          | None -> None)
        members
    in
    let bound =
      List.map
        (fun (name, key, (b : binding), _) ->
          let rocq = List.assoc name names in
          match List.assoc_opt name parameters with
          | Some (_, arguments) ->
            ( key,
              { rocq; kind = Function { parameters = arguments; fuel = false } }
            )
          | None ->
            ( key,
              { rocq;
                kind =
                  Function
                    { parameters = count_parameters b.b_expression;
                      fuel = true
                    }
              } ))
        members
    in
    let inside = { !top with bound = bound @ !top.bound } in
    let left_items = ref [] in
    let results =
      List.filter_map
        (fun (name, _, (b : binding), note) ->
          let rocq = List.assoc name names in
          match List.find_opt (fun (n, _, _) -> n = name) left with
          | Some (_, what, where) ->
            (* the parameter, with the comments of the definition *)
            let comments = take_comments b.b_loc.end_char in
            left_items
              := !left_items
                 @ fst
                     (unported_function !top ~rocq ~note ~comments b what where);
            None
          | None -> (
            match
              function_clause inside ~has_fuel:true ~rocq ~note
                ~upto:b.b_loc.end_char ~attributes:b.b_attributes
                ~binding:b.b_loc b.b_expression
            with
            | clause, _, marked -> Some (name, b, Ok (clause, marked))
            | exception Unported (what, where) ->
              ignore (take_comments b.b_loc.end_char);
              Some (name, b, Error (what, where))))
        members
    in
    let failed =
      List.filter_map
        (fun (name, _, r) ->
          match r with
          | Error (what, where) -> Some (name, what, where)
          | Ok _ -> None)
        results
    in
    if failed <> []
    then attempt (left @ failed)
    else (
      top := inside;
      List.iter
        (fun (name, (b : binding), r) ->
          match r with
          | Ok (_, marked) ->
            record_definition name b.b_loc
              (if marked then "marked" else "ported")
              ""
          | Error _ -> ())
        results;
      List.iter
        (fun (name, what, (where : loc)) ->
          ignore where;
          let _, _, (b : binding), _ =
            List.find (fun (n, _, _, _) -> n = name) members
          in
          record_definition name b.b_loc "unported" what)
        left;
      let clauses =
        List.filter_map
          (fun (_, _, r) ->
            match r with Ok (c, _) -> Some c | Error _ -> None)
          results
      in
      let wrappers =
        List.concat_map
          (fun (name, (b : binding), _) ->
            optional_wrapper ~rocq:(List.assoc name names) b.b_expression)
          results
      in
      !left_items
      @ (if clauses = [] then [] else [R.Fixpoint clauses])
      @ wrappers)
  in
  attempt []

(* ---- types, exceptions, modules ---------------------------------------- *)

let refuse (l : loc) what =
  raise (Refused (Printf.sprintf "line %d: %s" l.line what))

(* A module of the file has a name that no other module of the file has, at any
   depth, and not the name of the file. Rocq finds [M.x] by the last [M] that it
   sees which has an [x], and OCaml by the type or by the place: a name of a
   module [M] of the top, written in a module that has an [M] of its own, would
   be taken for a thing of the second. The tool also writes the name of the file
   before a name where it must be told from another. *)
let new_module (l : loc) name =
  let s = st () in
  if name = s.file.unit_name
  then refuse l ("the module " ^ name ^ " has the name of the file");
  (* the modules of Rocq that the tool names in the text that it writes *)
  if
    List.mem name
      ["Z"; "String"; "Misc"; "Lazy"; "Stdlib"; "Stdlib_"; "Port_monad"]
  then
    refuse l
      ("the module " ^ name
     ^ " has the name of a module of Rocq that the text of the tool names");
  if SS.mem name s.every_module
  then refuse l ("the file has two modules with the name " ^ name);
  s.every_module <- SS.add name s.every_module

(* The names of the values that the file defines at its top. *)
let value_names (items : item list) : SS.t =
  List.fold_left
    (fun acc (i : item) ->
      match i.i_desc with
      | Value (_, bindings) ->
        List.fold_left
          (fun acc (b : binding) ->
            match b.b_pattern.p_desc with
            | Pvar (name, _) -> SS.add name acc
            | _ -> acc)
          acc bindings
      | _ -> acc)
    SS.empty items

let field_names (items : item list) : SS.t =
  List.fold_left
    (fun acc (i : item) ->
      match i.i_desc with
      | Type decls ->
        List.fold_left
          (fun acc (d : type_declaration) ->
            match d.td_kind with
            | Record fields ->
              List.fold_left
                (fun acc (f : field_declaration) -> SS.add f.fd_name acc)
                acc fields
            | _ -> acc)
          acc decls
      | _ -> acc)
    SS.empty items

(* The names of the functions at the top of the file that read the field of
   their name of their one parameter. *)
let projection_names (items : item list) : SS.t =
  List.fold_left
    (fun acc (i : item) ->
      match i.i_desc with
      | Value (false, bindings) ->
        List.fold_left
          (fun acc (b : binding) ->
            match b.b_pattern.p_desc with
            | Pvar (name, _) when projection_shape name b.b_expression <> None
              ->
              SS.add name acc
            | _ -> acc)
          acc bindings
      | _ -> acc)
    SS.empty items

(* The place, in the text of the declaration of a type, after its first [=]: the
   first token [=] of the compiler's lexer inside the declaration (a [=] in a
   comment is no token). *)
let definition_equal (d : type_declaration) : int option =
  List.find_map
    (fun t ->
      match t.t_token with
      | Parser.EQUAL -> Some (t.t_end - d.td_loc.start_char - 1)
      | _ -> None)
    (tokens_between d.td_loc.start_char d.td_loc.end_char)

(* The text of the definition of a type, after its [=]. *)
let definition_text (d : type_declaration) : string =
  let text = source_text d.td_loc in
  match definition_equal d with
  | Some i -> String.trim (String.sub text (i + 1) (String.length text - i - 1))
  | None -> refuse d.td_loc ("the type " ^ d.td_name ^ " has no definition")

(* The line of the compiler's file where that text begins. *)
let definition_first_line (d : type_declaration) : int =
  let text = source_text d.td_loc in
  match definition_equal d with
  | Some i ->
    let rec go j line =
      if j >= String.length text
      then line
      else
        match text.[j] with
        | '\n' -> go (j + 1) (line + 1)
        | ' ' | '\t' | '\r' -> go (j + 1) line
        | _ -> line
    in
    go (i + 1) d.td_loc.line
  | None -> d.td_loc.line

(* What that text is, in the words of the first comment of the file. *)
let definition_words (d : type_declaration) : string =
  match d.td_kind with
  | Record _ -> "record"
  | Variant constructors ->
    if
      List.exists
        (fun (c : constructor_declaration) -> c.cd_inline <> None)
        constructors
    then "variant-and-record"
    else "variant"
  | Abstract | Open_type -> "type"

let x__ n = List.init n (fun i -> Printf.sprintf "x__%d" (i + 1))

let tuple_of = function [x] -> x | l -> "(" ^ String.concat ", " l ^ ")"

(* The place of a type among the types that the compiler defines together ([type
   a = .. and b = ..]). The compiler's text of all of them is the text of the
   first. *)
type group_role =
  | Alone
  | Carrier of string
      (** the first of them: the text of all, after the [=] of the first *)
  | Member  (** another of them: it has no text of its own *)

(* The words of the text of a type, an arrow with what is before it: for a line
   that is broken at the arrows. *)
let arrow_words text =
  let rec join = function
    | a :: "->" :: rest -> (a ^ " ->") :: join rest
    | a :: rest -> a :: join rest
    | [] -> []
  in
  let rec outside depth acc word = function
    | [] -> List.rev (word :: acc)
    | "->" :: rest when depth = 0 -> outside depth ("->" :: word :: acc) "" rest
    | w :: rest ->
      let count c = List.length (String.split_on_char c w) - 1 in
      outside
        (depth + count '(' - count ')')
        acc
        (if word = "" then w else word ^ " " ^ w)
        rest
  in
  join (outside 0 [] "" (String.split_on_char ' ' text))

(* The strongly connected components of a graph, each after those that it
   reaches; in each the nodes in the order in which they are given. *)
let components (nodes : string list) (edges : string -> string list) :
    string list list =
  let index = Hashtbl.create 17 in
  let low = Hashtbl.create 17 in
  let stack = ref [] in
  let counter = ref 0 in
  let result = ref [] in
  let rec visit v =
    Hashtbl.replace index v !counter;
    Hashtbl.replace low v !counter;
    incr counter;
    stack := v :: !stack;
    List.iter
      (fun w ->
        if not (Hashtbl.mem index w)
        then (
          visit w;
          Hashtbl.replace low v (min (Hashtbl.find low v) (Hashtbl.find low w)))
        else if List.mem w !stack
        then
          Hashtbl.replace low v
            (min (Hashtbl.find low v) (Hashtbl.find index w)))
      (edges v);
    if Hashtbl.find low v = Hashtbl.find index v
    then
      let rec pop acc =
        match !stack with
        | w :: rest ->
          stack := rest;
          if w = v then w :: acc else pop (w :: acc)
        | [] -> acc
      in
      let component = pop [] in
      result := List.filter (fun n -> List.mem n component) nodes :: !result
  in
  List.iter (fun v -> if not (Hashtbl.mem index v) then visit v) nodes;
  List.rev !result

(* What the items around a type say of it. *)
type type_facts =
  { head : bool;
        (** its definition is the compiler's text at the head of the extracted
            file *)
    group : group_role;
    hidden_later : bool;
        (** a module that the same items define after it has a type of its name:
            the strings of its directives cannot name the type *)
    later_constructors : SS.t;
        (** the constructors of the variants that the same items define after it
        *)
    later_fields : SS.t;
        (** the fields of the records that the same items define after it: OCaml
            reads a field whose record it does not know as that of the last
            record that has it, so the last one has the plain name *)
    type_names : SS.t;
        (** the names that the types of these items have in Rocq *)
    field_names : SS.t
        (** those among them that have the name of a field of another record of
            these items: the field keeps the name *)
  }

let source_lines (l : loc) : string list =
  String.split_on_char '\n' (source_text l)

(* A type that the file defines (GUIDE.md, section 4).

   PLAIN: a variant or a record whose names are free in Rocq, without an inline
   record, is an Inductive or a Record of Rocq with the compiler's names, and
   Rocq prints its definition; an abbreviation is a Definition.

   GIVEN: a variant with an inline record, a variant one of whose constructors
   is a constructor of another type of the file too, a record one of whose
   fields has a name that is taken: the type [t_] with the strings by which Rocq
   prints its constructors (the form of decl/, which tools/given.py makes again
   from the definition), and [t] is that type with the compiler's own text for
   its definition.

   AT THE HEAD: a type whose name a value of the file has too gets [_] in Rocq,
   so Rocq cannot print its definition under the compiler's name. The definition
   is the compiler's text, which stands at the head of the extracted file, and
   the Rocq type has the strings of the form; so has every type of the file that
   such a type names, since its definition must stand before.

   Any other is refused. *)
let type_declaration (top : context) ~values ~projections ~(facts : type_facts)
    (item : item) (d : type_declaration) : R.item list =
  let s = st () in
  let l = d.td_loc in
  let lines = lines_of item.i_loc.line l.last_line in
  if d.td_private then refuse l ("the private type " ^ d.td_name);
  (* the types of OCaml that the kit and decl/ name in their OCaml texts (a type
     of the file with such a name can stand at the head of the extracted file,
     where every later [int] would be it) *)
  if
    List.mem d.td_name
      [ "int";
        "bool";
        "unit";
        "string";
        "list";
        "option";
        "exn";
        "ref";
        "lazy_t";
        "array";
        "char";
        "float";
        "int32";
        "int64";
        "nativeint";
        "bytes";
        "in_channel";
        "out_channel";
        "format";
        "format4";
        "format6" ]
  then
    refuse l
      ("the type " ^ d.td_name
     ^ " has the name of a type of OCaml that the texts of the kit name");
  let taken_by_value =
    SS.mem d.td_name values
    || sanitize d.td_name <> d.td_name
    || SS.mem d.td_name facts.field_names
  in
  (* in a module of the file the definition cannot stand at the head: the type
     has the mark in Rocq and the strings of the form, and its definition is the
     text of an abbreviation that Rocq prints at its place (the hand port's
     form, lifting/Lifted_constant.v) *)
  let member = facts.group = Member in
  let in_place = taken_by_value && (not facts.head) && not member in
  (* Does the definition name a type of a module that the file makes with a
     functor INSIDE another module of the file (a type of FILE__local whose name
     in decl/ has the modules around it: [FILE__local.M.N.HV.t] for the
     compiler's [HV.t])? Rocq cannot print such a definition: it would print the
     name of the declaration, and OCaml has the type under the name that the
     file gives the module. The definition is then the compiler's text. (A
     module that the file makes with a functor at its top is [FILE__local.G] in
     decl/, and Rocq prints [G.t], which is the compiler's name.) *)
  let names_local =
    let found = ref false in
    let ty =
      iter_ty (fun (n : name) ->
          match n.resolved with
          | Global (u :: _ as comps) when Common.is_local_unit u -> (
            match Tables.find_type comps with
            | Some rocq ->
              if List.length (String.split_on_char '.' rocq) > 3
              then found := true
            | None -> found := true)
          | _ -> ())
    in
    Option.iter ty d.td_manifest;
    (match d.td_kind with
    | Variant cs ->
      List.iter
        (fun (c : constructor_declaration) ->
          List.iter ty c.cd_arguments;
          Option.iter
            (List.iter (fun (f : field_declaration) -> ty f.fd_type))
            c.cd_inline)
        cs
    | Record fs -> List.iter (fun (f : field_declaration) -> ty f.fd_type) fs
    | Abstract | Open_type -> ());
    !found
  in
  (* the compiler's text of the definition, after its [=] *)
  let definition_text (d : type_declaration) =
    match facts.group with Carrier text -> text | _ -> definition_text d
  in
  let rocq =
    let rec free name =
      if SS.mem name s.top_names then free (name ^ "_") else name
    in
    if taken_by_value then free (sanitize d.td_name ^ "_") else d.td_name
  in
  if SS.mem rocq s.top_names
  then refuse l ("the file defines the name " ^ rocq ^ " twice");
  let ctx = fresh_context top ~has_fuel:false in
  let parameters =
    List.map
      (fun (p : ty) ->
        match p with
        | Tvar (id, name) -> type_variable ctx id name
        | _ ->
          refuse l
            ("a parameter of the type " ^ d.td_name ^ " that is no variable"))
      d.td_parameters
  in
  let ty l' t =
    try rocq_type ctx l' t
    with Unported (what, _) ->
      refuse l' ("in the type " ^ d.td_name ^ ": " ^ what)
  in
  let register name =
    set_home d.td_key;
    s.types <- (d.td_key, name) :: List.remove_assoc d.td_key s.types
  in
  let comments = List.map (fun c -> R.Comment c) (take_comments l.end_char) in
  (* a label in the type of a function: the type that Rocq prints has none (the
     hand port's mark, unboxing/Unboxers.v) *)
  let label_marks ~plain =
    let rec labels (t : ty) : string list =
      match t with
      | Tarrow (label, a, b) ->
        (match label with
          | Labelled x -> ["~" ^ x]
          | Optional x -> ["?" ^ x]
          | Nolabel -> [])
        @ labels a @ labels b
      | Ttuple l -> List.concat_map (fun (_, t) -> labels t) l
      | Tconstr (_, args) | Tabbreviation_of_function (_, args, _) ->
        List.concat_map labels args
      | Tvar _ | Tvariant _ | Tother _ -> []
    in
    let of_types what (l' : loc) types =
      match List.concat_map labels types with
      | [] -> []
      | found ->
        keep "a label in a type of the file" l' "loose";
        [ R.Comment
            (comment_fill
               (Printf.sprintf
                  "(* PORT-GAP(loose): %s, in the compiler %s has the label%s \
                   %s; %s. *)"
                  (lines_of_loc l') what
                  (if List.length found > 1 then "s" else "")
                  (String.concat ", " (List.map (fun x -> "[" ^ x ^ "]") found))
                  (if plain
                   then "the type that Rocq prints has no label"
                   else
                     "the type in Rocq has no label (the definition in OCaml \
                      is the compiler's text, which has it)"))) ]
    in
    (match d.td_manifest with
      | Some t -> of_types ("the type [" ^ d.td_name ^ "]") l [t]
      | None -> [])
    @
    match d.td_kind with
    | Record fields ->
      List.concat_map
        (fun (f : field_declaration) ->
          of_types ("the field [" ^ f.fd_name ^ "]") f.fd_loc [f.fd_type])
        fields
    | Variant constructors ->
      List.concat_map
        (fun (c : constructor_declaration) ->
          of_types
            ("the constructor [" ^ c.cd_name ^ "]")
            c.cd_loc
            (c.cd_arguments
            @
            match c.cd_inline with
            | Some fields ->
              List.map (fun (f : field_declaration) -> f.fd_type) fields
            | None -> []))
        constructors
    | Abstract | Open_type -> []
  in
  (* The marks of the labels stand after the comments. Their words say whether
     Rocq prints the definition, which is known where the definition is written:
     [label_place] stands for them until then. *)
  let was_plain = ref (not (in_place || facts.head || facts.group <> Alone)) in
  let label_place = R.Comment "(* the marks of the labels *)" in
  let comments = comments @ [label_place] in
  (* An attribute of the definition ([@@unboxed]), of a field, of a constructor
     or of a type that it names. Where Rocq prints the definition it is not
     kept; where the definition is the compiler's text, that text has it. *)
  let attribute_marks ~plain =
    if not plain
    then []
    else
      let mark written =
        keep
          (Printf.sprintf "the attribute %s of the type %s is not kept" written
             d.td_name)
          l "loose";
        R.Comment
          (comment_fill
             (Printf.sprintf
                "(* PORT-GAP(loose): %s, the attribute %s of the type [%s] is \
                 not kept. *)"
                lines written d.td_name))
      in
      let named l =
        List.filter (fun a -> a <> "ocaml.doc" && a <> "ocaml.text") l
      in
      List.map (fun a -> mark ("[@@" ^ a ^ "]")) (named d.td_attributes)
      @ List.map
          (fun a -> mark ("[@" ^ a ^ "] (inside the definition)"))
          (named d.td_inner_attributes)
  in
  let note =
    if facts.group <> Alone
    then (* one note stands before all the types of the group *) ""
    else if facts.head
    then
      Printf.sprintf
        "(* %s. The type stands at the head of the extracted file. *)" lines
    else "(* " ^ lines ^ " *)"
  in
  (* the compiler's text of the definition, for the head of the extracted
     file *)
  let block () =
    if parameters <> [] && d.td_kind = Abstract
    then
      refuse l
        ("the abbreviation " ^ d.td_name
       ^ " has parameters and must stand at the head of the extracted file");
    R.Ocaml_block { at_end = false; text = source_lines l; o_note = note }
  in
  (* the type under the name [t_], and [t] with the compiler's text *)
  let inner_name () =
    if SS.mem (rocq ^ "_") s.top_names
    then refuse l ("the file has the name " ^ rocq ^ "_");
    s.top_names <- SS.add (rocq ^ "_") s.top_names;
    rocq ^ "_"
  in
  (* the variables of the type as OCaml writes them *)
  let ocaml_variables =
    List.map
      (fun (p : ty) ->
        match p with Tvar (_, Some name) -> "'" ^ name | _ -> "'a")
      d.td_parameters
  in
  let alias inner =
    s.type_texts
      <- s.type_texts
         @ [ ( rocq,
               (match facts.group with
               | Alone -> Some (definition_first_line d, d.td_loc.last_line)
               | Carrier _ | Member -> None),
               definition_words d ) ];
    match parameters with
    | [] ->
      [ R.Sentence (Printf.sprintf "Definition %s : Type := %s." rocq inner);
        R.Sentence
          (Printf.sprintf "Extract Constant %s =>\n  %s." rocq
             (R.quote (definition_text d))) ]
    | _ ->
      [ R.Sentence
          (Printf.sprintf "Definition %s (%s : Type) : Type := %s %s." rocq
             (String.concat " " parameters)
             inner
             (String.concat " " parameters));
        R.Sentence
          (Printf.sprintf "Extract Constant %s %s =>\n  %s." rocq
             (String.concat " " (List.map R.quote ocaml_variables))
             (R.quote (definition_text d))) ]
  in
  (* [type NAME_definition = NAME and NAME = ..]: the compiler's definition
     under its own name, at its place *)
  let definition_in_place () =
    if parameters <> []
    then
      refuse l
        ("the type " ^ d.td_name
       ^ " of a module of the file has parameters and a name that is taken");
    let rec free name =
      if SS.mem name s.top_names then free (name ^ "_") else name
    in
    let name = free (d.td_name ^ "_definition") in
    s.top_names <- SS.add name s.top_names;
    keep
      (Printf.sprintf
         "the type %s has a name that is taken: it is %s in Rocq, and its \
          definition is the text of the abbreviation %s"
         d.td_name rocq name)
      l "verbatim";
    [ R.Sentence
        (comment_fill
           (Printf.sprintf
              "(* PORT-GAP(verbatim): %s, the compiler's definition of [%s] is \
               the text of this abbreviation, which Rocq prints at this place \
               as [type %s = %s and %s = ..]. The name [%s] cannot be the \
               abbreviation's: in Rocq it is taken. *)"
              lines d.td_name name d.td_name d.td_name d.td_name)
        ^ "\n"
        ^ Printf.sprintf "Definition %s : Type := %s." name rocq);
      R.Sentence
        (Printf.sprintf "Extract Constant %s =>\n  %s." name
           (R.quote
              (d.td_name ^ "\n\nand " ^ d.td_name ^ " =\n" ^ definition_text d)))
    ]
  in
  (* the note of a type whose definition is the text of such an abbreviation:
     tools/given.py takes the definition of a type from the compiler's lines
     only, so the strings of the directives of the type need a mark *)
  let in_place_note () =
    keep
      (Printf.sprintf
         "the type %s: the strings of its directives are not checked against \
          its definition, which is the text of an abbreviation"
         d.td_name)
      l "type";
    let mark =
      comment_fill
        (Printf.sprintf
           "(* PORT-GAP(type): the type is [%s] in Rocq, where the name [%s] \
            is taken. The strings of its directives are the form of the \
            compiler's definition; that definition stands below as the text of \
            an abbreviation, and tools/given.py makes the form again only from \
            a definition that stands at its own lines. *)"
           rocq d.td_name)
    in
    if note = "" then mark else note ^ "\n" ^ mark
  in
  (* the type as an annotation in a string of a directive *)
  let annotation =
    match parameters with
    | [] -> d.td_name
    | [_] -> "_ " ^ d.td_name
    | l ->
      "(" ^ String.concat ", " (List.map (fun _ -> "_") l) ^ ") " ^ d.td_name
  in
  let items =
    match d.td_kind, d.td_manifest with
    | Abstract, Some t ->
      let body = ty l t in
      register rocq;
      s.top_names <- SS.add rocq s.top_names;
      if in_place
      then
        comments
        @ [ R.Together
              ([ R.Type_abbreviation
                   { a_name = rocq;
                     a_parameters = parameters;
                     a_body = body;
                     a_note = note
                   };
                 R.Sentence
                   (Printf.sprintf "Extract Inlined Constant %s => %s." rocq
                      (R.quote d.td_name)) ]
              @ definition_in_place ()) ]
      else if facts.head
      then
        comments
        @ [ R.Together
              [ block ();
                R.Type_abbreviation
                  { a_name = rocq;
                    a_parameters = parameters;
                    a_body = body;
                    a_note = ""
                  };
                R.Sentence
                  (Printf.sprintf "Extract Inlined Constant %s => %s." rocq
                     (R.quote d.td_name)) ] ]
      else
        comments
        @ [ R.Type_abbreviation
              { a_name = rocq;
                a_parameters = parameters;
                a_body = body;
                a_note = note
              } ]
    | Abstract, None -> refuse l ("the abstract type " ^ d.td_name)
    | Open_type, _ -> refuse l ("the extensible type " ^ d.td_name)
    | ( (Variant _ | Record _),
        Some (Tconstr (({ resolved = Local _; _ } as n), [])) )
      when (not facts.head) && (not in_place) && facts.group = Alone
           && parameters = [] ->
      (* [type t = u = { .. }], [u] a type of the file: an abbreviation of [u]
         in Rocq, with the compiler's text. The reader gives the constructors
         and the fields of [t] as those of [u]. (The hand port's form,
         unboxing/Unboxing_types.v.) *)
      let body = ty l (Tconstr (n, [])) in
      register rocq;
      s.top_names <- SS.add rocq s.top_names;
      was_plain := false;
      comments
      @ [ R.Together
            [ R.Type_abbreviation
                { a_name = rocq;
                  a_parameters = [];
                  a_body = body;
                  a_note = note
                };
              R.Sentence
                (Printf.sprintf "Extract Constant %s =>\n  %s." rocq
                   (R.quote (definition_text d))) ] ]
    | (Variant _ | Record _), Some _ ->
      refuse l ("the type " ^ d.td_name ^ " is given again from another module")
    | Variant constructors, None ->
      List.iter
        (fun (c : constructor_declaration) ->
          if c.cd_result <> None
          then refuse c.cd_loc ("the type " ^ d.td_name ^ " is a GADT"))
        constructors;
      let names =
        (* the name in Rocq of each constructor *)
        List.fold_left
          (fun acc (c : constructor_declaration) ->
            let rec free name =
              if SS.mem name s.top_names || List.mem name (List.map snd acc)
              then free (name ^ "_")
              else name
            in
            acc @ [c.cd_name, free c.cd_name])
          [] constructors
      in
      (* a constructor that another type of the file has too must be printed
         with its type: OCaml takes the bare name for the last type *)
      let told =
        List.exists (fun (c, r) -> c <> r) names
        || List.exists
             (fun (c : constructor_declaration) ->
               SS.mem c.cd_name facts.later_constructors)
             constructors
      in
      let inline =
        List.exists
          (fun (c : constructor_declaration) -> c.cd_inline <> None)
          constructors
      in
      let plain =
        (not told) && (not inline) && (not facts.head) && (not in_place)
        && facts.group = Alone && not names_local
      in
      was_plain := plain;
      s.top_names <- SS.add rocq s.top_names;
      let inductive =
        if plain || facts.head || in_place || member
        then rocq
        else inner_name ()
      in
      (* the type is known while its constructors are written: it may be
         recursive *)
      register inductive;
      let arguments (c : constructor_declaration) =
        match c.cd_inline with
        | Some fields_ ->
          List.map
            (fun (f : field_declaration) -> ty f.fd_loc f.fd_type)
            fields_
        | None -> List.map (ty c.cd_loc) c.cd_arguments
      in
      let rocq_constructors =
        List.map
          (fun (c : constructor_declaration) ->
            List.assoc c.cd_name names, arguments c)
          constructors
      in
      register rocq;
      List.iter
        (fun (c, r) ->
          (* the constructors of Rocq that the text of the tool writes bare,
             also where the compiler's file has no such constructor (an argument
             that is left out is [None]): Rocq would take the one of the file
             for them *)
          if List.mem r kit_names || List.mem r kit_capitals
          then
            refuse d.td_loc
              ("the constructor " ^ c ^ " of the type " ^ d.td_name
             ^ " has a name of the kit that the tool writes");
          s.top_names <- SS.add r s.top_names;
          s.constructors <- (d.td_key ^ "." ^ c, r) :: s.constructors)
        names;
      let inductive_item note =
        R.Inductive
          { i_name = inductive;
            i_parameters = parameters;
            i_constructors = rocq_constructors;
            i_note = note
          }
      in
      if plain
      then comments @ [inductive_item note]
      else
        let t = annotation in
        if facts.hidden_later && told
        then
          refuse l
            ("the type " ^ d.td_name
           ^ " has a constructor that another type has too, and a module after \
              it has a type of its name");
        (* [(e : t)], or [e] where the name of the type would mean another type
           at a use (tools/given.py takes both) *)
        let typed e =
          if facts.hidden_later then e else Printf.sprintf "(%s : %s)" e t
        in
        let builder (c : constructor_declaration) =
          match c.cd_inline with
          | Some fields_ ->
            let xs = x__ (List.length fields_) in
            Printf.sprintf "(fun %s -> %s)" (tuple_of xs)
              (typed
                 (Printf.sprintf "%s { %s }" c.cd_name
                    (String.concat "; "
                       (List.map2
                          (fun (f : field_declaration) x ->
                            f.fd_name ^ " = " ^ x)
                          fields_ xs))))
          | None -> (
            if not told
            then c.cd_name
            else
              match x__ (List.length c.cd_arguments) with
              | [] -> Printf.sprintf "(%s : %s)" c.cd_name t
              | xs ->
                Printf.sprintf "(fun %s -> (%s %s : %s))" (tuple_of xs)
                  c.cd_name (tuple_of xs) t)
        in
        let arm i (c : constructor_declaration) =
          let f = Printf.sprintf "f__%d" (i + 1) in
          match c.cd_inline with
          | Some fields_ ->
            let xs = x__ (List.length fields_) in
            Printf.sprintf "%s { %s } -> %s %s" c.cd_name
              (String.concat "; "
                 (List.map2
                    (fun (f : field_declaration) x -> f.fd_name ^ " = " ^ x)
                    fields_ xs))
              f (String.concat " " xs)
          | None -> (
            match x__ (List.length c.cd_arguments) with
            | [] -> Printf.sprintf "%s -> %s ()" c.cd_name f
            | xs ->
              Printf.sprintf "%s %s -> %s %s" c.cd_name (tuple_of xs) f
                (String.concat " " xs))
        in
        let builders = List.map builder constructors in
        let match_ =
          (* the form has it where a string is a function *)
          if
            List.exists
              (fun b -> String.length b > 4 && String.sub b 0 4 = "(fun")
              builders
          then
            " "
            ^ R.quote
                (Printf.sprintf "(fun %s x__0 -> match %s with %s)"
                   (String.concat " "
                      (List.mapi
                         (fun i _ -> Printf.sprintf "f__%d" (i + 1))
                         constructors))
                   (if facts.hidden_later then "x__0" else typed "x__0")
                   (String.concat " | " (List.mapi arm constructors)))
          else ""
        in
        let directive =
          R.Sentence
            (Printf.sprintf "Extract Inductive %s => %s [ %s ]%s." inductive
               (R.quote d.td_name)
               (String.concat " " (List.map R.quote builders))
               match_)
        in
        if in_place
        then
          comments
          @ [ R.Together
                ([inductive_item (in_place_note ()); directive]
                @ definition_in_place ()) ]
        else if facts.head
        then comments @ [R.Together [block (); inductive_item ""; directive]]
        else if member
        then comments @ [R.Together [inductive_item note; directive]]
        else
          comments
          @ [R.Together ([inductive_item note; directive] @ alias inductive)]
    | Record fields_, None
      when List.exists (fun (f : field_declaration) -> f.fd_mutable) fields_ ->
      (* A record with a mutable field (the hand port's form,
         Rebuilt_static_const.v): the type is abstract in Rocq, with a maker in
         the monad (the record has a state), a function for each field that does
         not change, and a getter and a setter in the monad for each mutable
         field. The OCaml definition is the compiler's text. *)
      if facts.head || in_place || parameters <> []
      then
        refuse l
          ("the type " ^ d.td_name
         ^ " has a mutable field, and a name that is taken or parameters");
      was_plain := false;
      let maker = "mk_" ^ d.td_name in
      let function_names =
        maker
        :: List.concat_map
             (fun (f : field_declaration) ->
               if f.fd_mutable
               then ["get_" ^ f.fd_name; "set_" ^ f.fd_name]
               else [f.fd_name])
             fields_
      in
      List.iter
        (fun name ->
          if
            SS.mem name s.top_names
            || sanitize name <> name
            || (SS.mem name values && not (SS.mem name projections))
          then
            refuse l
              ("the type " ^ d.td_name ^ " has a mutable field, and the name "
             ^ name ^ " is taken"))
        (rocq :: function_names);
      s.top_names <- SS.union (SS.of_list (rocq :: function_names)) s.top_names;
      register rocq;
      s.records <- (d.td_key, d) :: s.records;
      s.mutable_records
        <- ( d.td_key,
             ( maker,
               List.filter_map
                 (fun (f : field_declaration) ->
                   if f.fd_mutable then Some f.fd_name else None)
                 fields_ ) )
           :: s.mutable_records;
      List.iter
        (fun (f : field_declaration) ->
          if not f.fd_mutable
          then s.fields <- (d.td_key ^ "." ^ f.fd_name, f.fd_name) :: s.fields)
        fields_;
      let type_of (f : field_declaration) =
        R.ty_text 1 (ty f.fd_loc f.fd_type)
      in
      let names =
        String.concat " "
          (List.map (fun (f : field_declaration) -> f.fd_name) fields_)
      in
      keep
        ("the record " ^ d.td_name
       ^ " has a mutable field: the type is abstract in Rocq")
        l "type";
      comments
      @ [ R.Sentence
            (String.concat "\n"
               ([ note;
                  comment_fill
                    (Printf.sprintf
                       "(* PORT-GAP(type): the record has a mutable field. In \
                        Rocq the type is abstract: [%s] makes a record (in the \
                        monad: the record has a state), a function of the name \
                        of a field that does not change reads it, and [get_f] \
                        and [set_f] read and set a mutable field [f] (in the \
                        monad). The OCaml definition is the compiler's text; \
                        the functions are realised by OCaml texts written for \
                        this file, and Rocq prints them here as definitions \
                        that the compiler does not have. *)"
                       maker);
                  Printf.sprintf "Parameter %s : Type." rocq;
                  Printf.sprintf "Extract Constant %s =>\n  %s." rocq
                    (R.quote (definition_text d));
                  R.fill ~ind:2 ~col:0
                    [ "Parameter";
                      maker;
                      ": "
                      ^ String.concat " -> " (List.map type_of fields_)
                      ^ " -> M " ^ rocq ^ "." ];
                  Printf.sprintf "Extract Constant %s => %s." maker
                    (R.quote
                       (Printf.sprintf "fun %s -> { %s }" names
                          (String.concat "; "
                             (List.map
                                (fun (f : field_declaration) -> f.fd_name)
                                fields_)))) ]
               @ List.concat_map
                   (fun (f : field_declaration) ->
                     if f.fd_mutable
                     then
                       [ R.fill ~ind:2 ~col:0
                           [ "Parameter";
                             "get_" ^ f.fd_name;
                             Printf.sprintf ": %s -> M %s." rocq
                               (R.ty_text 2 (ty f.fd_loc f.fd_type)) ];
                         Printf.sprintf "Extract Constant get_%s => %s."
                           f.fd_name
                           (R.quote (Printf.sprintf "fun t -> t.%s" f.fd_name));
                         R.fill ~ind:2 ~col:0
                           [ "Parameter";
                             "set_" ^ f.fd_name;
                             Printf.sprintf ": %s -> %s -> M unit." rocq
                               (type_of f) ];
                         Printf.sprintf "Extract Constant set_%s =>\n  %s."
                           f.fd_name
                           (R.quote
                              (* (a field named [t]: the record under another
                                 name) *)
                              (let t =
                                 if f.fd_name = "t" then "t__0" else "t"
                               in
                               Printf.sprintf "fun %s %s -> %s.%s <- %s" t
                                 f.fd_name t f.fd_name f.fd_name)) ]
                     else
                       [ R.fill ~ind:2 ~col:0
                           [ "Parameter";
                             f.fd_name;
                             Printf.sprintf ": %s -> %s." rocq
                               (R.ty_text 0 (ty f.fd_loc f.fd_type)) ];
                         Printf.sprintf "Extract Constant %s => %s." f.fd_name
                           (R.quote (Printf.sprintf "fun t -> t.%s" f.fd_name))
                       ])
                   fields_)) ]
    | Record fields_, None ->
      (* the name in Rocq of each field: a field whose name is taken (a word of
         Rocq or of the kit, a field of an earlier record or of a later one, a
         type of the file, a function of the file that is not its projection)
         gets [_]. So of the records that have a field of one name the last has
         the plain name (the hand port's form, Simplify_let_cont_expr.v). *)
      let names_with ~projections =
        List.fold_left
          (fun acc (f : field_declaration) ->
            let taken name =
              SS.mem name s.top_names
              || SS.mem name facts.later_fields
              || sanitize name <> name
              || List.mem name (List.map snd acc)
              || SS.mem name facts.type_names
              || (SS.mem name values && not (SS.mem name projections))
            in
            let rec free name =
              if taken name then free (name ^ "_") else name
            in
            acc @ [f.fd_name, free f.fd_name])
          [] fields_
      in
      let names = names_with ~projections in
      let plain =
        List.for_all (fun (f, r) -> f = r) names
        && (not facts.head) && (not in_place) && facts.group = Alone
        && not names_local
      in
      was_plain := plain;
      (* Rocq prints the function of a field only for a plain record: for
         another one, a function of the file that reads the field of its name is
         a definition like any other, and the field gives it the name *)
      let names = if plain then names else names_with ~projections:SS.empty in
      s.top_names <- SS.add rocq s.top_names;
      let record =
        if plain || facts.head || in_place || member
        then rocq
        else inner_name ()
      in
      register record;
      let record_fields =
        List.map
          (fun (f : field_declaration) ->
            List.assoc f.fd_name names, ty f.fd_loc f.fd_type)
          fields_
      in
      register rocq;
      List.iter
        (fun (f, r) ->
          s.top_names <- SS.add r s.top_names;
          s.fields <- (d.td_key ^ "." ^ f, r) :: s.fields)
        names;
      s.records <- (d.td_key, d) :: s.records;
      let record_item note =
        R.Record_type
          { r_name = record;
            r_parameters = parameters;
            r_fields = record_fields;
            r_note = note
          }
      in
      if plain
      then comments @ [record_item note]
      else
        let t = annotation in
        if facts.hidden_later
        then
          refuse l
            ("the record " ^ d.td_name
           ^ " has strings that name it, and a module after it has a type of \
              its name");
        let xs = x__ (List.length fields_) in
        let record_text =
          Printf.sprintf "({ %s } : %s)"
            (String.concat "; "
               (List.map2
                  (fun (f : field_declaration) x -> f.fd_name ^ " = " ^ x)
                  fields_ xs))
            t
        in
        let builder =
          Printf.sprintf "(fun %s -> %s)" (tuple_of xs) record_text
        in
        let match_ =
          Printf.sprintf "(fun f__1 x__0 -> let %s = x__0 in f__1 %s)"
            record_text (String.concat " " xs)
        in
        let directives =
          R.Sentence
            (Printf.sprintf "Extract Inductive %s => %s\n  [ %s ]\n  %s." record
               (R.quote d.td_name) (R.quote builder) (R.quote match_))
          :: List.map
               (fun (f, r) ->
                 R.Sentence
                   (Printf.sprintf
                      "Extract Inlined Constant %s =>\n\
                      \  \"(fun (x__0 : %s) -> x__0.%s)\"."
                      r t f))
               names
        in
        if in_place
        then
          comments
          @ [ R.Together
                ((record_item (in_place_note ()) :: directives)
                @ definition_in_place ()) ]
        else if facts.head
        then comments @ [R.Together (block () :: record_item "" :: directives)]
        else if member
        then comments @ [R.Together (record_item note :: directives)]
        else
          comments
          @ [R.Together ((record_item note :: directives) @ alias record)]
  in
  List.concat_map
    (fun (i : R.item) ->
      if i == label_place
      then label_marks ~plain:!was_plain @ attribute_marks ~plain:!was_plain
      else [i])
    items

(* An exception of the file (GUIDE.md, section 4). *)
let exception_ (item : item) name key (arguments : ty list) : R.item list =
  let s = st () in
  let l = item.i_loc in
  if arguments <> [] then refuse l ("the exception " ^ name ^ " has arguments");
  if SS.mem name s.top_names
  then refuse l ("the file has the name " ^ name ^ " twice");
  if List.exists (fun (_, n) -> n = name) s.exceptions
  then refuse l ("the file has two exceptions of the name " ^ name);
  if List.mem name kit_names || List.mem name kit_capitals
  then
    refuse l
      ("the exception " ^ name ^ " has a name of the kit that the tool writes");
  s.top_names <- SS.add name s.top_names;
  s.exceptions <- (key, name) :: s.exceptions;
  [ R.Ocaml_block
      { at_end = false;
        text = source_lines l;
        o_note =
          Printf.sprintf
            "(* %s. The exception stands at the head of the extracted file. *)"
            (lines_of l.line l.last_line)
      };
    R.Sentence
      (Printf.sprintf
         "Parameter %s : exception unit.\n\
          Extract Inlined Constant %s =>\n\
         \  \"((fun () -> %s), (function %s -> Some () | _ -> None))\"."
         name name name name) ]

(* The abbreviations of modules that decl/Simplify_import.v has. *)
let simplify_import_modules (decl_dir : string) : SS.t =
  let prefix = "Module " in
  List.fold_left
    (fun acc line ->
      let n = String.length prefix in
      if String.length line > n && String.sub line 0 n = prefix
      then
        match String.split_on_char ' ' line with
        | _ :: name :: ":=" :: _ -> SS.add name acc
        | _ -> acc
      else acc)
    SS.empty
    (Tables.lines (Filename.concat decl_dir "Simplify_import.v"))

(* [open M] at the top of the file. *)
let open_ ~decl_dir (item : item) (n : name) : R.item list =
  let s = st () in
  let l = item.i_loc in
  let block words =
    R.Ocaml_block
      { at_end = false;
        text = source_lines l;
        o_note = "(* " ^ lines_of l.line l.last_line ^ words ^ " *)"
      }
  in
  match n.resolved with
  | Global comps when source_comps comps = ["Simplify_import"] ->
    let declared = simplify_import_modules decl_dir in
    s.imports_simplify_import <- true;
    s.opens <- comps :: s.opens;
    List.iter
      (fun (path, a, target) ->
        if
          path = n.written && SS.mem a declared
          && not (List.mem_assoc a s.abbreviations)
        then s.abbreviations <- s.abbreviations @ [a, target])
      s.file.imported_abbreviations;
    [block ""]
  | Global comps -> (
    match Tables.module_rocq comps with
    | Some rocq ->
      (match String.split_on_char '.' rocq with
      | u :: _ -> require u
      | [] -> ());
      s.opens <- comps :: s.opens;
      [block ""; R.Sentence ("Import " ^ rocq ^ ".")]
    | None ->
      refuse l
        ("the file opens "
        ^ String.concat "." n.written
        ^ ", of which decl/ declares nothing"))
  | _ ->
    refuse l
      ("the file opens the module "
      ^ String.concat "." n.written
      ^ " of its own")

(* [module A = P] at the top of the file, and those that follow it directly:
   abbreviations of the file's own library (GUIDE.md, section 1). The library is
   taken where the first of them stands. *)
let aliases (items : (item * string * name) list) : R.item list =
  let s = st () in
  let first, _, _ = List.hd items in
  let last, _, _ = List.nth items (List.length items - 1) in
  let l =
    { first.i_loc with
      last_line = last.i_loc.last_line;
      end_char = last.i_loc.end_char
    }
  in
  let none_before_in_library = s.library_abbreviations = [] in
  List.iter
    (fun ((item : item), name, (n : name)) ->
      match n.resolved with
      | Global comps -> (
        match Tables.module_rocq comps with
        | Some rocq ->
          (* a module of the file with the name of the unit: Rocq, and OCaml in
             the extracted file, would take it for the unit *)
          (match String.split_on_char '.' rocq with
          | unit :: _ when SS.mem unit s.file_modules ->
            refuse item.i_loc
              (Printf.sprintf
                 "the abbreviation %s is of the module %s, and the file has \
                  made a module of the name %s"
                 name rocq unit)
          | _ -> ());
          s.own_abbreviations <- s.own_abbreviations @ [name, comps, item.i_loc];
          s.abbreviations
            <- (name, comps) :: List.remove_assoc name s.abbreviations
        | None ->
          refuse item.i_loc
            ("the abbreviation " ^ name
           ^ " is of a module of which decl/ declares nothing"))
      | _ ->
        refuse item.i_loc
          ("the abbreviation " ^ name ^ " is of a module of the file"))
    items;
  let note = note_of l.line l.last_line in
  if
    List.for_all
      (fun (_, name, _) -> List.mem name s.file.exported_modules)
      items
  then
    (* the abbreviations are what the file gives to others: Rocq's own [Module A
       := P.], which Rocq prints at this place (GUIDE.md, section 7, the third
       kind) *)
    [ R.Sentence
        (String.concat "\n"
           (note
           :: List.map
                (fun (_, name, (n : name)) ->
                  match n.resolved with
                  | Global comps ->
                    let rocq = Option.get (Tables.module_rocq comps) in
                    let unit = List.hd (String.split_on_char '.' rocq) in
                    require unit;
                    (* the unit by its whole name where an abbreviation has its
                       name *)
                    let rocq =
                      if
                        List.exists
                          (fun (a, _, _) -> a = unit)
                          s.own_abbreviations
                      then "decl." ^ rocq
                      else rocq
                    in
                    Printf.sprintf "Module %s := %s." name rocq
                  | _ -> assert false)
                items)) ]
  else (
    s.library_abbreviations
      <- s.library_abbreviations
         @ List.map (fun ((i : item), name, _) -> name, i.i_loc) items;
    if none_before_in_library
    then
      [ R.Sentence
          (Printf.sprintf
             "%s\n\
              From SimplifyPort.abbrev.%s Require Import Port_abbreviations."
             note
             (String.uncapitalize_ascii s.file.unit_name));
        R.Ocaml_block { at_end = false; text = source_lines l; o_note = "" } ]
    else [R.Ocaml_block { at_end = false; text = source_lines l; o_note = note }])

(* ---- what the file writes, before anything is translated ---------------- *)

let rec iter_items ~(pat : pattern -> unit) ~(exp : expression -> unit)
    ~(ty : ty -> unit) (items : item list) =
  List.iter
    (fun (i : item) ->
      match i.i_desc with
      | Value (_, bindings) ->
        List.iter
          (fun (b : binding) ->
            iter_pattern pat b.b_pattern;
            iter_expression ~pat ~exp b.b_expression)
          bindings
      | Type decls ->
        List.iter
          (fun (d : type_declaration) ->
            Option.iter ty d.td_manifest;
            match d.td_kind with
            | Variant constructors ->
              List.iter
                (fun (c : constructor_declaration) ->
                  List.iter ty c.cd_arguments;
                  Option.iter
                    (List.iter (fun (f : field_declaration) -> ty f.fd_type))
                    c.cd_inline)
                constructors
            | Record fields ->
              List.iter (fun (f : field_declaration) -> ty f.fd_type) fields
            | Abstract | Open_type -> ())
          decls
      | Exception (_, _, args) -> List.iter ty args
      | Module (_, _, Structure (items, _)) -> iter_items ~pat ~exp ~ty items
      | Module_type (_, _, items) ->
        List.iter
          (fun (i : signature_item) ->
            match i with
            | Sig_value (_, t, _) -> ty t
            | Sig_abstract_type _ | Sig_other _ -> ())
          items
      | Module _ | Open_module _ | Include _ | Include_application _
      | Other_item _ | Attribute_item _ ->
        ())
    items

(* Every name that items write or mean (of a value, of a type, of the type of a
   constructor or of a field), and the constructors and the fields of types of
   the file that they write. *)
let mentions_of_items (items : item list) : name list * string list =
  let names = ref [] in
  let parts = ref [] in
  let add n = names := n :: !names in
  let of_the_file (n : name) =
    match n.resolved with Local _ | In_file _ -> true | _ -> false
  in
  let constructor (c : constructor) =
    add c.c_type;
    Option.iter add c.c_exception;
    if of_the_file c.c_type then parts := c.c_name :: !parts
  in
  let field (f : field) =
    add f.f_type;
    if of_the_file f.f_type then parts := f.f_name :: !parts
  in
  let ty = iter_ty add in
  let pat (p : pattern) =
    Option.iter ty p.p_constraint;
    match p.p_desc with
    | Pconstruct (c, _) -> constructor c
    | Precord (fields, _) -> List.iter (fun (f, _) -> field f) fields
    | _ -> ()
  in
  let exp (e : expression) =
    Option.iter ty e.e_constraint;
    match e.e_desc with
    | Ident (n, _) -> add n
    | Construct (c, _) -> constructor c
    | Record (fields, _) -> List.iter (fun (f, _) -> field f) fields
    | Field (_, f) | Setfield (_, f, _) -> field f
    | Coerce (_, t) -> ty t
    | _ -> ()
  in
  iter_items ~pat ~exp ~ty items;
  !names, !parts

(* What items define at their level: the names of values, types, exceptions and
   modules, and the constructors and the fields of the types. *)
let defined_by (items : item list) : string list * string list =
  let names = ref [] in
  let parts = ref [] in
  List.iter
    (fun (i : item) ->
      match i.i_desc with
      | Value (_, bindings) ->
        List.iter
          (fun (b : binding) ->
            iter_pattern
              (fun (p : pattern) ->
                match p.p_desc with
                | Pvar (x, _) | Palias (_, x, _) -> names := x :: !names
                | _ -> ())
              b.b_pattern)
          bindings
      | Type decls ->
        List.iter
          (fun (d : type_declaration) ->
            names := d.td_name :: !names;
            match d.td_kind with
            | Variant constructors ->
              List.iter
                (fun (c : constructor_declaration) ->
                  parts := c.cd_name :: !parts)
                constructors
            | Record fields ->
              List.iter
                (fun (f : field_declaration) -> parts := f.fd_name :: !parts)
                fields
            | Abstract | Open_type -> ())
          decls
      | Exception (x, _, _) ->
        names := x :: !names;
        parts := x :: !parts
      | Module (x, _, _) | Module_type (x, _, _) -> names := x :: !names
      | Include (_, brought) | Include_application (_, brought) ->
        List.iter (fun (_, x, _) -> names := x :: !names) brought
      | Open_module _ | Attribute_item _ | Other_item _ -> ())
    items;
  !names, !parts

(* How often the file writes each module of the sources by each name ([DA.denv]:
   the module of [denv] by [DA]), and every record update. *)
let look (file : file) (s : state) =
  let name (n : name) =
    match n.written, n.resolved with
    | [prefix; _], Global comps ->
      let modules, _ = split_last comps in
      let key = String.concat "." modules in
      let uses =
        match Hashtbl.find_opt s.prefix_uses key with
        | Some t -> t
        | None ->
          let t = Hashtbl.create 7 in
          Hashtbl.replace s.prefix_uses key t;
          t
      in
      Hashtbl.replace uses prefix
        (1 + Option.value ~default:0 (Hashtbl.find_opt uses prefix))
    | _ -> ()
  in
  let written_module (written : string list) (type_name : name) =
    (* a constructor or a field: its module is that of its type *)
    match written, type_name.resolved with
    | [prefix; _], Global comps ->
      name { written = [prefix; "t"]; resolved = Global comps }
    | _ -> ()
  in
  let ty t = iter_ty name t in
  let pat (p : pattern) =
    Option.iter ty p.p_constraint;
    match p.p_desc with
    | Pconstruct (c, _) -> written_module c.c_written c.c_type
    | Precord (fields, _) ->
      List.iter
        (fun ((f : field), _) -> written_module f.f_written f.f_type)
        fields
    | _ -> ()
  in
  let exp (e : expression) =
    Option.iter ty e.e_constraint;
    match e.e_desc with
    | Ident (n, _) -> name n
    | Construct (c, _) -> written_module c.c_written c.c_type
    | Field (_, f) -> written_module f.f_written f.f_type
    | Record (fields, base) -> (
      List.iter
        (fun ((f : field), v) ->
          if v <> None then written_module f.f_written f.f_type)
        fields;
      match base, fields with
      | Some _, (first, _) :: _ ->
        s.updates
          <- ( record_key first,
               List.map
                 (fun ((f : field), _) -> f.f_name)
                 (fields_in_text fields),
               e.e_loc )
             :: s.updates
      | _ -> ())
    | _ -> ()
  in
  iter_items ~pat ~exp ~ty file.items

(* ---- the file ---------------------------------------------------------- *)

(* The last word with a full stop after it. *)
let with_stop (words : string list) =
  match List.rev words with
  | last :: rest -> List.rev ((last ^ ".") :: rest)
  | [] -> []

type written =
  { text : string;  (** the Rocq file *)
    abbreviations : string option  (** the file's library of abbreviations *)
  }

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

(* What of the compiler's file a text has, for its first comment: the kinds of
   the items at the top of the file, with their names where they are three or
   fewer. *)
let scope_of (items : item list) : string =
  let listed names =
    let names = List.map (fun n -> "[" ^ n ^ "]") names in
    match List.rev names with
    | [] -> ""
    | [n] -> n
    | last :: before -> String.concat ", " (List.rev before) ^ " and " ^ last
  in
  let pick f = List.concat_map (fun (i : item) -> f i.i_desc) items in
  let aliases =
    pick (function Module (name, _, Alias _) -> [name] | _ -> [])
  in
  let modules =
    pick (function
      | Module (name, _, (Structure _ | Functor_application | Other_module _))
        ->
        [name]
      | _ -> [])
  in
  let module_types =
    pick (function Module_type (name, _, _) -> [name] | _ -> [])
  in
  let types =
    pick (function
      | Type tds -> List.map (fun (td : type_declaration) -> td.td_name) tds
      | _ -> [])
  in
  let exceptions =
    pick (function Exception (name, _, _) -> [name] | _ -> [])
  in
  let values =
    pick (function
      | Value (_, bindings) ->
        List.map
          (fun (b : binding) ->
            match b.b_pattern.p_desc with
            | Pvar (name, _) | Palias (_, name, _) -> Some name
            | _ -> None)
          bindings
      | _ -> [])
  in
  let few names = List.length names <= 3 in
  let s names = if List.length names = 1 then "" else "s" in
  let part names ~named ~many =
    if names = [] then [] else if few names then [named ()] else [many]
  in
  let parts =
    part aliases
      ~named:(fun () ->
        Printf.sprintf "the short name%s %s that it gives to %s" (s aliases)
          (listed aliases)
          (if List.length aliases = 1 then "a module" else "modules"))
      ~many:"the short names that it gives to modules"
    @ part module_types
        ~named:(fun () ->
          Printf.sprintf "the module type%s %s, item by item" (s module_types)
            (listed module_types))
        ~many:"its module types, item by item"
    @ part modules
        ~named:(fun () ->
          Printf.sprintf "its module%s %s" (s modules) (listed modules))
        ~many:"its modules"
    @ part types
        ~named:(fun () ->
          Printf.sprintf "its type%s %s" (s types) (listed types))
        ~many:"its types"
    @ part exceptions
        ~named:(fun () ->
          Printf.sprintf "its exception%s %s" (s exceptions) (listed exceptions))
        ~many:"its exceptions"
    @
    if values = []
    then []
    else if few values && List.for_all Option.is_some values
    then
      [ Printf.sprintf "its definition%s %s" (s values)
          (listed (List.filter_map Fun.id values)) ]
    else ["its definitions"]
  in
  match List.rev parts with
  | [] -> "its items"
  | [p] -> p
  | last :: before -> String.concat ", " (List.rev before) ^ " and " ^ last

(* The comments of a Rocq text that begin with a mark of the guide, [PORT-GAP(]:
   how many there are, and how many of them begin with [PORT-GAP(unported)]. A
   comment is counted, not the word: the word also stands in the OCaml text that
   the extraction gets for a definition that is not ported, and it could stand
   in a string of the compiler's file. (Rocq reads a string inside a comment, as
   OCaml does.) *)
let gap_comments (text : string) : int * int =
  let n = String.length text in
  let begins_with i word =
    let m = String.length word in
    i + m <= n && String.sub text i m = word
  in
  (* the place after a string of Rocq that begins at [i] *)
  let rec after_string i =
    if i >= n
    then n
    else if text.[i] = '"'
    then if i + 1 < n && text.[i + 1] = '"' then after_string (i + 2) else i + 1
    else after_string (i + 1)
  in
  let rec skip_blank i =
    if i < n && (text.[i] = ' ' || text.[i] = '\n')
    then skip_blank (i + 1)
    else i
  in
  let rec go i depth all unported =
    if i >= n
    then all, unported
    else if text.[i] = '"'
    then go (after_string (i + 1)) depth all unported
    else if begins_with i "(*"
    then
      let j = skip_blank (i + 2) in
      if depth = 0 && begins_with j "PORT-GAP("
      then
        go (i + 2) (depth + 1) (all + 1)
          (if begins_with j "PORT-GAP(unported)" then unported + 1 else unported)
      else go (i + 2) (depth + 1) all unported
    else if depth > 0 && begins_with i "*)"
    then go (i + 2) (depth - 1) all unported
    else go (i + 1) depth all unported
  in
  go 0 0 0 0

let translate ~decl_dir ~bare_constructors ~(not_bare : string list)
    (file : file) : written =
  let source_text =
    read_file (Filename.concat !Common.source_root file.source)
  in
  (* the name that Git gives the text that is followed (tools/follows.py reads
     it in the first comment) *)
  let blob = Blob.of_text source_text in
  let header = Src.header file.source in
  (* the notice at the head must be what the compiler's lexer reads there: the
     first comments of the file, from its first byte, each on the line after the
     one before ([Src.header] finds the notice by its lines) *)
  (if header <> []
   then
     let text = String.concat "\n" header in
     let n = String.length text in
     let rec covers at = function
       | (_, (l : loc)) :: rest when l.start_char = at ->
         l.end_char = n
         || l.end_char < n
            && source_text.[l.end_char] = '\n'
            && covers (l.end_char + 1) rest
       | _ -> false
     in
     if
       not
         (n <= String.length source_text
         && String.sub source_text 0 n = text
         && covers 0
              (List.sort
                 (fun (_, (a : loc)) (_, (b : loc)) ->
                   compare a.start_char b.start_char)
                 file.comments))
     then
       raise
         (Refused
            "the notice at the head of the file is not the first comments of \
             the file as the compiler's lexer reads them"));
  let header_lines = List.length header in
  let s =
    { file;
      source_text;
      requires = SS.empty;
      imports_simplify_import = false;
      module_path = [];
      rocq_module_path = [];
      homes = [];
      in_file_values = [];
      in_file_types = [];
      in_file_exceptions = [];
      imports_local = false;
      to_come = [];
      own_tuples = [];
      opens = [];
      comments =
        List.sort
          (fun (_, (a : loc)) (_, (b : loc)) ->
            compare a.start_char b.start_char)
          (List.filter
             (fun (_, (l : loc)) -> l.line > header_lines)
             file.comments);
      abbreviations = [];
      own_abbreviations = [];
      library_abbreviations = [];
      types = [];
      constructors = [];
      fields = [];
      shadowed = [];
      top_names = SS.empty;
      module_names = SS.empty;
      every_module = SS.empty;
      visible_modules = SS.empty;
      file_modules = SS.empty;
      level_values = SS.empty;
      constructor_uses = [];
      constants = [];
      list_scope = false;
      exceptions = [];
      records = [];
      setters = [];
      type_texts = [];
      mutable_records = [];
      abstract_records = [];
      pending = [];
      abstract_types = [];
      updates = [];
      prefix_uses = Hashtbl.create 97
    }
  in
  state := Some s;
  if file.opened_unreadable
  then
    raise (Refused "the file opens a module whose values the tool cannot read");
  (match
     List.find_opt
       (fun v ->
         List.mem v realized_operators
         || List.mem v kit_names || List.mem v kit_capitals)
       (file.opened_values @ file.opened_constructors)
   with
  | Some v ->
    raise
      (Refused
         (Printf.sprintf
            "the file opens a module that has ( %s ): a name of the kit, or an \
             operator that the extracted text writes with no path"
            v))
  | None -> ());
  (match
     List.find_opt (fun m -> List.mem m text_modules) file.opened_modules
   with
  | Some m ->
    raise
      (Refused
         (Printf.sprintf
            "the file opens a module that has a module %s: the OCaml texts of \
             the kit name the standard library, Misc and Port_monad by their \
             first names"
            m))
  | None -> ());
  kept := [];
  definitions := [];
  shared_functions := SS.empty;
  counter := 0;
  schemes := [];
  in_format_arguments := false;
  look file s;
  let top =
    ref
      { bound = [];
        names = SS.empty;
        type_variables = ref [];
        loose = ref [];
        uses_fuel = ref false;
        has_fuel = false;
        in_body = ref false
      }
  in
  (* the abbreviations of modules that follow one another are one group *)
  let rec groups (items : item list) : item list list =
    match items with
    | [] -> []
    | ({ i_desc = Module (_, _, Alias _); _ } as a) :: rest ->
      let rec run acc = function
        | ({ i_desc = Module (_, _, Alias _); _ } as b) :: rest ->
          run (b :: acc) rest
        | rest -> List.rev acc, rest
      in
      let group, rest = run [a] rest in
      group :: groups rest
    | i :: rest -> [i] :: groups rest
  in
  let rec items_of (items : item list) : R.item list =
    let outer_to_come = s.to_come in
    (* the names that these items define more than once *)
    s.to_come
      <- (let counts = Hashtbl.create 17 in
          List.iter
            (fun (i : item) ->
              match i.i_desc with
              | Value (_, bindings) ->
                List.iter
                  (fun (b : binding) ->
                    match b.b_pattern.p_desc with
                    | Pvar (name, _) ->
                      Hashtbl.replace counts name
                        (1
                        + Option.value ~default:0 (Hashtbl.find_opt counts name)
                        )
                    | _ -> ())
                  bindings
              | _ -> ())
            items;
          Hashtbl.fold
            (fun name n acc -> if n > 1 then (name, n - 1) :: acc else acc)
            counts []);
    let values = value_names items in
    let outer_values = s.level_values in
    s.level_values <- values;
    let projections = projection_names items in
    let inside_module = s.module_path <> [] in
    (* the types of these items: their names, and those whose definition must
       stand at the head of the extracted file (a type that has the name of a
       value, and every type that such a type names) *)
    let type_decls =
      List.concat_map
        (fun (i : item) -> match i.i_desc with Type ds -> ds | _ -> [])
        items
    in
    let field_names =
      (* a type that has the name of a field of a record of these items (of
         another record, or of its own): the field keeps the name, as a value
         does, and the type takes the mark (GUIDE.md, section 4, one name
         space) *)
      begin
        let fields_of (d : type_declaration) =
          match d.td_kind with
          | Record fs -> List.map (fun (f : field_declaration) -> f.fd_name) fs
          | _ -> []
        in
        SS.of_list
          (List.filter_map
             (fun (d : type_declaration) ->
               if
                 List.exists
                   (fun (r : type_declaration) ->
                     List.mem d.td_name (fields_of r))
                   type_decls
               then Some d.td_name
               else None)
             type_decls)
      end
    in
    let type_names =
      SS.diff
        (SS.of_list
           (List.map (fun (d : type_declaration) -> d.td_name) type_decls))
        field_names
    in
    let constructors_of (d : type_declaration) =
      match d.td_kind with
      | Variant cs ->
        List.map (fun (c : constructor_declaration) -> c.cd_name) cs
      | _ -> []
    in
    let named_by (d : type_declaration) : SS.t =
      let keys = ref SS.empty in
      let ty =
        iter_ty (fun (n : name) ->
            match n.resolved with
            | Local (_, key) -> keys := SS.add key !keys
            | _ -> ())
      in
      Option.iter ty d.td_manifest;
      (match d.td_kind with
      | Variant cs ->
        List.iter
          (fun (c : constructor_declaration) ->
            List.iter ty c.cd_arguments;
            Option.iter
              (List.iter (fun (f : field_declaration) -> ty f.fd_type))
              c.cd_inline)
          cs
      | Record fs -> List.iter (fun (f : field_declaration) -> ty f.fd_type) fs
      | Abstract | Open_type -> ());
      !keys
    in
    (* the types that the compiler defines together ([type a = .. and b]) *)
    let grouped =
      SS.of_list
        (List.concat_map
           (fun (i : item) ->
             match i.i_desc with
             | Type (_ :: _ :: _ as ds) ->
               List.map (fun (d : type_declaration) -> d.td_key) ds
             | _ -> [])
           items)
    in
    let head_types =
      if inside_module
      then SS.empty
      else
        let rec close (keys : SS.t) =
          let more =
            List.fold_left
              (fun acc (d : type_declaration) ->
                if SS.mem d.td_key keys
                then
                  SS.union acc
                    (SS.filter
                       (fun k ->
                         List.exists
                           (fun (x : type_declaration) -> x.td_key = k)
                           type_decls)
                       (named_by d))
                else acc)
              keys type_decls
          in
          if SS.equal more keys then keys else close more
        in
        (* a type that names, by itself or through others, a type of a group
           cannot stand at the head (the group does not): its definition stays
           at its place, as in a module of the file *)
        List.fold_left
          (fun acc (d : type_declaration) ->
            if
              (SS.mem d.td_name values
              || sanitize d.td_name <> d.td_name
              || SS.mem d.td_name field_names)
              && not (SS.mem d.td_key grouped)
            then
              let reached = close (SS.singleton d.td_key) in
              if SS.is_empty (SS.inter reached grouped)
              then SS.union acc reached
              else acc
            else acc)
          SS.empty type_decls
    in
    (* A module that is an argument of a functor whose result these items
       include is the compiler's text, and it stands with the include at the END
       of the extracted file (the hand port's form, Non_constructed_code.v): the
       keys of such modules, and those that were met. *)
    let end_modules =
      if inside_module
      then SS.empty
      else
        SS.of_list
          (List.concat_map
             (fun (i : item) ->
               match i.i_desc with
               | Include_application (keys, _) -> keys
               | _ -> [])
             items)
    in
    let moved = ref [] in
    let rec items_after (i : item) = function
      | [] -> []
      | x :: rest when x == i -> rest
      | _ :: rest -> items_after i rest
    in
    (* A text of the compiler that stands at the end of the extracted file must
       mean there what it means at its place: no [open] after it, and each thing
       of the file that it names has its own name in Rocq and is not defined
       again after it. *)
    let stands_at_end (i : item) ((names, parts) : name list * string list) =
      let later = items_after i items in
      List.iter
        (fun (x : item) ->
          match x.i_desc with
          | Open_module _ ->
            refuse x.i_loc
              "an open after a text that stands at the end of the extracted \
               file"
          | _ -> ())
        later;
      let defined, defined_parts = defined_by later in
      List.iter
        (fun (n : name) ->
          match n.resolved with
          | Local (x, k) -> (
            let rocq =
              match List.assoc_opt k !top.bound with
              | Some { rocq; _ } -> Some rocq
              | None -> List.assoc_opt k s.types
            in
            match rocq with
            | Some r when r <> x ->
              refuse i.i_loc
                (Printf.sprintf
                   "a text that stands at the end of the extracted file names \
                    %s, which is %s in Rocq"
                   x r)
            | Some _ when List.mem x defined ->
              refuse i.i_loc
                (Printf.sprintf
                   "a text that stands at the end of the extracted file names \
                    %s, which the file defines again after it"
                   x)
            | _ -> ())
          | _ -> ())
        names;
      List.iter
        (fun x ->
          if List.mem x defined_parts
          then
            refuse i.i_loc
              (Printf.sprintf
                 "a text that stands at the end of the extracted file writes \
                  %s, which a type that the file defines after it has too"
                 x))
        parts
    in
    (* Does a module that these items define after an item have, at any depth, a
       type of the name of a type of the item? *)
    let hidden_later (i : item) (d : type_declaration) =
      let rec types (items : item list) =
        List.concat_map
          (fun (x : item) ->
            match x.i_desc with
            | Type ds -> List.map (fun (d : type_declaration) -> d.td_name) ds
            | Module (_, _, Structure (sub, _)) -> types sub
            | _ -> [])
          items
      in
      List.exists
        (fun (x : item) ->
          match x.i_desc with
          | Module (_, _, Structure (sub, _)) -> List.mem d.td_name (types sub)
          | _ -> false)
        (items_after i items)
    in
    (* TYPES THAT THE COMPILER DEFINES TOGETHER ([type a = .. and b = ..]). Rocq
       prints the compiler's text of all of them as the text of the first
       (GUIDE.md, section 4; tools/given.py reads the definitions of the others
       there). Each of them has the form of a type whose definition Rocq does
       not print: the strings by which Rocq prints its constructors, or its
       record. In Rocq they stand in the order of what each needs, and those
       that need one another are one [Inductive .. with ..]. A RECORD that Rocq
       cannot define so is abstract, with a maker and an eliminator (the form of
       decl/ for such a record): one that is held in a type that Rocq cannot
       look into (an argument of a type of another module, a part of a function
       type), and one that is recursive, alone or with others. *)
    let type_group (i : item) (ds : type_declaration list) : R.item list =
      let no (d : type_declaration) what =
        refuse d.td_loc
          ("types that are defined together: " ^ d.td_name ^ " " ^ what)
      in
      let fields_of (d : type_declaration) =
        match d.td_kind with Record fs -> fs | _ -> []
      in
      List.iter
        (fun (d : type_declaration) ->
          if d.td_parameters <> [] then no d "has parameters";
          if d.td_private then no d "is private";
          match d.td_kind, d.td_manifest with
          | Variant _, None -> ()
          | Record fs, None ->
            if List.exists (fun (f : field_declaration) -> f.fd_mutable) fs
            then no d "has a mutable field"
          | _ -> no d "is no variant and no record")
        ds;
      let keys = List.map (fun (d : type_declaration) -> d.td_key) ds in
      let find k = List.find (fun (d : type_declaration) -> d.td_key = k) ds in
      let is_record k =
        match (find k).td_kind with Record _ -> true | _ -> false
      in
      (* the types of the group that a type names, each with: is it named in a
         place that Rocq cannot look into? *)
      let rec named hidden (t : ty) : (string * bool) list =
        match t with
        | Tvar _ | Tvariant _ | Tother _ -> []
        | Tarrow (_, a, b) -> named true a @ named true b
        | Ttuple l -> List.concat_map (fun (_, t) -> named hidden t) l
        | Tconstr (n, args) | Tabbreviation_of_function (n, args, _) ->
          let here =
            match n.resolved with
            | Local (_, k) when List.mem k keys -> [k, hidden]
            | _ -> []
          in
          let hidden =
            hidden
            ||
            match n.resolved with
            | Predef ("list" | "option") -> false
            | _ -> true
          in
          here @ List.concat_map (named hidden) args
      in
      let names_of (d : type_declaration) =
        List.concat_map (named false)
          (match d.td_kind with
          | Variant cs ->
            List.concat_map
              (fun (c : constructor_declaration) ->
                c.cd_arguments
                @
                match c.cd_inline with
                | Some fs ->
                  List.map (fun (f : field_declaration) -> f.fd_type) fs
                | None -> [])
              cs
          | Record fs -> List.map (fun (f : field_declaration) -> f.fd_type) fs
          | Abstract | Open_type -> [])
      in
      let names =
        List.map (fun (d : type_declaration) -> d.td_key, names_of d) ds
      in
      let abstract =
        ref
          (List.sort_uniq compare
             (List.concat_map
                (fun (_, l) ->
                  List.filter_map
                    (fun (k, hidden) -> if hidden then Some k else None)
                    l)
                names))
      in
      List.iter
        (fun k ->
          if not (is_record k)
          then
            no (find k)
              "is a variant that a type of another module or a function type \
               holds")
        !abstract;
      (* the others, in the order of what each needs; a record that is recursive
         is abstract too *)
      let rec order () =
        let rest = List.filter (fun k -> not (List.mem k !abstract)) keys in
        let edges k =
          List.sort_uniq compare
            (List.filter_map
               (fun (k', _) -> if List.mem k' rest then Some k' else None)
               (List.assoc k names))
        in
        let sccs = components rest edges in
        let recursive =
          List.concat_map
            (fun scc ->
              match scc with
              | [k] when not (List.mem k (edges k)) -> []
              | scc -> List.filter is_record scc)
            sccs
        in
        if recursive = []
        then sccs
        else (
          abstract := !abstract @ recursive;
          order ())
      in
      let sccs = order () in
      let carrier = List.hd ds in
      let text =
        (* after the first token [=] of the item, by the compiler's lexer *)
        let l = i.i_loc in
        match
          List.find_opt
            (fun t -> match t.t_token with Parser.EQUAL -> true | _ -> false)
            (tokens_between l.start_char l.end_char)
        with
        | Some t ->
          String.trim
            (String.sub (st ()).source_text t.t_end (l.end_char - t.t_end))
        | None -> no carrier "has no definition"
      in
      let comments =
        List.map (fun c -> R.Comment c) (take_comments i.i_loc.end_char)
      in
      let all_fields =
        List.concat_map
          (fun (d : type_declaration) ->
            List.map (fun (f : field_declaration) -> f.fd_name) (fields_of d))
          type_decls
      in
      let free name =
        let rec go name =
          if SS.mem name s.top_names then go (name ^ "_") else name
        in
        go name
      in
      (* the records that are abstract: the types first *)
      let abstract_types =
        List.concat_map
          (fun (d : type_declaration) ->
            if not (List.mem d.td_key !abstract)
            then []
            else
              let taken =
                SS.mem d.td_name values
                || sanitize d.td_name <> d.td_name
                || List.mem d.td_name all_fields
              in
              let rocq =
                if taken then free (sanitize d.td_name ^ "_") else d.td_name
              in
              if SS.mem rocq s.top_names
              then no d ("has the name " ^ rocq ^ ", which the file defines");
              let maker = "mk_" ^ rocq in
              let eliminator = "match_" ^ rocq in
              List.iter
                (fun x ->
                  if SS.mem x s.top_names || SS.mem x values
                  then
                    no d ("is abstract in Rocq, and the name " ^ x ^ " is taken"))
                [maker; eliminator];
              s.top_names
                <- SS.add rocq (SS.add maker (SS.add eliminator s.top_names));
              set_home d.td_key;
              s.types <- (d.td_key, rocq) :: List.remove_assoc d.td_key s.types;
              s.abstract_records
                <- (d.td_key, (maker, eliminator)) :: s.abstract_records;
              [ R.Sentence (Printf.sprintf "Parameter %s : Type." rocq);
                (if d == carrier
                 then (
                   if rocq <> d.td_name
                   then
                     no d
                       "is the first of them, is abstract in Rocq, and has a \
                        name that is taken";
                   R.Sentence
                     (Printf.sprintf "Extract Constant %s =>\n  %s." rocq
                        (R.quote text)))
                 else
                   R.Sentence
                     (Printf.sprintf "Extract Inlined Constant %s => %s." rocq
                        (R.quote d.td_name))) ])
          ds
      in
      let rec after_in (d : type_declaration) = function
        | (x : type_declaration) :: rest when x.td_key = d.td_key -> rest
        | _ :: rest -> after_in d rest
        | [] -> []
      in
      let declare (d : type_declaration) : R.item list =
        let later = after_in d type_decls in
        let facts =
          { head = false;
            group = (if d == carrier then Carrier text else Member);
            hidden_later = hidden_later i d;
            later_constructors =
              SS.of_list (List.concat_map constructors_of later);
            later_fields =
              SS.of_list
                (List.concat_map
                   (fun (d : type_declaration) ->
                     List.map
                       (fun (f : field_declaration) -> f.fd_name)
                       (fields_of d))
                   later);
            type_names;
            field_names
          }
        in
        type_declaration !top ~values ~projections ~facts i d
      in
      let written =
        List.concat_map
          (fun scc ->
            match scc with
            | [k] -> declare (find k)
            | _ ->
              (* those that need one another: while they are written, each is
                 known to the others by the name of its [Inductive] *)
              let inductive_name (d : type_declaration) =
                let taken =
                  SS.mem d.td_name values
                  || sanitize d.td_name <> d.td_name
                  || SS.mem d.td_name field_names
                in
                if taken
                then free (sanitize d.td_name ^ "_")
                else if d == carrier
                then d.td_name ^ "_"
                else d.td_name
              in
              let expected =
                List.map (fun k -> k, inductive_name (find k)) scc
              in
              let known () =
                List.iter
                  (fun (k, name) ->
                    set_home k;
                    s.types <- (k, name) :: List.remove_assoc k s.types)
                  expected
              in
              known ();
              let parts =
                List.map
                  (fun k ->
                    let d = find k in
                    let items = declare d in
                    let final = List.assoc k s.types in
                    known ();
                    match items with
                    | [R.Together ((R.Inductive { i_name; _ } as ind) :: rest)]
                      when i_name = List.assoc k expected ->
                      (k, final), ind, rest
                    | _ ->
                      no d
                        "needs the others, and has a form that the tool cannot \
                         write with them")
                  scc
              in
              List.iter
                (fun ((k, final), _, _) ->
                  s.types <- (k, final) :: List.remove_assoc k s.types)
                parts;
              [ R.Together
                  (R.Mutual (List.map (fun (_, ind, _) -> ind) parts)
                  :: List.concat_map (fun (_, _, rest) -> rest) parts) ])
          sccs
      in
      (* the makers and the eliminators of the records that are abstract *)
      let makers =
        List.concat_map
          (fun (d : type_declaration) ->
            if not (List.mem d.td_key !abstract)
            then []
            else
              let maker, eliminator = List.assoc d.td_key s.abstract_records in
              let rocq = List.assoc d.td_key s.types in
              let fields = fields_of d in
              let ctx = fresh_context !top ~has_fuel:false in
              let types =
                List.map
                  (fun (f : field_declaration) ->
                    try rocq_type ctx f.fd_loc f.fd_type
                    with Unported (what, _) ->
                      refuse f.fd_loc ("in the type " ^ d.td_name ^ ": " ^ what))
                  fields
              in
              if !(ctx.type_variables) <> []
              then no d "has a field whose type has a variable";
              let self = R.Ty (rocq, []) in
              let result = m (R.Ty ("Res", [])) in
              let xs = x__ (List.length fields) in
              let record_text =
                Printf.sprintf "({ %s } : %s)"
                  (String.concat "; "
                     (List.map2
                        (fun (f : field_declaration) x -> f.fd_name ^ " = " ^ x)
                        fields xs))
                  d.td_name
              in
              [ R.Sentence
                  (R.fill ~ind:2 ~col:0
                     (["Parameter"; maker; ":"]
                     @ arrow_words (R.ty_text 0 (R.Arrow (types, self)) ^ ".")));
                R.Sentence
                  (Printf.sprintf "Extract Inlined Constant %s =>\n  %s." maker
                     (R.quote
                        (Printf.sprintf "(fun %s -> %s)" (String.concat " " xs)
                           record_text)));
                R.Sentence
                  (R.fill ~ind:2 ~col:0
                     (["Parameter"; eliminator; ":"; "forall {Res : Type},"]
                     @ arrow_words
                         (R.ty_text 0
                            (R.Arrow ([self; R.Arrow (types, result)], result))
                         ^ ".")));
                R.Sentence
                  (Printf.sprintf "Extract Inlined Constant %s =>\n  %s."
                     eliminator
                     (R.quote
                        (Printf.sprintf
                           "(fun x__0 f__1 -> let %s = x__0 in f__1 %s)"
                           record_text (String.concat " " xs)))) ])
          ds
      in
      let words =
        Printf.sprintf
          "(* The compiler defines these %d types together. Rocq prints its \
           text of all of them as the text of [%s], the first; the others have \
           the strings by which Rocq prints their constructors and their \
           fields, and they stand in the order of what each needs.%s *)"
          (List.length ds) carrier.td_name
          (match
             List.filter_map
               (fun (d : type_declaration) ->
                 if List.mem d.td_key !abstract
                 then Some ("[" ^ List.assoc d.td_key s.types ^ "]")
                 else None)
               ds
           with
          | [] -> ""
          | l ->
            Printf.sprintf
              " Abstract in Rocq, each with a maker [mk_T] and an eliminator \
               [match_T] (a record that a type of another module or a function \
               type holds, or that is recursive): %s."
              (String.concat ", " l))
      in
      keep "types that are defined together" i.i_loc "type";
      comments
      @ [ R.Together
            ([ R.Comment (note_of i.i_loc.line i.i_loc.last_line);
               R.Comment (comment_fill words) ]
            @ abstract_types @ written @ makers) ]
    in
    let one (group : item list) : R.item list =
      let i = List.hd group in
      let before =
        List.map (fun c -> R.Comment c) (take_comments i.i_loc.start_char)
      in
      let items =
        match i.i_desc with
        | Value (false, bindings) ->
          List.concat_map (value_binding top i) bindings
        | Value (true, bindings) -> recursive_group top i bindings
        | Type [d] ->
          let rec after = function
            | (x : type_declaration) :: rest when x.td_key = d.td_key -> rest
            | _ :: rest -> after rest
            | [] -> []
          in
          let facts =
            { head = SS.mem d.td_key head_types;
              group = Alone;
              hidden_later = hidden_later i d;
              later_constructors =
                SS.of_list (List.concat_map constructors_of (after type_decls));
              later_fields =
                SS.of_list
                  (List.concat_map
                     (fun (d : type_declaration) ->
                       match d.td_kind with
                       | Record fs ->
                         List.map (fun (f : field_declaration) -> f.fd_name) fs
                       | _ -> [])
                     (after type_decls));
              type_names;
              field_names
            }
          in
          type_declaration !top ~values ~projections ~facts i d
        | Type ds -> type_group i ds
        | Exception (name, _, _) when inside_module && is_exported name ->
          (* its definition stands at the head of the extracted file (the hand
             port's form, Rebuilt_expr.v), which is not where the interface has
             it *)
          refuse i.i_loc
            ("the exception " ^ name
           ^ " is defined in a module of the file and the interface has it")
        | Exception (name, key, arguments) -> exception_ i name key arguments
        | Module (name, _, Alias _) when inside_module ->
          refuse i.i_loc
            ("the abbreviation " ^ name ^ " is made in a module of the file")
        | Module (_, _, Alias _) ->
          List.iter
            (fun (i : item) ->
              match i.i_desc with
              | Module (name, _, Alias _) ->
                if module_rocq name <> name
                then
                  refuse i.i_loc
                    ("the abbreviation " ^ name
                   ^ " has a name that Rocq reserves");
                new_module i.i_loc name;
                s.visible_modules <- SS.add name s.visible_modules
              | _ -> ())
            group;
          List.concat_map (fun i -> unmarked_attributes i ~under:[]) group
          @ aliases
              (List.map
                 (fun (i : item) ->
                   match i.i_desc with
                   | Module (name, _, Alias n) -> i, name, n
                   | _ -> assert false)
                 group)
        | Module (name, key, Structure (sub, _))
          when (not inside_module) && SS.mem key end_modules ->
          if SS.mem name s.module_names
          then refuse i.i_loc ("the file has the module " ^ name ^ " twice");
          new_module i.i_loc name;
          s.visible_modules <- SS.add name s.visible_modules;
          s.module_names <- SS.add name s.module_names;
          let no what (l : loc) =
            refuse l
              ("the module " ^ name
             ^ ", an argument of a functor whose result the file includes, has "
             ^ what)
          in
          (* nothing may run when the module is made: it is made later than in
             the compiler *)
          List.iter
            (fun (x : item) ->
              match x.i_desc with
              | Type _ -> ()
              | Value (_, bindings) ->
                List.iter
                  (fun (b : binding) ->
                    match b.b_expression.e_desc with
                    | Function _ | Ident _ | Constant _ -> ()
                    | _ ->
                      no "a value that is computed when the file starts" b.b_loc)
                  bindings
              | _ -> no "an item that is no type and no value" x.i_loc)
            sub;
          stands_at_end i (mentions_of_items sub);
          (* its text is the compiler's. A part of it that the tool cannot read
             could name anything; and a thing of the file with a label in its
             type takes its arguments by place in the extracted file. *)
          List.iter
            (fun (x : item) ->
              match x.i_desc with
              | Value (_, bindings) ->
                List.iter
                  (fun (b : binding) ->
                    iter_expression ~pat:ignore
                      ~exp:(fun (y : expression) ->
                        match y.e_desc with
                        | Other what ->
                          no
                            ("a part that the tool cannot read (" ^ what ^ ")")
                            y.e_loc
                        | Let_module _ -> no "a module in a value" y.e_loc
                        | Function _ -> ()
                        | _ ->
                          (* a part with a label in its type that names a thing
                             of the file (the thing itself, a field that holds
                             it, a call that leaves labelled arguments out) *)
                          let of_the_file (r : resolved) =
                            match r with
                            | Local (_, k) -> List.mem_assoc k !top.bound
                            | In_file (path, x) ->
                              List.mem_assoc (path, x) s.in_file_values
                            | Global _ | Predef _ -> false
                          in
                          if has_label y.e_type
                          then
                            iter_expression ~pat:ignore
                              ~exp:(fun (z : expression) ->
                                match z.e_desc with
                                | Ident ({ resolved; _ }, _)
                                  when of_the_file resolved ->
                                  no
                                    "a part with a label in its type that \
                                     names a thing of the file, which takes \
                                     its arguments by place in the Rocq file"
                                    y.e_loc
                                | _ -> ())
                              y)
                      b.b_expression)
                  bindings
              | _ -> ())
            sub;
          (* a value of the file that it names must have the compiler's name in
             the Rocq file, and so in the extracted file *)
          List.iter
            (fun (n : name) ->
              match n.resolved with
              | Local (x, k) -> (
                match List.assoc_opt k !top.bound with
                | Some { rocq; _ } when rocq <> x ->
                  refuse i.i_loc
                    (Printf.sprintf
                       "the module %s is copied as the compiler's text, which \
                        names %s, and that is %s in the Rocq file"
                       name x rocq)
                | _ -> ())
              | In_file (path, x) -> (
                match List.assoc_opt (path, x) s.in_file_values with
                | Some (k, _) -> (
                  match List.assoc_opt k !top.bound with
                  | Some { rocq; _ } when rocq <> x ->
                    refuse i.i_loc
                      (Printf.sprintf
                         "the module %s is copied as the compiler's text, \
                          which names %s of a module of the file, and that is \
                          %s in the Rocq file"
                         name x rocq)
                  | _ -> ())
                | None -> ())
              | _ -> ())
            (fst (mentions_of_items sub));
          List.iter
            (fun (n : name) ->
              match n.resolved with
              | In_file (k :: _, x) when k = key ->
                refuse i.i_loc
                  (Printf.sprintf
                     "the module %s is an argument of a functor whose result \
                      the file includes, and the file names %s.%s"
                     name name x)
              | _ -> ())
            (fst (mentions_of_items (List.filter (fun x -> x != i) items)));
          moved := key :: !moved;
          [ R.Ocaml_block
              { at_end = true;
                text = source_lines i.i_loc;
                o_note =
                  comment_fill
                    (Printf.sprintf
                       "(* %s. The module [%s] is an argument of the functor \
                        whose result the file includes: its text is the \
                        compiler's, and it stands at the END of the extracted \
                        file, before the include, not here; nothing else of \
                        this file names it, and nothing runs when it is made. \
                        *)"
                       (lines_of_loc i.i_loc) name)
              } ]
        | Module (name, key, Structure (sub, false)) -> module_ i name key sub
        | Module (name, key, Structure (sub, true)) ->
          (* the signature that the compiler writes for the module is not kept
             (the hand port's form, Common_subexpression_elimination.v) *)
          keep ("the signature of the module " ^ name) i.i_loc "loose";
          R.Comment
            (comment_fill
               (Printf.sprintf
                  "(* PORT-GAP(loose): %s, the signature that the compiler \
                   writes for the module [%s] is not kept. *)"
                  (lines_of_loc i.i_loc) name))
          :: module_ i name key sub
        | Module (name, _, Functor_application) ->
          (* the compiler's line, and the declarations of FILE__local *)
          let unit = file.unit_name ^ "__local" in
          if not (Sys.file_exists (Filename.concat decl_dir (unit ^ ".v")))
          then
            refuse i.i_loc
              ("the module " ^ name
             ^ ": the application of a functor, and decl/ has no " ^ unit);
          if SS.mem name s.module_names
          then refuse i.i_loc ("the file has the module " ^ name ^ " twice");
          new_module i.i_loc name;
          s.visible_modules <- SS.add name s.visible_modules;
          s.module_names <- SS.add name s.module_names;
          s.imports_local <- true;
          if not (List.mem [unit] s.opens) then s.opens <- [unit] :: s.opens;
          [ R.Ocaml_block
              { at_end = false;
                text = source_lines i.i_loc;
                o_note =
                  comment_fill
                    (Printf.sprintf
                       "(* %s. The module [%s] is made by a functor of the \
                        compiler; it is at the head of the extracted file, not \
                        at its place. *)"
                       (lines_of_loc i.i_loc) name)
              } ]
        | Module (name, _, Other_module what) ->
          refuse i.i_loc ("the module " ^ name ^ ": " ^ what)
        | Open_module (n, _) when inside_module ->
          refuse i.i_loc
            ("a module of the file opens " ^ String.concat "." n.written)
        | Open_module (n, _) -> open_ ~decl_dir i n
        | Include (({ resolved = Global _; _ } as n), _) when inside_module ->
          (* the names of the included module are the included module's own (the
             reader resolves them so); the module here has what the compiler's
             module adds (the hand port's form: Simplify_set_of_closures.v, the
             module [List_]) *)
          keep "an include in a module of the file" i.i_loc "loose";
          [ R.Comment
              (comment_fill
                 (Printf.sprintf
                    "(* PORT-GAP(loose): %s, the compiler's module includes \
                     [%s]: here the module has what it adds only, and the \
                     other names are those of [%s] itself. *)"
                    (lines_of_loc i.i_loc)
                    (String.concat "." n.written)
                    (String.concat "." n.written))) ]
        | Include ({ resolved = Local (m, mkey); _ }, brought)
          when not inside_module ->
          (* [include M], [M] a module of the file: one definition for each
             thing that the include brings (the hand port's form,
             Common_subexpression_elimination.v) *)
          keep "an include of a module of the file" i.i_loc "loose";
          let sentences =
            List.map
              (fun (kind, x, key') ->
                match kind with
                | "value" -> (
                  match List.assoc_opt ([mkey], x) s.in_file_values with
                  | Some (key, qualifier) -> (
                    match List.assoc_opt key !top.bound with
                    | Some
                        { rocq = original;
                          kind = (Function _ | Pure_value) as kind
                        } ->
                      let rocq = top_name i.i_loc x in
                      top
                        := { !top with
                             bound = (key', { rocq; kind }) :: !top.bound
                           };
                      Printf.sprintf "Definition %s := %s%s." rocq qualifier
                        original
                    | _ ->
                      refuse i.i_loc
                        ("an include of a module of the file: the value " ^ x
                       ^ " is a projection or has no form"))
                  | None ->
                    refuse i.i_loc
                      ("an include of a module of the file: the value " ^ x
                     ^ " was not written"))
                | "type" -> (
                  match List.assoc_opt ([mkey], x) s.in_file_types with
                  | Some (key, qualifier) ->
                    let original =
                      match List.assoc_opt key s.types with
                      | Some r -> r
                      | None ->
                        refuse i.i_loc
                          ("an include of a module of the file: the type " ^ x
                         ^ " was not written")
                    in
                    if SS.mem x s.top_names || sanitize x <> x
                    then
                      refuse i.i_loc
                        ("an include of a module of the file: the name " ^ x
                       ^ " is taken");
                    s.top_names <- SS.add x s.top_names;
                    s.types <- (key', x) :: s.types;
                    set_home key';
                    let prefix = key ^ "." in
                    let again table =
                      List.filter_map
                        (fun (k, r) ->
                          let n = String.length prefix in
                          if String.length k > n && String.sub k 0 n = prefix
                          then
                            Some
                              ( key' ^ "." ^ String.sub k n (String.length k - n),
                                qualifier ^ r )
                          else None)
                        table
                    in
                    s.fields <- again s.fields @ s.fields;
                    s.constructors <- again s.constructors @ s.constructors;
                    (match List.assoc_opt key s.records with
                    | Some d -> s.records <- (key', d) :: s.records
                    | None -> ());
                    Printf.sprintf "Definition %s := %s%s." x qualifier original
                  | None ->
                    refuse i.i_loc
                      ("an include of a module of the file: the type " ^ x
                     ^ " was not written"))
                | _ ->
                  refuse i.i_loc
                    ("an include of a module of the file that brings the "
                   ^ kind ^ " " ^ x))
              brought
          in
          [ R.Sentence
              (String.concat "\n"
                 (note_of i.i_loc.line i.i_loc.last_line
                 :: comment_fill
                      (Printf.sprintf
                         "(* PORT-GAP(loose): %s, [include %s] is written as \
                          one definition for each thing that the include \
                          brings. *)"
                         (lines_of_loc i.i_loc) m)
                 :: sentences)) ]
        | Include _ -> refuse i.i_loc "an include at the top of the file"
        | Include_application _ when inside_module ->
          refuse i.i_loc
            "an include of the result of a functor in a module of the file"
        | Include_application (keys, brought) ->
          (* the compiler's text, at the END of the extracted file (the hand
             port's form, Non_constructed_code.v): nothing of the file may use
             what it brings, and nothing after it may define a name that it
             brings (the include would then hide that definition) *)
          List.iter
            (fun k ->
              if not (List.mem k !moved)
              then
                refuse i.i_loc
                  "an include of the result of a functor: an argument is a \
                   module of the file that does not stand before it at the top \
                   of the file")
            keys;
          stands_at_end i ([], []);
          let defined, _ = defined_by (items_after i items) in
          List.iter
            (fun (_, x, _) ->
              if List.mem x defined
              then
                refuse i.i_loc
                  (Printf.sprintf
                     "the file includes the result of a functor, which brings \
                      %s, and defines %s after it"
                     x x))
            brought;
          let brought_keys = List.map (fun (_, _, k) -> k) brought in
          List.iter
            (fun (n : name) ->
              match n.resolved with
              | (Local (x, k) | In_file (k :: _, x))
                when List.mem k brought_keys ->
                refuse i.i_loc
                  (Printf.sprintf
                     "the file uses %s, which the include of the result of a \
                      functor brings"
                     x)
              | _ -> ())
            (fst (mentions_of_items items));
          keep
            "an include of the result of a functor: the compiler's text, at \
             the end of the extracted file"
            i.i_loc "verbatim";
          [ R.Ocaml_block
              { at_end = true;
                text = source_lines i.i_loc;
                o_note =
                  comment_fill
                    (Printf.sprintf
                       "(* %s. The include of the result of a functor is the \
                        compiler's text, and it stands at the END of the \
                        extracted file, not here: nothing of this file uses \
                        what it brings, and nothing after it defines a name \
                        that it brings. What the functor runs when it is \
                        applied runs at the end too. *)"
                       (lines_of_loc i.i_loc))
              } ]
        | Module_type (name, _, sig_items) ->
          (* a module type of values and of abstract types: each is a Parameter
             (the hand port's form, env/Continuation_uses_env_intf.v) *)
          let s = st () in
          if SS.mem name s.module_names
          then refuse i.i_loc ("the file has the module " ^ name ^ " twice");
          new_module i.i_loc name;
          s.module_names <- SS.add name s.module_names;
          let ctx = fresh_context !top ~has_fuel:false in
          let outer_types = s.types in
          let inside words =
            "  "
            ^ String.concat "\n  "
                (String.split_on_char '\n' (comment_fill_at 2 words))
          in
          let rec has_tvar (t : ty) =
            match t with
            | Tvar _ | Tother _ -> true
            | Tvariant _ -> false
            | Tarrow (_, a, b) -> has_tvar a || has_tvar b
            | Ttuple l -> List.exists (fun (_, t) -> has_tvar t) l
            | Tconstr (_, args) | Tabbreviation_of_function (_, args, _) ->
              List.exists has_tvar args
          in
          let lines =
            List.concat_map
              (fun (si : signature_item) ->
                match si with
                | Sig_abstract_type (t, key, l) ->
                  s.types <- (key, t) :: s.types;
                  [ "  " ^ note_of l.line l.last_line;
                    Printf.sprintf "  Parameter %s : Type." t;
                    "" ]
                | Sig_value (x, t, l) ->
                  if has_tvar t
                  then
                    refuse l
                      ("the value " ^ x ^ " of the module type " ^ name
                     ^ " has a type with a variable");
                  let rec labels (t : ty) =
                    match t with
                    | Tarrow (Labelled x, _, b) -> ("~" ^ x) :: labels b
                    | Tarrow (Optional x, _, b) -> ("?" ^ x) :: labels b
                    | Tarrow (Nolabel, _, b) -> labels b
                    | _ -> []
                  in
                  let labels = labels t in
                  let mark =
                    match labels with
                    | [] -> []
                    | [x] ->
                      keep "a label of a value of a module type" l "loose";
                      [ inside
                          (Printf.sprintf
                             "(* PORT-GAP(loose): the label [%s] is not kept. \
                              *)"
                             x) ]
                    | _ ->
                      keep "a label of a value of a module type" l "loose";
                      let first, last = split_last labels in
                      [ inside
                          (Printf.sprintf
                             "(* PORT-GAP(loose): the labels %s and [%s] are \
                              not kept. *)"
                             (String.concat ", "
                                (List.map (fun x -> "[" ^ x ^ "]") first))
                             last) ]
                  in
                  let rocq = sanitize x in
                  if rocq <> x
                  then
                    refuse l
                      ("the value " ^ x ^ " of the module type " ^ name
                     ^ " has a name that Rocq reserves");
                  (("  " ^ note_of l.line l.last_line) :: mark)
                  @ [ "  "
                      ^ R.fill ~ind:4 ~col:2
                          (["Parameter"; rocq; ":"]
                          @ arrow_words (R.ty_text 0 (rocq_type ctx l t) ^ ".")
                          );
                      "" ]
                | Sig_other (what, l) -> refuse l what)
              sig_items
          in
          s.types <- outer_types;
          let lines =
            match List.rev lines with "" :: rest -> List.rev rest | _ -> lines
          in
          (* the attributes of the module type and of what it has: none is
             kept *)
          unmarked_attributes i ~under:[]
          @ [ R.Sentence
                (String.concat "\n"
                   ([ note_of i.i_loc.line i.i_loc.last_line;
                      "Module Type " ^ name ^ "." ]
                   @ lines
                   @ ["End " ^ name ^ "."])) ]
        | Attribute_item _ ->
          (* an attribute that stands alone says how OCaml reads the file *)
          keep "an attribute that stands alone" i.i_loc "loose";
          [ R.Comment
              (comment_fill
                 (Printf.sprintf
                    "(* PORT-GAP(loose): %s, the attribute %s is not kept. *)"
                    (lines_of_loc i.i_loc)
                    (String.concat " "
                       (List.map String.trim (source_lines i.i_loc))))) ]
        | Other_item what -> refuse i.i_loc what
      in
      let last = List.nth group (List.length group - 1) in
      let inside =
        List.map (fun c -> R.Comment c) (take_comments last.i_loc.end_char)
      in
      (* what the definition needs before it (a setter, a number) stands
         first *)
      pending () @ before @ inside @ items
    in
    let written = List.concat_map one (groups items) in
    s.to_come <- outer_to_come;
    s.level_values <- outer_values;
    written
  (* A module of the file: a module of Rocq with the items of the module. What
     it defines is known outside it by its name and the module's. *)
  and module_ (i : item) name key (sub : item list) : R.item list =
    (* a module whose name is a word of Rocq takes [_], and a line of OCaml at
       the end of the extracted file gives it the compiler's name (the hand
       port's form, lifting/Lifted_constant.v); only at the top of the file *)
    let reserved_name = module_rocq name <> name in
    (* a module that includes the module of another unit of the same name
       ([module List = struct include List .. end]) takes [_] too, and keeps it:
       the name without it is the other unit's *)
    let includes_its_name =
      List.exists
        (fun (i : item) ->
          match i.i_desc with
          | Include ({ resolved = Global comps; _ }, _) -> (
            match List.rev comps with
            | last :: _ -> Common.short_unit last = name
            | [] -> false)
          | _ -> false)
        sub
    in
    if includes_its_name && List.mem name s.file.exported_modules
    then
      refuse i.i_loc
        ("the module " ^ name
       ^ " includes the module of its name and the interface of the file has it"
        );
    let rocq_module =
      if includes_its_name then name ^ "_" else module_rocq name
    in
    if reserved_name && s.module_path <> []
    then
      refuse i.i_loc
        ("the module " ^ name
       ^ " of a module of the file has a name that Rocq reserves");
    if SS.mem rocq_module s.module_names
    then refuse i.i_loc ("the file has the module " ^ rocq_module ^ " twice");
    new_module i.i_loc rocq_module;
    s.file_modules <- SS.add rocq_module s.file_modules;
    let outer_names = s.top_names in
    let outer_modules = s.module_names in
    let outer_visible = s.visible_modules in
    s.module_names <- SS.empty;
    let outer_constants = s.constants in
    let outer_setters = s.setters in
    let outer_shadowed = s.shadowed in
    s.top_names <- SS.empty;
    s.module_path <- s.module_path @ [name];
    s.rocq_module_path <- s.rocq_module_path @ [rocq_module];
    let inner = items_of sub in
    let inner =
      inner @ List.map (fun c -> R.Comment c) (take_comments i.i_loc.end_char)
    in
    s.module_path
      <- List.filteri
           (fun k _ -> k < List.length s.module_path - 1)
           s.module_path;
    s.rocq_module_path
      <- List.filteri
           (fun k _ -> k < List.length s.rocq_module_path - 1)
           s.rocq_module_path;
    s.top_names <- outer_names;
    s.module_names <- SS.add rocq_module outer_modules;
    s.visible_modules <- SS.add rocq_module outer_visible;
    (* a number and a setter that the module defined are not seen outside it *)
    s.constants <- outer_constants;
    s.setters <- outer_setters;
    s.shadowed <- outer_shadowed;
    let qualifier = rocq_module ^ "." in
    let again table nested_key nested_name =
      (* what is under a module of this module, as it is named from outside *)
      List.filter_map
        (fun ((path, x), (k, q)) ->
          match path with
          | first :: rest when first = nested_key ->
            Some ((key :: nested_name :: rest, x), (k, qualifier ^ q))
          | _ -> None)
        table
    in
    List.iter
      (fun (i : item) ->
        match i.i_desc with
        | Value (_, bindings) ->
          List.iter
            (fun (b : binding) ->
              match b.b_pattern.p_desc with
              | Pvar (x, k) ->
                s.in_file_values
                  <- (([key], x), (k, qualifier)) :: s.in_file_values
              | _ -> ())
            bindings
        | Type decls ->
          List.iter
            (fun (d : type_declaration) ->
              s.in_file_types
                <- (([key], d.td_name), (d.td_key, qualifier))
                   :: s.in_file_types)
            decls
        | Exception (x, k, _) ->
          s.in_file_exceptions
            <- (([key], x), (k, qualifier)) :: s.in_file_exceptions
        | Module (n, nkey, Structure (_, _)) ->
          s.in_file_values <- again s.in_file_values nkey n @ s.in_file_values;
          s.in_file_types <- again s.in_file_types nkey n @ s.in_file_types;
          s.in_file_exceptions
            <- again s.in_file_exceptions nkey n @ s.in_file_exceptions
        | Module _ | Module_type _ | Open_module _ | Include _
        | Include_application _ | Other_item _ | Attribute_item _ ->
          ())
      sub;
    (* the attributes of the module itself (of its binding, of the module that
       is written for it): those in its lines that are in none of its items *)
    let attribute_marks = unmarked_attributes i ~under:sub in
    attribute_marks
    @ R.Module (rocq_module, inner, note_of i.i_loc.line i.i_loc.last_line)
      ::
      (if not reserved_name
       then []
       else (
         keep
           (Printf.sprintf
              "the module %s has a name of Rocq: it is %s here, and a text of \
               OCaml gives it the compiler's name"
              name rocq_module)
           i.i_loc "verbatim";
         (* the text stands where the module ends, not at the end of the
            extracted file: a text of the compiler after the module (the
            definition of a type) may name the module *)
         let rec free x = if SS.mem x s.top_names then free (x ^ "_") else x in
         let alias = free ("module_" ^ name) in
         s.top_names <- SS.add alias s.top_names;
         [ R.Sentence
             (String.concat "\n"
                [ comment_fill
                    (Printf.sprintf
                       "(* PORT-GAP(verbatim): not from the compiler's file. \
                        The module is [%s] in Rocq ([%s] is a word of Rocq), \
                        and Rocq prints it under that name: the text of [%s], \
                        a value that the compiler does not have, gives the \
                        module the compiler's name at this place (Rocq prints \
                        [let %s = ()] and the text after it). *)"
                       rocq_module name alias alias);
                  Printf.sprintf "Definition %s : unit := tt." alias;
                  Printf.sprintf "Extract Constant %s => %s." alias
                    (R.quote
                       (Printf.sprintf "() module %s = %s" name rocq_module)) ])
         ]))
  in
  let items = items_of file.items in
  let trailing = List.map (fun c -> R.Comment c) (take_comments max_int) in
  let items = items @ trailing in
  (* the head *)
  let own = Common.short_unit file.unit_name in
  let requires =
    SS.elements
      (SS.filter
         (fun u ->
           u <> own
           && (not (u = "Simplify_import" && s.imports_simplify_import))
           && not (Common.is_local_unit u))
         s.requires)
  in
  let bare =
    if not bare_constructors
    then []
    else
      let types =
        List.sort_uniq compare
          (List.map (fun (t, _, _) -> t) s.constructor_uses)
      in
      List.filter
        (fun t ->
          List.for_all
            (fun (t', bare, c) ->
              t' <> t || (bare && not (List.mem c not_bare)))
            s.constructor_uses
          && not
               (List.exists (fun c -> Tables.type_has_constructor t c) not_bare))
        types
  in
  let body = R.file_text [] items in
  (* the types of the text that have the form of decl/ for a type that Rocq
     cannot print as OCaml (GUIDE.md, section 4): each has a directive [Extract
     Inductive], which gives the OCaml terms of its constructors and of its
     match. Read in the text itself: the name that the compiler's file has for
     the type, with its modules; whether the directive has a term for the match;
     and the directive [Extract Constant] that gives the compiler's text of the
     definition, if the type has one of its own after the directive ([Definition
     t : Type := t_.] and [Extract Constant t]) *)
  let directive_types =
    let module_ = Str.regexp "^Module \\([A-Za-z_0-9']+\\)\\.$" in
    let end_ = Str.regexp "^End \\([A-Za-z_0-9']+\\)\\.$" in
    let directive =
      Str.regexp "^Extract Inductive \\([A-Za-z_0-9']+\\) => \"\\([^\"]*\\)\""
    in
    let lines = Array.of_list (String.split_on_char '\n' body) in
    let n = Array.length lines in
    let ends_sentence line =
      let k = String.length line in
      k > 0 && line.[k - 1] = '.'
    in
    (* the sentence that begins at the line [i], and the line after it *)
    let sentence i =
      let rec go j acc =
        if j >= n
        then String.concat "\n" (List.rev acc), j
        else
          let line = String.trim lines.(j) in
          if ends_sentence line
          then String.concat "\n" (List.rev (line :: acc)), j + 1
          else go (j + 1) (line :: acc)
      in
      go i []
    in
    let texts = ref s.type_texts in
    (* the first text that is left for the constant [name] *)
    let take name =
      let rec go before = function
        | ((c, _, _) as t) :: rest when c = name ->
          texts := List.rev_append before rest;
          Some t
        | t :: rest -> go (t :: before) rest
        | [] -> None
      in
      go [] !texts
    in
    let modules = ref [] in
    let found = ref [] in
    Array.iteri
      (fun i line ->
        let line = String.trim line in
        if Str.string_match module_ line 0
        then modules := Str.matched_group 1 line :: !modules
        else if Str.string_match end_ line 0
        then match !modules with _ :: rest -> modules := rest | [] -> ()
        else if Str.string_match directive line 0
        then
          let inductive = Str.matched_group 1 line in
          let name =
            String.concat "." (List.rev (Str.matched_group 2 line :: !modules))
          in
          let text, after = sentence i in
          (* after the constructors, the term of the match *)
          let has_match =
            match String.rindex_opt text ']' with
            | Some k -> String.contains_from text k '"'
            | None -> false
          in
          (* [Definition t : Type := t_.] then [Extract Constant t], among the
             sentences that stand with the directive (no blank line) *)
          let definition =
            Str.regexp
              ("^Definition \\([A-Za-z_0-9']+\\) .*:= " ^ Str.quote inductive
             ^ "\\b")
          in
          let rec constant j =
            if j >= n || String.trim lines.(j) = ""
            then None
            else
              let t, after = sentence j in
              if Str.string_match definition t 0
              then
                let c = Str.matched_group 1 t in
                if
                  after < n
                  && Str.string_match
                       (Str.regexp ("^Extract Constant " ^ Str.quote c ^ "\\b"))
                       (String.trim lines.(after))
                       0
                then take c
                else None
              else constant after
          in
          found := (name, has_match, constant after) :: !found)
      lines;
    List.rev !found
  in
  let forms =
    let listed names =
      let names = List.map (fun n -> "[" ^ n ^ "]") names in
      match List.rev names with
      | [] -> ""
      | [n] -> n
      | last :: before -> String.concat ", " (List.rev before) ^ " and " ^ last
    in
    let names = List.map (fun (n, _, _) -> n) directive_types in
    (* (a type that the compiler does not name, a tuple with labels, has no name
       to say) *)
    let named =
      List.for_all
        (fun n ->
          Str.string_match (Str.regexp "^[A-Za-z_][A-Za-z_0-9'.]*$") n 0)
        names
    in
    let which =
      match names with
      | [] -> ""
      | ([_] | [_; _] | [_; _; _]) when named ->
        Printf.sprintf "its type%s %s"
          (if List.length names = 1 then "" else "s")
          (listed names)
      | [_] -> "one of its types"
      | _ -> Printf.sprintf "%d of its types" (List.length names)
    in
    let form =
      Printf.sprintf
        " The Rocq form of %s is the form of decl/ for such a type (GUIDE.md, \
         section 4)"
        which
    in
    match directive_types with
    | [] -> ""
    | [(_, has_match, Some (_, Some (first, last), words))] ->
      (* one type, whose text is a directive of its own *)
      Printf.sprintf
        "%s. An [Extract Constant] gives the donor's %s text (lines %d to %d); \
         an [Extract Inductive] gives the %s."
        form words first last
        (if has_match
         then "constructor and match terms"
         else "constructor terms")
    | types ->
      (* (which of them: the text says it at each type) *)
      Printf.sprintf
        "%s: %san [Extract Inductive] gives the OCaml terms of the \
         constructors and, where one of them is a function, of the match; the \
         donor's text of the type is in an [Extract Constant] or in a block of \
         OCaml text (a tuple with labels, which the donor does not define, has \
         its type in the [Extract Inductive] itself)."
        form
        (if List.length types = 1 then "" else "for each, ")
  in
  (* what the text says of its own departures from the file, counted in the text
     itself *)
  let gaps =
    let all, unported = gap_comments body in
    if all = 0
    then ""
    else if all = 1
    then
      if unported = 1
      then " It has one comment PORT-GAP, at an item that is not ported."
      else
        " It has one comment PORT-GAP, at the place where the text departs \
         from that file."
    else
      Printf.sprintf
        " It has %d comments PORT-GAP, each at a place where the text departs \
         from that file%s."
        all
        (if unported = 0
         then ""
         else
           Printf.sprintf " (%d of them at an item that is not ported)" unported)
  in
  let head =
    header
    @ [ "";
        comment_fill
          (Printf.sprintf
             "(* This file follows %s (Git blob %s): %s, under the compiler's \
              names; the numbers in the comments are the lines of that file. \
              tools/portgen wrote it from the compiler's typed tree of that \
              file. The Rocq-specific forms (the monad, introduced temporaries \
              [tmpN], positional application and explicit fuel) are \
              translation conventions specified by GUIDE.md; the translated \
              definitions and their control flow still follow that file.%s%s \
              No proof. *)"
             file.source blob (scope_of file.items) forms gaps);
        "";
        "From SimplifyPort Require Import Port_monad." ]
    @ (if s.imports_simplify_import
       then ["From SimplifyPort.decl Require Import Simplify_import."]
       else [])
    @ (if s.imports_local
       then
         [ Printf.sprintf "From SimplifyPort.decl Require Import %s__local."
             file.unit_name ]
       else [])
    @ (if requires = []
       then []
       else
         [ R.fill ~ind:2 ~col:0
             ("From SimplifyPort.decl Require" :: with_stop requires) ])
    @ (if bare = []
       then []
       else
         [ comment_fill
             ("(* CONSTRUCTORS-WITHOUT-MODULE: " ^ String.concat " " bare
            ^ " *)") ])
    @ ["Local Open Scope string_scope."; "Local Open Scope Z_scope."]
    @ if s.list_scope then ["Local Open Scope list_scope."] else []
  in
  let abbreviations =
    match
      List.filter
        (fun (name, _, _) -> List.mem_assoc name s.library_abbreviations)
        s.own_abbreviations
    with
    | [] -> None
    | own_abbreviations ->
      let first = List.hd own_abbreviations in
      let last =
        List.nth own_abbreviations (List.length own_abbreviations - 1)
      in
      let (_, _, (fl : loc)), (_, _, (ll : loc)) = first, last in
      let targets =
        List.map
          (fun (name, comps, _) -> name, Option.get (Tables.module_rocq comps))
          own_abbreviations
      in
      let units =
        List.sort_uniq compare
          (List.map
             (fun (_, rocq) -> List.hd (String.split_on_char '.' rocq))
             targets)
      in
      Some
        (String.concat "\n"
           (header
           @ [ "";
               comment_fill
                 (Printf.sprintf
                    "(* This file follows %s (Git blob %s): the abbreviations \
                     of modules that that file makes itself (lines %s), as \
                     Rocq's [Module A := P.], for %s.v (GUIDE.md, section 7, \
                     ABBREVIATIONS OF MODULES). The OCaml text at the head of \
                     %s.v has the compiler's own lines, [module A = P]. What \
                     is not from that file: the [Require] lines; and the name \
                     of the library: every such library is named \
                     Port_abbreviations, because Rocq writes [open \
                     Port_abbreviations] in an extracted file that needs it, \
                     and runtime/port_abbreviations.ml is that (empty) module. \
                     tools/portgen wrote this file. *)"
                    file.source blob
                    (lines_of fl.line ll.last_line)
                    own own);
               "";
               R.fill ~ind:2 ~col:0
                 ("From SimplifyPort.decl Require" :: with_stop units);
               "" ]
           @ List.map
               (fun (name, rocq) -> Printf.sprintf "Module %s := %s." name rocq)
               targets)
        ^ "\n")
  in
  { text = R.file_text head items; abbreviations }
