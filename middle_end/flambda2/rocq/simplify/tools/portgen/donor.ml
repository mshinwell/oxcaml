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

(* The file that is read, as the tool sees it: OCaml's constructs with every
   name resolved, the types attached and the lines of the source. No type of the
   compiler's library is named here: reader.ml makes this tree from a typed
   tree, and it alone knows which typed tree that is. This file follows no file
   of the compiler. *)

(* A place in the source: its lines, and the characters from the start of the
   file (to cut a literal or a definition out of the text). [ghost]: the
   compiler made the node; the source does not write it. *)
type loc =
  { line : int;
    last_line : int;
    start_char : int;
    end_char : int;
    ghost : bool
  }

type label =
  | Nolabel
  | Labelled of string
  | Optional of string

(* What a name means. *)
type resolved =
  | Local of string * string
      (** a variable or a thing of the file itself that has no module before it:
          its name, and a key that no other binding has *)
  | Global of string list
      (** a thing of another unit, as the sources name it: the unit, the
          modules, the name *)
  | Predef of string  (** [int], [Not_found] *)
  | In_file of string list * string
      (** a thing inside a module of the file: the modules (each with its key),
          then the name *)

(* A name: as the source writes it at this place ([DA; denv]), and what it
   means. For a thing that the source does not write (the type of an expression)
   [written] is empty. *)
type name =
  { written : string list;
    resolved : resolved
  }

type ty =
  | Tvar of int * string option  (** a variable: its identity and its name *)
  | Tarrow of label * ty * ty
  | Ttuple of (string option * ty) list
  | Tconstr of name * ty list
  | Tabbreviation_of_function of name * ty list * ty
      (** a type with a name that is an abbreviation of a function type, and the
          function type *)
  | Tvariant of string list
      (** a polymorphic variant that is closed and has constant tags only: the
          tags *)
  | Tother of string  (** a type that the tool has no form for: what it is *)

type constant =
  | Int of int
  | Char of char
  | String of string
  | Float of string
  | Other_number of string  (** int32, int64, nativeint: the kind *)

type constructor =
  { c_name : string;
    c_written : string list;
    c_type : name;  (** the type that it is a constructor of *)
    c_type_place : string;  (** where that type is declared: file and line *)
    c_type_origin : string;
        (** where the type that it is declared equal to is declared, or [""] *)
    c_arity : int;
    c_inline : string list option;
        (** the fields of its inline record, in the order of the type *)
    c_inline_mutable : bool;  (** has that record a mutable field? *)
    c_gadt : bool;
    c_exception : name option;  (** an exception: its own name *)
    c_all : string list  (** every constructor of the type, in order *)
  }

type field =
  { f_name : string;
    f_written : string list;
    f_type : name;  (** the record type *)
    f_type_place : string;
    f_pos : int;
    f_all : string list;  (** every field of the type, in order *)
    f_mutable : bool
  }

type pattern =
  { p_desc : pattern_desc;
    p_loc : loc;
    p_type : ty;
    p_constraint : ty option;  (** [(p : t)] *)
    p_attributes : string list
  }

and pattern_desc =
  | Pany
  | Pvar of string * string  (** the name and its key *)
  | Palias of pattern * string * string
  | Pconstant of constant
  | Ptuple of (string option * pattern) list
  | Pconstruct of constructor * pattern list
  | Precord of (field * pattern) list * bool  (** closed? *)
  | Por of pattern * pattern
  | Pexception of pattern
  | Pother of string

(* A type with every abbreviation expanded: a variable, or a head (a name, an
   arrow with its label, a tuple with its labels) and its parts. *)
type shape =
  | Any
  | Shape of string * shape list

(* What is known of a name of a value where it is used. *)
type value_info =
  { primitive : string option;  (** an external: the name of its primitive *)
    arrows : int;
        (** the arrows of its DECLARED type, the result expanded through
            abbreviations of function types *)
    first_argument_is_int : bool;
    instance : shape;
        (** the type that the name has at this use, with every abbreviation
            expanded *)
    parameter_arrows : int list
        (** for each argument of its DECLARED type: the arrows that the type of
            the argument has there ([f : ('a -> 'b) -> 'a list -> ..]: 1, 0) *)
  }

type expression =
  { e_desc : expression_desc;
    e_loc : loc;
    e_type : ty;
    e_constraint : ty option;  (** [(e : t)] *)
    e_attributes : string list;
    e_arrows : int
        (** the arrows of its type, the result expanded: 0 if it is no function
        *)
  }

and expression_desc =
  | Ident of name * value_info
  | Constant of constant
  | Format_string of string
      (** a string literal that OCaml types as a format *)
  | Let of bool * binding list * expression  (** recursive? *)
  | Function of parameter list * function_body
  | Apply of expression * (label * expression option) list
      (** the arguments in the order of the function's type; [None]: left out *)
  | Match of expression * case list * bool  (** exhaustive? *)
  | Try of expression * case list
  | Tuple of (string option * expression) list
  | Construct of constructor * expression list
  | Record of (field * expression option) list * expression option
      (** all the fields in the order of the type, [None] for one that is kept
          from the record of [{ e with .. }], which is the second part *)
  | Field of expression * field
  | Setfield of expression * field * expression
  | Array of expression list
  | Ifthenelse of expression * expression * expression option
  | Sequence of expression * expression
  | While of expression * expression
  | Assert of expression
  | Lazy of expression
  | Coerce of expression * ty
  | Open of expression  (** [let open M in e], [M.(e)] *)
  | Let_module of string * expression
      (** [let module A = P in e]: a local abbreviation of a module *)
  | Other of string  (** a construct that the tool has no form for *)

and binding =
  { b_pattern : pattern;
    b_expression : expression;
    b_loc : loc;
    b_attributes : string list
  }

and parameter =
  { a_label : label;
    a_pattern : pattern;
    a_default : expression option;
    a_loc : loc
  }

and function_body =
  | Body of expression
  | Cases of case list * bool * loc  (** [function ..]: exhaustive? *)

and case =
  { c_pattern : pattern;
    c_guard : expression option;
    c_body : expression
  }

type field_declaration =
  { fd_name : string;
    fd_mutable : bool;
    fd_type : ty;
    fd_loc : loc
  }

type constructor_declaration =
  { cd_name : string;
    cd_arguments : ty list;
    cd_inline : field_declaration list option;
    cd_result : ty option;  (** a GADT *)
    cd_loc : loc
  }

type type_kind =
  | Abstract
  | Variant of constructor_declaration list
  | Record of field_declaration list
  | Open_type

type type_declaration =
  { td_name : string;
    td_key : string;
    td_parameters : ty list;
    td_kind : type_kind;
    td_manifest : ty option;
    td_private : bool;
    td_loc : loc;
    td_attributes : string list;
    td_inner_attributes : string list
        (** the attributes of its fields, of its constructors and of the types
            that it names *)
  }

(* An item of a module type. *)
type signature_item =
  | Sig_value of string * ty * loc  (** [val x : t] *)
  | Sig_abstract_type of string * string * loc
      (** [type t]: the name and its key *)
  | Sig_other of string * loc  (** an item that the tool has no form for *)

type item =
  { i_desc : item_desc;
    i_loc : loc
  }

and item_desc =
  | Value of bool * binding list  (** recursive? *)
  | Type of type_declaration list
  | Exception of string * string * ty list
      (** the name, its key, the types of its arguments *)
  | Module of string * string * module_expression  (** the name and its key *)
  | Module_type of string * string * signature_item list
      (** [module type S = sig .. end]: the name and its key *)
  | Open_module of name * bool  (** [open M]; with [!]? *)
  | Include of name * (string * string * string) list
      (** [include M]. [M] a module of another unit, in a module of the file: a
          name of the module that its other items do not define is resolved to
          [M]'s. [M] a module of the file: what the include brings, each with
          its kind ([value], [type], [module], [exception]), its name and its
          key *)
  | Include_application of string list * (string * string * string) list
      (** [include F (X)], [F] a functor of another unit: the keys of the
          modules of the file that are its arguments, and what the include
          brings (as for [Include]) *)
  | Attribute_item of string  (** [[@@@a ..]]: the name of the attribute *)
  | Other_item of string

and module_expression =
  | Alias of name  (** [module A = P] *)
  | Structure of item list * bool
      (** the items; is a signature written for the module
          ([module M : sig .. end = struct .. end])? *)
  | Functor_application
      (** [module A = F (X)], [F] a functor of another unit: the names of [A]
          are under the unit [FILE__local] *)
  | Other_module of string

(* One file. *)
type file =
  { source : string;  (** its path from the root of the sources *)
    unit_name : string;  (** [Loopify_state] *)
    items : item list;
    comments : (string * loc) list;
        (** the comments of the source with their places: kept, not yet written
        *)
    attributes : (string * loc) list;
        (** every attribute of the file that is no documentation comment: its
            name, and the place of what has it (an expression, a pattern, a
            binding, a type) *)
    imported_abbreviations : (string list * string * string list) list;
        (** for each module that the file opens: its path as written, and each
            abbreviation of a module that it has ([DA], and what it names) *)
    opened_values : string list;
        (** the names of the values that the modules which the file opens at its
            top bring into scope *)
    opened_constructors : string list;
        (** and the names of their constructors and exceptions *)
    opened_modules : string list;
        (** and the names of the modules that they have *)
    opened_unreadable : bool;
        (** one of those modules is not a name, or its signature cannot be read:
            the three lists above do not have its names *)
    reserved_types : string list;
        (** the types that the compilation of the file can see and whose name
            begins with [port__], each with where it is declared; and what of
            the load path could not be read *)
    exported_modules : string list;
        (** the modules that the interface of the file has *)
    exported_values : string list list
        (** the values that the interface of the file has: the modules, then the
            name; [M; *] for a module whose interface is not written out there
        *)
  }
