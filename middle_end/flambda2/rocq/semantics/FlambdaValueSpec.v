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

(* The values of the machine of FlambdaSemanticsSpec.v, what symbols are
   bound to, and how a value is read. The compiler has no type of values:
   this file is the model's own, and FlambdaSemanticsSpec.v exports it.
   In this order:
   - [location] and [value]. A value is a constant (a tagged immediate, a
     naked number of any kind, null or poison), a pointer to what a
     symbol is bound to, something allocated that is immutable (a
     closure, a block of values, an immutable array of values, a boxed
     number, a partial application), or a location of the heap. Then
     [kind_of_value]: the kind of its constant, and [Value] for every
     other value.
   - What a symbol is bound to ([statically_allocated_value], with
     [import_class] for what a unit imports), and the static environment
     ([static_env]): the code of the code ids and what the symbols are
     bound to.
   - The types of the heap and of the read record are not here: they are
     in FlambdaHeapSpec.v, with what each primitive does to a heap.
   - How an allocated value is read: the five observations [closure_of],
     [block_of], [boxed_number_of], [string_of] and [array_of], each of
     which looks through a symbol to what it is bound to; a closure read
     as one of a set ([closure_in_set], [project_value_slot],
     [project_function_slot]); and [is_allocated], [imported_of],
     [is_imported_pointer], [identity_of].
   - Last, the statements that the observations are exclusive: a value is
     at most one of a closure, a block, a boxed number, a string and an
     immutable array ([observations_disjoint_statement],
     [array_of_disjoint_statement]).

   An allocated immutable value is its contents: two of them are the same
   value when they have the same contents, and nothing tells one
   allocation from another. A symbol is a value by itself, whether or not
   it is bound. README.md of this folder, section "FlambdaValueSpec.v",
   says more: symbols and blocks, immutable arrays, imports and their
   classes, closures, and boxed numbers.

   Next: FlambdaPrimitiveSpec.v, what a primitive computes on these
   values. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec.
Import ListNotations.

(* ======================================================================== *)
(* Values                                                                   *)
(* ======================================================================== *)

(* A location: the name of a cell of the heap. It is compared by equality
   only; nothing may depend on which number it is. *)
Definition location : Type := positive.

(* The values of variables: constants, closures made by a [Let], pointers
   to what symbols are bound to, and the immutable blocks, the immutable
   arrays and the boxed numbers that primitives make. A closure of a set
   of one function is the code of its function and the values of its
   value slots ([Value_closure]). A closure of a set of functions at
   named slots is the slot it is at, the code of each function slot of
   the set, and the values of the value slots ([Value_closure_of_set]).
   The contents of a boxed number are a constant, whose constructor says
   which number it is. A partial application
   ([Value_partial_application]) is what a call that gives a function
   fewer arguments than it has parameters comes to: the value called,
   the arguments given so far, and the arity they were given at. (The
   warning silenced is about induction schemes through the lists, which
   nothing uses yet.) *)
#[local] Set Warnings "-register-all".
Inductive value : Type :=
  | Value_const (c : const)
  | Value_closure (code : code_id) (value_slots : list (value_slot * value))
  | Value_closure_of_set (slot : function_slot)
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * value))
  | Value_symbol (s : symbol)
  | Value_block (tag : Z) (fields : list value)
  | Value_immutable_array (elements : list value)
  | Value_boxed_number (contents : const)
  | Value_location (l : location)
  | Value_partial_application (callee : value) (args : list value)
      (args_arity : arity).

(* The kind of a value. *)
Definition kind_of_value (v : value) : flambda_kind :=
  match v with
  | Value_const c => kind_of_const c
  | _ => Value
  end.

(* What the model knows of an object that a unit imports. An identity is
   an object that is made once and never shared or copied: a predefined
   exception, or an exception that another unit declares. Nothing that a
   unit allocates is it, and two of them are one object exactly when
   their symbols are one symbol. An allocated object of another unit
   that is not an identity is data: its contents are not known here,
   and the compiler may know them, so it is not told apart from what
   the unit allocates. Anything else is unknown: a value that another
   unit computed, of which the model knows nothing, not even that it
   is a pointer (a field of a module block that holds a number, a
   mutable object or an identity under another name). *)

(* CR mshinwell: an import of the class [Import_unknown] has no value
   under [Phys_equal], even against itself, where the program answers
   true; and nothing that inspects it has a value: no other primitive,
   no call of it, no [Switch] on it and no load from it. The model says
   less than the program does, never more: of a run that inspects such
   an import nothing is proved. Decision D41. *)
Inductive import_class : Type :=
  | Import_identity
  | Import_data
  | Import_unknown.

(* What a symbol points to. [Static_closure_of_set] is the closure at
   [slot] of a static set; [closure_symbols] are the symbols of the
   closures of the set. [Static_immutable_array] is an immutable array
   of values, by its elements. [Static_imported] is what the unit
   imports: an object of the class given, whose contents are not
   known. *)
Inductive statically_allocated_value : Type :=
  | Static_closure (code : code_id) (value_slots : list (value_slot * value))
  | Static_closure_of_set (slot : function_slot)
      (closure_symbols : list (function_slot * symbol))
      (function_decls : list (function_slot * code_id))
      (value_slots : list (value_slot * value))
  | Static_block (tag : Z) (fields : list value)
  | Static_boxed_number (contents : value)
  | Static_string (bytes : list Z)
  | Static_immutable_array (elements : list value)
  | Static_imported (c : import_class).

(* The static environment: the code and the statically allocated values
   bound so far. *)
Record static_env : Type := Static_env {
  static_code : list (code_id * code);
  static_values : list (symbol * statically_allocated_value)
}.

Definition empty_static_env : static_env := Static_env [] [].

(* ======================================================================== *)
(* Reading an allocated value                                               *)
(* ======================================================================== *)

(* A value as a closure: one made by a [Let], or a symbol bound to one.
   The code is that of the function the closure is of: for a closure of a
   set, the code of the slot it is at. *)
Definition closure_of (statics : static_env) (v : value)
    : option (code_id * list (value_slot * value)) :=
  match v with
  | Value_closure code value_slots => Some (code, value_slots)
  | Value_closure_of_set slot function_decls value_slots =>
    let* code := lookup slot function_decls in
    Some (code, value_slots)
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_closure code value_slots) => Some (code, value_slots)
    | Some (Static_closure_of_set slot _ function_decls value_slots) =>
      let* code := lookup slot function_decls in
      Some (code, value_slots)
    | _ => None
    end
  | _ => None
  end.

(* The function slot that a closure of a set of one function, with no
   function slot named, is taken to be at. *)
Definition unnamed_function_slot : function_slot := 1%positive.

(* A value as a closure of a set: the function slot it is at, the code of
   each function slot of the set, and the values of the value slots. It
   is defined where [closure_of] is, and the code [closure_of] gives is
   that of the slot (FlambdaSemanticsLawsSpec.closure_in_set_of_statement). *)

(* CR mshinwell: A value of the shape of a closure at a function slot
   that its set has not got is not a closure for [closure_in_set], nor
   for [closure_of], so calling it or projecting from it is undefined.
   No term makes one (FlambdaEvalSpec.eval_named), but a statement
   about every environment speaks of them. The other choice is to read
   it as a closure with no code. Decision D20. *)
Definition closure_in_set (statics : static_env) (v : value)
    : option
        (function_slot * list (function_slot * code_id)
         * list (value_slot * value)) :=
  match v with
  | Value_closure code value_slots =>
    Some (unnamed_function_slot, [(unnamed_function_slot, code)], value_slots)
  | Value_closure_of_set slot function_decls value_slots =>
    let* _ := lookup slot function_decls in
    Some (slot, function_decls, value_slots)
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_closure code value_slots) =>
      Some
        (unnamed_function_slot, [(unnamed_function_slot, code)], value_slots)
    | Some (Static_closure_of_set slot _ function_decls value_slots) =>
      let* _ := lookup slot function_decls in
      Some (slot, function_decls, value_slots)
    | _ => None
    end
  | _ => None
  end.

(* CR mshinwell: A projection that names another function slot than the
   one its closure is at has no value ([project_value_slot],
   [project_function_slot]), so a term that executes one is undefined;
   and so has the projection of a function slot that the set has not
   got, or for which a static set names no symbol. It is not certain
   that this is right. Simplify answers such a projection from the type
   of the closure where the type knows the result, without looking at
   the slot named, and replaces it by [Invalid] where it does not; no
   check is made where the term is built, and the native backend would
   compute an address from the offsets of the two slots. If the compiler
   could produce and execute a projection that names the wrong slot,
   undefined would be wrong here. Decision D3. *)

(* The value of the value slot [slot] of the set of which [v] is the
   closure at [project_from]. There is none if [v] is not a closure at
   [project_from], or if its set has no such value slot. *)
Definition project_value_slot (statics : static_env)
    (project_from : function_slot) (slot : value_slot) (v : value)
    : option value :=
  let* '(at_slot, _, value_slots) := closure_in_set statics v in
  if Pos.eqb at_slot project_from then lookup slot value_slots else None.

(* The closure at [move_to] of the set of which [v] is the closure at
   [move_from]: the same set at the other slot, for a closure made by a
   [Let]; the symbol of the other slot, for a symbol. There is none if
   [v] is not a closure at [move_from], or if its set has no [move_to].
   The closure of a set of one function, with no function slot named, is
   its own closure at [unnamed_function_slot]. *)

(* CR mshinwell: [project_function_slot] has no value on a closure at
   another function slot than [move_from], as [project_value_slot] has
   none on one at another than [project_from]: see the comment before
   [project_value_slot]. Decision D3. *)

(* CR mshinwell: From a symbol, [project_function_slot] gives the symbol
   that the set names for [move_to], whatever that symbol is bound to,
   and whether or not it is bound: nothing here checks that the symbols
   of a static set are bound to its closures.
   FlambdaWellFormedSpec.well_formed_unit asks it of a unit, and the run
   of a well-formed unit keeps it
   (FlambdaClosuresSpec.well_formed_sets_bound_statement). The other
   choices are to check it here, which needs an equality test on values,
   or to bind a static set with one binding. Decision D4. *)
Definition project_function_slot (statics : static_env)
    (move_from move_to : function_slot) (v : value) : option value :=
  let unnamed :=
    if Pos.eqb move_from unnamed_function_slot
    then if Pos.eqb move_to unnamed_function_slot then Some v else None
    else None
  in
  match v with
  | Value_closure _ _ => unnamed
  | Value_closure_of_set slot function_decls value_slots =>
    if Pos.eqb slot move_from
    then
      let* _ := lookup slot function_decls in
      let* _ := lookup move_to function_decls in
      Some (Value_closure_of_set move_to function_decls value_slots)
    else None
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_closure _ _) => unnamed
    | Some (Static_closure_of_set slot closure_symbols function_decls _) =>
      if Pos.eqb slot move_from
      then
        let* _ := lookup slot function_decls in
        let* _ := lookup move_to function_decls in
        let* s' := lookup move_to closure_symbols in
        Some (Value_symbol s')
      else None
    | _ => None
    end
  | _ => None
  end.

(* A value as an immutable block of values, with its tag: one made by a
   primitive, or a symbol bound to one. *)
Definition block_of (statics : static_env) (v : value)
    : option (Z * list value) :=
  match v with
  | Value_block tag fields => Some (tag, fields)
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_block tag fields) => Some (tag, fields)
    | _ => None
    end
  | _ => None
  end.

(* The kind of number a constant is, if its kind is a naked number kind
   that has a boxed form. It goes by the kind of the constant and not by
   its constructor, so a poison of such a kind is one. *)
Definition boxable_number_of_const (c : const) : option boxable_number :=
  boxable_number_of_kind (kind_of_const c).

(* The contents, if they are of a kind that has a boxed form. *)
Definition boxable_contents (c : const) : option const :=
  match boxable_number_of_const c with
  | Some _ => Some c
  | None => None
  end.

(* A value as a boxed number, by the naked number inside: one made by a
   primitive, or a symbol bound to one. The kind of the constant says
   which boxed number it is. *)
Definition boxed_number_of (statics : static_env) (v : value)
    : option const :=
  match v with
  | Value_boxed_number c => boxable_contents c
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_boxed_number (Value_const c)) => boxable_contents c
    | _ => None
    end
  | _ => None
  end.

(* A value as an immutable string, by its bytes: a symbol bound to one. *)
Definition string_of (statics : static_env) (v : value) : option (list Z) :=
  match v with
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_string bytes) => Some bytes
    | _ => None
    end
  | _ => None
  end.

(* A value as an immutable array of values, by its elements: one that a
   primitive made, or a symbol bound to one. A location of the heap
   that holds an array is not one: that array may be written, and is
   read through the heap. *)
Definition array_of (statics : static_env) (v : value)
    : option (list value) :=
  match v with
  | Value_immutable_array elements => Some elements
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_immutable_array elements) => Some elements
    | _ => None
    end
  | _ => None
  end.

(* A value as a partial application: the callee, the arguments it has
   been applied to so far, and the arity they were given at. *)
Definition partial_application_of (v : value)
    : option (value * list value * arity) :=
  match v with
  | Value_partial_application callee args args_arity =>
    Some (callee, args, args_arity)
  | _ => None
  end.

(* Whether a value is allocated: a closure, a block, a boxed number, a
   string, an immutable array or a partial application. A symbol bound
   to nothing is not, and nor is an imported symbol, of which no
   observation here says anything. *)
Definition is_allocated (statics : static_env) (v : value) : bool :=
  is_some (closure_of statics v)
  || is_some (block_of statics v)
  || is_some (boxed_number_of statics v)
  || is_some (string_of statics v)
  || is_some (array_of statics v)
  || is_some (partial_application_of v).

(* A value as an imported symbol: a symbol that the static environment
   binds to [Static_imported]. The answer is the symbol and the class of
   what it points to. *)
Definition imported_of (statics : static_env) (v : value)
    : option (symbol * import_class) :=
  match v with
  | Value_symbol s =>
    match lookup s (static_values statics) with
    | Some (Static_imported c) => Some (s, c)
    | _ => None
    end
  | _ => None
  end.

Definition is_imported (statics : static_env) (v : value) : bool :=
  is_some (imported_of statics v).

(* An imported symbol of which the model knows that it is a pointer to
   an object of another unit: one of the class of identities or of
   data. Of an import of the class [Import_unknown] it does not know
   that. *)
Definition is_imported_pointer (statics : static_env) (v : value) : bool :=
  match imported_of statics v with
  | Some (_, (Import_identity | Import_data)) => true
  | Some (_, Import_unknown) | None => false
  end.

(* A value as an identity: an imported symbol of the class
   [Import_identity]. The answer is the symbol, which is the identity:
   two such symbols point to one object exactly when they are one
   symbol. *)
Definition identity_of (statics : static_env) (v : value) : option symbol :=
  match imported_of statics v with
  | Some (s, Import_identity) => Some s
  | _ => None
  end.

(* ======================================================================== *)
(* The observations are exclusive                                           *)
(* ======================================================================== *)

(* The four ways in which a value is allocated are exclusive. *)
Definition observations_disjoint_statement : Prop :=
  ∀ (statics : static_env) (v : value),
    (block_of statics v <> None
     -> closure_of statics v = None
        ∧ boxed_number_of statics v = None
        ∧ string_of statics v = None)
    ∧ (closure_of statics v <> None
       -> boxed_number_of statics v = None ∧ string_of statics v = None)
    ∧ (boxed_number_of statics v <> None -> string_of statics v = None).

(* And an immutable array is none of the four. *)
Definition array_of_disjoint_statement : Prop :=
  ∀ (statics : static_env) (v : value),
    array_of statics v <> None ->
    closure_of statics v = None
    ∧ block_of statics v = None
    ∧ boxed_number_of statics v = None
    ∧ string_of statics v = None.
