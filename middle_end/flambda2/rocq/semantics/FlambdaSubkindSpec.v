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

(* Subkinds: whether a value is of what a binder states of it beyond
   its kind. It holds definitions only, in this order:
   [value_of_subkind], whether a value is of a subkind, by recursion on
   the subkind; [value_at], the same for a subkind with whether the value
   may be null ([FlambdaKindModel.param_subkind]); and
   [values_of_subkinds], for a list of values and what a list of
   parameters states.

   It is to be read against [With_subkind.Non_null_value_subkind.t] of
   middle_end/flambda2/kinds/flambda_kind.mli, and what Simplify reads of
   a subkind into the type of a parameter
   (middle_end/flambda2/types/more_type_creators.ml,
   [unknown_with_subkind]). The machine uses it: where a handler is
   applied and where the body of code is entered, it has no step unless
   the values are of what the parameters state
   (FlambdaControlFlowSpec.apply_cont_value and [call_code], through
   [values_of_subkinds]; the machine with a heap and the machine of
   regions do the same). That is decision D25, at parameters.

   [value_of_subkind] reads the value, and for a symbol what the static
   environment binds it to; it reads no heap, so a location is of no
   subkind but [Subkind_anything]. A null is accepted only where the
   binder says that the value may be null; poison only where nothing is
   said. README.md of this folder, section "FlambdaSubkindSpec.v", says
   what a variant accepts and where the subkinds come from.

   Next: what follows from the test, FlambdaSubkindBinderSpec.v; the order
   on what two binders state, FlambdaSubkindOrderSpec.v. *)

From Stdlib Require Import ZArith List Bool.
From OxCamlStdlib Require Import OxCamlLogic OxCamlOption OxCamlList.
From OxCamlFlambda2 Require Import FlambdaModel FlambdaMapSpec
  FlambdaValueSpec FlambdaPrimitiveSpec.
Import ListNotations.

Fixpoint value_of_subkind (statics : static_env) (sk : subkind) (v : value)
    {struct sk} : bool :=
  match sk with
  | Subkind_anything => true
  | Subkind_tagged_immediate => is_tagged_immediate v
  | Subkind_boxed_number n =>
    match boxed_number_of statics v with
    | Some c =>
      match boxable_number_of_const c with
      | Some n' => boxable_number_eqb n n'
      | None => false
      end
    | None => false
    end
  | Subkind_variant consts non_consts =>
    match v with
    | Value_const (Tagged_immediate i) =>
      is_tagged_immediate v && existsb (Z.eqb i) consts
    | _ =>
      match block_of statics v with
      | Some (tag, fields) => block_of_shapes statics non_consts tag fields
      | None => false
      end
    end
  end
with block_of_shapes (statics : static_env) (shapes : constructor_shapes)
    (tag : Z) (fields : list value) {struct shapes} : bool :=
  match shapes with
  | Shapes_nil => false
  | Shape_undetermined tag' rest =>
    if Z.eqb tag tag' then true
    else block_of_shapes statics rest tag fields
  | Shape_determined tag' sks rest =>
    if Z.eqb tag tag' then fields_of_subkinds statics sks fields
    else block_of_shapes statics rest tag fields
  end
with fields_of_subkinds (statics : static_env) (sks : field_subkinds)
    (fields : list value) {struct sks} : bool :=
  match sks, fields with
  | Fields_nil, [] => true
  | Fields_cons nullable sk sks, v :: fields =>
    kind_eqb (kind_of_value v) Value
    && match v with
       | Value_const (Poison _) => says_nothing nullable sk
       | Value_const Null => nullable
       | _ => value_of_subkind statics sk v
       end
    && fields_of_subkinds statics sks fields
  | _, _ => false
  end.

(* Whether a value is of what a binder states of it: whether it may be
   null, and its subkind if it is not. *)
Definition value_at (statics : static_env) (ps : param_subkind) (v : value)
    : bool :=
  match v with
  | Value_const (Poison _) => says_nothing (fst ps) (snd ps)
  | Value_const Null => fst ps
  | _ => value_of_subkind statics (snd ps) v
  end.

(* Whether values are of what the binders state of them, one for one.
   Nothing is asked of the values that are left where the list of what
   is stated is the shorter, nor of what is stated beyond the values:
   the empty list asks nothing. The recursion is on what is stated,
   so that the test of the empty list computes with values not yet
   known. *)
Fixpoint values_of_subkinds (statics : static_env) (vs : list value)
    (sks : list param_subkind) {struct sks} : bool :=
  match sks, vs with
  | ps :: sks, v :: vs =>
    value_at statics ps v && values_of_subkinds statics vs sks
  | _, _ => true
  end.
