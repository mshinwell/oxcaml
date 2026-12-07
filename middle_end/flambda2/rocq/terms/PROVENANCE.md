# terms/: where the parts of the files come from

The grammar files of this folder begin with the header of a file of the
compiler, the first box of the file they were made from:
`FlambdaKind.v` that of `kinds/flambda_kind.mli`, `FlambdaPrimitive.v`
that of `terms/flambda_primitive.mli`, and `FlambdaIdentifiers.v`,
`FlambdaArity.v`, `FlambdaApplyContExpr.v`, `FlambdaApplyExpr.v`,
`FlambdaCodeMetadata.v`, `FlambdaTermLanguage.v`, `FlambdaCode.v` and
`FlambdaClosureTermsSpec.v` that of `terms/flambda.mli`, the header of
the one file, `FlambdaModel.v`, that they were made from. The accounts
below stood at the heads of those files, word for word: which of their
definitions are written after which files of the compiler, with the
lines of authors and copyright of the other files.

## FlambdaTermLanguage.v, and the files made from FlambdaModel.v

````text
(* The following attribution account describes FlambdaModel.v before this
   split. The computations [is_one_param_of_kind_value],
   [partial_or_over_application] and [kinds_agree_on_prefix] are now in
   FlambdaSemanticsCallSpec.v, moved with their comments unchanged; that file
   retains their attribution account. The builders of terms
   [let_projections], [let_closures] and [bind_closures], which the
   account counts among the definitions "written for the model", are now
   in FlambdaClosureTermsSpec.v. Where the account says "as the comment
   below says", that comment is now README.md of this folder, section
   "FlambdaModel.v", which the head after the account names. *)
````

````text
(* This file is a partial adaptation of files of the compiler: it writes
   again for the model, with the compiler's names, some of their types and
   a few of their functions, renamed, cut down and restructured as the
   comment below says. [expr], [named] and [static_binding] are after
   [expr_descr], [named] and [static_const_or_code] of
   middle_end/flambda2/terms/flambda.mli. [const] is after [Const_data.t]
   of middle_end/flambda2/identifiers/int_ids.ml, and [kind_of_const] after
   [kind] of middle_end/flambda2/identifiers/reg_width_const.ml.
   [arity_component] is after the components of an arity of
   middle_end/flambda2/kinds/flambda_arity.mli, and the functions on
   arities whose comments name a function of [Flambda_arity] are after
   those of middle_end/flambda2/kinds/flambda_arity.ml. [static_const] is
   after a part of [t] of middle_end/flambda2/terms/static_const.mli;
   [raise_kind] and [trap_action] are after [Raise_kind.t] and [t] of
   middle_end/flambda2/terms/trap_action.mli; [apply_expr] and [apply_cont]
   keep some of the fields of [t] of
   middle_end/flambda2/terms/apply_expr.ml and of
   middle_end/flambda2/terms/apply_cont_expr.ml; [call_kind] is after
   [Function_call.t] of middle_end/flambda2/terms/call_kind.mli.
   [kinds_agree_on_prefix] and [partial_or_over_application] are after
   [arity_mismatch] and the conditions of [simplify_direct_function_call]
   of middle_end/flambda2/simplify/simplify_apply_expr.ml. Of the rest,
   [simple] has the three cases of the view that the compiler gives of its
   type of simples, and [code_metadata] keeps six fields of the compiler's
   record among its own; the other definitions are written for the model.

   The header above is that of
   middle_end/flambda2/terms/flambda.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/identifiers/int_ids.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/identifiers/reg_width_const.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/kinds/flambda_arity.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/static_const.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2021 OCamlPro SAS                                    *)
(*   Copyright 2014--2021 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/trap_action.mli,
     whose header is the same;
   - middle_end/flambda2/terms/apply_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/apply_cont_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/call_kind.mli,
     whose header is the same;
   - middle_end/flambda2/kinds/flambda_arity.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

## FlambdaKind.v

````text
(* This file writes again for the model, with the compiler's names, types
   and functions of two files of the compiler; a constructor is prefixed as
   the comment below says. After middle_end/flambda2/kinds/flambda_kind.mli:
   [naked_number_kind], [flambda_kind], [standard_int] and [boxable_number]
   are [Naked_number_kind.t], [t], [Standard_int.t] and [Boxable_number.t],
   each with the compiler's constructors in their order; [subkind], with
   [constructor_shapes] and [field_subkinds], is a part of
   [With_subkind.Non_null_value_subkind.t], cut down as its comment says;
   [param_subkind] is [With_subkind.t] without its kind, and [any_value] is
   [With_subkind.any_value]. After middle_end/flambda2/kinds/flambda_kind.ml:
   [kind_of_standard_int] and [unboxed_kind] are [Standard_int.to_kind] and
   [Boxable_number.unboxed_kind], case for case. The rest of the file is not
   a transcription: the functions that decide equality,
   [boxable_number_of_kind], [says_nothing] and [subkinds_say_nothing].

   The header above is that of
   middle_end/flambda2/kinds/flambda_kind.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/kinds/flambda_kind.ml,
     whose header is the same. *)
````

## FlambdaPrimitive.v

````text
(* This file is a partial translation into Rocq of two files of the
   compiler. Its inductive types, but [heap_primitive] and
   [region_primitive], are written after type declarations of those files,
   cut down: a type has only the constructors that the model has, and a
   constructor only the arguments that the model has, some under another
   name. The comment on each names the declaration, and the head comment
   below lists the differences.
   After middle_end/flambda2/terms/flambda_primitive.mli: [signedness]
   (signed_or_unsigned there), [block_access_field_kind],
   [block_access_kind], [unary_int_arith_op], [reinterpret_64_bit_word],
   [array_kind], [array_kind_for_length], [array_load_kind],
   [unary_primitive], [binary_int_arith_op], [int_shift_op],
   [int_comparison] (comparison there), [int_comparison_behaviour]
   (comparison_behaviour there), [string_accessor_width],
   [equality_comparison], [binary_primitive], [block_kind],
   [variadic_primitive], [init_or_assign] and [array_set_kind]; three of
   the constructors of [prim] (Without_args.t there); and the constructors
   of [heap_primitive] and of [region_primitive] other than
   [Local_allocation], which stand for constructors of the unary, binary,
   ternary and variadic primitives of that file, as the comment on each
   says, two of them under names of the model.
   After middle_end/flambda2/terms/mutability.mli: [mutability], and
   [cell_mutability], which is two of its three cases under names of the
   model.
   The rest is not a translation: the choice of the fragment; the gathering
   of the primitives of the heap and of regions into the types
   [heap_primitive] and [region_primitive], with the constructors [Heap],
   [Region_primitive] and [Local_allocation]; and the comments, but for the
   notices at the head of the file.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/terms/mutability.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

## FlambdaClosureTermsSpec.v

````text
(* The header above is retained from FlambdaModel.v, from which the three
   definitions of this file were moved with their comments unchanged: it
   is the header of middle_end/flambda2/terms/flambda.mli. The
   attribution account of FlambdaModel.v, which that file keeps, counts
   these definitions among those "written for the model": none of them is
   a transcription of a file of the compiler. *)
````

The account in the next section was written for README.md of this
folder. Its sections "FlambdaPrimitiveModel.v" and "FlambdaModel.v" are
now `DIFFERENCES.md`, and its section "FlambdaMapSpec.v" is
`../algorithms/README.md`.

## Where the accounts here come from, and their notices

The sections "FlambdaPrimitiveModel.v", "FlambdaModel.v" and
"FlambdaMapSpec.v" were moved, word for word, from the opening comments
of those files, as the files stood before the stage that gave them short
heads. Their text is unchanged except that `[x]` is written `` `x` ``,
and some names of files and of definitions that it wrote bare are
written so too; the marks and the indentation of the comment are taken
off; the paragraphs are reflowed; a paragraph that opened by naming its
subject has that subject as a heading above it instead (listed below);
and the sentences listed below are changed. Each stood under the notice
and the account of credit reproduced below for it. The file `LICENSE`
that a notice names is `LICENSE` at the root of the repository.

| Section | Source file | Lines of the source | Notice and credit |
|---|---|---|---|
| FlambdaPrimitiveModel.v | `terms/FlambdaPrimitiveModel.v` | 69-217 | A |
| FlambdaModel.v | `terms/FlambdaModel.v` | 102-258 | B |
| FlambdaMapSpec.v | `terms/FlambdaMapSpec.v` | 31-183 | C |

Written for this file, and not part of any imported account: the title,
the paragraphs before the first section, the section headings, the first
paragraph of the sections "FlambdaKindModel.v", "FlambdaPrimitiveModel.v"
and "FlambdaModel.v", this section, and these changed sentences:

- The first lines of each comment are not moved: its title, and in
  FlambdaPrimitiveModel.v and FlambdaModel.v what was to be reviewed, in
  whose place the first paragraph of the section, written for this file,
  stands; of line 102 of `terms/FlambdaModel.v`, only its last words, "The
  fragment has", are moved.
- The headings made of the words that opened a paragraph: "What the
  fragment has" (was "The fragment has, with the compiler's names:", of
  which "With the compiler's names:" stays, in FlambdaPrimitiveModel.v;
  was "The fragment has" in FlambdaModel.v); "Differences from the
  compiler" (was "Differences from the compiler:"); "To add a primitive"
  (was "To add a primitive: add", of which "Add" stays); "Kinds" (was
  "Kinds."); "Exception handlers" (was "Exception handlers.");
  "Differences of presentation from the compiler" (was "Differences of
  presentation from the compiler:").
- "FlambdaPrimitiveModel.v": "under `Heap`:" (was "under [Heap] below:");
  "this is provisional: the part of decision D25 on the fields of a made
  block is open (the note ...)" (was "... provisional; the part ... is open
  and is the human's (the note ...)"); "`FlambdaPrimitiveLawsSpec.prim_in_range`
  is the test" (was "FlambdaPrimitiveSpec.prim_in_range"); the section "To
  add a primitive" (the places named are those of the files now).
- "FlambdaModel.v": the heading "What is left out" (was "What is left out,
  and is to be added in later steps:"), and "partial and
  over-application" taken off its list; the sentence "Of these,
  execution ... reads ... (`FlambdaControlFlowSpec.apply_cont_value`)."
  (was "Execution (FlambdaSemanticsSpec.v) looks at none of these but the
  arities of a call and of the code called."); "have no variable or
  continuation in them; the metadata of code may name a code id
  (`cm_newer_version_of`), and no code id is renamed." (was "have no names
  in them."); "here there are such terms. The check of kinds refuses ...
  does not make that check." (was "here there are such terms, and nothing
  yet says that they are not well-formed."); "`let_closures`, a builder of
  terms and not a form of the syntax (`FlambdaClosureTermsSpec.v`), makes a
  term of `Let`s:" (was "[let_closures] is a term made of [Let]s:");
  "`FlambdaPrimitiveLawsSpec.v` says what the ranges are" (was
  "FlambdaPrimitiveSpec.v says").
- "FlambdaMapSpec.v": its first paragraph without "This file is to be
  reviewed: the definitions, and the statements at the end, which say what
  each operation does in terms of [lookup] and [among]."; "see the end of
  this section" (was "of this comment"); "The lemmas are in
  FlambdaMapProofs.v; a lemma" (was "... FlambdaMapProofs.v, which needs no
  review; a lemma"); and where writing `[x]` as `` `x` `` split a list
  literal, the literal is whole in one code span: `[]`,
  `[(x, Unknown); (x, Bottom)]` and `[(x, Unknown)]`.

A. The notice of `terms/FlambdaPrimitiveModel.v` (its lines 1-17), and its
account of credit (lines 19-60), under which the section
"FlambdaPrimitiveModel.v" stood. "The head comment below" in that account
is the opening comment that the section comes from.

````text
(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*             Xavier Leroy, projet Cristal, INRIA Rocquencourt           *)
(*            Mark Shinwell and Xavier Clerc, Jane Street Europe          *)
(*                                                                        *)
(*   Copyright 1996 Institut National de Recherche en Informatique et     *)
(*     en Automatique.                                                    *)
(*                                                                        *)
(*   Copyright 2017--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)
````

````text
(* This file is a partial translation into Rocq of two files of the
   compiler. Its inductive types, but [heap_primitive] and
   [region_primitive], are written after type declarations of those files,
   cut down: a type has only the constructors that the model has, and a
   constructor only the arguments that the model has, some under another
   name. The comment on each names the declaration, and the head comment
   below lists the differences.
   After middle_end/flambda2/terms/flambda_primitive.mli: [signedness]
   (signed_or_unsigned there), [block_access_field_kind],
   [block_access_kind], [unary_int_arith_op], [reinterpret_64_bit_word],
   [array_kind], [array_kind_for_length], [array_load_kind],
   [unary_primitive], [binary_int_arith_op], [int_shift_op],
   [int_comparison] (comparison there), [int_comparison_behaviour]
   (comparison_behaviour there), [string_accessor_width],
   [equality_comparison], [binary_primitive], [block_kind],
   [variadic_primitive], [init_or_assign] and [array_set_kind]; three of
   the constructors of [prim] (Without_args.t there); and the constructors
   of [heap_primitive] and of [region_primitive] other than
   [Local_allocation], which stand for constructors of the unary, binary,
   ternary and variadic primitives of that file, as the comment on each
   says, two of them under names of the model.
   After middle_end/flambda2/terms/mutability.mli: [mutability], and
   [cell_mutability], which is two of its three cases under names of the
   model.
   The rest is not a translation: the choice of the fragment; the gathering
   of the primitives of the heap and of regions into the types
   [heap_primitive] and [region_primitive], with the constructors [Heap],
   [Region_primitive] and [Local_allocation]; and the comments, but for the
   notices at the head of the file.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/terms/mutability.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

B. The notice of `terms/FlambdaModel.v` (its lines 1-15), and its account
of credit (lines 17-97), under which the section "FlambdaModel.v" stood.
"The comment below" in that account is the opening comment that the
section comes from.

````text
(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)
````

````text
(* This file is a partial adaptation of files of the compiler: it writes
   again for the model, with the compiler's names, some of their types and
   a few of their functions, renamed, cut down and restructured as the
   comment below says. [expr], [named] and [static_binding] are after
   [expr_descr], [named] and [static_const_or_code] of
   middle_end/flambda2/terms/flambda.mli. [const] is after [Const_data.t]
   of middle_end/flambda2/identifiers/int_ids.ml, and [kind_of_const] after
   [kind] of middle_end/flambda2/identifiers/reg_width_const.ml.
   [arity_component] is after the components of an arity of
   middle_end/flambda2/kinds/flambda_arity.mli, and the functions on
   arities whose comments name a function of [Flambda_arity] are after
   those of middle_end/flambda2/kinds/flambda_arity.ml. [static_const] is
   after a part of [t] of middle_end/flambda2/terms/static_const.mli;
   [raise_kind] and [trap_action] are after [Raise_kind.t] and [t] of
   middle_end/flambda2/terms/trap_action.mli; [apply_expr] and [apply_cont]
   keep some of the fields of [t] of
   middle_end/flambda2/terms/apply_expr.ml and of
   middle_end/flambda2/terms/apply_cont_expr.ml; [call_kind] is after
   [Function_call.t] of middle_end/flambda2/terms/call_kind.mli.
   [kinds_agree_on_prefix] and [partial_or_over_application] are after
   [arity_mismatch] and the conditions of [simplify_direct_function_call]
   of middle_end/flambda2/simplify/simplify_apply_expr.ml. Of the rest,
   [simple] has the three cases of the view that the compiler gives of its
   type of simples, and [code_metadata] keeps six fields of the compiler's
   record among its own; the other definitions are written for the model.

   The header above is that of
   middle_end/flambda2/terms/flambda.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/identifiers/int_ids.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/identifiers/reg_width_const.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/kinds/flambda_arity.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/static_const.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2021 OCamlPro SAS                                    *)
(*   Copyright 2014--2021 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/trap_action.mli,
     whose header is the same;
   - middle_end/flambda2/terms/apply_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/apply_cont_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/call_kind.mli,
     whose header is the same;
   - middle_end/flambda2/kinds/flambda_arity.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

C. The notice of `terms/FlambdaMapSpec.v` (its lines 1-26), the MIT
License notice of OxCaml, "Copyright (c) 2026 Jane Street Group LLC",
under which the section "FlambdaMapSpec.v" stood.

````text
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
````
