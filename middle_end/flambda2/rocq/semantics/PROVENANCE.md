# semantics/: the headers of the files of the machine

The files of the machine (`FlambdaSemanticsSpec.v` and the files
that it exports: `FlambdaSemanticsStateSpec.v`, the files of the
rules and `FlambdaSemanticsStepSpec.v`) begin with the header of
`middle_end/flambda2/simplify/simplify_common.ml`. They were one file,
of which some parts are written after files of the compiler, and each
keeps the header of that file. Only `FlambdaSemanticsCallSpec.v` holds
such parts: `tuple_access`, `tuple_fields_from` and `detuple`, after
`simplify_common.ml` and `simplify_apply_expr.ml`, and
`kinds_agree_on_prefix`, `is_one_param_of_kind_value` and
`partial_or_over_application`, after `simplify_apply_expr.ml` and
`kinds/flambda_arity.ml`. The other files hold the model's own
definitions.

The accounts below stood at the heads of those files, word for word,
with the lines of authors and copyright of the other files of the
compiler that they name.

## FlambdaSemanticsSpec.v

````text
(* The following attribution account is retained from this file before it was
   split. In that account, 'this file' and 'the rest of the file' mean the
   pre-split FlambdaSemanticsSpec.v. The three definitions it names,
   [tuple_access], [tuple_fields_from] and [detuple], are now in
   FlambdaCallSpec.v, moved there with their comments unchanged. The five
   files of the split retain this file's former header. *)
````

````text
(* Parts of this file are written after parts of two files of the compiler;
   the file as a whole transcribes none. [tuple_access] is the kind of block
   access that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml: values, the tag 0, the
   size of the tuple, any value as the kind of a field; and the load that
   [tuple_fields_from] evaluates is the immutable load at it that the same
   function builds. In [detuple], the arity that results is the one that
   [simplify_direct_tuple_application] builds in
   middle_end/flambda2/simplify/simplify_apply_expr.ml: as many values as
   the tuple has components, then the arity of the call less its first
   parameter. The rest of the file, the abstract machine and what it means
   for two terms to behave alike, is not a transcription: where one of its
   comments names a file of the compiler, it says what the compiler does
   there, or quotes it.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

## FlambdaSemanticsCallSpec.v

````text
(* The following attribution account is retained from the pre-split
   FlambdaSemanticsSpec.v. In that account, 'this file' and 'the rest of the
   file' mean that pre-split file. Its three named definitions,
   [tuple_access], [tuple_fields_from] and [detuple], are now in this file,
   moved here with their comments unchanged. The header above is retained
   from the pre-split file. *)
````

````text
(* Parts of this file are written after parts of two files of the compiler;
   the file as a whole transcribes none. [tuple_access] is the kind of block
   access that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml: values, the tag 0, the
   size of the tuple, any value as the kind of a field; and the load that
   [tuple_fields_from] evaluates is the immutable load at it that the same
   function builds. In [detuple], the arity that results is the one that
   [simplify_direct_tuple_application] builds in
   middle_end/flambda2/simplify/simplify_apply_expr.ml: as many values as
   the tuple has components, then the arity of the call less its first
   parameter. The rest of the file, the abstract machine and what it means
   for two terms to behave alike, is not a transcription: where one of its
   comments names a file of the compiler, it says what the compiler does
   there, or quotes it.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

````text
(* The following attribution account is retained, byte for byte, from
   FlambdaModel.v as it was before the split that moved the computations
   on arities here. In that account, 'this file' means that FlambdaModel.v,
   and 'the header above' the header of middle_end/flambda2/terms/
   flambda.mli, which is the same bytes as the header of this file. Of
   the definitions that it names, three are now in this file:
   [kinds_agree_on_prefix] and [partial_or_over_application], which it
   says are after [arity_mismatch] and the conditions of
   [simplify_direct_function_call] of simplify_apply_expr.ml, and
   [is_one_param_of_kind_value], one of the functions on arities whose
   comments name a function of [Flambda_arity]. Every other definition
   that it names is still in FlambdaModel.v. *)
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
