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

(* What code is annotated with: the compiler's [Code_metadata.t], cut
   down, after terms/code_metadata.ml. In this order:
   - [code_metadata], a record of eight fields: the arities of the
     parameters and of the results, what each states beyond kinds,
     whether the code is tupled, whether it is a stub, the code of which
     it is a newer version, and whether its body may use [my_closure].
     The comment above the record says what each field is and what reads
     it;
   - [make_code_metadata] and [make_tupled_code_metadata], the metadata
     of code that is not a stub, names no older version, may use
     [my_closure] and states nothing beyond kinds; and
     [stub_code_metadata], the same metadata of a stub;
   - [newer_version_of_eqb] and [code_metadata_eqb], the tests of
     equality that the comparison of two terms reads.
   The metadata is a record so that a later annotation is one more field
   and no term changes shape for it. Make one with a maker, read it with
   its projections, and bind it whole in a pattern: do not apply the
   constructor of the record or take one apart by position. A field added
   later is then given, by the maker, the value that keeps the meaning of
   a term written before. Code carries its metadata whole
   (FlambdaTermLanguage.v), and FlambdaCode.v reads it.
   Where its parts come from: PROVENANCE.md of this folder. The README.md
   of middle_end/flambda2/rocq/ explains the term state. *)

From Stdlib Require Import ZArith List.
From OxCamlStdlib Require Import OxCamlLogic.
From OxCamlFlambda2 Require Import FlambdaKind FlambdaIdentifiers
  FlambdaArity.
Import ListNotations.

#[local] Set Warnings "-register-all".

(* What code is annotated with, of [Code_metadata.t]: the arity of its
   parameters ([params_arity]; unarized, it gives the kinds of the
   parameters themselves) and that of its results ([result_arity];
   unarized, it gives the kinds of the parameters of its return
   continuation), whether it is tupled ([is_tupled]), whether it is a
   stub ([stub]), the code of which it is a newer version
   ([newer_version_of]) and whether its body may use [my_closure]
   ([is_my_closure_used]).

   Tupled code is what the compiler makes of a function whose one
   parameter is a tuple pattern, as in [let f (x, y) = ...]
   (lambda/translcore.ml, [transl_tupled_function]): the code has one
   parameter for each component of the tuple. A call that goes by the
   code gives it the components. A call that does not know the code
   gives the function one argument, the tuple
   (FlambdaSemanticsCallSpec.shape_of_closure_call).

   A stub is code that the compiler makes and the program does not
   write, such as the function that a partial application of a known
   function becomes, which keeps the function and the arguments given
   and calls the one with the others and its own
   (from_lambda/closure_conversion.ml, [wrap_partial_application]).
   [cm_is_stub] is the compiler's [Code.stub], as it is in the term.
   The machine (FlambdaSemanticsSpec.v) does not read it, and neither
   does FlambdaWellFormedSpec.well_formed_unit. Nothing is believed of
   it: it may be set on any code, and what a term means is the same
   whatever it says. The comparison of two terms reads it
   ([code_metadata_eqb]): two terms that differ in it are not the
   same. Two rewrites of the validation read it, to leave the code of
   a stub as Simplify leaves it: FlambdaKnownSlotsSpec.read_slots reads
   no value slot there, and
   FlambdaStubCallsSpec.demote_full_stub_calls makes calls of known
   arity of those of its direct calls that it knows to be full. Each
   refines whatever the flag says.

   [cm_params_subkinds] and [cm_result_subkinds] are what the
   parameters, unarized, and the results, unarized, state beyond their
   kinds; the empty list states nothing, and a list shorter than the
   kinds states nothing of those that are left. Decision D25, at
   parameters.

   [cm_newer_version_of] is the compiler's
   [Code_metadata.newer_version_of]: the code id of the code of which
   this code is a newer version, where it states one. The front end
   states none (from_lambda/closure_conversion.ml). Simplify gives
   the code that it makes of code that it simplifies a new code id,
   and states the old one there (simplify/simplify_set_of_closures.ml,
   simplify_set_of_closures_context.ml). The code id is no use of
   that code: being named there does not by itself keep the code.
   Where Simplify has the set of the code ids that can be reached
   ([reachable_code_ids] is [Known]), it makes deleted code of the
   code that it binds and that is not in the set, "pieces of code
   that are only referenced in [newer_version_of] fields" in the
   words of its comment ([create_let_symbol0], in
   simplify/expr_builder.ml); where it has not ([Unknown]), it
   deletes none there. The compiler counts the occurrence apart from
   the others ([Name_occurrences.add_newer_version_of_code_id], in
   terms/code_metadata.ml). So the check of scope does not ask that
   it is bound (FlambdaStaticsInScopeSpec.v), and code is not kept
   for being named there (FlambdaUnusedStaticsSpec.v). The machine
   (FlambdaSemanticsSpec.v) does not read the field, and neither does
   FlambdaWellFormedSpec.well_formed_unit. The comparison of two
   terms reads it ([code_metadata_eqb]). The links that the code of a
   static environment states make a code age relation
   (FlambdaCodeVersionsSpec.code_age_of), and that file has a machine
   that reads a direct call by it.

   [cm_is_my_closure_used] is the compiler's
   [Code_metadata.is_my_closure_used]: whether the body of the code
   may use [my_closure]. The machine reads it: a call adds a binding
   of [my_closure] to the closure called only where it is true
   (FlambdaSemanticsCallSpec.call_code). The free variables of the body
   of closed code are among its parameters and, where the field is
   true, [my_closure] (FlambdaBindersSpec.code_is_closed, row 6 of
   well-formedness); with the distinct binders of row 5, [my_closure]
   is then not free in the body where the field is false.

   The compiler has two flags. The body of code keeps one
   ([Function_params_and_body.is_my_closure_used]): it is true where
   [my_closure] is among the free names of the body that
   [Function_params_and_body.create] is given, or where those are not
   known. The metadata keeps the other, which is this field. Closure
   conversion and Simplify copy it from the flag of the body or
   compute it from the free names of the body, and closure conversion
   writes true for some code that it makes; the reaper writes false
   where it finds no use of [my_closure]. True may be said of a body
   in which [my_closure] is not free. At a direct call the backend
   passes the callee only where the flag of the metadata is true
   (to_cmm/to_cmm_expr.ml). Where it makes the function of the code,
   it adds the parameter for [my_closure] where the flag of the body
   is true (to_cmm/to_cmm_set_of_closures.ml). The model has this one
   field for both: that the two flags agree is supposed here, and no
   check of it was found in the compiler.

   The comparison of two terms reads the field
   ([code_metadata_eqb]). Decision D83. *)
Record code_metadata : Type := Code_metadata {
  cm_params_arity : arity;
  cm_params_subkinds : list param_subkind;
  cm_result_arity : arity;
  cm_result_subkinds : list param_subkind;
  cm_is_tupled : bool;
  cm_is_stub : bool;
  cm_newer_version_of : option code_id;
  cm_is_my_closure_used : bool
}.

(* The metadata of code that is not tupled, is not a stub and is a
   newer version of no code, and whose body may use [my_closure]; it
   states nothing of the parameters and of the results beyond their
   kinds. *)
Definition make_code_metadata (params_arity result_arity : arity)
    : code_metadata :=
  {| cm_params_arity := params_arity;
     cm_params_subkinds := [];
     cm_result_arity := result_arity;
     cm_result_subkinds := [];
     cm_is_tupled := false;
     cm_is_stub := false;
     cm_newer_version_of := None;
     cm_is_my_closure_used := true |}.

(* The metadata of tupled code, which is not a stub and is a newer
   version of no code, and whose body may use [my_closure]; it states
   nothing of the parameters and of the results beyond their kinds. *)
Definition make_tupled_code_metadata (params_arity result_arity : arity)
    : code_metadata :=
  {| cm_params_arity := params_arity;
     cm_params_subkinds := [];
     cm_result_arity := result_arity;
     cm_result_subkinds := [];
     cm_is_tupled := true;
     cm_is_stub := false;
     cm_newer_version_of := None;
     cm_is_my_closure_used := true |}.

(* The same metadata, of code that is a stub. *)
Definition stub_code_metadata (m : code_metadata) : code_metadata :=
  {| cm_params_arity := cm_params_arity m;
     cm_params_subkinds := cm_params_subkinds m;
     cm_result_arity := cm_result_arity m;
     cm_result_subkinds := cm_result_subkinds m;
     cm_is_tupled := cm_is_tupled m;
     cm_is_stub := true;
     cm_newer_version_of := cm_newer_version_of m;
     cm_is_my_closure_used := cm_is_my_closure_used m |}.

(* Whether two codes state the same older version, or neither states
   one. *)
Definition newer_version_of_eqb (older older' : option code_id) : bool :=
  match older, older' with
  | Some id, Some id' => Pos.eqb id id'
  | None, None => true
  | Some _, None | None, Some _ => false
  end.

Definition code_metadata_eqb (m m' : code_metadata) : bool :=
  arity_eqb (cm_params_arity m) (cm_params_arity m')
  && param_subkinds_eqb (cm_params_subkinds m) (cm_params_subkinds m')
  && arity_eqb (cm_result_arity m) (cm_result_arity m')
  && param_subkinds_eqb (cm_result_subkinds m) (cm_result_subkinds m')
  && Bool.eqb (cm_is_tupled m) (cm_is_tupled m')
  && Bool.eqb (cm_is_stub m) (cm_is_stub m')
  && newer_version_of_eqb (cm_newer_version_of m) (cm_newer_version_of m')
  && Bool.eqb (cm_is_my_closure_used m) (cm_is_my_closure_used m').
