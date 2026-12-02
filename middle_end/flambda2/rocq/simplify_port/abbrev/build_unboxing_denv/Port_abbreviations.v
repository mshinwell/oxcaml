(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows
   middle_end/flambda2/simplify/unboxing/build_unboxing_denv.ml (Git blob
   dadd8c183fc46486a88ad95d3e5a404a5a010b19): the abbreviations of modules that
   that file makes itself (lines 18), as Rocq's [Module A := P.], for
   Build_unboxing_denv.v (GUIDE.md, section 7, ABBREVIATIONS OF MODULES). The
   OCaml text at the head of Build_unboxing_denv.v has the compiler's own
   lines, [module A = P]. What is not from that file: the [Require] lines; and
   the name of the library: every such library is named Port_abbreviations,
   because Rocq writes [open Port_abbreviations] in an extracted file that
   needs it, and runtime/port_abbreviations.ml is that (empty) module.
   tools/portgen wrote this file. *)

From SimplifyPort.decl Require Unboxing_types.

Module U := Unboxing_types.
