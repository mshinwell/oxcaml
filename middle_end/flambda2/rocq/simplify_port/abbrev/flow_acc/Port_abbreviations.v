(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*    Pierre Chambart and Guillaume Bury, OCamlPro                        *)
(*                                                                        *)
(*   Copyright 2021--2021 OCamlPro SAS                                    *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows middle_end/flambda2/simplify/flow/flow_acc.ml (Git blob
   03509120f0fcc215afe1b6763c9eb4fff68dcfb0): the abbreviations of modules that
   that file makes itself (lines 15-16), as Rocq's [Module A := P.], for
   Flow_acc.v (GUIDE.md, section 7, ABBREVIATIONS OF MODULES). The OCaml text
   at the head of Flow_acc.v has the compiler's own lines, [module A = P]. What
   is not from that file: the [Require] lines; and the name of the library:
   every such library is named Port_abbreviations, because Rocq writes [open
   Port_abbreviations] in an extracted file that needs it, and
   runtime/port_abbreviations.ml is that (empty) module. tools/portgen wrote
   this file. *)

From SimplifyPort.decl Require Continuation_extra_params_and_args Flow_types.

Module T := Flow_types.
Module EPA := Continuation_extra_params_and_args.
