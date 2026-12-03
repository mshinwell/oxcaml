(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*                                                                        *)
(*   Copyright 2013--2021 OCamlPro SAS                                    *)
(*   Copyright 2014--2021 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows middle_end/flambda2/simplify/non_constructed_code.ml (Git
   blob 52ddae3e96fe3dda99cd5564a5ee34386e8f1cf0), under the compiler's names;
   the numbers in the comments are the lines of that file. tools/portgen wrote
   it from the compiler's typed tree of that file. The Rocq-specific forms (the
   monad, introduced temporaries [tmpN], positional application and explicit
   fuel) are translation conventions specified by GUIDE.md; the translated
   definitions and their control flow still follow that file. A comment
   PORT-GAP stands at each place where the text departs from that file. No
   comment of that file is copied but the notice above. No proof. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Code0 Code_metadata Format Name_occurrences
  Renaming Unit.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* 17 *)
Definition t : Type := Code0.t unit.

(* 19 *)
Definition code_metadata {A : Type} : Code0.t A -> M Code_metadata.t :=
  Code0.code_metadata.

(* 21-25. The module [Metadata_view] is an argument of the functor whose result
   the file includes: its text is the compiler's, and it stands at the END of
   the extracted file, before the include, not here; nothing else of this file
   names it, and nothing runs when it is made. *)
(*OCAML-END
module Metadata_view = struct
  type nonrec 'a t = t

  let metadata = code_metadata
end
OCAML-END*)

(* 27. The include of the result of a functor is the compiler's text, and it
   stands at the END of the extracted file, not here: nothing of this file uses
   what it brings, and nothing after it defines a name that it brings. What the
   functor runs when it is applied runs at the end too. *)
(*OCAML-END
include Code_metadata.Code_metadata_accessors [@inlined hint] (Metadata_view)
OCAML-END*)

(* 29-31 *)
Definition create_with_metadata
    : Name_occurrences.t -> Code_metadata.t -> M (Code0.t Unit.T.t) :=
  Code0.create_with_metadata Unit.print tt.

(* 33-34 *)
Definition create
    : Name_occurrences.t -> Code_metadata.create_type (Code0.t Unit.T.t) :=
  Code0.create Unit.print tt.

(* 36 *)
Definition print : Format.formatter -> Code0.t Unit.T.t -> M unit :=
  Code0.print Unit.print.

(* 38 *)
Definition free_names {A : Type} : Code0.t A -> M Name_occurrences.t :=
  Code0.free_names.

(* 40-41 *)
Definition apply_renaming : Code0.t unit -> Renaming.t -> M (Code0.t unit) :=
  Code0.apply_renaming (fun (_ : unit) (_ : Renaming.t) => ret tt).
