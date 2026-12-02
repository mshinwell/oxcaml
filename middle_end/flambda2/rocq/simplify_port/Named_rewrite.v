(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*   Nathanaëlle Courant, Guillaume Bury and Pierre Chambart, OCamlPro    *)
(*                                                                        *)
(*   Copyright 2022--2022 OCamlPro SAS                                    *)
(*   Copyright 2022--2022 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)

(* This file follows middle_end/flambda2/simplify/named_rewrite.ml (Git blob
   5dac36893ac6986009d7dbc1e2c0d331a5b46850): its module [Prim_rewrite], its
   type [t] and its definitions [print] and [prim_rewrite], under the
   compiler's names; the numbers in the comments are the lines of that file.
   tools/portgen wrote it from the compiler's typed tree of that file. The
   Rocq-specific forms (the monad, introduced temporaries [tmpN], positional
   application and explicit fuel) are translation conventions specified by
   GUIDE.md; the translated definitions and their control flow still follow
   that file. The Rocq form of its type [Prim_rewrite.t] is the form of decl/
   for such a type (GUIDE.md, section 4). An [Extract Constant] gives the
   donor's variant-and-record text (lines 21 to 26); an [Extract Inductive]
   gives the constructor and match terms. No proof. *)

From SimplifyPort Require Import Port_monad.
From SimplifyPort.decl Require Flambda_kind Format Simple Variable_.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Rewriting of primitives. Currently this is only used by the mutable unboxing
   (aka ref-to-var) analysis, and these rewrite are applied when going upwards
   and rebuilding expressions. *)

(* 19-40 *)
Module Prim_rewrite.

(* 20-26 *)
Inductive t_ : Type :=
| Remove_prim : t_
| Invalid : Flambda_kind.t -> t_
| Replace_by_binding : Variable_.t -> Simple.t -> t_.
Extract Inductive t_ => "t" [ "Remove_prim" "Invalid" "(fun (x__1, x__2) -> (Replace_by_binding { var = x__1; bound_to = x__2 } : t))" ] "(fun f__1 f__2 f__3 x__0 -> match (x__0 : t) with Remove_prim -> f__1 () | Invalid x__1 -> f__2 x__1 | Replace_by_binding { var = x__1; bound_to = x__2 } -> f__3 x__1 x__2)".
Definition t : Type := t_.
Extract Constant t =>
  "| Remove_prim
    | Invalid of Flambda_kind.t
    | Replace_by_binding of
        { var : Variable.t;
          bound_to : Simple.t
        }".

(* 28-33 *)
Definition print (ppf : Format.formatter) (t : Named_rewrite.Prim_rewrite.t)
    : M unit :=
  match t with
  | Invalid _ => Format.fprintf0 ppf "Invalid"
  | Remove_prim => Format.fprintf0 ppf "Remove_prim"
  | Replace_by_binding var bound_to =>
    Format.fprintf4 ppf "Replace_by_binding { %a = %a }" Variable_.print var
      Simple.print bound_to
  end.

(* 35 *)
Definition invalid (k : Flambda_kind.t) : M t := ret (Invalid k).

(* 37 *)
Definition remove_prim : t := Remove_prim.

(* 39 *)
Definition replace_by_binding (var : Variable_.t) (bound_to : Simple.t)
    : M t :=
  ret (Replace_by_binding var bound_to).

End Prim_rewrite.

(* We currently only rewrite primitives *)

(* 43 *)
Inductive t : Type :=
| Prim_rewrite : Prim_rewrite.t -> t.

(* 45-46 *)
Definition print (ppf : Format.formatter) (t : Named_rewrite.t) : M unit :=
  match t with
  | Prim_rewrite prim_rewrite => Prim_rewrite.print ppf prim_rewrite
  end.

(* 48 *)
Definition prim_rewrite (prim_rewrite : Prim_rewrite.t) : M t :=
  ret (Prim_rewrite prim_rewrite).
