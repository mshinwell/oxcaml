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

(* CR-someday mshinwell: Maybe have two types, one giving the reasons why
   something can be inlined, and one giving the reasons why something cannot be
   inlined. *)
type t =
  | Missing_code
  | Definition_says_not_to_inline
  | In_a_stub
  | Doing_speculative_inlining
  | Argument_types_not_useful
  | Unrolling_depth_exceeded
  | Max_inlining_depth_exceeded
  | Recursion_depth_exceeded
  | Never_inlined_attribute
  | Forward_inlined_attribute_but_nothing_to_forward
  | Speculatively_not_inline of
      { cost_metrics : Cost_metrics.t;
        evaluated_to : float;
        threshold : float;
        is_a_functor : bool
      }
  | Attribute_always
  | Replay_history_says_must_inline of t
  | Begin_unrolling of int
  | Continue_unrolling
  | Definition_says_inline of { was_inline_always : bool }
  | Speculatively_inline of
      { cost_metrics : Cost_metrics.t;
        evaluated_to : float;
        threshold : float;
        is_a_functor : bool
      }
  | Jsir_inlining_disabled
  | Inlining_disabled_by_flag

val print : Format.formatter -> t -> unit

val report : Format.formatter -> t -> unit

(** What becomes of the inlined attribute of a call that is not inlined. *)
type attribute_if_not_inlined =
  | Keep_attribute
      (** Kept, marked as not used because of the call site decision. *)
  | Erase_attribute  (** Replaced by [Default_inlined]. *)
  | Erase_request_to_inline
      (** See [Inlined_attribute.erase_request_to_inline]. *)

type can_inline = private
  | Do_not_inline of { attribute_if_ignored : attribute_if_not_inlined }
  | Inline of
      { unroll_to : int option;
        was_inline_always : bool
      }

val can_inline : t -> can_inline
