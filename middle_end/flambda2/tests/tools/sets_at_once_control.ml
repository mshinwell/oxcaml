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

(* A control of [Flsemantics.sets_bound_at_once], on the unit of a [.fl] file
   and on what Simplify makes of it. It has the command line of the test tool,
   and reads the unit and runs Simplify as the test tool does
   ([Flsemantics.main]); it makes no check of the two terms.

   The conversion of the test tool gives, of a [Let] of a set of closures, the
   term of FlambdaTermLanguage.let_closures: a [Let] for each closure. With
   [sets_bound_at_once] set it gives the model's binding of every closure at
   once ([Let_set_of_closures]), and the check then takes each term through
   FlambdaExpandSetsSpec.expand_sets before it does anything with it. The
   control converts the two terms both ways, as the check converts them
   ([Flsemantics.convert_both]: the two terms and the prefix made from the
   [.cmx] files), and compares what it gets. It prints one line, of one of three
   forms.

   Where the two terms and the prefix are the same both ways, the line says so,
   and gives the number of bindings that the conversion made with the option in
   the term before Simplify and in the term after, and how many of them are of
   several functions. The prefix is compared whole: its groups of bindings, the
   units that it is made from with the digests of their files, and its four
   lists of symbols ([Flsemantics.prefix]).

   Where the conversion refuses the unit both ways for one reason, the line says
   what it does not convert. The check says the same thing in its own words
   ("not checked: the model has not got ..."), which are of the conversion and
   not of the model.

   Otherwise the line says "NOT THE SAME", with what differs, and the exit
   status is 1.

   So where the line is of the first form, the two terms and the prefix that the
   check is given with the option are, to the last name, those that it is given
   without it. That is all that the control compares: not the tables that the
   conversion leaves behind it, and not what the check then does or prints. The
   rules of tests/semantics/sets_at_once/ compare what the tool prints, for the
   units that they name. And the control does not make the conversion that keeps
   regions, which the check makes for its run on the machine of regions: the
   check makes that one with the option unset ([Flsemantics.check_regions]). *)

open Import
module Model = Flambda2_rocq_semantics.FlambdaTermLanguage

(* The bindings of sets of closures at once in a term, in its handlers and in
   the bodies of its code: how many, and how many of several functions. *)
let rec bound_at_once (e : Model.expr) : int * int =
  let ( ++ ) (a, b) (c, d) = a + c, b + d in
  let in_handler (Model.Handler (_, _, handler)) = bound_at_once handler in
  match e with
  | Let (_, _, _, body) -> bound_at_once body
  | Let_set_of_closures (_, function_decls, _, body) ->
    (1, if List.compare_length_with function_decls 1 > 0 then 1 else 0)
    ++ bound_at_once body
  | Let_static (bindings, body) ->
    List.fold_left
      (fun count (binding : Model.static_binding) ->
        match binding with
        | Bind_code (_, Code (_, _, _, _, _, code_body)) ->
          count ++ bound_at_once code_body
        | Bind_deleted_code _ | Bind_symbol _ -> count)
      (bound_at_once body) bindings
  | Let_cont_non_recursive (_, handler, body) ->
    in_handler handler ++ bound_at_once body
  | Let_cont_recursive (handlers, body) ->
    List.fold_left
      (fun count (_, handler) -> count ++ in_handler handler)
      (bound_at_once body) handlers
  | Apply _ | Apply_cont _ | Switch _ | Invalid -> 0, 0

let control ~filename ~units (before : Flambda_unit.t) (after : Flambda_unit.t)
    : Flsemantics.checked =
  let with_option set f =
    Flsemantics.reset_conversion ();
    Flsemantics.sets_bound_at_once := set;
    Fun.protect
      ~finally:(fun () -> Flsemantics.sets_bound_at_once := false)
      (fun () ->
        match f () with
        | exception Flsemantics.Unsupported what ->
          Error (Format.asprintf "%t" what)
        | result -> Ok result)
  in
  let both () = Flsemantics.convert_both ~units before after in
  (* The terms as the conversion gives them with the option, before they are
     expanded, for the count. *)
  let counts () =
    let count unit = bound_at_once (Flsemantics.convert_unit unit).body in
    let before = count before in
    before, count after
  in
  (* Every field of the prefix. The units are compared in the order in which the
     conversion lists them, each by its name and by the digest of its file. *)
  let same_units (units : (Compilation_unit.t * Digest.t) list)
      (units' : (Compilation_unit.t * Digest.t) list) =
    List.equal
      (fun (unit, digest) (unit', digest') ->
        Compilation_unit.equal unit unit' && Digest.equal digest digest')
      units units'
  in
  let same_prefix (p : Flsemantics.prefix) (p' : Flsemantics.prefix) =
    p.prefix_groups = p'.prefix_groups
    && same_units p.prefix_units p'.prefix_units
    && p.prefix_symbols = p'.prefix_symbols
    && p.prefix_unasked = p'.prefix_unasked
    && p.prefix_unmentioned = p'.prefix_unmentioned
    && p.prefix_hidden = p'.prefix_hidden
  in
  let by_lets = with_option false both in
  let at_once = with_option true both in
  let counted = with_option true counts in
  match by_lets, at_once, counted with
  | Ok (before, after, prefix), Ok (before', after', prefix'), Ok (nb, na) ->
    let differs =
      List.filter_map
        (fun (same, what) -> if same then None else Some what)
        [ before = before', "the term before";
          after = after', "the term after";
          same_prefix prefix prefix', "the prefix" ]
    in
    if List.compare_length_with differs 0 = 0
    then (
      Format.printf
        "%s: sets bound at once: %d in the term before (%d of several \
         functions), %d in the term after (%d of several functions); expanded, \
         the two terms and the prefix are those of the conversion that binds \
         each closure by a Let@."
        filename (fst nb) (snd nb) (fst na) (snd na);
      Not_checked)
    else (
      Format.printf "%s: sets bound at once: NOT THE SAME: %s@." filename
        (String.concat ", " differs);
      Failed)
  | Error why, Error why', (Ok _ | Error _) when String.equal why why' ->
    Format.printf
      "%s: sets bound at once: the conversion refuses the unit both ways (it \
       does not convert %s)@."
      filename why;
    Not_checked
  | ( ((Ok _ | Error _) as by_lets),
      ((Ok _ | Error _) as at_once),
      ((Ok _ | Error _) as counted) ) ->
    let said = function
      | Ok _ -> "converted"
      | Error why -> "refused (the conversion does not convert " ^ why ^ ")"
    in
    Format.printf
      "%s: sets bound at once: NOT THE SAME: with a Let for each closure, %s; \
       with the sets bound at once, %s; for the count, %s@."
      filename (said by_lets) (said at_once) (said counted);
    Failed

let () =
  Flsemantics.in_place_of_check := Some control;
  Flsemantics.main ()
