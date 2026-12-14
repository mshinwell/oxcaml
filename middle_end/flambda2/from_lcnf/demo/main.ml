(******************************************************************************
 *                                  OxCaml                                    *
 *                                Jane Street                                 *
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

(* Lean's [List Nat] differs from OxCaml's [int list] only in the tag of the
   cons cell. *)
let rec to_lean = function
  | [] -> Obj.repr 0
  | x :: xs ->
    let cell = Obj.new_block 1 2 in
    Obj.set_field cell 0 (Obj.repr (x : int));
    Obj.set_field cell 1 (to_lean xs);
    cell

let rec of_lean o : int list =
  if Obj.is_int o
  then []
  else Obj.obj (Obj.field o 0) :: of_lean (Obj.field o 1)

let show l = String.concat "; " (List.map string_of_int l)

let () =
  let tree = Demo.from_list (to_lean [5; 3; 8; 1]) in
  Printf.printf "Tree.sum = %d\n" (Obj.obj (Demo.tree_sum tree));
  Printf.printf "Tree.toList = [%s]\n" (show (of_lean (Demo.tree_to_list tree)));
  Printf.printf "addAll = [%s]\n"
    (show (of_lean (Demo.add_all (to_lean [1; 2; 3]) (Obj.repr 10))));
  Printf.printf "useTwice 5 = %d\n" (Obj.obj (Demo.use_twice (Obj.repr 5)));
  let add4 = Demo.adder (Obj.repr 4) in
  Printf.printf "adder 4 38 = %d\n" (Obj.obj (add4 (Obj.repr 38)));
  Printf.printf "twice succ 0 = %d\n"
    (Obj.obj (Demo.twice (Obj.repr (fun (x : int) -> x + 1)) (Obj.repr 0)));
  Printf.printf "answer = %d\n" (Obj.obj Demo.answer);
  Printf.printf "greeting = %s\n" (Obj.obj Demo.greeting)
