# heap/: laws and conditions about the heap, and the prototype of the heap

The heap of the machine and what each primitive does to it are in
`../semantics/FlambdaHeapSpec.v`, and its laws in
`../semantics/FlambdaHeapLawsSpec.v`. The files here are conditions on
terms that concern the heap (`FlambdaHeapFreeSpec.v`, the
`FlambdaNoArrayValue` files) and the prototype of the heap,
`FlambdaHeapMachineSpec.v`: a machine of its own, written before `step`
ran the primitives of the heap. Its head says which machine it is and how
it is tied to `step`; this file keeps the rest of its old account.

## FlambdaHeapMachineSpec.v

The prototype of the heap: a machine that runs the primitives of
FlambdaHeapSpec.v. It was written before the machine of FlambdaSemanticsSpec.v
ran those primitives, which it now does (the two machines agree at
every step that is not a `Let` of a primitive:
`heap_step_agrees_statement`). What this file still has is its
relation on what is observed at exit up to a correspondence between
the locations of two runs (`outcome_related`), stated of this
machine. Of `step`, a refinement that compares two exits up to a
renaming of locations is
FlambdaUpToLocationsSpec.refines_up_to_locations (decision D40);
it is another relation, and nothing here says how the two sit.

It has
- a machine with a heap (`heap_state`, `heap_step`): that of
  FlambdaSemanticsSpec.v with the primitives of the heap run, and an
  exit that carries the memory;
- the relation on what is observed at exit (`outcome_related`), up to
  a correspondence between the locations of two runs, and refinement
  for it;
- the invariant of a state (`state_closed`);
- the relation on states that the machine respects
  (`states_related`), with the simulation and what follows from it;
- the same relation up to symbols that the second state binds and the
  first neither binds nor names (`states_related_except`), which
  lifting needs, with the invariant of the first state
  (`state_code_free_of`) under which the machine respects it;
- the invariant of states (a step keeps a state closed) and the
  statements that Simplify will need: deleting a binding that is not
  used, exchanging two bindings, sharing two applications of a
  primitive, a load from a block that is known, lifting a block or a
  closure to a symbol. They are proved.

What is proved is in FlambdaHeapMachineProofs.v: every `_statement`
here.

## Where the account here comes from, and its notice

The section "FlambdaHeapMachineSpec.v" was moved, word for word,
from the opening comment of `heap/FlambdaHeapMachineSpec.v` (its
lines 28-62), as the file stood before the stage that gave it a short
head. The text is unchanged except that `[x]` is written `` `x` ``,
the indentation of the comment is taken off, and the sentences listed
below are changed. It stood under the notice below, the MIT License
notice of OxCaml, "Copyright (c) 2026 Jane Street Group LLC", at lines
1-26 of that file.

Written for this file, and not part of the imported account: the title,
the paragraph before the section, the section heading, this section, and
these changed sentences:

- "The prototype of the heap: a machine that runs the primitives of
  FlambdaHeapSpec.v. It was written before the machine of
  FlambdaSemanticsSpec.v ran those primitives" (was "C4's prototype of
  the heap: ... It was evidence for the request (requests/C4-heap.md)
  before the machine of FlambdaSemanticsSpec.v ran those primitives").
- "It has" (was "This file is to be read with the request. It has").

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
