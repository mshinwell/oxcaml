# deprecated/: what has been replaced and is still built

The files here are kept, compiled and proved as before; some of them
because live files still require them. Each one has been replaced by
something else. Nothing new is to be written on them.

**The rule.** A file in `deprecated/` may require live files. No new
live file may require a file in `deprecated/`. Each section below says
which live files still require its folder, so this README is also the
list of what must be redone before a thing here can be deleted. The
counts below, and the full list, one line for each module and file, in
`REQUIRED-BY.txt` beside this file, are of the tree at the commit that
added that list, and are not kept up to date: the port changes after it.
The head of `REQUIRED-BY.txt` says how the list is made.

Moving a folder here changes no `Require` line. Every folder of the
model is bound to its library by name (`-Q`, in `rocq/Makefile` and
`_CoqProject`), so a module keeps its name wherever its folder is.

## simplify/

- WHAT IT WAS: the model-level simplifier, written before the port:
  functions on terms that rewrite a term from a typing environment, made
  of rewrites that Simplify makes, with the proofs that each refines.
  Its own heads say that it "is not Simplify, and is not a definition of
  what Simplify does" (`FlambdaSimplifyPassSpec.v`). It is in the
  library `OxCamlFlambda2Types`, as before.
- WHAT TAKES ITS PLACE: the port of the compiler's Simplify to Rocq,
  with its proofs against the model (`../simplify/`).
- STILL REQUIRED BY, at the commit that added `REQUIRED-BY.txt`: 24
  of its 46 modules, from 174 files outside it. 155 are files
  of the port (`rocq/simplify/`), 12 are of `validation/` (9 of
  `checks/`, 3 of `names/`), and 7 are of `types/` (4 of
  `join/`, 3 of `meet/`). Among those of `validation/` is
  `validation/checks/FlambdaValidateSpec.v`, of the validator: its
  `normalise_before` calls `simplify_by_types_carried` of
  `FlambdaSimplifyCarriedSpec.v` here, and the test tool that
  `middle_end/flambda2/tests/semantics/` runs
  (`middle_end/flambda2/tests/tools/flsemantics.ml`) calls
  `normalise_before` as `validation/checks/FlambdaExtract.v` extracts
  it. So that test tool still calls code of this folder. The other
  22 modules are required by nothing outside it. The examples at the end of
  `FlambdaSimplifyClosuresUnionSpec.v` are all that call `closures_union_env`:
  they compute answers for the parameter, and they test no pass that uses the
  environment. The terms of `example_local_function_statement`,
  `example_closure_from_pair_statement` and
  `example_function_argument_statement` (`FlambdaSimplifyApplySpec.v`) are
  written by hand after what the compiler makes of the functions, and none is
  taken from a run of it.

## heap-prototype/

- WHAT IT WAS: the prototype of the heap
  (`FlambdaHeapMachineSpec.v`, `FlambdaHeapMachineProofs.v`). It is a
  machine of its own, `heap_step`, that ran the primitives of the heap
  before `FlambdaSemanticsStepSpec.step` did. Its own head says that step
  now does, and that the two machines agree at every step that is not a
  `Let` of a primitive (`heap_step_agrees_statement`). With it are the
  renamings that act on its states (`FlambdaHeapEquivarianceSpec.v`,
  `FlambdaHeapEquivarianceProofs.v`, from `nominal/`), whose own head
  says that `FlambdaEquivarianceSpec.v` says the same of the main
  machine; and the statements of two live files about it, moved with
  their text unchanged: those of `heap/FlambdaNoArrayValueSpec.v`
  (`FlambdaNoArrayValueHeapMachineSpec.v`, `...Proofs.v`; their account
  is in `../heap/README.md`) and the one of
  `semantics/FlambdaKnownAritySpec.v`
  (`FlambdaKnownArityHeapMachineSpec.v`, `...Proofs.v`).
- WHAT TAKES ITS PLACE: `FlambdaSemanticsStepSpec.step`, with the heap of
  `FlambdaHeapSpec.v`. The three items of the prototype that live files
  used left it, with their text unchanged, before it moved here:
  `heap_exec_named` (`../semantics/FlambdaHeapExecNamedSpec.v`),
  `exec_named_heap_exec_named`
  (`../semantics/FlambdaHeapExecNamedProofs.v`) and
  `cont_value_induction` (`../semantics/FlambdaSemanticsStateProofs.v`). The
  relations of the prototype on its environments, continuations, states
  and exits (`env_related`, `cont_related`, `conts_related`,
  `states_related`, `outcome_related`) and its statements stayed with
  it: when it moved here, no file outside `deprecated/` named one of
  them, checked over the `.glob` files of the build.
- STILL REQUIRED BY, at the commit that added `REQUIRED-BY.txt`: no live
  file. Checked, as for that list, over the `.v` files outside
  `deprecated/`, the port's included, for a `Require` of any of the
  eight modules here.

### FlambdaHeapMachineSpec.v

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
  statements of rewrites that Simplify will need, each under the
  premises that it names: deleting a binding, exchanging two bindings,
  sharing two applications of a primitive, a load from a block that is
  known, lifting a block or a closure to a symbol. They are proved.

What is proved is in FlambdaHeapMachineProofs.v: every `_statement`
here.

## Where the account of FlambdaHeapMachineSpec.v comes from, and its notice

The section "FlambdaHeapMachineSpec.v" was moved, word for word, from
the opening comment of `heap/FlambdaHeapMachineSpec.v` (its lines
28-62), as the file stood before that comment was cut to a short head;
it stood in `heap/README.md` until the file moved here. The text is
unchanged except that `[x]` is written `` `x` ``, the marks and the
indentation of the comment are taken off, and the sentences listed below
are changed. It stood under the notice below, the MIT License notice of
OxCaml, "Copyright (c) 2026 Jane Street Group LLC", at lines 1-26 of
that file.

Written for this README, and not part of the imported account: all but
that section, and these changed sentences:

- "The prototype of the heap: a machine that runs the primitives of
  FlambdaHeapSpec.v. It was written before the machine of
  FlambdaSemanticsSpec.v ran those primitives" (was "C4's prototype of
  the heap: ... It was evidence for the request (requests/C4-heap.md)
  before the machine of FlambdaSemanticsSpec.v ran those primitives").
- "It has" (was "This file is to be read with the request. It has").
- "the statements of rewrites that Simplify will need, each under the
  premises that it names: deleting a binding," (was "the statements
  that Simplify will need: deleting a binding that is not used,").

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
