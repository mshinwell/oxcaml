# regions/machine/: the machine of regions

`FlambdaRegionsSpec.v` is a machine beside `step` that runs a term with
its regions and says where a value allocated in a region is used after
the region is gone; the other files here are its invariant and its
calls. Its head says which machine it is and how it is tied to
`step`. This file keeps the rest of its old account.

## FlambdaRegionsSpec.v

Regions and local allocation: a machine beside that of
FlambdaSemanticsSpec.v, which runs a term that has the primitives of
regions (FlambdaPrimitiveModel.region_primitive) and says where a
value allocated in a region is used after it is gone.

It checks a term; nothing is proved in this file of Simplify or of the
validation, which still drops regions (decision D37).
FlambdaRegionsProofs.v proves the statements at the end.

WHAT RUNS

When the program runs there are no regions. There is one stack of
local allocations and a pointer to its top. A `Begin_region` or a
`Begin_try_region` that is not a ghost reads the pointer; an
`End_region` or an `End_try_region` that is not a ghost writes back
the pointer that its region read; a local allocation moves the
pointer and uses the space, whatever region its mode names
(`To_cmm_primitive`, `To_cmm_shared.alloc_mode_for_allocations_to_cmm`).
Nothing is passed to a function for the region of its code. A raise
does not write the pointer: the handler's `End_try_region` does. A
return from the body of a `try` leaves the pointer where it is, by
design, as the body may return something local.

The conversion from Lambda relies on the write of the pointer
ending every region begun since. Where a region is in tail position
of another, the term that it makes has no end for the inner region
on that way out: the body returns to the continuation that ends the
outer one (`Lambda_to_flambda`, the case of `Lregion`: "we will
jump directly to the region closure continuation for the outermost
open region. For this to be correct we rely on the fact that the
code structure here `...` ensures this is equivalent to going
through the sequence of nested `region_closure_continuation`s we
generate").

THE STATE

The machine here is the state of FlambdaSemanticsSpec.v with a stack
of frames, one for each region begun and not yet cut away, newest
first. A frame has a mark, which is what the variable of the region
is bound to, whether the region is that of a `try`, and the local
allocations made while it was the newest frame.

- `Begin_region` and `Begin_try_region` push a frame with a fresh
  mark.
- A local allocation is put in the newest frame. Not in the frame
  of the region that its mode names: decision D44.
- `End_region` and `End_try_region` pop the frames down to and with
  the frame of their region. So the end of a region ends every
  region begun since that is still there, as the write of the
  pointer does.
- A raise does nothing to the stack.
- An `Apply_cont` may give a region to a continuation, as an
  argument. That does nothing to the stack either.

The program has no stack of marks, and makes no test that a region
is still there: a region is the number that its begin read. The
stack of frames is the model's, and what has no step for it
(decision D47) is a restriction of the model.

A LOCAL ALLOCATION IS A SYMBOL

The allocated values of the model have no identity, so "this block
is gone" needs a name for the block. A local allocation binds a
fresh symbol to what was made (`localise`), in its frame, and its
value is the symbol. The machine of FlambdaSemanticsSpec.v already
reads a symbol bound to a block as the block, because of lifted
constants; `step` is given the static environment of the term with
the local symbols of the frames in front (`live_statics`). When a
frame is popped its symbols are bound to nothing any more: by
decision D8 every operation on one is then undefined in `step`, and
this machine asks more (decision D45, below).

The symbols are drawn from a counter that only goes up (`rs_next`),
and popping a frame gives none back. So a symbol that is gone is
never bound again (`region_step_draws_upwards_statement`,
`gone_stays_gone_statement`). That is here what "the static
environment only grows" is to the machine of
FlambdaSemanticsSpec.v: the static environment that `step` is given
does shrink, by the symbols of the frames popped and by nothing
else.

A local allocation made with no frame on the stack is bound in the
static environment of the state, and so for ever: no end of a
region would free it (decision D44). It is counted
(`count_no_frame`).

The allocation primitives of the model have no mode. The mode
`Local` of an allocation is a second `Let` directly after that of
the allocation, of the primitive `Local_allocation` applied to the
variable of the allocation and, where the conversion has a
variable for the region that the mode names, to it. The two are
one step here (`marker_of`, `local_allocation`), which binds the
variable of each of the two `Let`s to the symbol: the value is
never bound as a heap value. What the conversion must make: the
second `Let` directly under the first, at the kind `Value`, its
first argument the variable that the first binds. The conversion
of the test tool has the second bind the same variable again. The
step does not ask that: whether two binders have one name is not
kept by a renaming of bound names, and the step is to be the same
on two terms that differ by one. A `Local_allocation` anywhere
else, or after a `Let` that is not an allocation, has no step
(`Not_of_the_conversion`).

A MARK

A mark is a symbol that this machine draws and that is never bound
to anything; the variable of a region is bound to `Value_symbol` of
it. So no primitive of FlambdaPrimitiveSpec.v has a value on a mark
(FlambdaPrimitiveLawsSpec.eval_prim_symbols_bound_statement). `step`
would pass a mark on where it reads nothing (a `Let` of a simple,
an argument, a value slot, a field of a static block); this machine
has no step where a simple that `step` is about to evaluate has a
mark for its value, but for an argument that gives a region to a
continuation (below). A mark is not a value that may be evaluated
(`value_usable`): it is a drawn symbol that nothing binds. Apart
from being given to a continuation, it is read in two places only:
by the primitive that ends its region, and by a `Local_allocation`
that names it.

A REGION GIVEN TO A CONTINUATION

Simplify may make the variable of a region a parameter of a
continuation. Where it lifts a handler out of another, which it
does with `-flambda2-match-in-match`, what the handler uses of the
other becomes its parameters, and the region that it ends or
allocates in is one of them. When the program runs, that is a
number given as an argument.

Here an `Apply_cont` may have, for an argument, a mark that is on
the stack, at a parameter that the handler of the continuation
gives the kind `Region` (`region_places`). The parameter is bound
to the mark (`region_apply_cont`); the stack is left as it is. The
end of the region, and a `Local_allocation` that names it, read the
mark through the parameter as through the variable that the begin
bound. `step` has no step for such an `Apply_cont`: for it a mark is
a symbol, of the kind `Value`.

That is all that may be done with a region. A mark that is on the
stack and that a step evaluates anywhere else has no step
(`Region_used_as_value`): as the callee or an argument of a call, in
a block or a closure, given to a way out of the term or to a
parameter of another kind. And of the symbols that the machine
drew, only a mark that is on the stack may be given at a parameter
of the kind `Region`: a region that is gone has no step there
(decision D47).

A value that may be evaluated and is given at such a parameter is
left to `step`, as before. `step` refuses it for its kind, unless
it is a poison constant of the kind `Region`, the one value that
FlambdaValueSpec.kind_of_value gives that kind. Such a constant is
no region: the parameter is bound to it, and its end, or a
`Local_allocation` that names it, has no step. The conversion gives
nothing but the variable of a region at such a parameter.

The machine does not tell the handler that a call returns to from
another. So code that gave a mark to its return continuation would
have a step, where the call returns to a handler whose parameter is
of the kind `Region`. No term of the compiler is known to do that,
and the conversion refuses a call that returns or raises to such a
handler (`calls_return_no_region`).

The symbols drawn, for marks and for local allocations, are
`rs_base`, its successor, and so on. `region_names_fresh` is the
test that a term and a static environment have no symbol at or
above `rs_base`, and that the static environment holds no
location. The test tool computes it once, of the term that
it runs and of the imports, before the run. Here it is the premise
of one statement, about one step (`gone_stays_gone_statement`);
that a step keeps it is not stated ("what is not stated", below).

WHAT HAS NO STEP

- Decision D45. A simple that the step evaluates
  (`evaluated_simples`) whose value is a symbol that this machine
  drew, that is not bound in `live_statics` and that is the mark of
  no frame: a local allocation whose frame is gone. This is more
  than the program asks. A use of what was freed goes wrong where
  the freed space has been written again, by a later local
  allocation or by the poison of a debugging runtime; where the
  collector has stopped tracing and updating the fields of the
  freed block; or where a root that is still live makes the
  collector look at the freed space. The mark of a region that is
  gone is such a symbol too, and the machine does not tell it from
  a local allocation: where it is evaluated it is refused under
  this rule, but at a parameter that is a region (D47, below).
- A mark that is on the stack and that a step evaluates anywhere
  but as an argument at a parameter that is a region
  (`Region_used_as_value`). Nothing freed is used there; the
  machine has no meaning for a region as a value.
- Decision D46. An allocation on the heap one of whose arguments is
  a local value that is in a frame (`value_local`): a `Let` of an
  allocation with no `Local_allocation` after it, every
  `Let_set_of_closures`, and every `Let_static`. A local allocation
  is not asked this: what it holds is in a frame at or below its
  own, and lives as long. The closures of a `Let_set_of_closures`
  are always on the heap here: the machine has no local allocation
  of them, and a `Local_allocation` after the binding is not of the
  conversion.
- Decision D47. The end of a region whose mark is in no frame; a
  `Local_allocation` that names such a region; and an `Apply_cont`
  that gives, at a parameter that is a region, a symbol that the
  machine drew, that nothing binds and that is the mark of no
  frame. The program has no such test: it writes whatever pointer
  the region read, and passes it on.
- Where `step` has none.

CELLS

A block with an identity and a mutable array are cells of the heap
of the state (FlambdaHeapSpec.v), and `step` runs the primitives
that make them, read them and store in them. This machine runs
them too, on the same heap.
- A local allocation of a cell (the `Let` of a primitive that makes
  one, with a `Local_allocation` after it) makes the cell in the
  heap, as `step` does, and lists its location with the mark of the
  newest frame (`rs_cells`). Its value is the location: a cell has
  an identity, and needs no symbol.
- The end of a region does nothing to the heap. A cell whose mark
  is on the stack no more is dead (`cell_dead`), and a simple that
  the step evaluates whose value is its location has no step
  (decision D45): so no step reads a dead cell or stores in one.
  The cell stays in the heap. Because a dead cell keeps its entry,
  the proofs of the erasure can ask that the heap of a state of
  this machine and the heap of the state that answers it, in the
  run of `step` on the term with its regions dropped, bind the same
  locations. No statement says that the two runs draw the same
  locations.
- A cell of the heap is made with no local value (decision D46, of
  a `Let` of a primitive that makes a cell with no
  `Local_allocation` after it). A cell that a local allocation
  makes may be made with local values: they are in a frame at or
  below the newest, and live as long as the cell.
- A store puts in a cell a value that lives at least as long as
  the cell (`store_fault`): in a cell of the heap a value that is
  not local; in a cell that a local allocation made, a value that
  is not local, or that is in the frame of the cell or in one
  below it. The type checker asks more of a source program: it
  refuses every store of a local value. Decision D54.
- A read of a cell is the step of `step`. What is read lives at
  least as long as the cell.

What is not undefined: leaving code, by a return or by a raise,
with frames that the code pushed (decision D48); a
`Local_allocation` that names another region than the newest plain
one, which is the newest frame that is not of a `try`. Neither is
found where it happens. What there is of the first: the frames
that are left in the state when a run ends, and the count of the
plain frames that the end of another region popped. Of the second:
a count (`count_other_region`), and only of an allocation that
names a region by a variable; one that names the region of its
code names nothing here, and is not counted whatever is open. The
allocation itself goes in the newest frame, of a `try` or not.

THE SIMPLES THAT A STEP EVALUATES

`evaluated_simples` is, for each form, the simples that `step`
evaluates when it has a step:
- `Let`: those of the defining expression (`simples_of_named`): the
  simple itself, the arguments of a primitive, the simples of the
  value slots of a set of closures, the closure of a projection;
- `Let_static`: the fields of the blocks and arrays, the contents
  of the boxed numbers and the simples of the value slots of the
  constants bound; none for code, whose body is not run there;
- `Apply`: the callee, the arguments, the extra arguments of the
  exception continuation;
- `Apply_cont`: the arguments (a trap action has no simple). One
  of them may be at the place of a region (`region_places`); no
  other simple is;
- `Switch`: the scrutinee (the arguments of the arm are those of
  the `Apply_cont` that the next step runs);
- the two `Let_cont` and `Invalid`: none.
Where `step` has no step it may stop before it evaluates them all
(a group one of whose symbols is bound already, a closure at a
function slot that its set has not got). Then this machine has no
step either, and only the reason it gives may be another.

A SYMBOL AND WHAT IT IS BOUND TO

Where FlambdaValueSpec.v, FlambdaPrimitiveSpec.v and
FlambdaSemanticsSpec.v treat a symbol and the value that it is
bound to differently, and what is done here:
1. `FlambdaValueSpec.project_function_slot`: of a
   `Value_closure_of_set` it is the same set at the other slot; of
   a symbol bound to a `Static_closure_of_set` it is the symbol
   that the binding lists for the other slot. `localise` binds a
   symbol for each function slot of the set, each to the closure at
   its slot with the list of them all, in one frame: the projection
   from the local closure has a value where that from the value
   has one, and it lives as long.
2. `FlambdaValueSpec.boxed_number_of`: of a symbol, the contents
   must be a constant (`Static_boxed_number` holds a value).
   `localise` binds `Static_boxed_number` of the constant.
3. `FlambdaValueSpec.string_of` reads symbols only,
   `partial_application_of` values only, `cell_of` locations only.
   Nothing local is a string; `localise` has no value on a partial
   application or on a location. Partial applications are not
   localised; local cells instead keep their locations and are
   recorded in `rs_cells`.
4. `FlambdaPrimitiveSpec.bound_if_symbol` (`Opaque_identity`,
   `Make_block`, `Make_immutable_array`): true of every value that
   is not a symbol. This is the difference that the machine uses.
5. `FlambdaValueSpec.imported_of`, and by it `identity_of`,
   `is_imported_pointer` and `FlambdaPrimitiveSpec.eval_phys_equal`:
   they tell a symbol bound to `Static_imported` from everything
   else. No local symbol is bound to that, so `Phys_equal` has on a
   local symbol what it has on the value: nothing against an
   allocated value, itself included, and 0 against a tagged
   immediate.
6. `FlambdaSemanticsStateSpec.eval_simple` gives `Value_symbol` of a
   symbol of the term, bound or not; `eval_static_const`,
   `eval_value_slots`, the arguments of a call and of an
   `Apply_cont`, and `call_code` for `my_closure`, pass a symbol on
   without reading it. No symbol of the term is one that the
   machine drew (`region_names_fresh`), and the test of the simples
   (`simples_fault`) is made before `step` is asked.
7. `FlambdaSemanticsLetSpec.eval_static_bindings` refuses a symbol that
   the static environment binds already. Here a `Let_static` is run
   on the static environment of the term, without the local
   symbols; it binds none of them (`region_names_fresh`).
8. An exit (`Exit`) gives the values as they are. `Region_exit`
   gives the state with them: they are to be read under
   `live_statics` of it.
9. `FlambdaPrimitiveLawsSpec.value_in_range` and the checks of
   FlambdaWellFormedSpec.v do not look at what a symbol is bound
   to. They are not of the machine.
The readings `closure_of`, `closure_in_set`, `project_value_slot`,
`block_of`, `array_of`, `is_allocated` and `kind_of_value` answer
the same of a block, a boxed number, an array or a closure and of
a symbol that `localise` binds to it.
The primitives of FlambdaHeapSpec.v are run by `step`, on the heap
of the state, and this machine runs them through it (see CELLS,
above).

WHAT THIS STAGE LEAVES OUT

- Ghost regions, the parent of a region, and the `alloc_region` of
  a mode: nothing runs for them, and the conversion makes nothing
  of them.
- The region of the code that an allocation is in: nothing is
  passed for it, so the `Local_allocation` names no region, and the
  allocation goes in the newest frame like any other.
- The modes of calls and the result mode of code, and so whether a
  function leaves a frame behind (decision D48).
- A partial application: the machine makes it a value, whatever
  the mode that the compiler would give its closure. So it is
  never local here: D46 is not asked of it, and it is never found
  dead, though the program may have freed its closure. A dead
  value among the arguments it keeps is found (D45) where a simple
  that holds it is evaluated, as when the code that is at last
  called reads its parameter. What `step` reads from inside the
  partial application, its callee, is not a simple: if that is
  dead the state has no step for the reason of `step`, and not for
  D45.
- Everything else that moves the pointer of the local stack when
  the program runs, which is no primitive of the term: local
  allocation by C code and the regions that the runtime begins and
  ends, callbacks, the switch of stack of an effect or of a thread,
  an asynchronous exception, and the helpers that the backend makes
  for a generic application. Among those helpers, the closure that
  currying makes for a partial application may be local: its
  lifetime is not here (the partial application, above).
- Which variables are roots of the collector. The program keeps as
  a root whatever the liveness of the code says is live, on any
  path; D45 asks only of the simples that a step of the path taken
  evaluates.
- What the backend does after: a term that passes here can still be
  compiled so that a load is moved after the end of its region.

WHAT IS NOT STATED

- The law of this machine under a renaming of variables and of
  continuations, and that a step is the same on two terms that
  differ by bound names. No rewrite is applied to a term with
  regions: the validation drops them (decision D37).
- That a run does not depend on `rs_base`: of two bases that are
  both fresh (`region_names_fresh`) the runs should differ by the
  symbols drawn and by nothing else.
- That the machine keeps
  FlambdaClosuresSpec.static_sets_bound of `live_statics`. It
  would be of sets whose function slots are distinct only (the
  comment of `localise`).
- That a run keeps what `region_names_fresh` tests. As it is
  written it does not: a local allocation made with no frame binds
  a symbol that the machine drew in the static environment of the
  state. So `gone_stays_gone_statement` is a law of one step, under
  a premise on the state before that step, and nothing here says
  that the premise holds of every state of a run.
- That the run of a term with its regions dropped (`erase`) on the
  machine of FlambdaSemanticsSpec.v is what its run here comes to.
  None of the statements of this file is that. What is stated of
  the two runs is in other files, and is of a run from the first
  state of a term that the erasure is meant for (`erasable`), with
  symbols to draw that are none of the term or of the static
  environment, which holds no location (`region_names_fresh`): an
  exit of the run here is
  an exit of the run of the erased term, and where the erased term
  exits the run here exits alike or stops with no step
  (FlambdaRegionsErasureSpec.v, and FlambdaRegionsCallsSpec.v for
  the values at the exit); where the run here stops because `step`
  has no step, the run of the erased term goes wrong, under
  premises on the states of the run that a term which passes the
  check of regions has (FlambdaRegionsCheckSoundSpec.v).

THE TERM WITH ITS REGIONS DROPPED (`erase`)

The validation is given terms with their regions dropped (decision
D37). `erase` is that, as a function of the model, of a term that
has them:
- The `Let` of a `Begin_region` or of a `Begin_try_region` is
  dropped: its variable is bound to nothing.
- The `Let` of an `End_region` binds the unit value. That of an
  `End_try_region` binds it through `Opaque_identity`.
- The `Let` of a `Local_allocation` applied to a variable binds that
  variable again, under the name that the `Let` gives; if the name
  is that of the variable, the `Let` is dropped.
- A parameter of a handler that is of the kind `Region` is dropped,
  with its kind, and so is the argument at its place in every
  `Apply_cont` of the continuation that a `Let_cont` binds to the
  handler, in the arms of a `Switch` too.
- Everything else is as it was, and the same is done in the
  handlers, in the bodies of code, and under every `Let`.
A begin or an end that is not applied as above (a begin with an
argument, an end with none) is left: neither machine has a step
for it. A `Local_allocation` is erased by its first argument
alone, whatever follows it: `erase` does not test that it is as
the conversion makes it (`marker_of`), and this machine has no
step for one that is not.

An `Apply_cont` of a continuation that no `Let_cont` of the body
binds is left as it is: the return or exception continuation of
code, a way out of the term. So `erase` is meant for a term in
which no call returns or raises to a handler that has a region
parameter (`calls_return_no_region`); of another term the erased
one would give the handler a value that it has no parameter for.
It is meant for a term in which no handler states anything of a
parameter that is a region (`regions_state_nothing`, which
`calls_return_no_region` asks of every handler): the machine tests
what a handler states of each value that it is given, a mark
passes only an entry that states nothing or that says no more than
not null, and the erased term has neither the mark nor the test of
what was stated of its parameter. The condition asks more than
that: it refuses a handler that states not null of a region, which
a mark would pass. The conversion states nothing of a parameter
that is not of the kind `Value`.
And it is meant for a term, and a static environment, that have no
poison constant of the kind `Region` (`no_region_poison`,
`statics_no_region_poison`): given at a region parameter, such a
constant is a value that the handler may go on to evaluate, where
the erased handler has no parameter for it. `erasable` is the two
tests together.

The term that `erase` gives does not bind the variable of a region.
A term that uses that variable anywhere but at the end of its
region, in a `Local_allocation` or as an argument at a region
parameter has no step on this machine where it does.

This is, `Let` for `Let` and argument for argument, what the
conversion of the test tool makes of a region that is not a ghost,
of an allocation whose mode is `Local` and of a region parameter
where it drops them: the conversion for the validation. The tool
converts each term twice, once for the validation and once with
regions kept, for this machine. It tests of every unit that it runs
here that `erase` of the second is the first, up to bound names
(FlambdaCompareSpec.expr_eqb), and that `erasable` holds of the
second and of the imports; it runs nothing here of a unit that
fails either. Nothing in this file states what the two runs have in
common; `../erasure/FlambdaRegionsErasureSpec.v` compares their exits
(`erasure_exits_statement`, `erasure_adds_no_exit_statement`), for a
term that `erase` is meant for, with fresh region names (`erasable`,
`region_names_fresh`).

## Where the account here comes from, and its notice

The section "FlambdaRegionsSpec.v" was moved, word for word, from the
opening comment of `regions/machine/FlambdaRegionsSpec.v` (its lines
28-495), as the file stood before the stage that gave it a short head.
The text is unchanged except that `[x]` is written `` `x` ``, the marks
and the indentation of the comment are taken off, and the sentences
listed below are changed. It stood under the notice below, the MIT
License notice of OxCaml, "Copyright (c) 2026 Jane Street Group LLC", at
lines 1-26 of that file.

Written for this file, and not part of the imported account: the title,
the paragraph before the section, the section heading, this section, and
these changed sentences:

- "It checks a term; nothing is proved in this file of Simplify or of the
  validation, which still drops regions (decision D37)." (was "This file
  is to be reviewed: all of it. It is a first stage. It checks a term;
  nothing is proved here of Simplify or of the validation, which still
  drops regions (decision D37).").
- "Nothing in this file states what the two runs have in common;
  `../erasure/FlambdaRegionsErasureSpec.v` compares their exits
  (`erasure_exits_statement`, `erasure_adds_no_exit_statement`), for a
  term that `erase` is meant for, with fresh region names (`erasable`,
  `region_names_fresh`)." (was "Nothing here states what the two runs
  have in common.").
- "(FlambdaPrimitiveLawsSpec.eval_prim_symbols_bound_statement)" (was
  "(FlambdaPrimitiveSpec.eval_prim_symbols_bound_statement)") and "9.
  `FlambdaPrimitiveLawsSpec.value_in_range`" (was "9.
  [FlambdaPrimitiveSpec.value_in_range]"): the stage that gave the file
  its short head moved both to `../../semantics/FlambdaPrimitiveLawsSpec.v`.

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
