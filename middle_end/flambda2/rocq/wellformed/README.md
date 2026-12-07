# wellformed/: what a unit must be

The checks of a term and of a unit: well-formed, well-kinded, in scope,
in range, and the discipline of trap actions.
`FlambdaWellFormedSpec.well_formed_unit` puts together the checks of
structure, of the names (in scope, binders distinct, code closed), of
range and of trap actions; the check of kinds
(`FlambdaWellKindedSpec.v`) and that of the static names in scope
(`FlambdaStaticsInScopeSpec.v`) stand apart from it.
Beside them, `FlambdaTrapSpec.v` has a second machine, which goes by a
stack of exception handlers; its head says which machine it is and how
it is tied to `step`. This file keeps the rest of the old accounts of
`FlambdaWellFormedSpec.v` and `FlambdaTrapSpec.v`; the last section says
where each comes from, under which notice.

## FlambdaWellFormedSpec.v

To be read against the compiler: `statics_outside_loops_and_code`
against where Simplify puts the static bindings of the term it makes
(simplify/simplify_let_expr.ml and simplify_let_cont_expr.ml, where
the lifted constants are placed; simplify_apply_cont_expr.ml, a
handler put at its one use) and against what To_cmm needs of a
static binding (to_cmm/to_cmm_shared.ml, make_update),
`statics_at_unit_toplevel` against the definition of toplevel in
Simplify (simplify/simplify_let_cont_expr.ml, at_unit_toplevel, and
Downwards_env.at_unit_toplevel), `sets_well_formed` against what the
compiler checks of a set of closures (terms/static_const.ml,
match_against_bound_static_pattern; terms/flambda.ml, Let_expr.create;
bound_identifiers/bound_pattern.ml, set_of_closures) and what it
assumes (terms/function_declarations.ml, create), `numbers_in_range`
against
the types of the compiler's numbers (the comment of its section says
which), `unit_exn_handlers_well_formed` and `traps_well_formed`
against what the backend requires of the terms it is given
(to_cmm/to_cmm_expr.ml: translate_raise, translate_apply,
let_cont_exn_handler; backend/select_utils.ml: combine_traps,
set_traps, Stack_offset_and_exn.process_basic; backend/ssa/ssa.ml:
compute_block_end_trap_stack) and what the front end builds
(from_lambda/lambda_to_flambda.ml, the case Ltrywith;
closure_conversion.ml, close_raise0), `unit_exits_one_value` against
how Simplify declares the continuations of a unit and of code
(simplify/simplify.ml, run; simplify_expr.ml,
simplify_toplevel_common; env/continuation_uses.ml, add_use) and
against the uses of them that the front end makes
(from_lambda/closure_conversion.ml: close_program,
wrap_final_module_block, close_raise0), `no_callee_calls_direct`
against the invariant of the compiler's call (terms/apply_expr.ml,
invariant). Three of the
conditions of `well_formed_unit` are
defined in FlambdaBindersSpec.v and are read there, against the
compiler's binders: `names_in_scope`, `binders_distinct` and
`code_closed`.

A `Let_static` is executed once at most. Two rules say where one
may stand, and a unit is asked the second.

Simplify accepts a `Let_static` at the toplevel of the compilation
unit that it is given, and nowhere else. Toplevel is:
- the unit itself;
- the body of a `Let`, of a `Let_static` or of a `Let_cont` that is at
  toplevel;
- the handler of a non-recursive continuation bound at toplevel, which
  is not an exception handler, when the only continuations that its
  body uses are that continuation and the exception continuation of
  the unit. A use is an application of the continuation, an arm of a
  test that goes to it, or a call that returns or raises to it; a
  trap action that names a handler is not a use of the handler
  (`continuations_used`).
Nothing else is: not the handler of a recursive continuation, which may
run many times, and never the body of code, which runs once for each
call.

`statics_at_unit_toplevel` is the model's reading of this, as a check
of the text: it carries down the term
whether it is at toplevel, as Simplify does. It reads the uses off
the term; Simplify counts those that it met in its own run, and the
CR at `continuations_used` says where the two differ.

The term that Simplify returns need not keep that rule: it can have
static bindings in handlers that are not at toplevel. The rule that
a unit is asked is that no `Let_static` is in the handler of a
recursive continuation or in the body of code, at any depth:
`statics_outside_loops_and_code`, which is row 1 of the table of
requests/C0-well-formed.md as a unit is asked it (decision D60; the
CR at the definition says what Simplify and To_cmm do). It is asked
of the terms that are given to Simplify and of those that it
returns; that every term the compiler makes keeps it is not proved,
and is not said. A term that passes `statics_at_unit_toplevel`
passes this one
(`at_unit_toplevel_outside_loops_and_code_statement`).
Whether a static name is bound where it is mentioned is not part of
either rule: FlambdaStaticsInScopeSpec.v has that check, and a
verdict on a unit needs both.

`well_formed_unit` asks `statics_outside_loops_and_code`, and
also that no code id or symbol is bound twice, that the sets of
closures of the unit are whole (`sets_well_formed`), that its
numbers are in range (`numbers_in_range`), that its exception
handlers and trap actions are in order
(`unit_exn_handlers_well_formed`, `traps_well_formed`), that its
two continuations, and the exception continuation of each piece of
its code, are given one value wherever they are used
(`unit_exits_one_value`), and that each of its calls that has no
callee is direct (`no_callee_calls_direct`).

It asks three things of the variables and the continuations of the
unit as well, which are rows 3, 5 and 6 of the table of
requests/C0-well-formed.md:
- every variable and every continuation that the unit uses is bound
  around the use, but for the two continuations of its interface
  (`names_in_scope`);
- the names that one binder binds are distinct: the parameters of a
  handler; the parameters of code and its `my_closure`, which is so
  not one of them; the two continuations of code; the continuations
  of a recursive group, which is not empty; the variables of a
  `Let_set_of_closures` (`binders_distinct`);
- code is closed: its body has no free variable but its parameters
  and `my_closure`, and no free continuation but its two; what the
  body binds itself it may use (`code_closed`).
The first the compiler checks where a name is visited (Simplify
stops on a name that its environment has not got), not where a term
is built. In the last two the model asks more than the compiler
checks, by the ruling that it may where the condition ought to be an
invariant; FlambdaBindersSpec.v says at each definition what the
compiler does.
What they give is that the run of a well-formed unit reads no
variable that has no value and leaves only by a continuation of its
interface (`well_formed_names_bound_statement`, from
FlambdaScopeSpec.v).

A run keeps `binders_distinct` as well (FlambdaDistinctBindersSpec.v).
A state has distinct binders (`state_binders_distinct`) when its
expression, the handlers that its continuation environment holds, and
the code that its static environment binds all pass
`binders_distinct`. A unit that passes `binders_distinct`, run on its
own from its imports, starts in such a state
(`unit_starts_binders_distinct_statement`). A step from such a state
is to such a state (`step_keeps_binders_distinct_statement`), and so a
run from such a state reaches only such states
(`run_keeps_binders_distinct_statement`). Four equivalences say what
`binders_distinct` asks of a `Let_set_of_closures`, of a `Let_cont`,
of a recursive `Let_cont` and of a `Let_static`, and of the parts of
each (`binders_distinct_let_set_statement` and the three after it).

The model can express sets of closures that the compiler does not
make (FlambdaSemanticsSpec.v says what the machine does with them).
`sets_well_formed` is what the compiler's sets have that the model's
may lack:
- a closure is at a function slot of its set, and the function slots
  of a set are distinct;
- a `Let_set_of_closures` binds as many variables as its set has
  functions, and the set has a function. The compiler binds the
  closures of a set by position, and does not check the number of
  the variables where the `Let` is built (row 15 of the table of
  requests/C0-well-formed.md, which also asks that the variables are
  distinct: that is `binders_distinct`);
- the functions of a set have each their own code id. The compiler
  builds a set in which two have the same, and Simplify fails on it;
  such a term is not well-formed Flambda 2 (the human's ruling);
- the closures of a static set are bound together. The compiler binds
  them with one pattern; here each symbol has a binding of its own,
  which repeats the set and the symbols of its closures, and the
  check is that one group has the binding of each symbol of the set,
  all with the same set;
- the static sets that one group binds have no code in common, be
  they of one function or of several. Simplify fails on a group two
  of whose sets have the same code.
It does not ask that the value slots of a set are distinct (the
compiler's are a map), nor that a code id is named by one set only:
two sets of a unit may have the same code, unless they are static
and one group binds them both.
FlambdaClosuresSpec.v says what follows for a well-formed unit: it
never makes a closure at a slot its set has not got, and the symbols
of a static set are bound to its closures in every state of its run.

Exception handlers and trap actions. The machine does not execute
trap actions and goes by the names in a term: a raise goes to the
continuation it names, and an exception of a call to the exception
continuation the call names (FlambdaSemanticsSpec.v). The code that
the backend makes has a stack of handlers and goes by that: a `Push`
installs a handler on it and a `Pop` removes the one installed last,
whatever continuation the trap action names; a raise goes to the
handler installed last, whatever continuation it names; and so does
an exception raised by a call, whatever exception continuation the
call names. Two checks are of what the front end keeps to, under
which the names and such a stack cannot part, and the handlers of a
term are what the backend takes them for:
- `unit_exn_handlers_well_formed`: exception handlers are apart from
  the other continuations. A handler says whether it is one
  (`handler_is_exn_handler`). One that does is not applied as an
  ordinary continuation and takes the exception; one that does not
  is not named by a trap action nor as the exception continuation of
  a call; none is recursive. Of the continuations that a unit, or
  code, does not bind, only the exception continuation is used as an
  exception handler, and that by calls and raises only; and no call
  gives one extra arguments (`ways_out_well_formed`);
- `traps_well_formed`: the discipline of trap actions. The check
  follows the term with the stack of the handlers installed, as a
  list of continuation names, the last installed first. The body of
  code, and a unit, start with one handler installed: their
  exception continuation, which stands for the handler of the
  caller. A `Pop`, a raise and the exception continuation of a call
  name the handler installed last; a continuation is entered with
  one stack, however it is reached; code returns, and a unit ends,
  with the stack they started with.
Both are stricter than anything the compiler checks; the comment at
each definition says what the compiler does check. Both are
conditions of `well_formed_unit`. FlambdaTrapSpec.v has a machine
with a stack of handlers and the statement of what the discipline
buys: a unit that follows it, and whose binders are distinct,
behaves on that machine as it does on this one. Of the first check
it has the statement that, in a unit that passes it, the
`Apply_cont`s that to_cmm takes for raises are those that the term
says are raises. FlambdaTrapProofs.v has examples of terms that each
check accepts and refuses.

One value for each continuation of a unit. Where a unit is run its
return continuation takes the module block and its exception
continuation the exception, and the exception continuation of code
takes the exception. `unit_exits_one_value` asks that each use of
one of them gives it one value. The machine cannot ask it of a
unit: a way out of the term that it runs has no arity to test a use
against (FlambdaSemanticsApplyContSpec.apply_cont_value). It is a count and
no agreement of kinds: nothing is asked of the kind of the value.
The comment at the definition says what the compiler checks.

The machine enforces the part of this that keeps a static binding from
being executed more than once. Calling code whose body binds something
static is undefined, as is a `Let_cont_recursive` one of whose handlers
does (FlambdaBindersSpec.binds_statics); and binding a name that is
bound already is undefined
(FlambdaSemanticsLetSpec.eval_static_bindings). It follows, for any term,
that what a code id or a symbol is bound to never changes during a run
(`step_extends_statics_statement`, `run_extends_statics_statement`):
this is what a rewrite needs, to rely in a handler on a binding made
before the handler was defined. That the handler of a non-recursive
continuation with static bindings postdominates its body is left to
the check here.

A well-formed unit, run on its own, is never undefined for one of
these reasons (`well_formed_never_faults_statement`): `static_fault`
is the three of them, as a test on a state. The proof does not use
that a handler with static bindings postdominates its body: a
non-recursive continuation is out of scope in its own handler, which
is enough for the handler to run once at most.

A handler says whether it is an exception handler
(FlambdaTermLanguage.handler_is_exn_handler), and toplevel goes by that.
`raises_to` says whether an expression uses a continuation as one: a
call names it as its exception continuation, or a trap action names
it.

## FlambdaTrapSpec.v

A machine with a stack of exception handlers and of calls, and what the
discipline of trap actions buys: on a unit that follows it, and whose
binders are distinct, this machine and the machine of
FlambdaSemanticsSpec.v behave alike.

It is to be read against what the backend does: `stack_entry`,
`stack_run_call`, `unwind`, `stack_enter`, `stack_call`,
`stack_apply_cont`, `stack_step`, `stack_run`, `stack_behaves`,
`initial_stack` and the three statements about the two machines,
against what the backend does with the terms it is
given (middle_end/flambda2/to_cmm/to_cmm_expr.ml: translate_raise,
translate_apply, translate_jump_to_continuation;
backend/select_utils.ml: combine_traps, set_traps,
Stack_offset_and_exn.process_basic; backend/ssa/ssa.ml:
compute_block_end_trap_stack);
`raises_as_marked` against to_cmm's test of what is a raise
(to_cmm_expr.ml: apply_cont, let_cont, let_cont_not_inlined;
to_cmm_env.ml: create, add_exn_handler, is_exn_handler), with its
two statements; and the action of renamings on a stack
(`rename_stack_entry`), with its four statements.

The machine of FlambdaSemanticsSpec.v goes by the names in a term: a
raise goes to the continuation it names, and an exception of a call
to the exception continuation the call names; it does not execute
trap actions. The code that the backend makes goes by a stack. The
machine here is that reading of a term, written from to_cmm and from
the selection of instructions; that the backend's code behaves as
this machine does is not stated here, and nothing here proves it:
- a `Push` installs a handler: it puts on the stack what the
  continuation it names stands for. A `Pop` removes the entry on
  top, whatever it names. (The backend stops, when it compiles, on
  a `Pop` of a jump or of a return that names another handler than
  the one on top: backend/select_utils.ml,
  `Stack_offset_and_exn.process_basic`; backend/ssa/ssa.ml,
  `compute_block_end_trap_stack`. The machine here does not check
  the handler that a `Pop` names; `traps_well_formed` checks it
  against the top);
- a raise (FlambdaApplyContExpr.is_raise) removes the entry on top and goes
  to it, whatever continuation the raise names;
- a call of code with as many arguments as it has parameters
  (FlambdaSemanticsCallSpec.shape_of_call, and shape_of_no_callee_call
  for a call with no callee, say what a call is) puts on
  the stack the return continuation of the caller,
  with the extra arguments of the call, and above it a handler that
  stands for the exception continuation of the code called, which is
  how the body of code starts: with one handler installed. The body
  runs with its two continuations bound to nothing, so that applying
  either leaves the body (`Exit`); the return continuation leaves it
  with values of the kinds of the return arity of the call and with
  no others, as on the machine that goes by names
  (FlambdaSemanticsStateSpec.Return_at). By the return continuation, the
  call returns to what the stack holds; by the exception
  continuation, the exception is raised again in the caller, with
  the extra arguments of the call after it, to the handler that is
  then on top. The exception continuation that the call names is
  not looked at (To_cmm_expr.translate_apply does not look at it
  either, and wraps the call in a handler that adds the extra
  arguments);
- a call that makes a partial application puts nothing on the stack:
  the partial application is given to the return continuation of the
  call. A call with more arguments than the code has parameters is
  the call of the code with the first of them, as above, but the
  stack keeps the arguments that remain (`Call_then`); when the body
  returns, its result is called with those, under the stack as it
  was at the call, for the return continuation and with the extra
  arguments of the whole call. So a raise in either of the two calls
  goes to the caller's handler with the extra arguments. That is the
  backend's path for an indirect call of unknown arity: the compiled
  program makes the two calls in one generic application
  (caml_applyN), inside the handler that To_cmm_expr.translate_apply
  wraps it in. The machine reads a direct call and a call of known
  arity in the same way, which the backend does not: it refuses the
  one and compiles the other as a full call (discrepancy C3-9), and
  nothing is said here of what the compiled program does with
  those;
- a unit starts with one handler installed, which stands for its
  exception continuation, and ends when it applies a continuation it
  does not bind.
Everything else is the step of FlambdaSemanticsStepSpec.v.

Choices, where the backend's code would be in no state that a term
describes; none matters to a term that follows the discipline:
- a `Pop` or a raise with no handler on top of the stack is
  undefined, and so is a return with a handler still installed above
  the one the body started with;
- which `Apply_cont` is a raise is said by the term
  (FlambdaApplyContExpr.is_raise: it pops the continuation that it applies).
  to_cmm takes an `Apply_cont` for a raise when the continuation it
  applies is an exception handler, and stops if it has no `Pop`
  (discrepancy C5-2). The two agree on a unit whose exception
  handlers are apart from its other continuations
  (`raises_as_marked_statement`).

`stack_agrees_statement`: a unit whose binders are distinct
(FlambdaBindersSpec.binders_distinct) and that follows the discipline
of trap actions (FlambdaWellFormedSpec.traps_well_formed) has the
same behaviours on the two machines of the model. Both are conditions
of a well-formed unit. The first is needed: the check of trap
actions is for such a term, and without it lets through code whose
return and exception continuations are one name, on which the two
machines differ (`stack_needs_distinct_binders_statement`).
`stack_agrees_from_statement` is the same of a unit run from a
static environment that holds no code, as that of the symbols that
a unit imports is.
`stack_differs_statement`: without the discipline they differ; the
term is one where a raise names a handler other than the one
installed last (discrepancy C5-1), and its binders are distinct.

What the statements do not say. They are about the two machines of
the model, not about the backend. One part of the step from here to
the backend's code is made: this machine takes for a raise what the
term says is one, where to_cmm goes by the mark on the handler
applied, and in a unit that passes the other check
(FlambdaWellFormedSpec.unit_exn_handlers_well_formed) the two take
the same `Apply_cont`s for raises (`raises_as_marked_statement`; not
without the check, `raises_not_as_marked_statement`). The rest is
not made: what to_cmm does with a raise, a call or a trap action is
not modelled.

This machine commutes with renaming, as the other does
(`stack_step_equivariant_statement` and the three after it;
FlambdaEquivarianceSpec.v has the other's). A stack holds names (the
two continuations of the code of a call in progress) and
continuation values, and the action renames those.

The proofs are in FlambdaTrapProofs.v.

## Where the accounts here come from, and their notice

The two sections were moved, word for word, from the opening comments of
the files of their names, as the files stood before the stage that gave
them short heads. The text is unchanged except that `[x]` is written
`` `x` ``, the marks and the indentation of the comment are taken off,
and the sentences listed below are changed.

| Section | Source file | Lines of the source | Notice |
|---|---|---|---|
| FlambdaWellFormedSpec.v | `wellformed/FlambdaWellFormedSpec.v` | 30-249 | A |
| FlambdaTrapSpec.v | `wellformed/FlambdaTrapSpec.v` | 28-153 | A |

Written for this file, and not part of an imported account: the title,
the paragraph before the first section, the section headings, this
section, and these changed sentences:

- "FlambdaWellFormedSpec.v": "To be read against the compiler:" (was
  "This file is to be reviewed:"); "... (terms/apply_expr.ml, invariant).
  Three of the" (was "... invariant), [well_formed_unit], and the
  statements. Three of the"); "and are read there" (was "and are reviewed
  there"); the first line of the old comment, "Where static bindings may
  be: the well-formedness of a compilation unit.", is not here, and the
  head opens with other words ("What a compilation unit must be: ...");
  nor is its last line here, "The proofs are in FlambdaWellFormedProofs.v,
  which needs no review.".
- "FlambdaTrapSpec.v": "It is to be read against what the backend does:
  [the definitions and statements], against what the backend does with
  the terms it is given ..." (was "This file is to be reviewed: [the same
  list], against what the backend does with the terms it is given ...");
  "The proofs are in FlambdaTrapProofs.v." (was "..., which needs no
  review.").

A. The notice at lines 1-26 of both source files, the same bytes in
each: the MIT License notice of OxCaml, "Copyright (c) 2026 Jane Street
Group LLC", under which both sections stood.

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
