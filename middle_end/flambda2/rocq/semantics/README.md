# semantics/: the machine of Flambda 2

The semantics of the terms of `../terms/`: an abstract machine, and what
it means for two terms to behave alike. Read the files in this order:
`FlambdaValueSpec.v`, `FlambdaPrimitiveSpec.v`, `FlambdaHeapSpec.v`,
`FlambdaSubkindSpec.v`, `FlambdaSemanticsStateSpec.v`, the files of
the rules (`FlambdaSemanticsLetSpec.v`, `FlambdaSemanticsLetContSpec.v`,
`FlambdaSemanticsCallSpec.v`, `FlambdaSemanticsApplyContSpec.v`,
`FlambdaSemanticsApplySpec.v`, `FlambdaSemanticsSwitchSpec.v`,
`FlambdaSemanticsInvalidSpec.v`), `FlambdaSemanticsStepSpec.v`, which
has `step`, and last `FlambdaSemanticsSpec.v`, which exports the others.
Each
opens with a short head; this file keeps the longer accounts that the
heads leave out. The decisions (D25 and so on) are in `../DECISIONS.md`.
Beside `step` this folder has another machine, a machine given the
versions of code (`FlambdaCodeAgeCallsSpec.v`, `FlambdaCodeVersionsSpec.v`);
its head says how it is tied to `step`, and its account is at the end.
The laws of three files are in files of their own, beside them:
`FlambdaPrimitiveLawsSpec.v`, `FlambdaHeapLawsSpec.v` and
`FlambdaSemanticsLawsSpec.v`. The last section says where each account
here comes from, under which notices.

## The machine

The semantics is an abstract machine. A state is an expression with an
environment giving values to variables, one giving closures to
continuations, and the static environment; `step` is a function, so
execution is deterministic by construction. A continuation closure keeps
the environments of its definition, so no substitution is involved and
binders may shadow.

The static environment is what `Let_static` has bound so far: the code
of code ids, and the values that symbols point to. It is global: it is
not kept in closures, and only grows. A symbol is a value by itself, a
pointer (`Value_symbol`), whether or not it is bound; what it points to
is looked up where it is used, as a closure to call or to project
from. So a group of bindings may be recursive, and static data cyclic.
A `Let_static` is executed where it stands; nothing lifts it.

Simplify takes a `Let_static` at the toplevel of a compilation unit
only; a well-formed unit has its `Let_static`s outside loops and
code. FlambdaWellFormedSpec.v has both conditions. The machine keeps
static bindings out of the two places where one could be executed more
than once: calling code whose body binds something static is
undefined, and so is a `Let_cont_recursive` one of whose handlers does
(`binds_statics`). It also makes undefined binding a code id or a
symbol that is bound already. So what a name is bound to never changes
in a run, and what is known of the static environment where a handler
is defined still holds where it runs. The rest of the condition, that
the handler of a non-recursive continuation with static bindings
postdominates its body, is not the machine's to check.

A continuation with no binding stands for a way out of the term: the
return or exception continuation of the enclosing unit. Applying one
ends execution: the result `Exit` carries the continuation, its
arguments, and the heap and the read record of the state. What is
observed of an exit (`Exits`) is the continuation, the values and
the heap, and not the read record.

A state has a heap (FlambdaHeapSpec.v: locations bound to cells, a
cell being a block with an identity or a mutable array) and a read
record (`read_record`). A `Let` of a primitive is
run on the heap (`exec_named`, by FlambdaHeapSpec.exec_prim): a
primitive of the heap makes a cell or writes to one, and a load,
`Get_tag`, `Is_int`, `Is_null`, `Opaque_identity`, the length of an
array and `Phys_equal` read a cell, or answer of it, where they are
given a location. A step changes the heap only at a `Let`
(`step_heap_statement`). The read record is carried: nothing adds
to it (`step_keeps_reads_statement`) and nothing reads it
(`step_ignores_reads_statement`; decisions D49 and D52). A primitive
that makes a cell puts it at a location that the heap does not bind
(FlambdaHeapSpec.fresh_location). FlambdaSemanticsStepAtSpec.step_at
is the step with that location given as an argument, and `step` is
`step_at` at the location that `fresh_location` gives
(`step_at_fresh_statement`). Two exits
are compared with their heaps, which must
be equal (`refines`). That is the strict relation. Decision D40 is
that a refinement observes neither a cell
that the values of the exit do not reach nor which location a cell
is at: the relation that observes neither is
FlambdaUpToLocationsSpec.refines_up_to_locations, which stands
beside `refines` and which `refines` implies. Between the two is
FlambdaRefinesModuloRenamingSpec.refines_modulo_renaming: two exits
are the same when one permutation of locations carries the values
of the first onto those of the second, and the heap of the first,
as a finite map, onto the heap of the second. So every cell that a
lookup of the heap returns is compared, an entry that a later write
hides is not, and which location a cell is at is not observed.
`refines` implies it, and it implies the relation up to locations.
One permutation of locations applied to two states whose heaps bind
every location that they hold keeps it
(`refines_modulo_renaming_equivariant_statement`), and need not
keep `refines` (`refines_not_equivariant_statement`). A statement
says which of the three it concludes; the comment at `refines` says
more of the first two. Each of the three holds of two states
exactly when FlambdaRefinesModuloSpec.refines_modulo does, at one
comparison of the values and the heaps of two exits for each. That
file states the laws of the refinement once, for every relation
between what two runs leave at an exit, with the properties of the
relation that a law needs as premises. FlambdaContextModuloSpec.v
states that a context, which is a term with one hole, keeps the
refinement of two expressions modulo a comparison that is reflexive
and transitive. That refinement is asked from every state whose
heap binds every location that the state holds. Where the second
expression refines the first, the context with the second in its
hole refines the context with the first in its hole. Where the hole
is in the body of code or in a handler of a recursive `Let_cont`, a
premise is that the two expressions agree on `binds_statics`. The
refinement modulo a renaming and the refinement up to locations are
two cases (`plug_refines_modulo_renaming_statement`,
`plug_refines_up_to_locations_statement`).

The permutation that relates two exits modulo a renaming may be any
permutation. FlambdaRefinesModuloRenamingFixingSpec.v has the
refinement in which it moves no location that the state at the
start holds. For two expressions, each run from every state whose
heap binds every location that the state holds, that refinement
holds exactly when the refinement modulo a renaming does
(`expr_refines_modulo_renaming_fixing_iff_statement`). For two
states it implies the refinement modulo a renaming, and there are
two states, whose heaps bind every location that they hold, for
which the converse does not hold
(`refines_modulo_renaming_fixing_stronger_statement`).

FlambdaHeapExtendsRunSpec.v says what a run does on a heap with
cells more. Take a state whose heap binds every location that the
state holds, and the same state on a second heap, which binds every
location that the first heap binds, to the same cell, and may bind
more. The two states go wrong together and diverge together, and
where one exits the other exits by the same continuation. One
permutation, which moves no location that the first heap of the
start binds, moves the values of the first exit onto those of the
second. The heap of the second exit binds the cells of the heap of
the first exit, moved by that permutation, and the cells more of
the second heap of the start, as they were at the start, and
nothing else (`cells_more_exactly_statement`). So what a run comes
to does not depend on the cells more, but for the locations that
its allocations take, and at an exit the cells more are as they
were at the start. Heaps are compared here by what a lookup
returns.
Two states that differ only in their heaps, where every location
has the same lookup in both heaps and the first heap binds every
location that the state holds, are equivalent modulo a renaming
(`same_map_equivalent_modulo_renaming_statement`).

FlambdaSimulationModuloSpec.v has five ways to conclude a
refinement from a relation between states that the machine keeps.
Four are the ways of FlambdaSemanticsLawsProofs.v,
FlambdaSimulationProofs.v, FlambdaRoundsProofs.v and
FlambdaLaggingProofs.v, which conclude `refines`; here each takes a
relation between what two runs leave at an exit, asks that relation
of two exits where those ask for the same exit, and concludes
FlambdaExitWorldSpec.refines_world at it. Nothing is asked of the
relation between exits. In the fifth way the relation between
states is kept up to a permutation of locations: where the source
steps, the target steps, and the relation holds of the state of
the source moved by some permutation and the state of the target;
where the source exits, the target exits by the same continuation,
with values and a heap that are the same modulo a renaming; where
the step of the source is undefined, nothing is asked. The
relation between states must hold only of two states of which the
first has a heap that binds every location that it holds. The
conclusion is the refinement modulo a renaming
(`simulation_up_to_renaming_refines_statement`).

A function call (`call_function`) runs the body of the code of the
closure called, with the code's return and exception continuations
standing for the caller's. There is no stack. Where the code
returns, the values must be of the kinds of the return arity of the
call (`Return_at`).

A call need not give a function as many arguments as its code has
parameters: it is the generic application of the compiler
(`shape_of_call` says what a call is). With fewer arguments it makes
a partial application, a value of its own that keeps the closure and
the arguments so far (`Value_partial_application`), and gives it to
the return continuation of the call; an indirect call of that value
with more arguments is the call of the closure with all of them. With
more arguments it is a full call with the first of them, whose result
is then called with the rest: the full call returns to what is left
of the application (`Over_application`), which is a continuation that
no term names. A partial application is not a closure: nothing can be
projected from it, and a direct call of it is undefined. The compiler
has no such value: Simplify turns the partial application of a
function it knows into a closure of new code, and at run time one of
a function it does not know is a closure of `caml_curryN`. The
machine cannot make code, and its one value stands for both.

Tupled code (FlambdaCode.code_is_tupled) has a parameter for each
component of a tuple, and a call gives its closure one argument, the
tuple, in place of them (`detuple`): the machine reads the fields of
the tuple as Simplify's projections do (`tuple_fields`) and goes on
with them as the arguments, followed by any others that the call
gives. Every call of this fragment does so, a direct one too; the
compiler's direct call of tupled code, which gives the code the
components themselves, is not in the fragment.

Exceptions. An exception handler is a continuation; a raise is an
`Apply_cont` of it, the exception being the first argument; and a call
names the continuation that its exceptions go to, with extra
arguments, which the call evaluates: the callee raises to the caller's
handler applied to the exception followed by them (`with_extra_args`).
The two calls that an over-application makes, the full call and the
call of its result, raise to that one continuation with those extra
arguments.
So where an exception goes is said by the term, as for any
continuation, and the machine has no stack of handlers: a trap action
(`Push`, `Pop`) is not executed. The code that the backend makes does
have such a stack and goes by it, not by the names. The front end
builds terms in which the two cannot differ: a raise, and a call
that raises, names the handler installed last.
FlambdaWellFormedSpec.v has that discipline as a check of a term
(`traps_well_formed`). FlambdaTrapSpec.v has a second machine, which
goes by a stack of handlers as the backend's code does, and the
statement that the two machines of the model behave alike on a unit
that passes the check and whose binders are distinct. That the
backend's code behaves as that second machine is not stated, and
nothing proves it. There are no backtraces, so the kind of a raise
changes nothing. The exception is any value: nothing here says what
an exception is made of.

A set of closures has functions, each the code of a function slot, and
value slots, which the functions share. Each closure of the set is a
value of its own: the set and the function slot the closure is at
(`Value_closure_of_set`). The closures of one set differ in that slot
only; a closure does not hold the others. Calling a closure runs the
code of its slot with `my_closure` bound to that closure, where the
code says that its body may use `my_closure` (`call_code`), so the
functions of a set have each their own `my_closure`, and reach one
another by projecting a function slot from it
(`project_function_slot`): that is how a set is recursive, and no value
is cyclic. The closures of a static set are symbols, each bound to its
closure with the symbols of the others (`Static_closure_of_set`);
projecting a function slot from a symbol gives the symbol of that
slot. A closure has no identity: two sets made alike are equal.

A `Let_set_of_closures` makes the closures of a new set and binds its
variables to them in one step, the first variable to the closure at
the first function slot of the set and so on (`set_closure_values`).
It changes no heap. The CRs before `rule_let_set_of_closures`
(FlambdaSemanticsLetSpec.v) say where it has no step.

The closures of a set of one function whose function slot is not named
(`Value_closure`, `Static_closure`) are those of the fragment before
function slots. They are read as the closure at
`unnamed_function_slot` of a set with that one function.

These definitions can express sets of closures that the compiler does
not make. In a set the compiler makes, every closure is at a function
slot of the set, no function slot and no value slot is given twice,
the functions have each their own code, and the symbols of a static
set are bound together, each to the closure at its slot. What the
machine does with the other sets is a choice, not a model of the
compiler:
- a closure at a function slot that is not among those of its set is
  not made: making one is undefined
  (`closure_of_set_made_statement`,
  `static_closure_of_set_made_statement`). A value of that shape may
  still be in an environment given to a statement; it is not a closure
  (`closure_in_set`), so calling it or projecting from it is undefined;
- where a function slot or a value slot is given twice, the first of
  the two is the one found, as everywhere in FlambdaContainerTypesSpec.v. The
  second is not removed: every value slot is evaluated where the set
  is made, so a second one that has no value makes that undefined,
  and the closure holds both lists as they were given;
- a set in which two function slots have the same code is made, and
  each of its closures runs that code; so are two static sets of one
  group that have the same code;
- a closure of code that is not bound is made, and calling it is
  undefined, as for the closures of the fragment before;
- nothing checks that the symbols a static closure names as those of
  the closures of its set are bound to them. A projection from it
  gives the symbol named, bound or not, as a symbol is a value whether
  or not it is bound. FlambdaClosuresSpec.v says what holds of a set
  whose symbols are bound as `bind_closures` binds them
  (`static_set_bound`).
A unit that makes only sets such as the compiler's is well-formed
(FlambdaWellFormedSpec.sets_well_formed, a check, which does not look
at value slots). The statements of the semantics are about every term and
every environment, those that no well-formed unit reaches included;
FlambdaClosuresSpec.v says what more holds of the run of a
well-formed unit.

Execution is undefined (`Undefined`) at `Invalid`, at an unbound variable,
at a continuation applied to the wrong number of arguments, at a
function called with as many arguments as it has parameters at
arities that are not those of its code, or with fewer or more
arguments at arities that the compiler does not take for a partial
application or an over-application, or with arguments that are not
of the kinds of the call's arity, at a call of a partial application
that is direct or gives it no argument, at a call of tupled code
whose first argument is not a tuple with one field of kind `Value`
for each parameter of the code,
at a `Let` whose defining expression has a value of another kind than
the `Let` gives its variable, at a handler applied to values of other
kinds than it gives its parameters,
at a `Switch` whose scrutinee is not a naked immediate with
an arm, where a primitive has no value, at a call of what is not a
closure, of a closure whose code is not bound, or directly of a closure
of other code than the one named, at the projection of a value slot
from what is not a closure with that slot, at the projection of a
value slot or of a function slot that names the function slot it
projects from, from what is not a closure at that function slot of a
set with the slot asked for, and where a closure is made, by a `Let` or
statically, at a function slot that is not among those of its set.
A transformation may do anything to a term whose
execution is undefined: that is `refines`, the statement of correctness
to use for a transformation; `equivalent` is the stronger, symmetric one.
`refines_defined_statement` and `refines_antisymmetric_statement` say how
the two are related.

Kinds. The kinds and arities that terms carry (FlambdaTermLanguage.v) are
tested where a variable is bound and where code returns, and
nowhere else. A call
(`call_function`) is undefined unless it agrees with the code called,
in the three ways given at `call_code` for a full call and in those
given at `shape_of_closure_call` for the others. Simplify assumes
each of them, and a well-typed program whose types are refined by a
GADT can break the second and the third in a branch that is never
run. A `Let` is
undefined unless the value of its defining expression is of its kind
(`rule_let`), and the application of a handler unless the values are of
the kinds of its parameters (`apply_cont_value`). So, in every run, a
variable is bound only to a value of the kind that its binder gives
(FlambdaWellKindedSpec.v has the statements). The CR at `rule_let` says
why the last two are less certain than the first. And code that a
call runs is undefined where it returns values of other kinds than
those of the return arity of the call (`call_code`,
`apply_cont_value`; decision D81).

The primitives are those of FlambdaPrimitive.v, and
`FlambdaPrimitiveSpec.eval_prim` says what each computes. A law of a
primitive (say, that an addition commutes) is a lemma about it.

## FlambdaValueSpec.v

A value is a constant (a tagged immediate, a naked number of any kind,
null or poison), a pointer to what a symbol is bound to, something
allocated that is immutable (a closure, a block of values, an immutable
array of values, a boxed number, a partial application), or a location.
An allocated immutable value is its contents: two of them are the same
value when they have the same contents, and nothing tells one
allocation from another. Mutable memory is the heap (`cell`, `heap`),
which the state of the machine carries: a location (`Value_location`)
names a cell of it where the heap binds it, a block of values that has
an identity or a mutable array of values. None of the five observations
reads a location, and a location is not allocated in the sense of
`is_allocated`: it is read with a heap (`cell_of`), and what a
primitive does with one is FlambdaHeapSpec.exec_prim's to say.

A symbol is a value by itself, whether or not it is bound, and what it
points to is in the static environment. So a block made by a primitive
and a symbol bound to a block of the same tag and fields are different
values, although no primitive tells them apart: every reading of an
allocated value goes through an observation, which takes the static
environment and answers the same for both. The observations are
pairwise exclusive: a value is at most one of a closure, a block, a
boxed number, a string and an immutable array
(`observations_disjoint_statement`, `array_of_disjoint_statement`).

An immutable array of values is a value that a primitive makes
(`Value_immutable_array`, made by `Make_immutable_array`:
FlambdaPrimitiveSpec.eval_variadic_primitive), or what a symbol is
bound to (`Static_immutable_array`): the table that Simplify makes
of a `Switch` whose arms give one continuation constants
(simplify/simplify_switch_expr.ml), or an immutable array that it
lifts. Either is immutable data, as a block is, and not a location
of the heap: nothing writes it. `array_of` reads both, by the
elements. The value keeps no array kind: an array of the model
holds values of kind `Value`, and a load says at which kind it
reads (FlambdaPrimitiveSpec.v).

A symbol may also be bound to something that the unit imports
(`Static_imported`): an object or a value of another unit (a
predefined exception is of a unit of its own), of which the model
knows the symbol and its class (`import_class`) and nothing else.
An import of the class `Import_identity` is an object with an
identity, which is its symbol (`identity_of`): an exception. One of
the class `Import_data` is an object that another unit allocated
and that is not an identity, and is to the model what an immutable
allocated value of the unit is, without its contents. One of the
class `Import_unknown` is a value of which nothing is known: it may
be a tagged immediate, an identity, or an object that another unit
allocated, mutable or not.
None of the five observations reads an import of any class, so
it is not a closure, a block, a boxed number, a string or an
immutable array, and is not allocated in the sense of
`is_allocated`. The identity returns an import of any class, and it
can be a field of a block that is made. Physical equality has a
value on an import of the first two classes, of which the model
knows that they are pointers (`is_imported_pointer`): it tells an
identity from everything else (FlambdaPrimitiveSpec.v). On an
import of the third class it has no value against anything, itself
included; no other unary or binary primitive has a value on an
import. No static binding of a term makes an import: the static
environment in which a unit is run has them
(FlambdaImportsSpec.v).

A closure is one of a set of closures. The closure of a set of one
function whose function slot has no name is its code and the values
of its value slots (`Value_closure`, `Static_closure`). The closure
of a set of functions at named function slots is the slot it is at,
the code of every function slot of the set, and the values of the
value slots (`Value_closure_of_set`); the closures of one set differ
in that slot only, and a closure does not hold the others. A symbol
bound to a closure of a static set also has the symbols of the
closures of its set (`Static_closure_of_set`). `closure_of` reads
any of them as the code of its own function and the value slots;
`closure_in_set` as the slot, the set and the value slots, the
unnamed forms being at `unnamed_function_slot` of a set of that one
function. A value of the shape of a closure at a function slot that
its set has not got is not a closure: neither reads it. The section
"The machine" above says more of sets of closures.

A boxed number is recognised by the kind of its contents, which is
one of the naked number kinds that have a boxed form. So the contents
may be poison of such a kind, and a symbol bound to a boxed poison is
a boxed number, and allocated. What a primitive does with it is the
primitive's to say (FlambdaPrimitiveSpec.v). One that asks what a
value is sees the box: `Is_null` answers no of it, and so does
`Is_int` without `variant_only`, and the identity returns it. Boxing
a poison and unboxing a boxed poison have no value.

The kind of a value is that of its constant, and `Value` for
everything else.

## FlambdaPrimitiveSpec.v

It is to be read against
`middle_end/flambda2/terms/flambda_primitive.mli` for what each
primitive is, and against
`middle_end/flambda2/simplify/simplify_unary_primitive.ml`,
`simplify_binary_primitive.ml`, `simplify_variadic_primitive.ml` and
`number_adjuncts.ml` for what Simplify takes each to compute; the kinds,
against `arg_kind_of_unary_primitive`, `args_kind_of_binary_primitive`,
`args_kind_of_variadic_primitive` and the `result_kind_of_` functions
of `flambda_primitive.ml`.

`eval_prim statics p vs` is the value of the primitive `p` applied to
the values `vs`, if it has one. Of a primitive that it computes, where
it has none the term is undefined (FlambdaSemanticsSpec.v), and a
transformation may do anything to it; the primitives of the heap and
the accesses to an array that has an identity it leaves to
`FlambdaHeapSpec.exec_prim`. A primitive has no value
- when it is not given as many arguments as it takes;
- when an argument is not of the kind it takes: this is what Simplify
  assumes, which replaces a primitive applied to an argument of the
  wrong kind by `Invalid` (`Simplify_primitive.arg_kind_mismatch`);
- when an argument is not what the primitive is for, even if of the
  right kind: the cases are listed at each primitive below. Most are
  there because Simplify assumes that the case does not arise, where
  the machine would compute something;
- when it computes with an integer that is out of the range of its
  kind;
- when an argument is a symbol that is bound to nothing
  (`eval_prim_symbols_bound_statement`): any operation on such a
  symbol is undefined, and a well-formed term has none.

The integers. The model is of a 64-bit target: the tagged and the
naked immediates are OCaml's `int`, of 63 bits, and the other kinds
have 8, 16, 32 and 64 bits (`int_width`). A constant holds any integer
(FlambdaTermLanguage.v); the arithmetic, the comparisons, tagging and
untagging take only integers in the range of their kind
(`int_of_value`), and their results are in range. Arithmetic is on
mathematical integers and wraps (`wrap`), which is two's complement.

Numbers in range. The compiler's numbers are of types that hold
a range only, and the model's are integers. The section "Numbers
in range" of FlambdaPrimitiveLawsSpec.v says which integers the
compiler's are: a constant of each kind (`const_in_range`),
the tag of a block (`tag_in_range`), the numbers that a
primitive carries (`prim_in_range`), and a value all of whose
numbers are such (`value_in_range`). A unit that passes the check
FlambdaWellFormedSpec.numbers_in_range has no other, and no primitive
makes one (`eval_prim_in_range_statement`), so the run of such a unit
never meets one (FlambdaRangeSpec.v).  FlambdaPrimitiveLawsProofs.v
shows that the results of arithmetic are in range, that at 64 bits
`wrap`, `unsigned` and `in_range` are the `wrap64`, `unsigned64` and
`fits_int64` of rocq/OxCamlInt64.v, and that at 63 bits addition,
subtraction and multiplication are those of OCaml's `int` as
rocq/OxCamlInt.v models it.

Allocated values are read through the observations of
FlambdaValueSpec.v (`block_of`, ...), which look through a symbol to
what it is bound to. So the value of a primitive may depend on the
static environment, but only on what the symbols among its arguments
are bound to (`eval_prim_static_values_statement`).

Arrays. An array that has an identity is a cell of the heap
(FlambdaHeapSpec.v), and `eval_prim` has no value on an access to
one, as it has none on the primitives of the heap. An immutable
array of values is a value that `Make_immutable_array` makes of its
arguments, or what a symbol may be bound to
(FlambdaValueSpec.array_of): the table that Simplify makes of a
`Switch` whose arms give one continuation constants. Either is
immutable data and not a location, and `eval_prim` has a value on
`Array_length` and on `Array_load` of one. The section
"Arrays" says what the four primitives of arrays compute on the
elements of an array, which is what FlambdaHeapSpec.v applies to a
cell and what is applied here to the elements of an immutable
array;
it is to be read against
`Simplify_common.specialise_array_kind` and the functions for
arrays of the four files of Simplify above, and against
`Lambda_to_flambda_primitives` for the checks of bounds that the
front end puts before an access.

The laws. The rest of the model does not look inside a primitive: it
uses the statements of FlambdaPrimitiveLawsSpec.v, which hold of every
primitive. `eval_prim` is opaque after FlambdaPrimitiveLawsProofs.v, as
`step` is, so
that no proof elsewhere comes to depend on which primitives there are.
A proof about one primitive rewrites with the equation of its arity
there (`eval_prim_unary`, `eval_prim_binary`, `eval_prim_variadic`).
The last law says that the value of a primitive on its arguments is
its value on arguments that the observations read alike
(`eval_prim_related_statement`): a block made by a primitive and a
symbol bound to an equal block, for one.

The proofs are in FlambdaPrimitiveLawsProofs.v.

## FlambdaHeapSpec.v

This is the account of the file before its laws went to
`FlambdaHeapLawsSpec.v` and the types of the heap came to it from
`FlambdaValueSpec.v`. Of the six things that it lists, the first is in
`FlambdaHeapSpec.v`, and the other five are in `FlambdaHeapLawsSpec.v`.

The primitives of the heap: allocation, what each primitive does to a
heap, and the compiler's classification of primitives by effects and
coeffects. It comes before FlambdaSemanticsSpec.v, whose machine runs
these primitives (FlambdaSemanticsLetSpec.exec_named, by `exec_prim`).
FlambdaHeapMachineSpec.v has the prototype that ran them before that
machine did.

It has
- allocation, and what the primitives of the heap compute
  (`exec_prim`, over FlambdaPrimitiveSpec.eval_prim, which is
  unchanged). The mutable arrays of values are cells too
  (`Cell_array`): what their four primitives do to a cell is here,
  over the functions of the section "Arrays" of
  FlambdaPrimitiveSpec.v, which say what they compute on the
  elements;
- the compiler's classification of primitives by effects and
  coeffects (`effects_of_prim`, `coeffects_of_prim`), against
  `Flambda_primitive.effects_and_coeffects`, and the laws that tie it
  to `exec_prim`;
- what a run may do to a heap (`heap_evolves`);
- when a memory is closed: no location dangles in it
  (`memory_closed`);
- when two heaps are alike up to a relation between values
  (`heap_alike`), and that what a primitive does on one it does on
  the other (`exec_prim_related_statement`): what a pass that
  changes values is proved with.
- what a primitive does, with nothing asked of what a cell holds
  but of the cells that its arguments name
  (`exec_prim_preserves_given_statement`,
  `exec_prim_load_statement`, `exec_prim_adds_statement`,
  `exec_prim_related_given_statement`):
  what a machine is proved with whose heap has cells that it is
  not to look at.

## FlambdaSubkindSpec.v

The compiler gives a parameter of a continuation and a parameter of
code a kind with a subkind (`Bound_parameter.kind`, a
`Flambda_kind.With_subkind.t`): a tagged immediate, a boxed number
of one kind, a variant with given constant constructors and, for
each tag, given fields; and whether the value may be null. The type
of subkinds is in FlambdaKind.v, and the metadata of a handler
and of code state those of their parameters
(FlambdaTermLanguage.hm_params_subkinds, cm_params_subkinds,
cm_result_subkinds).

`value_of_subkind` is by recursion on the subkind, to the bottom of
it. It reads the value, and for a symbol what the static
environment binds it to; it reads no heap, so a value that is a
location is of no subkind but `Subkind_anything`.

A variant: a tagged immediate that is one of the constant
constructors, or a block whose tag is listed. A number that is not
in the range of a tagged immediate is no constant constructor,
whatever the list says. For a tag whose fields are given, the block
has exactly those fields, each of kind `Value` and of its subkind;
of the entries with one tag the first counts.

Null and poison. A value that is null is accepted where the binder
says that the value may be null, and nowhere else: the subkind is
of a value that is not null. Poison is accepted only where nothing
is said: where the binder says that the value may be null and gives
the subkind `Subkind_anything`.

## FlambdaCodeAgeCallsSpec.v

A direct call may use a closure of a newer version of the code it names:
on a machine that is given a code age relation, under the premises that
`direct_call_newer_version_refines_statement` names, the call that names
the newer version refines the call as it was.

The machine, `step_aged`, with `shape_of_aged_direct_call`, is to be
read against FlambdaSemanticsStepSpec.step and shape_of_closure_call and
against what the compiler says of a direct call (below). The relation,
its order and the compiler's functions on it are
FlambdaCodeAgeRelation.v and FlambdaCodeAgeRelationSpec.v.

THIS IS A SECOND MACHINE. The machine of the tree is
FlambdaSemanticsStepSpec.step: the validation and the rewrites that it
uses are of `step`. The tree has other machines beside it, with
statements of their own (FlambdaTrapSpec.stack_step,
FlambdaHeapMachineSpec.heap_step); this is one more, and no statement
outside this file and FlambdaCodeVersionsSpec.v is of it. This file
changes nothing of the tree, and it does not say of any statement
of the tree that it holds on `step_aged`. Until the tree is moved
to this machine, the statements here compose with no statement of
the validation: they say what holds of a direct call on this
machine, and no more.

Why a second machine. On `step` a direct call that has a callee is
undefined unless that callee is a closure of the code that the
call names (FlambdaSemanticsCallSpec.shape_of_closure_call;
discrepancy C0-1). (A direct call with no callee reads no closure,
and this machine leaves it as `step` has it.) So
on `step`, where the callee is a closure of a newer version of the
code that a direct call names, and that is another code, the call
is undefined. Anything refines it there, and that the call naming
the newer version does would say nothing. (Where the callee is a
closure of the code named itself, it is the call naming a newer
version that is undefined, and it need not refine.) To say the
replacement with content, the direct call of a closure of a newer
version of the code named must mean something. This machine gives
it a meaning, and the replacement then needs the relation to be
sound. The call is not given a meaning in `step`: there are
statements of the tree that are of every static environment and of
every term, and with such a meaning some of them do not hold as they
stand (the last part of this comment).

What the machine is given. `age_of` gives each static environment a
code age relation. It is a parameter of the machine and of every
statement, which hold whatever it is. The code of the model states
of which code it is a newer version
(FlambdaCodeMetadata.cm_newer_version_of, the compiler's
`Code_metadata.newer_version_of`). FlambdaCodeVersionsSpec.v has
the relation that the code of a static environment states
(`code_age_of`) and this machine given that relation
(`step_versions`). The conversion of the test tool gives every
code no older version, so the relation of a unit that it converts
is empty.

What the machine does. `step_aged age_of` is `step` but at a direct
call that has a callee. A direct call with no callee takes the arm
of `step` for it (FlambdaSemanticsApplySpec.call_no_callee), which reads
no relation. At a direct call that has a callee:
- The callee must be a closure of the code named or of a newer
  version of it, in the relation of the static environment
  (FlambdaCodeAgeRelationSpec.same_or_newer_b), and the code NAMED
  must be bound. It is the code named that the call goes by,
  whatever the code of the closure: the compiler says of a direct
  call that "The `code_id` uniquely determines the function symbol
  that must be called" (terms/call_kind.mli).
- Only that test and the choice of the code differ from `step`. The
  callee, the arguments and the extra arguments of the exception
  continuation are evaluated and the continuations are resolved as
  `step` does, and the call is the generic application that a direct
  call is on `step` (FlambdaSemanticsCallSpec.shape_of_code_call;
  discrepancy C3-9), told by the code named. A full call runs the
  body of the code named with the callee as `my_closure`, where
  that code says that `my_closure` is used
  (`call_code`, with its tests of the kinds, of the arities and of
  what the parameters state). An over-application is that full call
  with the first arguments, whose result is then called with the
  rest. A partial application runs no code: it is the value that
  keeps the callee and the arguments, whichever code the call names,
  and a later call of that value is a call of unknown arity, which
  goes by the callee's own code. Tupled code is given the fields of
  the tuple (`arguments_for_code`).
- Only the code named is looked up: the callee's own code need not
  be bound. On `step` the two are one code.
- A direct call of a closure of any other code is undefined, as it
  is on `step`.
A state that `step` gives a step has the same step on the machine,
whatever the relation (`step_aged_extends_statement`), and with the
empty relation the machine is `step` (`step_aged_empty_statement`);
so a state that does not go wrong on `step` behaves in the same way
on the machine (`behaves_aged_extends_statement`). These are of one
state. They do not carry a statement of the tree to the machine: a
refinement of the tree may rest on its source being undefined at a
direct call that has a meaning here.
`direct_call_older_code_example_statement` has such a call: `step`
gives it no step, and the machine runs it.

What the statements suppose: a relation that is sound for a closure.
- `code_refines_for age_of statics v c c'`: a full call of the code
  `c'` with the closure `v` refines the full call of `c` with it,
  whatever the arguments, the arities of the call, the
  continuations, the heap and the read record; and the two codes
  have the same arity of parameters, the same arity of results and
  the same `is_tupled`. The three equalities are restrictions, and
  not consequences of the order: they are what gives a call one
  shape whichever of the two codes it names.
- `sound_for age_of statics v`: for each code that `v` is a closure
  of, or of a newer version of, that code refines its older version
  for `v`, where both are bound. It is refinement and not
  equivalence: the newer code may be defined where the older is not.
  It is a hypothesis, and not a consequence of having a relation or
  of the relation being well-formed.
- It is of ONE closure, and not of every closure of the code.
  Simplify makes a newer version of code where a set of closures is
  made, with what it knows there of the value slots
  (FlambdaCopyCodeSpec.v, its head): the newer code is right for the
  closures that hold those values. The model has other closures of
  the same code, since a set of closures is made with any values in
  its slots and nothing checks them against its code. For such a
  closure the newer code need not refine the older. So the
  statement supposes soundness for the closure called. That a unit
  makes only closures for which its relation is sound would be an
  invariant of the unit; nothing here shows one, and nothing here
  says that a relation which the compiler makes is sound.

The statement (`direct_call_newer_version_refines_statement`). A
direct call names `named`; its callee is a closure of `newer` or of
a newer version of it; `newer` is `named` or a newer version of it;
the relation is sound for the callee; and every code from `newer`
down to `named` is bound. Then the call that names `newer` refines
it.
- The condition on the callee cannot go: a newer version of the
  code named that the callee is not a closure of is no replacement.
  `direct_call_other_version_statement` is a unit with two newer
  versions of one code, in which every other hypothesis holds and
  the call that names the sibling version does not refine.
- `versions_bound` asks for the code of `newer`, of `named` and of
  every version between them. It is what this proof needs: the
  hypothesis is of links between bound code, and the proof goes down
  the versions link by link. It is not said to be necessary. The
  machine looks up the code named and no other, so the two calls may
  both be defined, and the second may refine the first, where a
  version between them is not bound; the statement does not say so.
- An exit is compared as `refines` compares it: the same
  continuation, the same values and the same heap (decision D40).

The form in which Simplify makes the replacement
(`direct_call_meet_set_refines_statement`,
`direct_call_meet_set_bottom_statement`). Simplify meets the code id
of the call with the code id that the type of the callee gives, as
two sets of one code id. Where the answer is one code id whose
metadata it has, the call names that code id; where the answer is
`Bottom`, it puts `Invalid` (simplify/simplify_apply_expr.ml,
`simplify_direct_function_call`). It has other cases, of which
nothing is stated here: where the answer has several code ids, or
one whose metadata it has not, the call names the code id of the
type. The two statements are of `meet_set` for one compilation
unit, with enough steps (FlambdaCodeAgeRelationSpec.v says why);
they are not of a resolver that answers. What the type says of the
callee is a premise of both: the callee is a closure of the code of
the type or of a newer version of it. The first supposes besides
that every code from the code id answered down to the code named is
bound and that the relation is sound for the callee. It does not
suppose that the callee is a closure of the code id answered or of
a newer version: where it is not, the call was undefined. The
second says that the call is undefined on the machine: nothing of
the kind is tested when the program runs.

Not here: the lists of code ids of calls of known arity (decision
D59) and the code ids of function types (discrepancy T4-4), which
mean "or a newer version" in the compiler too; the relation that
the code of a term states, which FlambdaCodeVersionsSpec.v has; a
check of the links by the validation.

THE STATEMENTS OF THE TREE, ON THE MACHINE. "On the machine" is:
with `step_aged age_of` in the place of `step`, for every `age_of`.
Three statements of the tree are shown here not to hold on it as
they stand. Of others an argument is given that they do not; Rocq
has not checked it, and they are not said to be shown. No search of
every statement of the tree was made: what follows is what was
found in the files of rewrites/calls/ and rewrites/closures/.
- Shown here, by Rocq, on one unit
  (`direct_call_runs_code_named_statement`: the direct call exits
  with one value, and the same call made indirect with another):
  FlambdaStubCallsSpec.demote_call_step_statement
  (`demote_call_step_aged_fails_statement`),
  demote_calls_refines_statement
  (`demote_calls_refines_aged_fails_statement`) and
  demote_full_call_step_statement
  (`demote_full_call_step_aged_fails_statement`). A direct call that
  is made indirect goes by the callee's own code, where the direct
  call went by the code named. The unit has a relation that is not
  sound: what is shown is that the statements do not hold of every
  relation, and not that they fail of each.
- By the same argument, read from the definitions and not checked by
  Rocq: the other refinements of FlambdaStubCallsSpec.v
  (demote_in_stubs_refines_statement,
  demote_stub_calls_refines_statement,
  demote_full_calls_refines_statement,
  demote_full_in_stubs_refines_statement,
  demote_full_stub_calls_refines_statement); and the statements of
  FlambdaCopyCodeSpec.v and FlambdaCopyLetsSpec.v that their rewrites
  refine (copy_static_code_program_refines_statement,
  with_copies_program_refines_statement,
  copy_let_code_program_refines_statement,
  with_let_copies_program_refines_statement, and those from the
  imports and for the observers), whose rewrites make indirect the
  direct calls that name copied code.
  What one such call would need: for the two steps to be the same,
  that the callee is a closure of the code named; for the call made
  indirect to refine it, that, or that the relation is sound for
  the callee with the versions bound, since the callee's own code
  then refines the code named. These are conditions at one call,
  and not statements of the rewrites that have been repaired. A
  statement of a term or of a unit would need them at every such
  call that a run comes to, in the static environment that the run
  has there, and kept by the rewrite; and `age_of` is any function,
  which may give two static environments relations that have
  nothing in common. No such invariant is stated or shown here.
- By an argument from the heads of their files, not checked by Rocq:
  the statements that rest on "the body of code runs only for
  closures of that code". `step` gives that of the code that says
  that `my_closure` is used, which is the code that their rewrites
  change; other code also runs with no closure, at a call with no
  callee (FlambdaSemanticsCallSpec.shape_of_no_callee_call). On the
  machine the body of code also runs for a closure of a newer
  version, at a direct call that names it. They are
  FlambdaClosureOfCodeSpec.know_code_closures_program_refines_statement,
  know_code_slots_program_refines_statement and the three statements
  of `know_own_closures` ("`my_closure` is known to be a closure of
  the code `id`: a call finds the body that it runs by the code of
  its callee"); the statements of FlambdaSlotsThroughSpec.v that are
  of `know_own_closures_through`, which applies that rewrite; and
  FlambdaLiftSpec.lift_unit_program_refines_statement, which applies
  FlambdaMyClosureSpec.bind_my_closures ("It is right only if the
  closure called is the symbol whenever that code runs").
  What they lack on the machine is a fact of the closure that the
  body is given: that it is one of the closures of that code, which
  are the closures that the tests of these rewrites read. Soundness
  of the relation does not give it, and the two codes being
  equivalent would not either: a closure of another code need not
  hold in its slots what the sets of this code were found to hold,
  nor be the one closure of this code. Where no direct call names
  an older version of the code of its callee, as with the empty
  relation, the body of code that says that `my_closure` is used
  runs only for closures of that code, as on `step`; that is a
  condition on every call of a run, and no invariant that gives it
  is stated or shown here.
- The proofs of validation/checks/ that use these statements would
  have to be gone through again. That a statement which another
  rests on does not hold does not show that the other does not:
  nothing is said here of what the statements of the validation
  conclude, on the machine.
Read and not found to fail, by the same reading and not checked by
Rocq: the inlining of a direct call by the code that it names
(FlambdaInlineSpec.inline_statement and what is built on it), which
is what the machine does at such a call. The other meaning that
such a call could be given is that the callee's own code runs. A
direct call and the same call made indirect would then go by one
code, which takes away what refutes the three statements above; it
would be at odds with the inlining by the code named; and the
statement of this file would need no sound relation. That is no
proof of any other statement of the tree on such a machine.

The proofs are in FlambdaCodeAgeCallsProofs.v.

## FlambdaCodeVersionsSpec.v

The versions of code that the terms state, as a code age relation.

`code_age_of` and `unit_age` read a code age relation off a static
environment and off a term, and are to be read against how the
compiler makes the relation of its typing environment (below). The
field that these read is FlambdaCodeMetadata.cm_newer_version_of. The
relation, its order and the compiler's functions on it are
FlambdaCodeAgeRelation.v and FlambdaCodeAgeRelationSpec.v. The
machine that is given a relation is
FlambdaCodeAgeCallsSpec.step_aged, and its head says what that
machine is and is not.

NOTHING OF THE TREE CHANGES ITS MEANING HERE. The machine of the
tree is FlambdaSemanticsStepSpec.step, which does not read the field:
on it a direct call that has a callee is undefined unless that
callee is a closure of the very code that the call names
(discrepancy C0-1), a direct call with no callee is undefined or
runs the very code that it names
(FlambdaSemanticsCallSpec.shape_of_no_callee_call), and a call of
known arity reads its list of code ids as it stands (decision D59).
`step_versions` is the second machine of FlambdaCodeAgeCallsSpec.v
with the relation that the code states, and no statement outside
this file and that one is of it.

What the compiler does. Code states the code of which it is a newer
version (`Code_metadata.newer_version_of`). Where Simplify defines
code, it adds the link that the code states to the code age
relation of its typing environment
(simplify/env/downwards_env.ml, `define_code`;
types/env/typing_env.ml, `add_to_code_age_relation`, which calls
`Code_age_relation.add` where the code states an older version and
leaves the relation as it is where it states none). So the
relation of the environment has, for each code that has been
defined, the link that it states. `code_age_of` is that relation
for the code that a static environment binds.

What is not here:
- Deleted code. The model's `Bind_deleted_code` keeps no metadata,
  and the machine binds nothing for it, so `code_age_of` has no
  link from deleted code. A link TO deleted code is there: it is
  stated by the newer code, which is bound.
- The code of other units. The static environment of the model is
  that of one unit; the compiler asks a resolver for the relation
  of another unit (FlambdaCodeAgeRelation.v).
- That the relation is well-formed
  (FlambdaCodeAgeRelationSpec.well_formed). Nothing asks it of a
  term: code may state itself as its older version.

## FlambdaImportsSpec.v

This file was once a prototype that came with a request
(`../requests/C5-imported-symbols.md`). It is part of the model now: the
validation states its verdict of a whole unit with `unit_refines`, and 17
files of `validation/` and 36 of `rewrites/` require it.

A unit mentions symbols that it does not bind. The first that the
front end makes are the predefined exceptions: a division tests its
divisor and raises `Division_by_zero`, a checked access raises
`Invalid_argument`, a match that is not exhaustive raises
`Match_failure`, and a handler that catches an exception by name
compares what it caught with the symbol of the exception
(`Closure_conversion`, at `Pgetpredef`, makes the symbol; it is of a
compilation unit of its own, `Compilation_unit.predef_exn`). The
symbols of other units are the same case.

In the model such a symbol is bound, in the static environment that
the unit starts with, to `Static_imported` of a class. An import of
the class `Import_identity` is an object with an identity, which is
its symbol: an exception. One of the class `Import_data` is an
object that another unit allocated and that is not an identity. One
of the class `Import_unknown` is a value of which nothing is known:
it may be a tagged immediate, an identity or an object, mutable or
not. The model knows the contents of none. So:
- `Phys_equal` tells an identity from everything else: two
  identities are the same when they are one symbol, and an identity
  is not a tagged immediate, an allocated value of the unit or an
  import that is data (`phys_equal_identities_statement`,
  `phys_equal_imported_immediate_statement`,
  `phys_equal_identity_other_statement`);
- an import that is data is as an immutable allocated value is: it
  is not a tagged immediate, and `Phys_equal` has no value on it
  against an allocated value, another import that is data, or itself
  (`phys_equal_data_import_statement`);
- an import of which nothing is known is compared with nothing:
  `Phys_equal` has no value on it against any value, itself
  included (`phys_equal_unknown_import_statement`). What tells the
  two other classes from it is `is_imported_pointer`, which is
  `is_imported` of a value that is not an import of this class
  (`imported_pointer_statement`). Where the static environment has
  no import of this class the comparison, and that of the machine
  with a heap against a location, are the functions written with
  `is_imported` (`phys_equal_two_classes_statement`); and a unit
  whose imports are of the two other classes is run in such
  environments only (`unit_two_classes_statement`);
- no other primitive reads an import of any class: of the unary
  and binary primitives only `Opaque_identity`, which returns it,
  and `Phys_equal` have a value on it
  (`imported_not_read_statement`). It may be an argument of a
  continuation or of a call, a field of a block, and what a unit
  returns or raises (`unknown_import_statement` is an example of
  the third class);
- a static binding of the unit cannot bind it again: the machine is
  undefined on a symbol bound twice
  (FlambdaSemanticsLetSpec.eval_static_bindings).

That is enough for a handler that catches a constant exception by
name, whether what was raised is a constant exception or a block,
and one that catches an exception with arguments where what was
raised is a block (`catches_by_name_statement`,
`catches_with_argument_statement`).

What it leaves undefined, and a program does. An exception with
arguments is a block whose first field is the exception; a constant
exception is the exception itself. A handler tests its constant
cases first, by comparing what it caught with each; if none is it
and the handler has a case for an exception with arguments, or one
for any exception that comes after such a case, it loads the first
field of what it caught. So when it has caught a constant exception
that is none of its constant cases, it loads a field of an imported
symbol (the name of the exception: the object is a block of tag 248
with the name and a number, `Cmm_helpers.predef_exception`). That
load has no value here: the last part of
`catches_with_argument_statement`.

## Where the accounts here come from, and their notices

Each section after the first paragraphs was moved, word for word, from
the opening comment of a file, as the file stood before the stage that
gave it a short head. The text is unchanged except that `[x]` is written
`` `x` ``, the marks and the indentation of the comment are taken off,
paragraphs are reflowed where a changed sentence made a line too long,
and the sentences listed below are changed. Each stood under the notice,
and the account of credit, reproduced below for it. The file `LICENSE`
that notice A names is `LICENSE` at the root of the repository.

| Section | Source file | Lines of the source | Notice and credit |
|---|---|---|---|
| The machine | `semantics/FlambdaSemanticsSpec.v` | 74-298 | A |
| FlambdaValueSpec.v | `semantics/FlambdaValueSpec.v` | 43-132 | C |
| FlambdaPrimitiveSpec.v | `semantics/FlambdaPrimitiveSpec.v` | 78-164 | B |
| FlambdaHeapSpec.v | `heap/FlambdaHeapSpec.v` | 28-61 | C |
| FlambdaSubkindSpec.v | `semantics/FlambdaSubkindSpec.v` | 45-71 | C |
| FlambdaCodeAgeCallsSpec.v | `semantics/FlambdaCodeAgeCallsSpec.v` | 28-292 | C |
| FlambdaCodeVersionsSpec.v | `semantics/FlambdaCodeVersionsSpec.v` | 28-75 | C |
| FlambdaImportsSpec.v | `semantics/FlambdaImportsSpec.v` | 48-115 | C |

Written for this file, and not part of any imported account: the title,
the paragraphs before the first section, the section headings, the first
paragraph of the sections "FlambdaPrimitiveSpec.v", "FlambdaHeapSpec.v"
and "FlambdaImportsSpec.v", this section, and these changed sentences:

- "The machine": "(`read_record`)" (was "(FlambdaValueSpec.read_record)");
  "The statements of the semantics are about every term" (was "The
  statements of this file ..."); the last paragraph of the old account,
  "The lemmas and the proofs are in FlambdaSemanticsProofs.v, which needs
  no review.", is not here.
- "FlambdaValueSpec.v": "Mutable memory is the heap (`cell`, `heap`),
  which the state of the machine carries:" (was "Mutable memory is the
  heap, which this file defines after the values ([cell], [heap]) and
  which the state of the machine carries:"); "The section "The machine"
  above says more of sets of closures." (was "The header of
  FlambdaSemanticsSpec.v says more of sets of closures.").
- "FlambdaPrimitiveSpec.v": its first paragraph (was "This file is to be
  reviewed: [eval_prim] and what it is made of, against ... and the
  statements at the end."); "The section "Numbers in range" of
  FlambdaPrimitiveLawsSpec.v says" (was "The section "Numbers in range"
  says"); "FlambdaPrimitiveLawsProofs.v shows" (was
  "FlambdaPrimitiveProofs.v shows"); "it is to be read against" (was
  "reviewed against"); "it uses the statements of
  FlambdaPrimitiveLawsSpec.v" (was "the statements at the end");
  "opaque after FlambdaPrimitiveLawsProofs.v" (was "after
  FlambdaPrimitiveProofs.v"); "The proofs are in
  FlambdaPrimitiveLawsProofs.v." (was "The proofs are in
  FlambdaPrimitiveProofs.v, which needs no review."); "Of a primitive
  that it computes, where it has none the term is undefined ...; the
  primitives of the heap and the accesses to an array that has an
  identity it leaves to `FlambdaHeapSpec.exec_prim`." (was "Where it has
  none the term is undefined (FlambdaSemanticsSpec.v), and a
  transformation may do anything to it.").
- "FlambdaHeapSpec.v": "It has" (was "This file is to be read with the
  request (requests/C4-heap.md). It has"); the last sentence of the old
  account, "What is proved is in FlambdaHeapProofs.v: every [_statement]
  here.", is not here.
- "FlambdaCodeAgeCallsSpec.v": "A direct call may use a closure of a
  newer version of the code it names: on a machine that is given a code
  age relation, under the premises that
  `direct_call_newer_version_refines_statement` names, the call that
  names the newer version refines the call as it was." (was "A direct
  call may name a newer version of the code that it names: the
  statement, on a machine that is given a code age relation.");
  "The machine, `step_aged`, with `shape_of_aged_direct_call`, is to be
  read against ... (below)." (was
  "This file is to be reviewed: [step_aged], the machine, with
  [shape_of_aged_direct_call], against ... (below); [closure_at_least],
  [code_refines_for], [sound_for] and [versions_bound], which the
  statements suppose; and the statements."); "The proofs are in
  FlambdaCodeAgeCallsProofs.v." (was "..., which needs no review.").
- "FlambdaCodeVersionsSpec.v": "`code_age_of` and `unit_age` read a code
  age relation off a static environment and off a term, and are to be
  read against how the compiler makes the relation of its typing
  environment (below)." (was "This file is to be reviewed: [code_age_of]
  and [unit_age], which read ... (below); [versions_agree_b]; and the
  statements.").
- "FlambdaImportsSpec.v": its first paragraph is new. It stands in place
  of the old "This is a prototype, to be agreed with the owners of the
  files it touches before it is a request for a change:
  requests/C5-imported-symbols.md.", which is no longer so: by their
  Require lines on the tip, 17 files of validation/ and 36 of rewrites/
  require the file, and the request says that the owners of the files it
  touched agreed. The rest of the section is the old account without its
  list for review (the old lines 34-46).

A. The notice of `semantics/FlambdaSemanticsSpec.v` (its lines 1-15), and
its note and account of credit (lines 17-50), under which the section
"The machine" stood.

````text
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
````

````text
(* The following attribution account is retained from this file before it was
   split. In that account, 'this file' and 'the rest of the file' mean the
   pre-split FlambdaSemanticsSpec.v. The three definitions it names,
   [tuple_access], [tuple_fields_from] and [detuple], are now in
   FlambdaCallSpec.v, moved there with their comments unchanged. The five
   files of the split retain this file's former header. *)

(* Parts of this file are written after parts of two files of the compiler;
   the file as a whole transcribes none. [tuple_access] is the kind of block
   access that [project_tuple] builds in
   middle_end/flambda2/simplify/simplify_common.ml: values, the tag 0, the
   size of the tuple, any value as the kind of a field; and the load that
   [tuple_fields_from] evaluates is the immutable load at it that the same
   function builds. In [detuple], the arity that results is the one that
   [simplify_direct_tuple_application] builds in
   middle_end/flambda2/simplify/simplify_apply_expr.ml: as many values as
   the tuple has components, then the arity of the call less its first
   parameter. The rest of the file, the abstract machine and what it means
   for two terms to behave alike, is not a transcription: where one of its
   comments names a file of the compiler, it says what the compiler does
   there, or quotes it.

   The header above is that of
   middle_end/flambda2/simplify/simplify_common.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

B. The notice of `semantics/FlambdaPrimitiveSpec.v` (its lines 1-17), and
its account of credit (lines 19-73), under which the section
"FlambdaPrimitiveSpec.v" stood.

````text
(**************************************************************************)
(*                                                                        *)
(*                                 OCaml                                  *)
(*                                                                        *)
(*             Xavier Leroy, projet Cristal, INRIA Rocquencourt           *)
(*            Mark Shinwell and Xavier Clerc, Jane Street Europe          *)
(*                                                                        *)
(*   Copyright 1996 Institut National de Recherche en Informatique et     *)
(*     en Automatique.                                                    *)
(*                                                                        *)
(*   Copyright 2017--2019 Jane Street Group LLC                           *)
(*                                                                        *)
(*   All rights reserved.  This file is distributed under the terms of    *)
(*   the GNU Lesser General Public License version 2.1, with the          *)
(*   special exception on linking described in the file LICENSE.          *)
(*                                                                        *)
(**************************************************************************)
````

````text
(* This file is a partial translation into Rocq of parts of three files of
   the compiler: the definitions named here are written after those parts,
   and the rest of the file is not a translation of any file.
   After middle_end/flambda2/terms/flambda_primitive.ml: the tables of
   kinds [arg_kind_of_unary_primitive], [result_kind_of_unary_primitive],
   [args_kind_of_binary_primitive], [result_kind_of_binary_primitive],
   [args_kind_of_variadic_primitive] and
   [result_kind_of_variadic_primitive], each the table of the function of
   that name there on the primitives that the model has, the cases grouped
   otherwise, and [prim_result_kind] (result_kind' there);
   [byte_width_of_string_accessor_width], the function of that name there
   without the widths that the model has not; [array_element_ok], the
   first two cases of Array_kind.element_kinds there, made a test of a
   value; and, at the end of [eval_string_load], the cases that give the
   kind of the result of a load of each width, which are those of
   result_kind_of_binary_primitive there.
   After middle_end/flambda2/to_cmm/to_cmm_primitive.ml: the case analysis
   of [eval_unary_int_arith], by the operation and then by the kind as in
   unary_int_arith_primitive there; what each case computes is the
   model's.
   After middle_end/flambda2/simplify/simplify_unary_primitive.ml: the
   case [Boolean_not] of [eval_unary_primitive], which is the test on zero
   and on one of simplify_boolean_not there; and the two cases of
   [eval_reinterpret_64_bit_word] with what the first computes, twice the
   integer plus one, as a function convert there computes it (the two
   cases are also those of to_cmm_primitive.ml).
   The rest is not a translation. What the primitives compute ([eval_prim]
   and what it is made of, but for the parts above) is the model's own
   statement, on mathematical integers and on the values of the model; its
   comments name the functions of the compiler against which it is to be
   reviewed. [result_kind_of_heap_primitive] and
   [result_kind_of_region_primitive] are tables of the model, with no
   function of their own in the compiler; their kinds agree with those
   that flambda_primitive.ml gives the primitives that their constructors
   stand for. The section on numbers in range, the statements of the laws
   and the comments, but for the notices at the head of the file, are the
   model's own too.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.ml,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/to_cmm/to_cmm_primitive.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                        Guillaume Bury, OCamlPro                        *)
(*   Copyright 2019--2019 OCamlPro SAS                                    *)
   - middle_end/flambda2/simplify/simplify_unary_primitive.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2019 OCamlPro SAS                                    *)
(*   Copyright 2014--2019 Jane Street Group LLC                           *)
   *)
````

C. The notice at lines 1-26 of each of `semantics/FlambdaValueSpec.v`,
`semantics/FlambdaHeapSpec.v`, `semantics/FlambdaSubkindSpec.v`,
`semantics/FlambdaCodeAgeCallsSpec.v`, `semantics/FlambdaCodeVersionsSpec.v`
and `semantics/FlambdaImportsSpec.v`, the same bytes in each: the MIT
License notice of OxCaml, "Copyright (c) 2026 Jane Street Group LLC",
under which the sections of those names stood.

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
