# terms/: the terms of Flambda 2

The terms of Flambda 2 as the semantics sees them, written as Rocq data
with the compiler's names. Three files are the term language; read them
in this order:

1. `FlambdaKindModel.v`: kinds and subkinds.
2. `FlambdaPrimitiveModel.v`: the primitives, without their arguments.
3. `FlambdaModel.v`: names, constants, arities, and the terms with their
   handlers, static bindings and code.

Each holds definitions only, and opens with the licence header of the
first file of the compiler that it follows, the list of the others with
their authors and copyright, and a short head: what it defines, in what
order, and where to go next. This file keeps what those heads leave
out: what each fragment has and leaves out, and how it differs from the
compiler. Paths of the compiler are under `middle_end/flambda2/`; the
decisions (D25 and so on) are in `../DECISIONS.md`.

The other files of the folder are not the term language: finite maps
keyed by names (`FlambdaMapSpec.v`, which the semantics reads; its
account is the last section here), builders of terms for a set of
closures of several functions (`FlambdaClosureTermsSpec.v`), binders
(`FlambdaBindersSpec.v`), and their proofs. The last section says where
each account here comes from, under which notices.

## FlambdaKindModel.v

Its head is the whole account of it. It follows
`kinds/flambda_kind.mli` and `kinds/flambda_kind.ml`.

## FlambdaPrimitiveModel.v

It follows `terms/flambda_primitive.mli` and `terms/mutability.mli`.
The comment on each type names the declaration of the compiler that it
is written after. What each primitive computes is
`semantics/FlambdaPrimitiveSpec.v`.

### What the fragment has

With the compiler's names:

- of `unary_primitive`: `Block_load` from a block of values (from an
  immutable one, whatever the load says of mutability; from one that
  has an identity, as `FlambdaHeapSpec.v` says), `Is_int`, `Is_null`,
  `Get_tag`, `Array_length` of an array of values, `String_length` of a
  string, `Opaque_identity`, the unary `Int_arith` (here
  `Unary_int_arith`), `Num_conv` between the integer kinds,
  `Boolean_not`, `Unbox_number`, `Box_number`, `Untag_immediate`,
  `Tag_immediate` and `Reinterpret_64_bit_word` between a tagged
  immediate and an int64;
- of `binary_primitive`: `Array_load` from an array of values,
  `String_or_bigstring_load` of an integer of one, two, four or eight
  bytes from a string, `Phys_equal`, and `Int_arith`, `Int_shift` and
  `Int_comp`, at every `Standard_int.t`;
- of `variadic_primitive`: `Make_block` of an immutable block of
  values, and `Make_array` of an immutable array of values (here
  `Make_immutable_array`);
- under `Heap`, the primitives of the heap, which the machine runs
  (`FlambdaHeapSpec.v`): `Make_block` of a block of values that has an
  identity (here `Make_block_with_identity`) and the binary `Block_set`
  into one made `Mutable`, `Make_array` of a mutable array of values
  (here `Make_mutable_array`) and the ternary `Array_set` into one;
- under `Region_primitive`, the primitives of regions that are not
  ghosts, `Begin_region`, `Begin_try_region`, `End_region` and
  `End_try_region`, and `Local_allocation`, which is no primitive of
  the compiler. The machine of `FlambdaSemanticsSpec.v` gives none of
  them a value; `FlambdaRegionsSpec.v` says what they do.

Every other primitive is left out. The conversion from the compiler's
terms must refuse a primitive that is not here, and a primitive whose
fields have a value that is not here; it must never approximate one.

### Differences from the compiler

- `Opaque_identity` has no `middle_end_only`, which has no effect on
  execution.
- `Box_number`, `Make_block` and `Make_immutable_array` have no
  allocation mode. The values they make are immutable and have no
  identity, so nothing in the model tells an allocation in a region
  from one on the heap, and the conversion of the test tool, which
  drops the regions, reads a local one as an ordinary one where it
  converts the primitive (decision D37, which is open;
  `rocq/TRUST-LEDGER.md`, "Regions"). The machine of
  `FlambdaRegionsSpec.v` is told that an allocation is local by the
  primitive `Local_allocation` after it. `Make_block_with_identity` and
  `Make_mutable_array`, under `Heap`, have no allocation mode either.
  What they make has an identity: it is a cell of the heap
  (`FlambdaHeapSpec.v`). The machine of `FlambdaRegionsSpec.v` is told
  in the same way that the allocation of a cell is local: it makes the
  cell in the same heap, and says when such a cell is dead.
- `Make_block` has no mutability: it is that of immutable blocks
  (`Immutable`, not `Immutable_unique`), and the conversion must not
  make it of the others. So every block that `Make_block` makes is
  immutable and has no identity: it is a value of the model. At
  `Mutable` or `Immutable_unique` the compiler's `Make_block` is
  `Make_block_with_identity`, under `Heap`: that makes a cell of the
  heap, and its value is the location of the cell
  (`FlambdaHeapSpec.v`). `Block_load` has the mutability of the
  compiler's. From a block that is a value, or that a symbol is bound
  to, it is a load whatever that is: the front end marks `Mutable` a
  load that the source declares as one of a field that may be written
  (`Reads_vary`: `%field0` and `%field1`, and the `!` of a reference),
  and nothing stops a source from declaring such a load of a tuple.
  From a cell, the mark is tested against how the cell was made
  (`FlambdaHeapSpec.load_allowed`). The only `Block_access_kind.t` and
  `Block_kind.t` are those of blocks of values, `Values`; an
  `Or_unknown.t` is an `option`, `Unknown` being `None`.
- `Block_kind.Values` has no list of the kinds of the fields. In the
  compiler each has a subkind, which Simplify takes an argument that is
  a variable to be of (`Simplify_variadic_primitive`). The model has
  subkinds at parameters (`FlambdaKindModel.subkind`) and none in the
  block kind of a `Make_block`: the conversion drops the subkind of
  each field, and whether the field may be null, and must refuse a
  field that is not of kind `Value`. The tool reads every field of a
  `Make_block` at block kind `Values` as any value; this is
  provisional: the part of decision D25 on the fields of a made block
  is open (the note above `FlambdaPrimitiveSpec.eval_variadic_primitive`).
- A tag is any integer, where the compiler's `Tag.Scannable.t` is at
  least 0 and below 251. The field and the size of a `Block_load` are
  any integers too, where the compiler's are signed integers of 63 bits
  (`Target_ocaml_int.t`). A primitive with a number out of its range is
  one the compiler cannot build. No type here refuses it:
  `FlambdaPrimitiveLawsSpec.prim_in_range` is the test, and a unit that
  passes the check `FlambdaWellFormedSpec.numbers_in_range` has no such
  primitive.
- The comparisons are those of integers only: the compiler's
  `comparison` and `comparison_behaviour` are polymorphic in the
  signedness so as to serve the floats too, which are not here. Their
  constructors are prefixed with `Int_`, as `Eq`, `Lt` and `Gt` are
  Rocq's.
- `signedness` is both `Flambda_primitive.signed_or_unsigned` and
  `Scalar.Signedness.t`, which have the same constructors.
- The constructors of `equality_comparison` are prefixed with `Phys_`,
  for the same reason: the compiler's are `Eq` and `Neq`.
- `String_length` has no `string_or_bytes`: it is the length of a
  string (`String`). The model has no bytes, which are mutable, and the
  conversion must refuse `Bytes`.
- `Num_conv` is between two `Standard_int.t`, where the compiler's is
  between two `Standard_int_or_float.t`, a record of `src` and `dst`:
  the conversions to and from the two kinds of float are not here, and
  the conversion must refuse them.
- The unary `Int_arith` of the compiler is `Unary_int_arith` here, as
  `Int_arith` is the binary one.
- `reinterpret_64_bit_word` has the two of the compiler's
  `Reinterpret_64_bit_word.t` that are between integers. The two that
  are between an int64 and a float are not here, and the conversion
  must refuse them.
- `String_or_bigstring_load` has no `string_like_value`: it is the load
  from a string (`String`), and the conversion must refuse `Bytes` and
  `Bigstring`. The only `string_accessor_width`s are those of an
  integer of one, two, four or eight bytes; the conversion must refuse
  the others (`Single`, which loads a float, the three of vectors, and
  `Mask`).
- The only arrays are those whose elements are of kind `Value`:
  `array_kind` has `Immediates`, `Gc_ignorable_values` and `Values` of
  the compiler's `Array_kind.t`, and the conversion must refuse the
  others (the arrays of floats, of naked numbers, of vectors and of
  masks, and `Unboxed_product`). `array_load_kind` and `array_set_kind`
  have the same three of `Array_load_kind.t` and of
  `Array_set_kind.t`. The constructors are prefixed with `Array_`,
  `Load_` and `Set_`: the three types of the compiler have the same
  names in three modules. `Float_array_opt_dynamic`, the kind of an
  `Array_length` of an array that may be one of floats, is here: the
  model has no array of floats, and the conversion must refuse the load
  and the store that the front end makes for the case of floats.
- `Make_array` is two primitives, by its mutability, and neither
  carries it. At `Mutable` it is `Make_mutable_array`, under `Heap`,
  with no allocation mode: it makes an array that has an identity, a
  cell of the heap. At `Immutable` it is `Make_immutable_array`, a
  variadic primitive, which makes a value with no identity, as
  `Make_block` makes an immutable block. `Immutable_unique` is not a
  mutability of arrays: Simplify stops on a `Make_array` that has it,
  and the conversion must refuse it.
- The conversion must refuse an `Array_set` whose array kind is
  `Values` and whose set kind is not. The front end makes none, and
  Simplify stops on one unless the type of the array lets it change the
  array kind to `Immediates` first, or make the store `Invalid`
  (`Simplify_ternary_primitive.simplify_array_set`, after
  `Simplify_common.specialise_array_kind`).

### To add a primitive

Add its constructor to `FlambdaPrimitiveModel.v`; its case to the
evaluation, in `../semantics/FlambdaPrimitiveSpec.v`; its case to the
kinds and to `prim_in_range`, in `../semantics/FlambdaPrimitiveLawsSpec.v`;
and its case to the proofs of the laws, in
`../semantics/FlambdaPrimitiveLawsProofs.v`. Nothing else in the model
looks inside a primitive.

## FlambdaModel.v

It follows `terms/flambda.mli` and the modules it refers to; its notice
lists the others, with what of each it is after.

### What the fragment has

- the constants (`Reg_width_const.t`), in full but for the string of
  `Poison`; the kinds (`Flambda_kind.t`) are in `FlambdaKindModel.v`;
- `Let` of one variable, bound to a `Simple`, a primitive application,
  a closure of a new set of closures, or the projection of a value slot
  or of a function slot; the primitives (`Flambda_primitive.t`) are in
  `FlambdaPrimitiveModel.v`, a fragment of their own;
- `Let` with the bound pattern `Set_of_closures`, here
  `Let_set_of_closures`: one variable bound to each closure of a new
  set of closures;
- `Let` with the bound pattern `Static` ("let symbol"), here
  `Let_static`: a group of bindings of code ids to code and of symbols
  to static constants;
- `Let_cont`, non-recursive and recursive;
- `Apply` of a function, direct or indirect, with a return continuation
  and an exception continuation, which may have extra arguments
  (`Exn_continuation.t`);
- `Apply_cont`, with its trap action (`Trap_action.t`);
- `Switch`;
- `Invalid`.

### What is left out

- of a set of closures: a function slot whose code is deleted
  (`Function_declarations.Deleted`), the allocation mode (a set on the
  stack is not told from one on the heap), `only_full_applications`,
  and everything about its layout in memory;
- the static constants that are arrays of naked numbers or of floats,
  the empty array or float blocks, and mutable blocks and strings (an
  immutable array of values is here:
  `Static_const_immutable_value_array`);
- `Rec_info`;
- the other call kinds (methods, C calls, effects), `Never_returns`,
  and the modes and inlining attributes of an `Apply`;
- the `is_cold` flag of continuation handlers, and the
  `is_applied_with_traps` of a non-recursive `Let_cont`, which says of
  its body what can be read there;
- the subkinds and the nullability (`Flambda_kind.With_subkind`) of the
  arities of an `Apply` and of the fields of a `Make_block` (those of
  the parameters of handlers and of code, and of the results of code,
  are kept: decision D25, at parameters), debuginfo, and every
  annotation that has no effect on execution.

### Kinds

A variable has a kind, given where it is bound: the compiler's
`Variable.kind`. A `Let` gives the kind of its variable; a continuation
handler gives the kinds of its parameters; code gives the arity of its
parameters and that of its results, and an `Apply` the two arities it
calls at (`Apply_expr.args_arity`, `return_arity`) and the kind of each
extra argument of its exception continuation. Code also says whether it
is tupled (`cm_is_tupled`, the compiler's `Code_metadata.is_tupled`):
whether a call that does not know the code gives it one argument, a
tuple, for all its parameters. It says whether it is a stub too
(`cm_is_stub`, the compiler's `Code.stub`), which is no kind and which
execution does not read. And it states two things more: of which code
it is a newer version, if of any (`cm_newer_version_of`, the compiler's
`Code_metadata.newer_version_of`), which execution does not read
either; and whether its body may use the closure that it is called with
(`cm_is_my_closure_used`, the compiler's
`Code_metadata.is_my_closure_used`), which execution reads where it
binds the variables of a call (`FlambdaSemanticsCallSpec.call_code`). An
arity (`arity`) is the compiler's `Flambda_arity.t`: it keeps how the
parameters are grouped into unboxed products, which the compiler
compares at a call, while the parameters and the arguments themselves
are unarized, here as there. Of these, execution
(`FlambdaSemanticsSpec.v`) reads the arities of a call and of the code
called, whether code is tupled and whether its body may use its
closure, and the kinds and the subkinds of the parameters of a handler,
which it tests where it applies the handler
(`FlambdaSemanticsApplyContSpec.apply_cont_value`).

### The two records of metadata

What a handler and code are annotated with is a record each
(`handler_metadata`, `code_metadata`), so that a later annotation is one
more field and no term changes shape for it. Make one with
`make_handler_metadata` or `make_code_metadata`, read it with its
projections, and bind it whole in a pattern; do not apply the
constructor of the record or take one apart by position. A field added
later is then given, by the function, the value that leaves a term
written before with its meaning.

### Exception handlers

A handler says whether it is an exception handler (`hm_is_exn_handler`,
the compiler's `Continuation_handler.is_exn_handler`): one that trap
actions install and remove, and that raises and the exceptions of calls
go to. Execution does not look at the flag. `make_handler_metadata`
makes a handler that is not one, and `make_exn_handler_metadata` one
that is.

### Kinds, arities and metadata under renaming

Kinds, arities and the two records of metadata have no variable or
continuation in them; the metadata of code may name a code id
(`cm_newer_version_of`), and no code id is renamed. Renaming a term
leaves them as they are, and two terms that are the same up to the
names they bind have the same ones.

### Differences of presentation from the compiler

- Variables and continuations are plain names. The compiler works up to
  alpha-equivalence (`Name_abstraction`); here a binder shadows, and the
  semantics (`FlambdaSemanticsSpec.v`) uses environments and closures,
  so no substitution and no freshness condition is needed to define
  execution. Symbols and code ids are plain names in the compiler too.
- The two forms of `Let_cont` are two constructors of `expr`, and the
  `Let` of static constants a third, `Let_static`.
- A `Let_static` pairs each name with what it is bound to
  (`static_binding`), where the compiler has a `Bound_static.t` and a
  `Static_const_group.t` side by side.
- A recursive `Let_cont` in the compiler has `invariant_params` shared
  by all its handlers; here every handler lists all its parameters, the
  invariant ones first.
- The kinds of the parameters of a handler are a list beside the list
  of parameters (`hm_params_kinds`), where the compiler pairs each
  parameter with its kind (`Bound_parameter.t`). Code has no such list:
  the kinds of its parameters are those of its parameter arity,
  unarized (`code_params_kinds`); in the compiler the two are kept
  equal by construction. The compiler has no term in which the list of
  kinds and the list of parameters differ in length; here there are
  such terms. The check of kinds refuses a handler whose two lists
  differ in length (`FlambdaWellKindedSpec.bind_param_kinds`, under
  `handler_well_kinded`); `FlambdaWellFormedSpec.well_formed_unit` does
  not make that check.
- A primitive application is a primitive with a list of arguments,
  where `Flambda_primitive.t` holds the arguments by arity. A primitive
  applied to the wrong number of arguments has no value
  (`FlambdaPrimitiveSpec.v`).
- `Project_value_slot` and `Project_function_slot`, unary primitives in
  the compiler, are forms of `named` of their own, as their meaning is
  fixed by that of closures.
- A set of closures has two presentations. `Set_of_closures` and
  `Static_const_set_of_closures` have the compiler's names and are
  narrower than the compiler's `Set_of_closures` and
  `Static_const.Set_of_closures`, which are whole sets: each is the
  closure of one code with no set around it, whose function slot is
  not named. `Project_value_slot` projects from a closure whatever
  function slot it is at; it has the compiler's name and is narrower
  than the compiler's `Project_value_slot`, which names the function
  slot that it projects from. `Closure_of_set` and
  `Static_const_closure_of_set` are a set of any number of functions,
  each at a named function slot; `Project_value_slot_from` is the
  compiler's projection of a value slot, which names the function slot
  of the closure it projects from (`project_from`).
- A `Let` binds one variable. The compiler's `Let` of a set of closures
  binds one variable to each closure of the set
  (`Bound_pattern.Set_of_closures`). It has two forms here.
  `Let_set_of_closures` is that binding: one form of `expr`, which
  binds the variables at once. `let_closures`, a builder of terms and
  not a form of the syntax (`FlambdaClosureTermsSpec.v`), makes a term
  of `Let`s:
  a `Let` of the first closure, and for each other closure a `Let` of
  its projection from the first. Closures have no identity, so where
  the variables are distinct the two forms bind them to the same
  closures.
- Likewise a `Let_static` binds one symbol to each closure of a static
  set by a `Bind_symbol` of its own, which repeats the set and says
  which symbols its other closures are bound to; the compiler binds
  them all with one pattern (`Bound_static.Pattern.Set_of_closures`).
- Of the names in the forms of a set, a renaming acts on the variables
  only: those of the value slots and of the closure projected from, the
  variables that `Let_set_of_closures` binds, and the variables that
  `let_closures` binds, each by a `Let`. Function slots and value slots
  are not renamed, here or in the compiler. Nor are the code ids of the
  functions and the symbols of the closures of a static set, like every
  code id and symbol of the model: the compiler's `Bound_pattern.Static`
  does not permute the names it binds either.
- The exception continuation of an `Apply` is two fields, the handler
  and the extra arguments with their kinds, where the compiler has an
  `Exn_continuation.t`.
- The numbers in constants are integers: those of the floats and
  vectors are bit patterns, as in the compiler. No type here restricts
  one to its range, nor a tag, nor any other number of a term:
  `FlambdaPrimitiveLawsSpec.v` says what the ranges are, and
  `FlambdaWellFormedSpec.numbers_in_range` is the check that every
  number of a term is in its range.

## FlambdaMapSpec.v

Whatever maps names to things or collects names, in the
semantics and in the types alike, is to be built with what is here: a
file must not define its own lookup, membership test or merge. (The
typing environment of today is not built so, and is not a map: see
the end of this section.) The lemmas are in FlambdaMapProofs.v; a
lemma about these operations that is not about one
construct of the terms belongs there, and nowhere else.

Names. Variables, continuations, symbols, code ids and value slots are
all `positive` (FlambdaModel.v), so one map and one set serve where the
compiler has `Variable.Map`, `Symbol.Map`, `Code_id.Map`,
`Continuation.Map` and `Value_slot.Map`, and the sets of each.

The representation. A map is an association list (`finite_map`) in
which the first binding of a name is the one that counts (`lookup`). A
set of names is a list of them, in which a name may occur more than
once (`among`). The empty map and the empty set are `[]`; to bind a
name is to cons a pair, which shadows the bindings after it; the union
of two sets is `++`.

Why lists.
- The machine of FlambdaSemanticsSpec.v is built of them and every
  statement is written with them: a state's environments, the
  environments its continuation closures keep, and the static
  environment are association lists, extended by cons, which is the
  shadowing of the model's binders. Another representation would mean
  rewriting the machine and every Spec file, or having two.
- They nest. A continuation closure holds an environment of
  continuation closures, a value holds the values of its slots, and
  types will hold maps of types. An inductive type may recur through
  `list`, and functions and proofs over it are structural recursion
  through `map`, `forallb` and `flat_map`, which Rocq accepts as they
  stand.
- They extract to OCaml lists and functions over them, with no functor
  and no proof carried in the data, and the conversion from the
  compiler's maps is `bindings`.

What was rejected.
- Rocq's `FMapPositive` and `FMapAVL` (and the `MSet`s), whose lookups
  are logarithmic. Two maps with the same bindings need not be equal
  there either, so nothing is gained for equality. A proof about a
  type that recurs through one goes by induction on the tree inside
  the map and by the lemmas about `find` and `elements`, where with a
  list it is `induction` on the list, as every nested proof here
  already is. The AVL maps are functors and extract as functors. And
  the machine and its proofs would have to be rewritten.
- Canonical binary tries, in which maps with the same bindings are
  equal. The best for equality and for speed, but the installation
  has no such library (only Rocq's own), so it would have to be
  written and proved here; nesting is as for the trees above; and the
  machine and its proofs would have to be rewritten.
- Functions `positive -> option A`: no domain to iterate over, nothing
  decidable, nothing to extract.
- Sorted lists without duplicates, as a subset type: canonical, but to
  bind is no longer to cons, so the environments of closures share
  nothing, and proofs travel with the data.

What this costs, and how to live with it.
- `lookup` is linear and `merge` quadratic. The extracted code is for
  tests and differential comparison, not for the compiler.
- Two maps that bind the same names to the same things need not be
  equal: say `map_equal`, not `=`, and state what an operation does by
  its `lookup` (as the statements here do), never by the list it
  returns. `compact` gives the bindings that count, one for each name,
  for when a map has to be gone through.
- Only `lookup` and consing may look at the list. Go through the
  other operations and their lemmas, so that a faster representation
  can be put under them one day without touching their users.

Keys that are not names. The types have maps and sets keyed by tags
and by numbers, which are integers, and by the names of the types,
each a variable or a symbol. The module `Keyed`, in the second half
of this file, is for those: it has every definition on names again,
for keys of any type `K`.
- Each one that compares keys takes the equality test of the keys,
  `eqb : K -> K -> bool`, as its first argument, and is otherwise the
  definition on names with `eqb` where that has `Pos.eqb`.
  `Keyed.lookup Z.eqb tag cases` is the first case of a tag, and
  `Keyed.inter Z.eqb` the numbers of both of two sets. Those that
  compare no keys take no test: `Keyed.finite_map`,
  `Keyed.map_values`, `Keyed.tabulate` and `Keyed.is_empty`.
- Use one test for each type of key, named once, with the proof that
  it decides equality: `Pos.eqb` and `Pos.eqb_eq` for names, `Z.eqb`
  and `Z.eqb_eq` for integers, and for another type of key a test
  defined beside the type. The definitions accept any test. The
  statements speak only of one that decides equality; and two such
  tests, though they agree on every pair of keys, are two terms, so
  that a lemma used with one does not apply as it stands to a
  definition written with the other.
- The statements about `Keyed` are the statements about names, for
  every `K` and every `eqb` that tells whether two keys are the same
  (`decides_equality`), as `Pos.eqb` and `Z.eqb` do. Nothing is
  stated for a test that takes two different keys for the same.
- The definitions on names stay as they are, under their short
  names, for the machine and all that is written with it. Each is
  the one of `Keyed` at `Pos.eqb`, by computation
  (`names_are_keys_statement`), so a lemma about `Keyed` applies to
  them as it stands, and nothing need be proved twice.
- An operation that is added from now on is added to `Keyed` only.
  Those that go through a map (`Keyed.for_all_bindings`,
  `Keyed.at_binding` and their tests) have short names on names;
  these are abbreviations, not definitions.
- Changing the keys of a map (`Keyed.map_bindings`, `Keyed.map_keys`)
  and the folds that thread a state (`Keyed.fold2`, `Keyed.merge_fold`,
  `Keyed.tabulate_fold`, `Keyed.tabulate_fold_opt`,
  `Keyed.filter_map_fold` and those that take the keys to go through)
  are in `Keyed` only. A fold goes through the keys in the order of
  the list it is given, or, over a map, in the order of `domain`: the
  latest bound first. The statements say what a fold binds each key
  to and in which state it asks, so that nothing need be proved by
  the order in which a map happens to list its keys.

Why the test is an argument, and what was rejected.
- A copy of the definitions and of the statements for integers, and
  another for each type of key to come: as many of everything to
  review, and to keep the same.
- A functor over the type of the keys, as OCaml's `Map.Make` and
  Rocq's `FMapInterface` are. Each type of key gets a module of its
  own; a statement cannot be about all of them, so each has its own
  copy of the statements to be checked; and the extracted code is
  functors.
- A type class of keys, so that the test need not be written. Which
  test is used would then be nowhere in the text that uses it; this
  development has no type classes; and the extracted code would pass
  dictionaries.
- Coding every key as a `positive`, as an integer or a name can be,
  and keeping the one type of map. The grammar of types would show
  codes where the compiler has tags and names, every statement would
  be about `lookup (code tag)`, and the coding would be one more
  thing to review.
With the test as an argument, a definition says which equality it
uses where it is used, `Keyed.lookup` is one function to review
whatever the keys, and it extracts to an OCaml function that takes
the test.

An exception, for now: the typing environment. `typing_env` of
FlambdaTypesSpec.v has the type of a map of types,
`list (variable * flambda_type)`, and is not one. It is a list of
constraints: `env_satisfies` asks for every pair in the list, not for
the first pair of each variable, so a variable listed twice has to
have both types. `[(x, Unknown); (x, Bottom)]` and `[(x, Unknown)]`
are `map_equal` and mean different things: no environment of values
satisfies the first, and any that binds `x` satisfies the second. So
`compact`, or putting for a typing environment another that is
`map_equal` to it, need not preserve `env_satisfies`, and what is
stated here by `lookup` says nothing of what a `typing_env` means.
When the typing environment is rebuilt on these maps, with one type
for each variable, what it asks of a variable must still be the
conjunction of the constraints the list had for it (the meet of its
types, not the first of them), and the migration has to prove that:
that `env_satisfies` is preserved.

## Where the accounts here come from, and their notices

The sections "FlambdaPrimitiveModel.v", "FlambdaModel.v" and
"FlambdaMapSpec.v" were moved, word for word, from the opening comments
of those files, as the files stood before the stage that gave them short
heads. Their text is unchanged except that `[x]` is written `` `x` ``,
and some names of files and of definitions that it wrote bare are
written so too; the marks and the indentation of the comment are taken
off; the paragraphs are reflowed; a paragraph that opened by naming its
subject has that subject as a heading above it instead (listed below);
and the sentences listed below are changed. Each stood under the notice
and the account of credit reproduced below for it. The file `LICENSE`
that a notice names is `LICENSE` at the root of the repository.

| Section | Source file | Lines of the source | Notice and credit |
|---|---|---|---|
| FlambdaPrimitiveModel.v | `terms/FlambdaPrimitiveModel.v` | 69-217 | A |
| FlambdaModel.v | `terms/FlambdaModel.v` | 102-258 | B |
| FlambdaMapSpec.v | `terms/FlambdaMapSpec.v` | 31-183 | C |

Written for this file, and not part of any imported account: the title,
the paragraphs before the first section, the section headings, the first
paragraph of the sections "FlambdaKindModel.v", "FlambdaPrimitiveModel.v"
and "FlambdaModel.v", this section, and these changed sentences:

- The first lines of each comment are not moved: its title, and in
  FlambdaPrimitiveModel.v and FlambdaModel.v what was to be reviewed, in
  whose place the first paragraph of the section, written for this file,
  stands; of line 102 of `terms/FlambdaModel.v`, only its last words, "The
  fragment has", are moved.
- The headings made of the words that opened a paragraph: "What the
  fragment has" (was "The fragment has, with the compiler's names:", of
  which "With the compiler's names:" stays, in FlambdaPrimitiveModel.v;
  was "The fragment has" in FlambdaModel.v); "Differences from the
  compiler" (was "Differences from the compiler:"); "To add a primitive"
  (was "To add a primitive: add", of which "Add" stays); "Kinds" (was
  "Kinds."); "Exception handlers" (was "Exception handlers.");
  "Differences of presentation from the compiler" (was "Differences of
  presentation from the compiler:").
- "FlambdaPrimitiveModel.v": "under `Heap`:" (was "under [Heap] below:");
  "this is provisional: the part of decision D25 on the fields of a made
  block is open (the note ...)" (was "... provisional; the part ... is open
  and is the human's (the note ...)"); "`FlambdaPrimitiveLawsSpec.prim_in_range`
  is the test" (was "FlambdaPrimitiveSpec.prim_in_range"); the section "To
  add a primitive" (the places named are those of the files now).
- "FlambdaModel.v": the heading "What is left out" (was "What is left out,
  and is to be added in later steps:"), and "partial and
  over-application" taken off its list; the sentence "Of these,
  execution ... reads ... (`FlambdaControlFlowSpec.apply_cont_value`)."
  (was "Execution (FlambdaSemanticsSpec.v) looks at none of these but the
  arities of a call and of the code called."); "have no variable or
  continuation in them; the metadata of code may name a code id
  (`cm_newer_version_of`), and no code id is renamed." (was "have no names
  in them."); "here there are such terms. The check of kinds refuses ...
  does not make that check." (was "here there are such terms, and nothing
  yet says that they are not well-formed."); "`let_closures`, a builder of
  terms and not a form of the syntax (`FlambdaClosureTermsSpec.v`), makes a
  term of `Let`s:" (was "[let_closures] is a term made of [Let]s:");
  "`FlambdaPrimitiveLawsSpec.v` says what the ranges are" (was
  "FlambdaPrimitiveSpec.v says").
- "FlambdaMapSpec.v": its first paragraph without "This file is to be
  reviewed: the definitions, and the statements at the end, which say what
  each operation does in terms of [lookup] and [among]."; "see the end of
  this section" (was "of this comment"); "The lemmas are in
  FlambdaMapProofs.v; a lemma" (was "... FlambdaMapProofs.v, which needs no
  review; a lemma"); and where writing `[x]` as `` `x` `` split a list
  literal, the literal is whole in one code span: `[]`,
  `[(x, Unknown); (x, Bottom)]` and `[(x, Unknown)]`.

A. The notice of `terms/FlambdaPrimitiveModel.v` (its lines 1-17), and its
account of credit (lines 19-60), under which the section
"FlambdaPrimitiveModel.v" stood. "The head comment below" in that account
is the opening comment that the section comes from.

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
(* This file is a partial translation into Rocq of two files of the
   compiler. Its inductive types, but [heap_primitive] and
   [region_primitive], are written after type declarations of those files,
   cut down: a type has only the constructors that the model has, and a
   constructor only the arguments that the model has, some under another
   name. The comment on each names the declaration, and the head comment
   below lists the differences.
   After middle_end/flambda2/terms/flambda_primitive.mli: [signedness]
   (signed_or_unsigned there), [block_access_field_kind],
   [block_access_kind], [unary_int_arith_op], [reinterpret_64_bit_word],
   [array_kind], [array_kind_for_length], [array_load_kind],
   [unary_primitive], [binary_int_arith_op], [int_shift_op],
   [int_comparison] (comparison there), [int_comparison_behaviour]
   (comparison_behaviour there), [string_accessor_width],
   [equality_comparison], [binary_primitive], [block_kind],
   [variadic_primitive], [init_or_assign] and [array_set_kind]; three of
   the constructors of [prim] (Without_args.t there); and the constructors
   of [heap_primitive] and of [region_primitive] other than
   [Local_allocation], which stand for constructors of the unary, binary,
   ternary and variadic primitives of that file, as the comment on each
   says, two of them under names of the model.
   After middle_end/flambda2/terms/mutability.mli: [mutability], and
   [cell_mutability], which is two of its three cases under names of the
   model.
   The rest is not a translation: the choice of the fragment; the gathering
   of the primitives of the heap and of regions into the types
   [heap_primitive] and [region_primitive], with the constructors [Heap],
   [Region_primitive] and [Local_allocation]; and the comments, but for the
   notices at the head of the file.

   The header above is that of
   middle_end/flambda2/terms/flambda_primitive.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/terms/mutability.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

B. The notice of `terms/FlambdaModel.v` (its lines 1-15), and its account
of credit (lines 17-97), under which the section "FlambdaModel.v" stood.
"The comment below" in that account is the opening comment that the
section comes from.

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
(* This file is a partial adaptation of files of the compiler: it writes
   again for the model, with the compiler's names, some of their types and
   a few of their functions, renamed, cut down and restructured as the
   comment below says. [expr], [named] and [static_binding] are after
   [expr_descr], [named] and [static_const_or_code] of
   middle_end/flambda2/terms/flambda.mli. [const] is after [Const_data.t]
   of middle_end/flambda2/identifiers/int_ids.ml, and [kind_of_const] after
   [kind] of middle_end/flambda2/identifiers/reg_width_const.ml.
   [arity_component] is after the components of an arity of
   middle_end/flambda2/kinds/flambda_arity.mli, and the functions on
   arities whose comments name a function of [Flambda_arity] are after
   those of middle_end/flambda2/kinds/flambda_arity.ml. [static_const] is
   after a part of [t] of middle_end/flambda2/terms/static_const.mli;
   [raise_kind] and [trap_action] are after [Raise_kind.t] and [t] of
   middle_end/flambda2/terms/trap_action.mli; [apply_expr] and [apply_cont]
   keep some of the fields of [t] of
   middle_end/flambda2/terms/apply_expr.ml and of
   middle_end/flambda2/terms/apply_cont_expr.ml; [call_kind] is after
   [Function_call.t] of middle_end/flambda2/terms/call_kind.mli.
   [kinds_agree_on_prefix] and [partial_or_over_application] are after
   [arity_mismatch] and the conditions of [simplify_direct_function_call]
   of middle_end/flambda2/simplify/simplify_apply_expr.ml. Of the rest,
   [simple] has the three cases of the view that the compiler gives of its
   type of simples, and [code_metadata] keeps six fields of the compiler's
   record among its own; the other definitions are written for the model.

   The header above is that of
   middle_end/flambda2/terms/flambda.mli,
   the first of the files of the compiler of which this file transcribes
   parts. The others:
   - middle_end/flambda2/identifiers/int_ids.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/identifiers/reg_width_const.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   - middle_end/flambda2/kinds/flambda_arity.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/static_const.mli,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2021 OCamlPro SAS                                    *)
(*   Copyright 2014--2021 Jane Street Group LLC                           *)
   - middle_end/flambda2/terms/trap_action.mli,
     whose header is the same;
   - middle_end/flambda2/terms/apply_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/apply_cont_expr.ml,
     whose header is the same;
   - middle_end/flambda2/terms/call_kind.mli,
     whose header is the same;
   - middle_end/flambda2/kinds/flambda_arity.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2023 OCamlPro SAS                                    *)
(*   Copyright 2014--2023 Jane Street Group LLC                           *)
   - middle_end/flambda2/simplify/simplify_apply_expr.ml,
     whose header differs from the one above; its lines of authors and
     of copyright:
(*                       Pierre Chambart, OCamlPro                        *)
(*           Mark Shinwell and Leo White, Jane Street Europe              *)
(*   Copyright 2013--2020 OCamlPro SAS                                    *)
(*   Copyright 2014--2020 Jane Street Group LLC                           *)
   *)
````

C. The notice of `terms/FlambdaMapSpec.v` (its lines 1-26), the MIT
License notice of OxCaml, "Copyright (c) 2026 Jane Street Group LLC",
under which the section "FlambdaMapSpec.v" stood.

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
