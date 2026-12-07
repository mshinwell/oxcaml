# terms/: what the model's terms have, leave out and change

What the fragment of the compiler's terms that `FlambdaTermLanguage.v` and
the files it exports hold has, what it leaves out, and how it differs
from the compiler, file by file. Paths of the compiler are under
`middle_end/flambda2/`; the decisions (D25 and so on) are in
`../DECISIONS.md`. `PROVENANCE.md` says where the text of each section
comes from.

## FlambdaPrimitive.v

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
  subkinds at parameters (`FlambdaKind.subkind`) and none in the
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


## FlambdaTermLanguage.v

It follows `terms/flambda.mli` and the modules it refers to; its notice
lists the others, with what of each it is after.

### What the fragment has

- the constants (`Reg_width_const.t`), in full but for the string of
  `Poison`; the kinds (`Flambda_kind.t`) are in `FlambdaKind.v`;
- `Let` of one variable, bound to a `Simple`, a primitive application,
  a closure of a new set of closures, or the projection of a value slot
  or of a function slot; the primitives (`Flambda_primitive.t`) are in
  `FlambdaPrimitive.v`, a fragment of their own;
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

