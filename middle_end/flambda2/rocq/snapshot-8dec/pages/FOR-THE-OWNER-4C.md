# The port in Rocq on the one tree: how to read it (number 4B)

The architect, 8 December 2026, 12:00 UTC, for the owner. It follows
number 3 (`tmp/ARCH/rearr/base/BASE-ENCODING-FOR-THE-OWNER-3.md`).
READ THIS PAGE IN THE PLACE OF NUMBER 4: it is number 4 with its
note 1 and with the fixes of the review of number 4
(`tmp/ARCH/reviews/OWNER-4-REVIEW-1.md`). The last section explains
the words of the page.
Everything is in scratch; nothing lands. Paths are under the team's
scratch folder. `R4` is `tmp/ARCH/rearr/one-tree-4/`.

**Who wrote and who read.** Every proof was written on Fable, by the
sessions 733ed127, d3c1e0ce, f7f8c8ea and 164ae13c, and five small
folders by two writers of the lead of the Simplify proofs (657f4e74
two, d814300b three). The table of seals names the writer of each
folder. Session
b581d37c on Opus built each folder again from nothing and wrote its
seal; it wrote no proof. I read each statement before its proof and
each page; I did not read every proof. A reviewer on Astra read 16
folders of the terms (`tmp/ARCH/reviews/TERMS-REVIEW-1.md`): no
finding against a statement; its three fixes were to the table of
premises and are made. A second reviewer read 35 folders of the
base and the maps (`tmp/ARCH/reviews/BASE-REVIEW-1.md`): no finding
against a statement; one wrong sentence in two old pages
(`R4/ERRATA-STD-3-1.txt`, `R4/ERRATA-STD-4-1.txt`). Marks: [T]
compiled, and for a law proved with Qed; [R] read by me in the
compiler's file; [N] not checked.

## 1. What changed since number 3

- **The texts are the tool's, not ours.** The base of number 3 was
  written by hand. Since 08:52 UTC today every proof is over one
  tree that the tool wrote from the compiler at `98737d9332`:
  `tmp/TL/night/pure-first/r4/trunk-4/` (the page
  `overnight-8dec/THE-ONE-TREE-2.md`; `SUMS.txt`, 7945 files,
  sha256 `ca32c6158bf3bdc2…`; I ran the check). The lead of the
  Simplify proofs and I use the same tree.
- **The tree is not whole.** From that page: 177 texts compile, 22
  files are declared from their interface, 4 are refused by the
  tool. `terms/flambda_primitive.ml` is a text up to its line 2755
  only. The tree does not extract `terms/flambda.ml` nor the 66
  files that require it.
- **One more change of the tree is ordered** (the next cut). It
  gives texts for most of what section 4 lists. It is not handed in.

## 2. What is sealed

68 folders are sealed over the tree [T]. The table is
`R4/SEALS-ON-THE-SECOND-NAME.rows-1-69.tsv` (sha256
`d23bcc6cad3308dc…`; row 52 was dropped). 11 of the 68 are kept
only for reference: older versions, or the texts of another
folder. `R4/MANIFEST-FOR-THE-SNAPSHOT-1.tsv` says which, and which
40 the lead's sealed proofs read. By subject:

- **Numbers and maps.** OCaml's `int`; the Patricia maps of names
  (`find` after `add`, `update`, the union, the folds), under the
  invariant `map_ok`; the standard maps and sets of slots.
- **The record of the free names** (`Name_occurrences`): the packed
  counts, the adds, the unions, the folds, with and without slots.
- **The leaves of a term:** a simple, a primitive up to line 2755, a
  bound name, an `Apply_cont` under a premise (section 4): their
  free names, their renaming, and "the run leaves the state".
- **The makers:** `Let_expr.create`, `Continuation_handler.create`,
  `Let_cont_expr.create_non_recursive`, `Simplified_named.create`.
- **The reading of a term into the model** (`R4/terms-3/`): a hand
  term with the tool's binders, and its reading. This is the base
  of the first theorem of the lead.
- **The bridge** (`R4/terms-tree-2/`, `R4/terms-tree-3/`): section 3.
- **The opening of a `Let`** over the tree's own
  `Let_expr.pattern_match` (`R4/terms-tree-opening/`), which is the
  lead's row 9, and its join at the translators that the first
  theorem names (`R4/terms-tree-opening-apply-cont/`). For the next
  class: the opening of a `Let_cont` that is not recursive
  (`R4/terms-tree-opening-3/`).

The first theorem itself is the lead's and is not proved. Its class
is: `Let`s of a simple or of a primitive with no effect on the
heap, then one `Apply_cont` to the return continuation, or
`Invalid`. The lead's frame also asks for a term with no free
variable, numbers in range and a 64-bit target.

## 3. How to read a law

- **A law of a run** has one of three forms. "The run leaves the
  state": every run that returned left the state that it began
  from. "A run that returned, returned the named answer": the
  answer is a plain Rocq function, named in the statement. "The run
  returns": from some fuel on, under premises that the statement
  names. Where a law has only the first two forms, nothing is
  proved about whether the compiler stops.
- **The answer is a named plain function** wherever the text allows
  it. A law of the form "some answer exists" was refused (row 52).
- **The bridge** (choices 101 and 102). The tree's type of a term
  is not yet the type that the reading takes. `hand_expr` is a
  partial function from a term of the tree to the hand term of the
  same form, and the reading of a term of the tree is the sealed
  reading of `hand_expr` of it. A TERM OF A FORM THAT `hand_expr`
  DOES NOT HAVE HAS NO READING. Edition 2 has `Invalid`, a `Let` of
  a simple or a primitive, and an `Apply_cont`, a call and a
  `Switch` each through a translator. At the instance of the first
  theorem only the `Apply_cont` has a translator. Edition 3 adds a
  `Let_cont` that is not recursive.
- **A translator is one named definition** in every theorem that is
  shown to you as a result. A theorem at an `Apply_cont`, a call or
  a `Switch` is not called a result while the tree declares its
  type or its renaming.

## 4. What is declared, and which laws take a premise on it

The table is `R4/PREMISES-ON-DECLARED-4.tsv` (sha256
`fce503849225303f…`; 34 rows of premises, and 7 rows for the four
Axioms of the tree). Each row names the premise, the
declared thing by file and line, the laws that take it, and whether
the next cut gives a text. In short:

- **`Apply_cont_expr`, `Set_of_closures`, `Static_const`,
  `Flambda_arity`:** declared from the interface. The laws of the
  readers and the updates of an `Apply_cont` take one named
  premise: the eight members answer what a hand record answers.
  The opening takes another: the declared renaming of an
  `Apply_cont` is the renaming of that record, and each record is
  the record of some `Apply_cont`. The closed statement of the
  opening takes both. The reading of an `Apply_cont` at a given
  record takes neither.
- **`Flambda_primitive` past line 2755:** `free_names` and
  `apply_renaming` are declared. The laws take the premise that
  each is the hand text.
- **The renaming of a call and of a `Switch`**
  (`Apply_expr.apply_renaming`, `Switch_expr.apply_renaming`):
  declared. Some laws of the opening take the premise that each is
  the hand text. TODAY THE TWO PREMISES CANNOT BE MET: the tree's
  functions stop with a fatal error. The opening that the first
  theorem loads, at the translator of an `Apply_cont` only, takes
  neither of them.
- **The compares of primitives:** declared. One of them waits for
  your answer (section 6, item 2).
- **The readers of the flags** (the 42 members of
  `Flambda_features` that a text reads, and
  `Clflags.target_is_jsir`): declared. A law that concludes "the
  run leaves the state" after a flag is read takes the premise
  "the reader leaves the state".
- **`Compilation_unit.compare`:** declared. The laws of the slots
  take the premise that it is an order.
- **Four laws are Axioms of the tree** (`Outside.v` 37, 42, 128,
  147): the equality of compilation units answers true at one unit
  twice, and three laws "equal values have one hash". The folder of
  the numbers rests on them, and three examples of the terms rest
  on the first. No law of an opening rests on one.
- **The loader of `.cmx` files** (`cmx/flambda_cmx.ml`) and
  `Profile.record_call`: declared, and they stay so in the next
  cut. The lead's frame takes the premise that the loader answers
  no code.

## 5. What was run against the compiler

- **The extracted compiler** (the tool's harness; from the tree's
  page): extracted texts took the place of parts of 90 of 188
  candidate source files of the compiler; 2755 inputs; "AGREE:
  2755; DIFFER: 0"; 722 of 997 extracted functions reached. The
  line is about the functions that an input reached: 275 were not
  reached. Some functions inside a swapped file are still the
  compiler's own, and `terms/flambda.ml` is not extracted; the
  line does not test a text of those.
- **The texts in Rocq against the compiler, call by call** (the
  tester X5; `tmp/X5/WORLDS-ON-THE-SECOND-NAME-1.md` to `-5.md`):
  the makers and tests of a simple, the record of the free names,
  the renaming of a simple, `Exn_continuation`, the bound patterns.
  No row differs. TWO LIMITS: the compiler side is linked at
  `d61b54f41d`, not at `98737d9332`; and the texts run in trial
  worlds, because Rocq cannot compute over declarations. In each
  world the tree's `Outside.v` is replaced by a file of
  definitions. Some worlds change more lines, and each page lists
  them: the printing of a fatal error and the compare of
  compilation units (page 4), the flag of the invariant checks
  (page 5), the compares of subkinds and of debug uids (page 5,
  one world).
- **Not run:** the bridge's translators against the sealed reading
  (the tester X6 has it next), and the readings of whole units over
  the tree.

## 6. Findings about the compiler, and questions for you

1. **A count of occurrences has 20 bits** [R] [T].
   `nominal/name_occurrences.ml` 94 packs the three counts of one
   name into one integer, and lines 105-116 assert that each is at
   most 0xfffff. A run confirms it: a record united with itself
   returns 19 times and stops with `Assert_failure` at the 20th, in
   the compiler and in the text. Each law that needs a union to
   return has the bound as a premise.
2. **QUESTION. Two lines compare a kind with OCaml's library
   compare** [R]. `kinds/flambda_kind.ml` 859 is
   `let compare = Stdlib.compare` for a subkind. A subkind can hold
   a set and a map (lines 606-607). Two subkinds whose sets and
   maps have the same contents can compare unequal, because the
   trees can have two shapes (a control:
   `tmp/TL/night/patricia/r2/study-trees/`). The compiler's own
   `equal` of a subkind is this compare (line 861).
   `terms/flambda_primitive.ml` 2311 calls `Array_set_kind.compare`
   on the second parts of two `Write_offset`. That function is
   `Stdlib.compare` (line 326) and is polymorphic inside the file;
   the second part of a `Write_offset` is a
   `Flambda_kind.With_subkind.t` (line 2224), not an array set
   kind. So this line too compares a kind by its representation.
   Does line 2311 change to `With_subkind.compare`, and line 859 to
   a compare of the set and the map? Until your answer the tool
   writes no text for the two.
3. **The fast paths of the Patricia maps** [R]. `union_shared`,
   `diff_shared`, `equal` and `compare` (`patricia_tree.ml` 835,
   841, 1574, 1596) answer at once where the two arguments are one
   object. The texts take the slow branch. The two agree only where
   the callback has the property that the interface assumes. No
   sealed folder names `union_shared` or `diff_shared`; a table of
   every caller is owed by the tool.
4. **`check_no_duplicates` does not check that the variables
   differ** [R] [T]. Where the invariant checks are on,
   `bound_parameters.ml` 84-90 tests that the set of the parameters
   has as many members as the list. The set's compare reads the
   variable, then the kind, then the debug uid. So two parameters
   with one variable and two kinds pass. A run confirms it
   (`tmp/X5/WORLDS-ON-THE-SECOND-NAME-5.md`): with the checks on,
   `Bound_parameters.create` answered a list with one variable
   twice, at two kinds, on 70 calls, in the compiler and in the
   text (the first such row: Value and Naked_immediate). The second
   parameter was made by `Bound_parameter.with_kind`. Our law of
   the opening keeps "the variables are distinct" as a premise.
5. **The compiler has no function "the free names of a term"** [R].
   `Expr_builder.create_let` computes them in the accumulator on
   the way up. The names that the tree records also hold the
   variables of an allocation mode and of the mode of the return of
   a call; the reading drops those. So a law says "covers", not
   "is equal to".
6. **PROPOSAL, from number 3's list, still open.** The export of a
   `.cmx` rests on a write that `Name_abstraction`'s `descr` makes
   (`nominal/name_abstraction.ml` 65-74). In an earlier run of the
   harness the extracted text wrote nothing, and 10 of 1559 inputs
   then differed. The tree of today takes the compiler's own type
   and `descr` in the extracted build, as a trusted claim. The
   proposal: the export makes each code's renamings empty by a
   function that answers the code.
7. **The start state of the tests is not the state at the entry of
   Simplify** [R]. Closure conversion makes names before
   `flambda2.ml` 212 calls Simplify. So every theorem about
   Simplify begins from "a state in order", and "closure conversion
   leaves a state in order" is owed by a later theorem.
8. **For the day inlining is on** [R]. Our condition on a term
   asks that a delayed renaming sends a continuation to one of the
   same sort. That is false of a term that an inlining run returns
   (`simplify_shared/inlining_helpers.ml` 24-29 puts the caller's
   continuations in the place of the function's). The condition
   needs another form then.

## 7. What the theorems do not state

- Nothing about a term with a recursive `Let_cont`, a call that the
  model does not read (a C call, a direct call of tupled code, a
  call with a list of code ids), or a region primitive.
- The bridge drops the map of the counts of a `Let` and of the
  parameters of a handler. `to_cmm` reads that map. A statement
  that each returned `Let` has its counts is in work, not proved.
- Nothing about a unit that loads the code of another unit.
- The premise of the opening on the translators is about every
  leaf form at once. A translator that reads a `Switch` cannot meet
  it today: the tree's renaming of a `Switch` stops with a fatal
  error. So the laws of the opening that the first theorem loads
  (over edition 2 of the bridge) are about bodies made of `Let`s
  that end in `Invalid` or in an `Apply_cont`. The opening over
  edition 3 is also about a body that holds a `Let_cont` that is
  not recursive.
- The reading of a call takes the reader of an arity as an
  argument, because the tree declares `Flambda_arity`. A wrong
  reader gives a reading that the model rejects. No theorem that is
  called a result has a call.
- A plain member of a Patricia map that runs on fuel (`find_opt`,
  `mem`, `cardinal`, `bindings`) has an unknown value in Rocq where
  its computation does not end well. Under `map_ok` each proof
  first shows that it ends.
- `Print Assumptions` lists what the Rocq proof rests on. To carry
  a law to the extracted OCaml one also needs the lemma of each
  site of `==` on its path; for the maps they are stated and open.
- The place of a failed `assert` and the text of a fatal error are
  not kept. `Misc.fatal_error`'s printing is a declared function.

## 8. Choices since number 3 (each can be overturned)

- **100.** A compare that a functor asks to be no computation is a
  plain function that answers a declared value where the compiler
  stops (`Static_const.compare`). Each statement that uses it has
  the premise under which the compiler does not stop.
- **101, 102.** The bridge and the rule of the named translator
  (section 3).
- **103.** The base of the first theorem is `R4/terms-3/` until
  that theorem stands.
- **Hand rows.** `Flambda2_types.kind` and
  `Typing_env.machine_width` become plain functions by hand rows in
  the next cut; the extraction keeps the compiler's functions.

## 9. Corrections to number 3

- "I read every file whole" was true of number 2. For number 3 I
  read the writer's result and its diffs, not every file whole.
- Section 1, `Table_by_int_id.v` "whole": instances with valid
  flags only; `export` takes a fold; the details of `Hashtbl` are
  not there.
- Choice 2, sets and maps "are right up to elements": they are
  taken up to elements; the obligations are open.
- Choice 6: `identifiers/field.ml` 158 is filled when the module
  starts and also later (lines 160, 191-195, 201, 203).
- The hand base of number 3 is a record now. No proof of today
  loads it.

## 10. The words of this page

- **The tree:** one fixed folder of Rocq definitions that the tool
  wrote from the compiler's files. The bridge, the readers and the
  hand terms are still written by hand.
- **A text:** the Rocq definition that the tool wrote for one
  definition of the compiler. **Declared:** a name with a type and
  no definition.
- **Sealed:** built again from nothing by another session, with the
  sums of its files in a table. A seal shows that the proofs
  compile; it does not show that a statement is the right one.
- **The model:** the Rocq semantics of Flambda 2 that existed before
  the port. **The reading:** the partial function from a term of
  the port to a term of the model.
- **Plain:** a Rocq function with no state. **Fuel:** the bound on
  the steps of a Rocq run; "returns" means that from some fuel on
  the run gives a value.
- **The frame:** the part of the lead's proof at the entry and the
  exit of Simplify. **A state in order:** the invariant of the
  tables and counters of the names; it is not every invariant of
  the compiler's state.
- **Covers:** each free variable of the model's term is among the
  names that the compiler recorded. **Has its counts:** the counts
  stored in a `Let` are the numbers of occurrences in its body.
