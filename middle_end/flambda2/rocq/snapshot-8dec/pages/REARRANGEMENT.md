# The rearrangement of the port of Simplify: plan and state

This file tracks the rearrangement that the owner ordered on 7 December
2026. The orchestrator keeps it. Each change of state gets a line in the
log at the end. Facts are of the tip 7b28bc2157 unless a line says
otherwise.

## 1. The order

The owner's words (7 December, about 12:55 UTC):

> ok let's make a new file to track these rearrangements, and stop work
> on the existing proof structure until we have rearranged. Then let's
> try incrementally fixing things carefully. Perhaps we should start
> with numbers, identifers and the term language. The files dealing with
> numbers can surely be encoded in Rocq, and hopefully the identifiers
> too, although something needs doing about the hash-consing scheme.
> Unsure about that. The term language and its binders should hopefully
> be ok? I don't think the down_to_up PR is ready yet but I will check

## 2. Why

The port of Simplify has a Rocq text for the files of Simplify itself.
Most modules that those texts call are declared only: each of their
functions is a `Parameter` of Rocq, a name with no body. The
theorem for the term `let id` assumes 5866 such names (the lead's
sealed list). 2911 of them are in 126 modules with no text. The largest
are `Numeric_types` (922), `Flambda2_types` (222), `Flambda` (153),
`Target_ocaml_int` (142), `Targetint_32_64` (122), `Code_id` (100) and
`Name` (98).

Rocq knows nothing of a name with no body. So each fact that a proof
needs about one is a premise. Of the 164 premise lines of that theorem,
118 name a declared module themselves, and 150 do when the definitions
that many lines share are counted (the lead's table, section 8).

The rearrangement gives bodies to the declared modules, from the bottom
up. A fact about a module with a body is a lemma or it is false. It is
no longer a premise.

## 3. The rule while the rearrangement runs

1. Work on the existing proof structure has stopped. No new theorem, no
   fix of a false or open premise line, no new reading of a declared
   function, no trial commit. This covers `simplify/against_model/`
   (784 files, 1393 theorems at the tip) and all scratch work for the
   term `let id`.
2. Everything is kept. The landed proofs stay as records. Scratch work
   is sealed where it stood.
3. A step of the rearrangement is tried in scratch first. The owner
   sees the encoding before it lands.
4. No agent pushes. No commit lands without the owner's word.
5. Open point: must the 1393 landed theorems still compile after each
   step? See question Q1.

## 4. The measures

Each step reports these, before and after:

- M1: the number of `Parameter` lines in `simplify/decl/` (9037 in 206
  files today, by `grep -rc "^ *Parameter "`).
- M2: the number of names that the theorem for `let id` assumes (5866
  today). This can be measured only while that theorem compiles.
- M3: for each new text, a comparison with the compiler. The tester
  runs the extracted OCaml and the compiler's own module on the same
  inputs.
- M4: what Rocq itself can compute with the new text (`vm_compute`).
  The aim at the end: Rocq computes `Simplify.run` on a small term.

## 5. The steps

State is one of: not started, study, proposal with the owner, in work,
landed.

| Step | What                                         | State       |
|------|----------------------------------------------|-------------|
| 0    | The base: integers, the state, references    | in work     |
| 1    | Numbers                                      | in work     |
| 2    | Identifiers and the hash-consing scheme      | decided     |
| 3    | The term language and its binders            | decided     |
| 4    | Kinds and primitives                         | not started |
| 5    | `Name_occurrences`, bound names, small files | not started |
| 6    | The types library behind one interface       | study       |
| 7    | The texts call each other (decisions 2, 3)   | not started |
| 8    | One recursive group for `simplify_*_expr`    | trial       |
| 9    | The `down_to_up` change in the compiler      | the owner   |

Steps 6 to 9 are those of my answer of 7 December. They are not ordered
yet. "proposal" means: the study is in, and the proposal of section 5a
waits for the owner. The texts under "Step 0" to "Step 3" below are what
I wrote before the studies; section 5a is newer where they differ.

## 5a. The proposals after the studies (7 December)

Three studies are sealed. I read each whole.

- Steps 0 and 2: `tmp/ARCH/rearr/BASE-AND-IDS-1.md` (the architect;
  sha256 de0a328c...), with a trial `tmp/ARCH/rearr/trial/`.
- Step 1: `tmp/TL/rearr/numbers/NUMBERS-STUDY-2.md` (the lead of the
  tool; sha256 0c27f2dd...), with a trial
  `tmp/TL/rearr/numbers/trial/core/Numbers_core.v` (448 lines).
- Step 3: `tmp/PLAN/rearr/terms/TERMS-STUDY-1.md` (the planner; sha256
  dc58caca...). Nothing was compiled for it.

### Step 0, the proposal

- P0-1. OCaml's `int` is Rocq's primitive 63-bit integer in every new
  body. It comes in as a new type beside today's `int := Z`. So no
  landed theorem breaks. Where a new body meets an old text, a small
  file gives the old declared name, defined from the new body.
- P0-2. The state is a record of two parts. `ids` is described: one
  field for each table and each counter of names. `rest` stays a
  `Parameter`. A global `ref` becomes a named field; no general heap.
- P0-3. One definition says when the tables and counters are in order
  (each stamp in a table is below its counter, and so on). Each maker
  of a name keeps it, by a lemma. "The maker answers a new name" then
  follows; it was a premise before, and false at a free start.

To know: `Print Assumptions` of a lemma on primitive integers lists
Rocq's primitive operations and the library's specifications of them.
Such a lemma is not "closed under the global context".

### Step 1, the proposal

- P1-1. The number modules are pure functions, not in the port's
  monad. They use no state. Where the compiler stops with a fatal
  error, the function answers a value that says so.
- P1-2. `Int32` and `Int64` are integers of `Z` that wrap. In the
  extracted code each is OCaml's own function.
- P1-3. The sets and maps. Of the 2008 `Parameter` lines of the three
  declared number modules, 1790 are sets, maps and pairs that
  `Container_types.Make` and `Pair` make; 218 are the files' own. That
  functor is OCaml's `Set.Make` and `Map.Make` with additions. Choice:
  (a) one Rocq functor for the port, with sorted lists; (b) the text
  of OCaml's `set.ml` and `map.ml` by the tool, exact also in the
  shape of the trees (2200 lines); (c) declared with laws. The study
  recommends (a). THE OWNER CHOSE (b) (section 7).
- P1-4. Floats: 64 bits by Rocq's primitive floats; 32 bits stay
  declared at first. Vectors are lists of `int64`. Printing and
  `Hashtbl.hash` stay declared.
- P1-5. The tool refuses six of the seven files today, five of them
  for a functor. It needs five changes (functors; pure modules;
  constants of `int32` and `int64`; values named `<=` and the like;
  externals).
- The order: the base (`Int32`, `Int64`, the functor of P1-3);
  `or_infinity.ml`; `targetint_32_64.ml`; the integers of
  `numeric_types.ml`; `one_bit_fewer.ml`; `target_ocaml_int.ml`;
  `vector_types.ml`; the floats.

The trial: the integer core by hand compiles. Rocq computes that the
greatest integer of 31 bits plus one is the least. `Print Assumptions`
says "Closed under the global context". The extracted OCaml prints the
same values on nine terms.

### Step 2, the proposal

- P2-1. Choice (A) with an addition (D). The hash is one declared pure
  function with no law. `table_by_int_id.ml` and `int_ids.ml` get
  texts over it. Every theorem holds for any hash. To compute, Rocq
  takes the stamp of a name as its hash.
- P2-2. (B) is an instance of (A) and can come later (400 to 600 lines
  and a test, by the architect's estimate). (C) is a change of the
  compiler for the owner to judge. It needs no change of the `.cmx`
  format. For the proofs it adds little over (A).

To know: the order of names stays visible in Simplify's result under
every choice. A walk over a set or a map of names goes in the signed
order of the integers. The architect's search finds 82 places under
`simplify/` that read such a set or map in order. So a theorem must
hold at every order of names.

The tester's first results (its runs; the page is to come). The corpus
is the 1021 `.fl` files of `middle_end/flambda2/tests`.

- The integers of names are the same from run to run and in two
  builds. The seed is the first draw of OCaml's default generator.
- The seed enters only the hash of a variable. Through the variables
  it reaches the integers of the simples with a coercion.
- With three other seeds, at the default flags: no unit differs beyond
  the names; 3 to 5 units differ in the stamps of names only. In the
  one unit traced, the join of the CSE equations at a continuation
  makes one more fresh variable or not, by the order of a map.
- At `-O3`, with two other seeds: 9 and 10 more units differ, only in
  the order in which the equations of result types are printed.

The trial: `Id`, `add` and `find` of `table_by_int_id.ml` on primitive
integers over an abstract hash compile. Three lemmas are proved: `find`
after `add`; `add` twice gives the same integer; the search loop does
not run out of fuel.

### Step 3, the proposal

- P3-1. An abstraction keeps its three fields as data, and the text
  never writes them. It is the compiler's text without three lines.
  Two facts justify it, each proved once. Limit: after a call of
  `descr`, the result agrees up to the fresh names only.
- P3-2. Physical equality stays, over one declared function with one
  law: where it answers true, the two values are equal.
- P3-3. Step 3 can be written before step 2 is decided. It needs two
  functions (`Variable.rename`, `Continuation.rename`) and one fact:
  the name returned is new.
- P3-4. The model's term language stays what the theorems about
  meaning speak of. The compiler's term gets its own text. One defined
  partial function reads a compiler term into a model term. Today that
  reading is a parameter of each theorem.
- `name_occurrences.ml` (1243 lines) is needed by every `free_names`
  of step 3. It moves from step 5 to before step 3, or those functions
  stay declared for now.

For step 8: the body that `pattern_match` gives is a renamed term, not
a part of the term. A Rocq function that walks a term through it needs
a size that renaming keeps, or fuel.

### Step 0. The base of the port

Found while I prepared step 1 (read by me in
`simplify/monad/real/Port_monad.v`). Steps 1 to 3 cannot be exact
without it.

- `int` is Rocq's `Z`. The file says: "OCaml's integers wrap at 63 bits
  and Rocq's do not." So the port's `x + y` is not OCaml's when the sum
  overflows. Every number module is built on `int`.
- `ocaml_state` is a `Parameter`. The counters and the tables of
  `Int_ids` are inside it, and nothing is stated of them.
- `ref`, `Lazy.t`, arrays, the polymorphic comparisons and physical
  equality are `Parameter`s.

Choices for `int`:

- (i) Rocq's primitive 63-bit integers (`Sint63`). They have the same
  width as OCaml's `int` on a 64-bit machine. Rocq computes with them
  at machine speed, and extraction maps them to OCaml's `int`. Their
  laws are in Rocq's library. The cost: every text of the port and
  every landed proof that uses `Z` on an `int` changes.
- (ii) Keep `Z`, and wrap after each operation by a defined function.
  It is slower in Rocq, and the wrap is in each text.
- (iii) Keep `Z` with no wrap, with a stated limit: results hold while
  no `int` overflows. This is today's state. It is not exact.

### Step 1. Numbers

The compiler's files (`middle_end/flambda2/numbers/`): `numeric_types.ml`
(402 lines), `one_bit_fewer.ml` (244), `or_infinity.ml` (38),
`targetint_32_64.ml` (395), `target_ocaml_int.ml` (632),
`vector_types.ml` (155), `floats/float32.ml` (68, with 367 lines of C).

In the port today: `decl/Numeric_types.v` (1647 `Parameter` lines),
`decl/Target_ocaml_int.v` (189), `decl/Targetint_32_64.v` (172). The
text `Number_adjuncts.v` is built on them.

What the files need from outside (by `grep`, read by me):

- OCaml's `Int32`, `Int64`, `Nativeint` and their `%bswap` primitives:
  integers that wrap at 32 and 64 bits. A definition in Rocq is direct.
- `Hashtbl.hash` in ten places. It is a C function. See step 2.
- Floats. Rocq has primitive 64-bit floats with a specification
  (`PrimFloat`, `SpecFloat`). The 32-bit floats are C stubs in the
  compiler. They need a definition by `SpecFloat` at 24 bits, or they
  stay declared.
- Sets and maps (`Container_types.Make`), and printing.

Proposal: integers first (`Target_ocaml_int`, `Targetint_32_64`,
`One_bit_fewer`, `Or_infinity`, the integer parts of `Numeric_types`).
Then vectors, which are bit patterns. Then floats. Printing stays
declared.

### Step 2. Identifiers and the hash-consing scheme

The compiler's files (`middle_end/flambda2/identifiers/`): `int_ids.ml`
(1083 lines) and 18 smaller files. Under them:
`algorithms/table_by_int_id.ml` (127 lines).

What the scheme does (read by me in those two files):

- A variable, a symbol, a constant, a code id or a `Simple` is an
  integer. Its top three bits say which sort it is.
- The integer comes from a hash of the data: `Id.create (E.hash elt)
  E.flags`. When another element has that integer, the next free one is
  taken.
- The data is in five global hash tables (`grand_table_of_variables`
  and four more), each in a `ref`.
- The hash is made with `Hashtbl.hash` and with a seed that is
  `Random.bits ()` at the start of the program (`int_ids.ml`, line 17).
- A new variable or code id gets a stamp from a global counter, and
  the stamp is part of its data.
- Equality and order of two names are those of the integers. So the
  sets and maps of names are in the order of the hashes.

What is hard for Rocq:

- H-a. The tables and counters are global state that changes. They
  must be parts of a described state (step 0).
- H-b. `Hashtbl.hash` is C code over OCaml's memory layout. To get the
  compiler's integers in Rocq, that function must be defined in Rocq.
- H-c. The order of names, and so the order in which Simplify walks a
  set or a map, depends on the hash. A result can depend on it.
- H-d. The search for a free integer is a loop. Rocq needs a reason
  why it ends.

Choices (the owner decides; a study is ordered):

- (A) The hash stays one declared pure function. The texts of
  `table_by_int_id.ml` and `int_ids.ml` are written in Rocq over it.
  Every theorem holds for any hash function, so also for the real
  one. To compute in Rocq, any simple hash is given. The result then
  agrees with the compiler's up to the choice of the integers. No
  change of the compiler.
- (B) `Hashtbl.hash` is defined in Rocq for the shapes of data that
  are hashed, and the seed is fixed. Rocq then computes the compiler's
  own integers. Much work, and tied to OCaml's runtime.
- (C) The compiler changes: a name's integer comes from a counter, and
  the tables stay only to find equal constants. The order of names is
  then the order of creation. The integer of a name does not cross a
  `.cmx` file: `import` reads the data from the file's table and adds
  it to the table of the running compiler again (`int_ids.ml`, lines
  465, 554, 638, 960; found by the architect, read by me). So (C) may
  need no change of the `.cmx` format. The study will say.

My judgement before the study: (A) first. It needs no change of the
compiler, and (B) can be added later without a change of the texts.

First findings of the architect (its reading; the page follows):

- The scheme has seven tables, not five: `continuation.ml` and
  `field.ml` have one each. More global counters are in `slot.ml`,
  `symbol.ml`, `apply_cont_rewrite_id.ml`, `named_rewrite_id.ml` and
  `inlined_debuginfo.ml`.
- `Z` with no wrap is wrong for the names, not only at an overflow. A
  code id has the flags 4, and `4 lsl 60` is the sign bit of a 63-bit
  integer. So code ids are negative in OCaml and positive in `Z`, and
  the order of names differs.
- The data that is hashed is plain: integers, strings, tuples and
  lists of them. No closure and no cycle.
- No call of `Random.self_init` was found, so the seed is one fixed
  number for a given binary (not checked by a run; the tester
  measures it).
- The search loop ends within the size of the table plus one steps.

### Step 3. The term language and its binders

The compiler's files: `terms/flambda.ml` (1728 lines),
`nominal/name_abstraction.ml` (168), `nominal/renaming.ml` (383),
`nominal/permutation.ml` (118), `nominal/bindable.ml`, and the bound
names (`bound_identifiers/`).

In the port today: `decl/Flambda.v` (155 `Parameter` lines). The model
has its own term language (`rocq/terms/`) and a library of binders
(`rocq/nominal/`). They are not the compiler's text.

What I read in the source:

- An abstraction is a record of three mutable fields: the bound names,
  the term, and a renaming that waits (`name_abstraction.ml`, lines 48
  to 52).
- `descr` applies the waiting renaming and writes the result back into
  the three fields. The free names, the ids for export and the
  printing go through it.
- `pattern_match` writes nothing. It gives the body under new names.
  New names come from the counters of step 2.
- The planner's first reading of `flambda.ml`: no mutable field, no
  laziness, no recursive module; 21 uses of physical equality, 2 local
  references, 20 first-class modules; about 470 of its 1728 lines
  print. Symbols and code ids are never renamed by a binder.

So the term language needs steps 0 and 2. The writes of `descr` change
no result that a caller can see. Rocq cannot know that by itself. A
choice is needed: the text hides those writes by a stated rule, or the
text keeps them in the state. A study is ordered.

## 6. How a step is done

1. Study: an inventory of the files, what they need from outside, what
   the tool that writes Rocq from the compiler's typed trees can do
   with them, and a proposal with its choices.
2. A small trial in scratch that compiles, with the measures M3 and M4.
3. The owner reads the encoding and decides.
4. The step is made whole in scratch, with the gates.
5. It lands at the owner's word, with a line in the log here.

## 7. Questions for the owner

THE OWNER's ANSWER to A1 to A6 (7 December, in the orchestrator's
session): "yes to all" of the above list I think.

So: A1 yes; A2 yes; A4 yes; A5 yes; A6 yes. A3: I first read his yes as
(a). HE THEN CHANGED IT (his words): "ah sorry for 3 maybe we should do
3(b) in fact?" SO A3 IS (b): the text of OCaml's `set.ml` and `map.ml`
by the tool, exact also in the shape of the trees.

"decided" in the table of section 5 means: the way is decided, and the
work waits for the steps under it. The work is in scratch. The owner
reads an encoding before it lands.

After the studies the questions were these. Each has my proposal; "yes"
to all six is one answer.

- A1. Step 0: P0-1, P0-2 and P0-3 as written? (This answers Q1 and Q2
  below: no landed theorem breaks, and `int` is the primitive integer
  in new bodies.)
- A2. Step 1: pure number modules (P1-1)?
- A3. Step 1: the sets and maps: (a) sorted lists, (b) OCaml's own
  text, or (c) declared with laws (P1-3)?
- A4. Step 2: (A) with (D) (P2-1)?
- A5. Step 3: P3-1 to P3-4 as written?
- A6. May the tool be changed in scratch for P1-5, and the number
  texts be made by it there, before you read an encoding?

The questions as I wrote them before the studies:

- Q1. May a step break the landed 1393 theorems of
  `simplify/against_model/`? If they must still compile, each step
  must keep the old declared names beside the new bodies. That costs
  time at each step. If they may break, they are set aside as records
  and mended or dropped at the end.
- Q2. `int`: choice (i), (ii) or (iii) of step 0.
- Q3. The hash-consing scheme: (A), (B) or (C) of step 2.
- Q4. Where this file lives. It is in the team's scratch now. It can
  land at `middle_end/flambda2/rocq/simplify/REARRANGEMENT.md`.

## 8. Sources

- The lead's table of the 164 premise lines by declared module:
  `simplify-port/lead/audit/PREMISES-BY-DECLARED-MODULE-1.tsv` (sha256
  f2e193b5...). 109 declared modules; 42 have a text, 2 in part, 65
  none. 46 of the 164 lines name no declared module.
- The architect's page on why the port is harder:
  `tmp/ARCH/WHY-THE-PORT-IS-HARDER-1.md`.
- The gate at the tip: `simplify-port/lead/gates/CKFG-6.txt`.

Paths are under the team's scratch folder
`TEAM-FOLDER/`.

## 9. Log

- 7 Dec, between 13:04 and 13:06 UTC: the stop order went to the lead.
- 7 Dec: this file was made. Studies for steps 0 to 3 were ordered.
- 7 Dec, 13:15 UTC: CORRECTION in step 3 (found by the planner, checked
  by me in `name_abstraction.ml`): `descr` writes the three fields;
  `pattern_match` does not. The first text here said that reading
  writes back, with no difference between the two.
- 7 Dec, 13:17 UTC: CORRECTION in step 2, choice (C) (found by the
  architect, checked by me in `int_ids.ml`): the integer of a name does
  not cross a `.cmx` file. The first text here said that (C) touches
  the `.cmx` files. The architect's first findings were added.
- 7 Dec, 13:29 UTC: the three studies are sealed and read by me. Section
  5a and the questions A1 to A6 were added. Steps 0 to 3 are at
  "proposal". The tester's two measurements are not in yet.
- 7 Dec, 13:34 UTC: the tester's first results on the order of names were
  added to the proposal of step 2.
- 7 Dec, 13:58 UTC: the owner answered "yes to all" to A1 to A6. Steps 0
  and 1 are in work in scratch; the ways of steps 2 and 3 are decided.
- 7 Dec, 14:15 UTC: the owner changed A3 to (b): the sets and maps are the
  text of OCaml's `set.ml` and `map.ml` by the tool. The lead of the
  tool and the tester are told; work on the sorted lists has stopped.
- 7 Dec, 14:25 UTC: the owner's idea: switch some optimisations off for a
  time, CSE first, "whilst we deal with the proof of the surrounding
  code"; and then: "Having a flag to disable Flambda CSE entirely would
  be fine". No flag turns CSE off as a whole today. The compiler-fixes
  worker makes the flag (default on) as one commit on its branch. The
  planner studies which other parts of Simplify can be switched off.
- 7 Dec, 14:32 UTC: the planner's study of switching parts of Simplify
  off is sealed: `tmp/PLAN/rearr/switch-off/SWITCH-OFF-STUDY-1.md`
  (sha256 bb565945...). The compiler with no `-O` flag already has the
  join at two or more uses, match-in-match, the lifting and the
  specialisation of continuations and result types off. The proposal:
  that compiler, with inlining off by an existing flag, a loader that
  answers "none", and six flags that do not exist yet (CSE, being
  added; the unboxing of parameters; mutable unboxing; the merging of
  switch arms with shortcuts; reification; loopify). It waits for the
  owner.
- 7 Dec, 14:32 UTC: the owner's word on step 6: work on the types
  library "could start ... in the background"; the way is "a formal
  contract that describes what is expected of the types by Simplify
  (this is actually the intention of flambda2_types.mli in the compiler
  code)", and then to show that the typing code matches lemmas and
  theorems that describe the contract. The planner makes the plan and
  the first draft of the contract.
- 7 Dec, 16:33 UTC: two more answers of the owner on step 1 (his words):
  "you can refactor numeric_types.mli to directly have the signature
  written out, that's ok. (a) looks ok w.r.t. machine width yes". So:
  (1) `Target_ocaml_int.compare`, which stops on two machine widths,
  is given to the functor of sets and maps through a function of the
  kit that gives a value where it stops; each lemma on such a set
  takes the premise "one machine width". (2) The compiler's
  `numeric_types.mli` gets the signatures of its `Int32` and `Int64`
  written out, as one commit on the branch of compiler fixes, so that
  the extracted text compiles under it.
- 7 Dec: state of the day. Step 0: the base file for `int`, the state
  record, `table_by_int_id.ml` and the first makers compile, with a
  page for the owner (`tmp/ARCH/rearr/base/`); the port's whole build
  passes over the record where nothing of `decl/` changes; the proofs'
  part over the landed theorems runs. Step 1: the tool writes
  `set.ml`, `map.ml`, `container_types.ml` and the integer files but
  `target_ocaml_int.ml`; the tester finds no disagreement with the
  compiler (471 rows; the shape of the trees is compared). The flag
  `-no-flambda2-cse` exists on the branch of compiler fixes.
- 7 Dec, 16:58 UTC: the owner's answers on the places that go by the
  order of names (his words): "For 1, 2, 3 above ("For your word"), all
  ok. For 4, I'm unsure, that sounds like something we should record
  maybe? For 5, do whatever gets us further down the road quickest".
  So: the root change (integers of names from a counter) is tried on a
  branch of its own with measurements; the 5 lines for the `.cmx` file
  and the one change for the printers of debug dumps are made on the
  branch of compiler fixes; the place of row 12 is recorded and not
  fixed. MY DECISION on point 5: the rearrangement goes on a new line
  that starts from the tip 7b28bc2157 with the compiler fixes in it,
  so that the texts are made from the fixed compiler with its flags.
  The branch `flambda2-rocq-semantics` stays at 7b28bc2157, where
  every proof compiles. A trial of that line is ordered first: the
  fixes brought onto the tip in a scratch branch, the compiler built
  and tested there; then the texts that follow changed compiler files
  made again, and a count of the landed proofs that no longer compile.
- 7 Dec, about 17:00 UTC: the owner's rule on models (his words):
  "ensure that appropriate agents are being used at all times. Fable for
  coordination, design, and hard coding/proof. Opus for easier things. …
  Astra to review for complicated things. Opus can probably review easy
  things." What was found: the Rocq files of the base (step 0) were
  written by a worker on Opus and read by nobody stronger; the compiler
  fixes were written on Opus (each was reviewed by Astra); no review by
  Astra of today's Rocq work existed. What changed: a writer on Fable
  has the root change and the hard compiler fixes, and the worker on
  Opus keeps the branch (it lands and checks); hard proofs under the
  architect are written on Fable; Astra reviews the base (a fresh
  session), the draft of the types contract, and the numbers when their
  folder is sealed; the architect reads the base's texts whole itself.
- 7 Dec, 17:12 UTC: the owner's answers (his words): "yes just add
  flags as you need to disable optimizations, keeping changes neatly on
  a branch as a sequence of commits so they can be used later, likewise
  for remediations to problems where the compiler depends on the order
  of variable/etc stamps; (iii) and (iv) I will have to think about
  later, make a sensible decision for now". So: the five other switch-
  off flags are ordered on the branch of compiler fixes, one commit
  each, and afterwards a second branch with the same tree in which every
  commit builds by itself. (iii) was his reading of the base encoding:
  MY DECISION is that the form of the encoding is the working form and
  steps 1 and 2 go on; a text goes onto the rearrangement's line only
  when a review by Astra is answered, a session on Fable has read it
  whole against the compiler, the tester's comparison shows no
  disagreement, and the page for the owner lists the choices that he has
  not read. (iv) was the rule `make assumptions`: MY DECISION is that
  the integrator mends it now as one commit in scratch, to be the first
  commit of the rearrangement's line. The three questions of the types
  contract are not answered.
- 7 Dec: the state record breaks no landed theorem (the deputy's
  trial; not the full gate): over the port built with the record, all
  1393 theorems against the model compile, with the same names and the
  same kinds as at the tip; 807 of them now rest on the record's names
  in place of the old ones. A second trial, with the declared files
  mended by the tools, builds; four extracted files change in how one
  type's path is printed, which the gate would refuse: for the architect
  and the tool lead.
- 7 Dec, evening: the encoding of `==` is decided again, by me for now
  (the owner can overturn it; he said "phys_equal is problematic to deal
  with"). A review by Astra showed that `==` declared as a pure
  function, even with its one law, lets Rocq prove what OCaml breaks on
  two copies of one record. The new way: in a pure text there is no
  `==`; a kit form `shortcut` has the slow branch as its Rocq value and
  is extracted to the test; a lemma for each site says that the fast
  branch equals the slow one, and a gate counts the sites, proved and
  open. In texts in the monad the test stays as landed. Four sites found
  so far are not short cuts (`continuation_uses_env.ml` 131,
  `rebuilt_static_const.ml` 503, `coercion0.ml` 67, `patricia_tree.ml`
  2266): they stay declared in the monad until the owner says whether
  the compiler changes there. This replaces "one declared function with
  one law" of the morning.
- 7 Dec, evening: the owner's words on the join: "Just use
  -flambda2-join-sharing structural for now, you can make that the
  default on your branch. I forgot to say: you should only model the
  n-way join in the types contract. The binary join is deprecated, even
  if it is the default." So: one commit on the branch of compiler fixes
  makes the structural sharing the default; the rearrangement states its
  theorems at `-flambda2-join-algorithm n-way` with structural sharing
  (my decision that follows); nothing is ported or proved for the binary
  meet and join; the plan of the types contract gets a number 3 for the
  n-way files, and the study of the smallest Simplify a number 3. On the
  sites of `==` that are not short cuts he said: "The above 4 views
  sound ok, it doesn't matter if the continuation_uses_env check is
  slightly different" and "don't wait for me to ok those lines though,
  just go with them and I can check later - add dashboard entries": the
  items PHYS-EQUAL-00 to 06 exist; the writer on Fable writes the
  changes at sites 1, 2 and 3 (for site 2: `disjoint_union` with `eq`
  required, and a second function with no `==` test for the calls that
  give no equality).
- 7 Dec, evening: the sets and maps made from OCaml's `Set` and `Map`
  are exact in Rocq up to their elements, by the owner's word ("'up to
  elements' for the sets seems clearly fine"). The lead of the tool had
  found, with a run, that at five places (`Set.filter`, `Set.map`,
  `Set.filter_map`, `Map.filter`, `union_shared`) the slow branch
  answers another tree with the same elements in the same order. This
  replaces "exact also in the shape of the trees" of the morning at
  those places. What it costs: each function of the interface is shown
  to answer related trees on related trees, counted by the gate. The
  extracted OCaml keeps the tests by `==` and is exact in shape.
- 7 Dec, 18:04 UTC: the owner left for the day (his words): "please
  make as much progress overnight - I'm hoping we can make substantially
  more progress than on previous days now. Don't forget work for the
  types part in the background, as that is largely independent. Once the
  basic modules are done like the sets and maps, the term language
  operations should probably be next, but use your judgement". The
  night's plan: four streams with queues, each led on Fable: (A) the
  port: the numbers sealed, then the identifiers on the new base, then
  the operations of the term language; (B) the types part in the
  background: the model as the first witness of the contract, the
  compiler's invariant written down, repairs of two known faults of the
  n-way meet, the laws run as tests against the compiler; (C) the
  compiler: the root change's record, the place of the n-way join, the
  sites of `==`, the printers, the flags, the default of the join's
  sharing; (D) the line of the rearrangement: the count of the merge
  trial, then the line made. Each leader writes a state file in
  `overnight-8dec/`.
- 7 Dec, evening: the line of the rearrangement is decided (my
  decision, on the lead's proposal `overnight-8dec/LINE-PROPOSAL-1.md`).
  A new branch `flambda2-rocq-rearrange`: the Rocq tip 7b28bc2157, the
  fix of the rule `assumptions`, one merge of the branch of compiler
  fixes at a stable tip, the three references of the types tests made
  again, and the skeleton of a new folder
  `middle_end/flambda2/rocq/port/`. The old port
  (`middle_end/flambda2/rocq/simplify/`, with the 1393 theorems) is
  parked: it stays on the line byte for byte and is not in the gate; its
  build is a run on demand. The reason, from the merge trial: with the
  compiler fixes merged, 3 of its 78 texts no longer compile, and 651 of
  the 1393 theorems are in proof files that no longer compile; 17 texts
  written by hand follow compiler files that the fixes change. The
  branch `flambda2-rocq-semantics` stays at 7b28bc2157, where everything
  compiles. The gate of the line: the compiler; the model; the parked
  folder unchanged; the new folder's build.

- 7 Dec, evening (the orchestrator's decisions after the owner left; each is on the dashboard or in a choices file). (1) INLINING: the tester found that "-flambda2-inline-max-depth 0" allows one level of inlining (the limit is ((depth + 1) * 10) - 1). The planner's studies and the dashboard item SWITCH-OFF said that this value switches inlining off; that was false; the item is corrected and the planner's correction is tmp/PLAN/rearr/switch-off/CORRECTION-1.md. Decision: the first theorems are about the compiler with no inlining at all; a sixth flag is ordered from the keeper; until it lands the tester's runs use the value -1. (2) THE REVIEW OF STEP 2 by Astra (tmp/R7/base-review/REVIEW-STEP-2-1.md) found no blocking fault and two wordings to mend. Decision: "the tables in order" is an invariant of histories of makers that returned; a run that ends in the fatal error "No ids left" is outside the theorems. (3) SEED 134374: the planner let B3 commit its own fix (52 lines in join_env.ml, over the keeper's rule of 30 lines) as the last commit of its branch, so that it can be dropped. I let that stand.

- 7 Dec, evening (the orchestrator's ruling on the join points). The flag -flambda2-join-points is separate from the choice of the join algorithm. With no -O flag it is off, and then a continuation with two uses or more gets no join of types at all. Ruling: the core of the first theorems has the join points off, set by name. The class of the Switch is proved there first. The class after it is the Switch with the join points on: there the n-way join with structural sharing works at every continuation with two uses, and the laws of the join in the types contract are owed. The tester sets the flag by name in every run.

- 7 Dec, evening (the orchestrator's ruling on the maps of names). The opening of a Let is proved in Rocq. It rests on four laws of renamings and permutations, and those are facts about the maps of names (the Patricia trees). Ruling: first, the maps and sets of names get interface statements, stated and not proved, kept as one counted list; the four laws are proved from that list over the tool's texts of permutation.ml and renaming.ml. In parallel, a proof job of its own proves that list about the tool's text of patricia_tree.ml.

- 7 Dec, late evening (the orchestrator's ruling on one more flag of the core). The flag -flambda2-debug-keep-invalid-handlers is on by default (driver/oxcaml_flags.ml, line 442 at aff9ef0b52). With it on, a handler whose code is Invalid is never treated as removable (simplify/rebuilt_expr.ml, lines 87 to 93). The lemmas of class (c) for a kept continuation are true only with it on (the lead's flow reader, by reading). Ruling: the core of the first theorems has this flag ON, BY NAME. The tester's runs "at the core's flags" pass the switch by name. The first class and number 1 of class (b) do not read it. A theorem with the flag off is a later class.

- 7 Dec, late evening (the orchestrator changes one ruling on the order of the compiler fixes). Three commits were to land after the stable tip: c80a475b5d (union_disjoint_domains names itself in its fatal error), 23f857ce13 (the test function valid of the Patricia trees refuses two kinds of ill-formed tree) and f07e4d594b (its tests). Each changes or tests `middle_end/flambda2/algorithms/patricia_tree.ml`, a file of the port's base, and the tool lead cuts every text once at the stable tip. New ruling: the stable tip includes the three. The base moves to the stable tip together with the trunk, so that every text cites the compiler's files at one commit.

- 7 Dec, late evening (the orchestrator's ruling on one more flag of the core). The flag -flambda2-match-in-match is off by default (driver/oxcaml_flags.ml, line 222 at ed45891ea1). With it on, the code of Let_cont can specialize a continuation, and one line of that code replaces a part of the accumulator in a way that the lemmas of class (c) do not allow (simplify/simplify_let_cont_expr.ml, lines 1266 to 1273; the lead's flow reader, by reading). Ruling: the core of the first theorems has -no-flambda2-match-in-match BY NAME. The tester's runs at the core's flags pass the switch by name. A theorem with match-in-match on is a later class.

- 8 Dec, just after midnight UTC (the orchestrator's ruling on the form of the fix of the n-way meet; nothing lands without the owner's word). The fault has three routes now: two shown on the compiler, a third computed in the Rocq model and not yet run on the compiler. The compiler writer's first fix (commit 5442d451fd on its own branch) is a fine rule: in the join that the meet calls, a variable that has a value in only some of the joined cases gets no type. It closes the first two routes and not the third, and the proof in the model does not cover it. The model's witness of the types contract has a join inside the meet that forgets (it answers the meet's environment as given), and that meet is proved sound. Ruling: the first candidate for the owner is the forgetful join inside the meet, on a branch of its own, with its measure on the standard library and on the compiler's own units. The fine rule is the second candidate, with the routes that it does not close.

- 8 Dec, about 01:25 UTC (my clock, by date -u): THE STABLE TIP OF THE COMPILER FIXES IS d61b54f41d on the branch `flambda2-compiler-fixes`. The whole testsuite passes on it (the keeper's count: 2797 passed, 222 skipped, 0 failed). The keeper's message `compiler-fixes/STABLE-TIP-MESSAGE.txt` lists the commits and each reference that changed. The line of the rearrangement, the base of the tool's texts and the tester's reruns are made from this commit. The fix of the n-way meet is not in it; it waits for the owner. A second branch, `flambda2-compiler-fixes-neat`, is ordered: the same tree as a tidy series of one commit for each topic.

- 8 Dec, about 02:13 UTC (my clock, by date -u): THE ORCHESTRATOR's RULINGS OF THE LATE NIGHT, one line each. Each was sent to its stream when it was made; the notes of the night have the times.
  1. THE FIX OF THE N-WAY MEET: THE ORDER OF THE CANDIDATES CHANGED after the compiler writer's measure. Candidate (i) is now the first: where the meet keeps one case, the level of that case is copied and nothing is joined; where it keeps two or more cases, the join forgets (commit 2747dc31d2 on the branch `flambda2-compiler-fixes-carried-one-case`). Candidate (ii) is "the join always forgets" (3e4caa128c). Candidate (iii) is the finer rule (5442d451fd). None is on the stable tip; the owner chooses. B6 proved in the Rocq model that the meet of candidate (i) is a witness of draft 17 of the types contract (`overnight-8dec/stream-b/b6/CUT-OR-FORGET-4.md`).
  2. THE READING OF TERMS, EDITIONS 8 AND 9. Edition 8: a Let that binds a variable of kind Rec_info reads to the reading of its body, where the variable occurs only in coercions and in expressions of recursion depth; a Simple with a coercion that changes a depth only reads to the Simple without it. Edition 9: a C call and a call that never returns each get a reading (the architect's `notes/EDITION-9-SPEC.txt`). The regions do NOT get a reading: that is the owner's open decision D37 of the model.
  3. THE STANDARD OF A LEMMA THAT WAITS FOR THE TOOL's TEXT: it must be true of EVERY accumulator that meets its premises, not only of every accumulator that a run reaches. Two sealed skeletons failed this standard (number 3 of the first class; number 1 of class (c)); they stand as records, and their successors come after an audit of every field of the records of the walk.
  4. THE FLAG -no-flambda2-result-types DOES NOT JOIN THE CORE. A run of the second tester showed that it does not change which calls Simplify marks as never returning.
  5. THE TREE OF THE TYPES CONTRACT IS THE STABLE TIP d61b54f41d. The tree that the contract cited before (80418caa52) holds a commit that was reverted after a review. Every sealed page of the types stream that rests on a run of the compiler gets a row in an errata table, and the runs are done again on the stable tip.
  6. THE COMPILER OF THE THEOREMS IS THE LINE's. The line (branch `flambda2-rocq-rearrange`) is the merge of the Rocq side with the stable tip, and the Rocq side has its own small changes of the compiler: two calls of a test observer in Simplify, Get_tag of a proved immediate made Invalid, five functions for printing in `flambda.ml`, and six files of the types library. Until the line's gate passes, every Rocq text stays cut at the stable tip. After the gate the tool's tree is made at the line's tip and the texts of those files are cut again. The first theorems take a named premise "no test observer is set".
  7. THE TEST types_difftest ON THE LINE. With the stable tip merged, the compiler and the model disagree in two groups of cases. Where the compiler now answers bottom as the model does, the checks are written as agreements. Where the compiler keeps the variables of the only case of a meet and the model does not, the model follows the compiler: the test runs the model with that choice on. The line is not held for it.

- 8 Dec 2026, after the restart of the host (written at 03:08 UTC by my date command): three more rulings of the orchestrator.
  1. THE MACHINE, FOR THE LINE ONLY. The build and the gate of the line may start where the one-minute load is under 28; every other long run keeps the limit of 16. The host has 64 processors, and my sampler showed that the restart was not from the team's memory. Until the line's build has its START row, no new run of 2 jobs or more gets a go.
  2. A DECLARED MEMBER OF ARITY 0 IS A PURE VALUE OF ITS DECLARED TYPE, in the build with state too. Only the declared members that are functions go under the judge's rule of the tool. In OCaml the module makes such a value once, when it is initialized, and every use gives that one value. A declared computation that is run at each use says something else. Where the value has mutable parts, the reference is one pure value, and what it refers to is a premise on the state at the start. The architect's condition: the kit must have a type for such a reference that no pure function can look into; where it has none, the member is left out with a mark.
  3. THE REVIEW OF `real-nominal/` (Astra, no blocking point) leaves the seal as it is. Its one point of wording is in an errata file beside the sealed folder, and the right words go into edition 8.
  4. THE CACHE WRITE OF `descr` IN name_abstraction.ml. The swap harness showed that the compiler rests on it: before a .cmx is written, the collection of the ids for export calls `descr`, which stores the renamed term and empties the delayed renaming; a later import composes its renaming with the stored one, and that composition stops the compiler where the stored one is not empty. Ruling: the Rocq text keeps no write, and the extracted build takes the compiler's own type and `descr` by extraction lines (a claim of the trust table). The first theorems are of one unit with no .cmx of another unit read, and of the term that Simplify returns; there no renaming has an import map, the composition is total, and the write changes no result but sharing. The statement that says so stays owed by the architect. Whether the compiler should stop resting on the write is a design point for the owner.
  5. THE MACHINE, FOR EVERY LONG RUN (this replaces point 1). A run of 2 jobs or more may start where the one-minute load is under 32 and the available memory is over 40 GB. At most three runs of 4 jobs are on at one time. The line's gate keeps the first place. The limit of 16 starved the long runs: the load stays above it from the single compiles of the proof writers, and the host has 64 processors and memory to spare.
  6. A CORRECTION OF POINT 5 (the orchestrator's error). The agents' group on the host has a quota of 16 processors; the number 64 is the host's. So at most two runs of 4 jobs are on at one time, the gate of the line counted as one. A long run that has the lead's word starts by the count of the long runs that are open and by the memory, not by the load, because the load counts the single compiles of the proof writers and a limit on it starved the long runs.
  7. THE LEAF READERS MOVE ONTO THE TOOL's TEXTS BEFORE EDITION 9. After edition 8 the reading of the primitives leaves the architect's hand-written types and stands on the tool's text of `flambda_primitive.ml`, the binary primitives first. Edition 9 (the C calls and the calls that never return) stays a specification until the first stage of that move is sealed. The first classes of theorems have no call; the real lemmas of Simplify over the tool's text need the readings of the primitives.
  8. THE LAWS OF THE STANDARD LIBRARY's SETS AND MAPS HAVE ONE OWNER: the architect's Part E (`rearr/std-maps/`). The Simplify proofs send their list of laws there and assign no writer of their own for them.
  9. CANDIDATE 3 OF THE FIX OF THE N-WAY MEET IS NOT A FIX. A program of the third route (B3's `r12.ml`) is compiled to a wrong value by it, as by the stable tip. Candidates 1 and 2 compile every program that is known right. Candidate 1 stays the first choice, and nothing lands without the owner's word.
  10. ONE WORLD FOR EVERY PROOF, AT THE LINE's TIP. During the night the proofs stood on three generations of the tool's texts (the architect's sealed folders, the Simplify lemmas, the first text of the primitives), and nineteen texts differ between two of them. The tool lead names one tree, cut at the line's tip 98737d9332, with its sums and a table of what differs from the earlier base. Every stream moves onto it once, and the sealed folders are built again on it. The seals of the night stay as records of the earlier base.

- 8 Dec 2026, early morning (written at 05:22 UTC by my date command): what the orchestrator ruled after two finds about the compiler.
  1. A SECOND FAULT OF THE COMPILER IS LOOKED FOR TONIGHT. A program with no attribute (B3's `bjoin_noattr.ml`, from the tester's `y1.ml`) prints wrong values with no message where it is compiled with -O3 alone. A build from nothing of the upstream base 4280b7f2a0 does the same, so no commit of this branch causes it. It needs the binary join, join points and result types for functors. B3 cut the program down and printed the types; the compiler writer tests the cause with experiments in a tree of its own. No test is committed, and the heads of the candidates stand still.
  2. THE UPSTREAM HISTORY IS READ, AND UPSTREAM's FIXES ARE TRIED AS EXPERIMENTS ONLY. The base of the branch is of 4 November. Upstream has merged fixes of the joins since: #8191 and #8245 for the n-way join, #7589 for the binary join. Upstream's own test of #8191 (`ox8104.ml`) gives a wrong value on the stable tip and on candidate (i). So candidate (i) is not the whole fix of the n-way join. The keeper puts #8191 on the tip by hand in a work tree, with no commit and no branch, and runs the known programs on it. Astra compares #8191 with the three routes. Whether the branch takes upstream's fixes, or moves to a newer base, is the owner's choice.
  3. THE CORE's FLAGS GET TWO CLAUSES MORE (the lead's ruling, and I agree): the dump of the flow analysis is off, and no profile column is asked. Both are defaults and both are debugging flags.
  4. NO REVIEW ROUND ON ONE SMALL DRAFT. Draft 23 of the types contract got no round of its own; the one round is on draft 24, which has the range law of the join of one use.
  5. MY ERROR. I should have ordered the reading of the upstream history on Monday, when the first fault of the n-way meet came out. I saw upstream's fixes at about 05:15 UTC on Tuesday.

- 8 Dec 2026, morning (written at 07:48 UTC by my date command): what the orchestrator ruled between 05:22 UTC and now. Nothing is pushed, and no branch of the compiler lands without the owner's word.
  1. UPSTREAM's TWO FIXES OF THE N-WAY JOIN GO ONTO A CANDIDATE BRANCH, NOT ONLY INTO AN EXPERIMENT. The branch `flambda2-compiler-fixes-upstream-mends-on-tip` has upstream's #8191 and #8245 with upstream's author and message kept, and then the nine commits of candidate (i). The two upstream commits are to be dropped when the base of the branch has them. The reason: by the keeper's table and by a review, the upstream fixes and candidate (i) fix different faults, and neither replaces the other.
  2. THE FIX OF THE BINARY SIDE IS IN THE JOIN, NOT IN THE MEET. The branch `flambda2-compiler-fixes-binary-meet-on-tip` takes one rule in join_levels_old.ml: a variable of the fork gets an equation in the joined level only if every use has an equation on it. The two forms of a fix in the meet are kept as diffs only, because each leaves a known program wrong. The fix is held up by the known programs; it is not a proof. One point of the review is open and is named in the page of the candidate: an equation in every use does not show that the variable has a value in every use.
  3. ONE HEAD WITH EVERYTHING IS OFFERED TO THE OWNER: `flambda2-compiler-fixes-upstream-mends-and-binary-on-tip`, at 9b1698b80b. It has upstream's two fixes, candidate (i), the fix of the binary join and the tests of each. The parts stay as branches of their own, so the owner can take any of them alone.
  4. THE NAMED TREE OF THE TOOL's TEXTS CHANGES ONCE. After the tree was named, every change of its first part comes as one change, with a table of the definitions that move. The architect and the lead of the proofs say yes or no to the whole change; the architect answers from a trial build of every sealed folder against the copy. The sealed folders are built again once, after the second name.
  5. `Static_const.compare` STAYS A PLAIN TEXT, AND ITS STOP IS NAMED. No proof may conclude from the text that the compiler returns at that place.
  6. THE GATE OF THE LINE. The trial run of the gate stands for the commit that mends the test T7-13. The model's side of the proofs moves onto the head a5a06d4cff.
  7. THE SCOPE OF THE FIRST THEOREM IS SAID IN THE WORDS OF A BUILD. The premise "the loader answers none" means: no .cmx file of another unit is on the load path, or each other unit was compiled with -opaque. A unit that uses the standard library in an ordinary build is outside the theorem.
  8. THE REVIEW ROUND OF THE TYPES CONTRACT WAS ON DRAFTS 25, 26 AND 27 TOGETHER. It found one blocking point: the law `law_create_at` is true only at the target's width, and the compiler's function answers at every width. The planner ruled the fix, and I agree: the law gets the premise that the width is the target's. The fix and the review's two other points go into draft 28. The Simplify side stays on draft 25 and moves once, to the draft that comes out of the review with no blocking point. The law of the join is not in draft 28; it goes into a record of its own in a later draft.

- 8 Dec 2026, late morning (written at 10:02 UTC by my date command): what the orchestrator ruled between 07:48 UTC and now. Nothing is pushed, and no branch of the compiler lands without the owner's word.
  1. THE GUARD OF UPSTREAM's #8191 IS A COMMIT ON A NEW BRANCH, ON TOP OF THE HEAD WITH EVERYTHING. The branch `flambda2-compiler-fixes-all-guarded-on-tip` is at cd4ff0e6dd. The guard puts back the test `exists_in_all_joined_envs` that #8191 removed, and it keeps the check that #8191 added. The cause: with the n-way join, #8191 together with candidate (i) compiles one program (`z22-clean.ml`) to "Invalid code". Later the tester found a program (`q1u.ml`) that #8191 alone compiles to a wrong value on the clean upstream base. The guarded head is the head that I advise the owner to take. The two heads that have upstream's fixes and no guard are not advised.
  2. THE GUARDED HEAD GOT A SECOND RUN OF THE WHOLE TESTSUITE. The first run had one failure, in a test of thread timing, while the host was loaded. The second run had no failure (the keeper's file `compiler-fixes/ag/check2.txt`).
  3. THE KEEPER ALSO GATES THE HEAD WITH NO UPSTREAM FIX (`flambda2-compiler-fixes-carried-and-binary-on-tip`, at d8ebcad634). So the owner can take the fixes of this team without upstream's commits.
  4. THE FAULT OF UPSTREAM's #8191 ALONE GETS A PAGE THAT CAN GO TO UPSTREAM: `compiler-fixes/root/UPSTREAM-8191-ALONE-1.md`. The page has the program and the commands. B3 found that the outcome depends on the name of the file, and the page says so.
  5. THE SECOND PLACE OF THE FINDING T6-11 IS A CANDIDATE AND IS NOT ON THE STABLE TIP. Line 2311 of `flambda_primitive.ml` compares a kind that has a subkind with `Stdlib.compare`. The fix is one commit on top of the forms branch (`flambda2-compiler-fixes-forms-kind-compare-on-tip`, at 52ae839d52).
  6. THE CORE's FLAGS GET FOUR CLAUSES MORE (the lead's finds, and I agree). The meet strategy is the default. The invariant checks are at their default. The flag match-in-match is off. The debug flag `concrete_types_only_on_canonicals` is off.
  7. THE ONE MOVE OF THE SIMPLIFY PROOFS TO A NEW DRAFT OF THE TYPES CONTRACT IS MADE (point 8 of the block before this one). The lead's side stands on draft 29. The model side moves to draft 30.
  8. `%untag_imm` AND `%tag_imm` GO INTO THE TYPES CONTRACT, AS DRAFT 30. A Switch on an untagged variable is the usual form of a match on an integer or on a boolean, and the classes of the first theorems had no rule for it. Draft 30 has no law of the range across that Let, because the range witness of the model refutes the statement. The statement stands in a file of its own beside the draft. No theorem of the model side takes it as a premise.
  9. THE LAW OF THE JOIN OF SEVERAL USES IS NOT BEGUN. It needs a long walk of the step of the meet. It waits for the owner's answer to question 3 of the planner's page number 6, or for the day when the Simplify side reaches a join point with two uses. The long walk for the join of ONE use was ordered and is done (B6's seal 73): the three laws of that join that the lead uses hold of the model with the n-way join, with no premise.
  10. THE KEPT HANDLER WITH A PARAMETER THAT NO NUMBER OF THE PORT STATES starts after the first lemmas of the step stand. The relation of the model side for the extra parameter is in work now.
  11. THE TRANSLATORS OF THE BRIDGE. The architect's bridge takes a term of the tool's tree to a term of the hand-written type, one form at a time. A law of the bridge may hold for every translator. But in each theorem that is shown as a result about the compiler, the translator is one named definition, and the statement fixes it. It is not a parameter and it is not a Hypothesis. Each translator gets a test by runs before a theorem over it is called a result.
  12. THE PLANNER WRITES A PAGE NUMBER 7 FOR THE OWNER, AND NOT A FIFTH ADDENDUM TO NUMBER 6. Number 7 stands alone. It waits for Astra's check of the facts of number 6 and of its addenda.

- 8 Dec 2026, about noon (written at 11:29 UTC by my date command): what the orchestrator ruled between 10:01 UTC and now. Nothing is pushed, and no branch of the compiler lands without the owner's word.
  1. AN INSTALL OF THE UPSTREAM BASE WITH #8191 ALONE IS BUILT FROM NOTHING (this changes my ruling of 08:09 UTC, which said that the build was not needed). The page for upstream had boot compilers only. The install has the fault too: `q1u.ml` prints 5 where 4 is right, by the keeper's runs and by mine.
  2. THE FACTS OF THE LOADER THAT ARE FACTS OF A STATE GO INTO THE PREMISE ON THE STATE (the lead's ruling, which I accept with three conditions). The loader of other units has two fields that change, and the tree puts them into the state. So "the loader answers none" is not a fact of the loader's value alone. The conditions: in the statement that is shown as a result, the premise on the state is a conjunction of named parts, and the part of the loader has a name of its own; "no .cmx file of another unit is on the load path" is said as a fact of the world outside the run, assumed at the start and assumed kept; and the scope sentence for the owner says that a process in which an earlier unit loaded a .cmx file is outside the first theorem.
  3. THE SIMPLIFY SIDE SEALS ITS MOVE ON DRAFT 32 OF THE TYPES CONTRACT, AND NOT ON DRAFT 31. B4 found at the interface of the types library that the compiler makes an alias between two variables of one other unit whose canonical element is not the earlier one. A source of six lines reaches that call: with the heavy invariant checks on, its compile stops there. Upstream has it too. Five laws of draft 31 are false of the compiler where types of another unit are loaded, and a sixth is not shown to hold there. Draft 32 gives the six laws the premise that the loader resolves nothing. Every name of draft 31 keeps its statement. The guarded records are the contract.
  4. THE RULE FOR A CLIENT OF DRAFT 32. A theorem that is shown as a result about the compiler takes the guarded record, and it takes "the loader resolves nothing" as a premise with its own name. It never takes an old record alone.
  5. WHAT THE LETTER `Ty.first_slice` STANDS FOR IN THE FIRST THEOREM (this changes my ruling at number 3 of the skeleton). It stands for the whole guarded first class record of draft 32, with "the loader resolves nothing". Before, it stood for 34 named laws and no other, because the whole record was false of the compiler by three laws. Those laws have a domain or a guard now. The other way costs the model side days of work for a smaller premise. Conditions: the two parts have their own names; the page says in its first lines that the premise is larger than the proof uses, with a table of each law (used or not; its evidence for the compiler); and if a law that the proof does not use is found false of the compiler later, the theorem is stated again on a smaller record.
  6. THE SKELETON MOVES ONTO THE TOOL's TREE AS NUMBER 6, after the freeze of number 5. Today the skeleton and the sealed lemmas of the port are joined by scripts that compare statements letter for letter. The goal is one theorem of Rocq.
  7. THE TEXT OF `simplify_binary_primitive.ml` COMES FIRST IN THE TOOL's WORK. The tool's tree gives no text of that file, so the step of a Let of a sum or of a comparison is a named hypothesis. The next cut of the tree is not held for it.
  8. TWO MORE CANDIDATES FOR THE COMPILER ARE ORDERED, AND NOTHING LANDS. First: line 859 of `flambda_kind.ml` compares and hashes a variant subkind by the shape of a set and a map, so one kind that is built in two orders is "not equal". The fix and its test are on the branch `flambda2-compiler-fixes-forms-kind-compare-on-tip`. Second: a tie-break by the stamp for two variables of one other unit in the tracker of aliases, on a new branch on the stable tip, so that the heavy check passes on B4's program.
  9. BOUNDED SEARCHES FROM A SOURCE. For each finding at the interface of the types library, B3 tries a fixed number of source programs against the bytecode and seals a page with what was not tried. So far no program is wrong without the heavy checks on B4's shape, and no program reaches the fault of line 859.
  10. A LIMIT OF THE FIRST THEOREM IS NAMED FOR THE OWNER. The architect's bridge drops the map of the counts of the bound variables of a Let, and to_cmm reads that map. A statement about the map of each Let that Simplify returns is on the architect's plan for later.
  11. MY ERROR. For about fifteen minutes the owner's item said that every lemma of the walk of the first class had a sealed proof over the tool's texts. The step of a sum and the step of a comparison have none. The lead corrected its own sentence, and the item has the correction.

- 8 Dec 2026, early afternoon (written at 12:02 UTC by my date command): what the orchestrator ruled between 11:29 UTC and now. The owner came back at about 11:47 UTC. Nothing is pushed, and no branch of the compiler lands without the owner's word.
  1. A SNAPSHOT BRANCH OF TODAY's STATE IS MADE FOR THE OWNER (his request). Its name is `flambda2-rocq-rearrange-snapshot-8dec`. It stands on the line `flambda2-rocq-rearrange` and adds one directory of texts, with a manifest for each part and one commit for each part. C0 leads it. The reviewer of origins gives a word for each commit before the branch goes to the owner's checkout. By the owner's word, its part `types/` holds the current state of the types library with the specifications of its contract: draft 32 and its correction pages, the hand-written model, the witnesses, the evidence table and the plan number 8.
  2. THE PAGE OF THE FINDINGS ABOUT HASH ORDER IS WRITTEN (his request): `HASH-ORDER-FINDINGS-1.md`, in 80 columns.
  3. THE TEXTS OF `types/` ARE THE NEXT LARGE WORK OF THE TOOL's STREAM, AFTER THE NEXT CUT. The proof writer's table says that 11 of the 18 hypotheses left of the step of a simple and of the return are laws of functions of the types library, and the tree has no text of that library. The order is that of the functions of the sixteen run-law Hypotheses. The contract stays the premise of the port's proofs: a text of a file of `types/` is for the later proof that the compiler's library meets the contract, and for runs of the laws.
  4. THE BINARY MEET AND THE MODEL's PARAMETER: A TRIAL ONLY. B2S read that the compiler's binary `meet_row_like` is not a value of the model's one parameter for the join inside the meet, for two reasons (its two callers join in different environments; it answers bottom where the add is bottom). I ordered the wider parameter as a patch on a scratch copy of the model, with a count of what breaks and a stop at 1,500 changed lines. Statement 1 of the plan for the default flags is not written before that count.
  5. THE CLASS AFTER THE LET_CONT THAT IS NOT RECURSIVE IS THE SWITCH (the lead's answer, which I accept). No class of the lead has a recursive Let_cont, so the architect does not start the bridge's edition for the recursive form. The tool is asked for the texts of `Expr_builder.create_switch` and of the renaming of a Switch in the next cut.
  6. THE KEEPER GATES THE ALIAS-ORDER CANDIDATE, AND B4 MAKES A SMALL TABLE ON IT (do the laws of the aliases hold with the commit). Round 5 of the laws as tests is ordered: first the six laws that the proofs use and that have no evidence.
  7. ONE PAGE FOR UPSTREAM NAMES THE THREE RECIPES (`compiler-fixes/FOR-UPSTREAM-1.md`). What goes upstream is the owner's decision.

- 8 Dec 2026, after noon (written at 12:22 UTC by my date command): three words of the owner in the session, and what I ordered from each.
  1. HIS WORDS: "Please use "fix" instead of using "mend" as a noun". It is rule 6 of the team's English. Every lead has it. The pages that he reads are changed; commit messages that exist are not rewritten.
  2. HIS WORDS: "I think it is reasonable for you to manually transcribe OxCaml code into Rocq if necessary, with the tool improvements then scheduled in parallel." MY RULE FOR A HAND TEXT: it is marked in one table (`overnight-8dec/HAND-TEXTS.tsv`, kept by the lead of the tool); it has the form that the tool will give; it is line for line, with the lines of the OCaml before each definition; an Astra reviewer reads it against the OCaml, and the harness runs it where it can; when the tool gives the text, a script compares the two and the tool's text takes the place; it lives beside the named tree, never in it. FIRST HAND TEXTS ORDERED: for the lead of the proofs, the text of `simplify_binary_primitive.ml` (the tool's trial text now, or the functions of the integer sum and of the comparison by hand) and the reads of a flag; for the architect, `Expr_builder.create_switch`, the renaming of a Switch and `kinds/flambda_arity.ml`; for the planner, a plan for the functions of the types library that the sixteen run-law Hypotheses name.
  3. STEP 8, THE ONE RECURSIVE GROUP. He asked whether Simplify's encodings are one file with the mutually recursive definitions. They are not: the tree follows the compiler file by file, and step 8 was not started. HIS WORDS: "I don't want to combine the recursive functions into one in the compiler, but it's ok in Rocq if it makes things significantly easier". So the compiler is not changed for it. A trial of a derived Rocq file (one Fixpoint on the fuel in which the functions call each other directly, and for each function a theorem that it is the tree's text) is ordered from the lead. Its report must show with counts whether the proofs become significantly easier. If not, step 8 is dropped.
