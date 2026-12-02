# The port of Simplify to Rocq

This folder holds a port to Rocq of the compiler's Simplify
(`middle_end/flambda2/simplify/`, 78 files). Each file `DIR/foo.ml` of the
compiler has here a Rocq file `DIR/Foo.v` that follows it definition by
definition, and the OCaml file that Rocq's extraction makes of that Rocq
file, `extracted/DIR/foo.ml`. Most of the Rocq files are written by hand;
the ones that `tools/portgen/FILES` names are written by a program from the
compiler's typed tree (the last section). Where to read on:

- `GUIDE.md`: how a file is ported and what the folder's checks ask;
- `PROGRESS.md`: where each of the 78 files stands (made by `make`);
- `PROVENANCE.md`: where each file of the folder comes from;
- `decl/README.md`: the declarations of what the port calls of the rest of
  the compiler, which a program makes from the compiler's interfaces;
- `record_order/README.md`: the 23 records with calls in more than one field,
  and whether the order of the fields can matter at each;
- `GUIDE.md`, section 8: what Rocq proves about the port, what a proof
  assumes, and what a reader has to trust. `monad/real/Kit_laws.v` has the
  laws of the monad that says what the port means; `contracts/README.md`,
  what a proof assumes of a declared function or exception;
  `proofs/README.md`, the first lemmas about ported files. They are not a
  specification of Simplify;
- `against_model/README.md`: statements about ported functions from the
  Spec files of the model (the other folders of `middle_end/flambda2/rocq/`),
  proved. `make against-model MODEL=ROOT` checks them against a built model;
  it is not a part of `make` or of the gate, which do not need the model.
  `AGAINST_MODEL_JOBS=N` in the environment compiles N files at a time, and
  checks the theorems of N files at a time; the text that is printed is
  the same.

## Who owns it

Every file under this folder belongs to one stream of the Rocq work, the
port of Simplify, and that stream alone edits it: for a change here, ask
that stream. The port edits no file outside this folder.

## How it is built

Not by `rocq/Makefile`. No `.v` file of this folder is in a list of that
file, `make -C rocq all` does not compile one, and its check of the layout
and of the licence heads does not look inside this folder (the comment
before the recipe `layout` there says so). The names and the heads of the
files here follow this folder's own rules (`GUIDE.md`, section 1): most
files follow a file of the compiler and begin with that file's header.

The folder has its own `Makefile`. In this folder:

    make -j1 CMI_ROOT=ROOT

where `ROOT` is the `_build/default` of a dune build of this repository
(the compiled interfaces of the compiler, which the check of the types
reads). `tools/typedtrees.sh` makes the part of such a build that the
tools of this folder read, without building the compiler.
It needs Rocq, OCaml, ocamlformat and Python on the path (`ROCQ`,
`OCAMLC`, `OCAMLFMT` and `PYTHON` name other programs), and `ocamlfind`
with the compiler's library (`compiler-libs`) of that OCaml, for the files
that `tools/portgen` writes (the last section). Use one
build job. It builds the port against both monads of `monad/` and extracts
OCaml from the identity-monad build. The build against the real monad also
compiles the laws, the contracts and the first lemmas. OCaml checks each
extracted file against the compiler's interfaces. The default target also
runs the text checks (`make shells`, `make given`, `make lines`, `make
follows`, `make exceptions`, `make portgen`, `make letorder`, `make papp`,
`make names` and `make named`), regenerates
`PROGRESS.md` and
checks the
comments. Build copies, compiled Rocq files
and type-checking outputs are under `_build/` here, and `make` leaves
nothing else in the folder. The head of the
`Makefile` lists the targets.

The extracted files are not compiled by the build of the compiler, nor is
any other `.ml` file of this folder. The file `dune` here has one stanza,
`(include_subdirs no)`: it takes the folder and its subdirectories out of
the group of modules that `middle_end/flambda2/dune` makes of its
subdirectories. The folder is not excluded from `dune build @fmt`;
formatting remains enabled for its extracted files and runtime.
`tools/linktest.sh` says how a compiler is built with the extracted files
in the place of its own Simplify, in a scratch tree (`GUIDE.md`, section
6).

## The local functions of the compiler that have a name here

A function that the compiler defines inside another function (a local
`let`, a value of a local functor) is, in a few places, a definition of
the module here, with a name that the compiler has not: where a statement
must speak of it, or where Rocq's local `let` will not do. The owner of
the compiler's files allowed such names (26 November 2026). `GUIDE.md`,
section 5, has the rule. In short: the name is the function around it and
the local name, as the compiler writes them, joined by `_`; it is no word
of the compiler's file; the definition's first parameters are the
variables of the function around it that the local function uses. Each
has the mark `PORT-GAP(named)` in its Rocq file. The extracted file has a
function of that name and no comment: THIS TABLE IS WHERE A READER OF AN
EXTRACTED FILE FINDS THAT A NAME IS THE PORT'S. `make named` compares it
with the marks, both ways.

| the name | the ported file | the compiler's lines | the function around it | the local name | its first parameters |
|---|---|---|---|---|---|
| `create_lookup_table_array_const_fields_to_or_variables` | `Simplify_switch_expr.v` | 224-252 | `create_lookup_table_array_const` | `fields_to_or_variables` | `dbg`, `machine_width` |
| `create_lookup_table_array_const_naked_number_array` | `Simplify_switch_expr.v` | 253-255 | `create_lookup_table_array_const` | `naked_number_array` | `dbg`, `rebuilding`, `simples`, `machine_width` |
| `simplify_For_kind_result` | `Simplify_unary_primitive.v` | 368-386 | `Make_simplify_int_conv.simplify` | `result` of `For_kind` | `dacc`, `original_term`, `result_var`, `is_` |
| `simplify_result_unknown` | `Simplify_binary_primitive.v` | 143-149 | `Binary_arith_like.simplify` | `result_unknown` | `op`, `dacc`, `original_term`, `result_var`, `denv` |
| `simplify_result_invalid` | `Simplify_binary_primitive.v` | 150-153 | `Binary_arith_like.simplify` | `result_invalid` | `dacc`, `result_var`, `kind` |
| `simplify_check_possible_results` | `Simplify_binary_primitive.v` | 154-189 | `Binary_arith_like.simplify` | `check_possible_results` | `op`, `dacc`, `original_term`, `dbg`, `result_var`, `denv`, `kind`, `result_invalid` |
| `simplify_only_one_side_known` | `Simplify_binary_primitive.v` | 190-240 | `Binary_arith_like.simplify` | `only_one_side_known` | `denv`, `result_unknown`, `check_possible_results` |

The first three rows are older than the rule: until the commit that
brought them under it they had the compiler's local name alone
(`fields_to_or_variables`, `naked_number_array`, and `for_kind` for the
value `result` of the local functor `For_kind`), under marks `loose`.
The four of `Binary_arith_like.simplify` are definitions because
statements of `against_model/` speak of them; the last two take another
local function of `simplify` as a function, as the compiler's closure
has it, and `simplify` keeps its local names for them.

WHAT WAS READ TO FIND THEM, ONCE, at that commit: the 99 definitions of
the 78 ported files that `make lines` does not judge because the
compiler's file has nothing under that name in those modules, and the 2
that it does not judge because they are in a module type. Those three
were the ones found; the others are modules that the compiler makes by
a functor or by `include` and the port writes out, types that the
compiler does not name, the first of two definitions of one name, and
the function that stands for a binding operator. IT IS NO PROOF THAT
THERE IS NO OTHER: a definition whose name and lines are those of an
item of the compiler is judged as that item, and nothing reads whether
its body comes from inside another function; the 155 definitions whose
OCaml text a directive gives were not read for this. Nothing repeats
the reading: a later definition that is a local function of the
compiler and has no mark is found by no tool.

## The gate

One command asks what a commit of the port must hold. In a work tree
that has only its tracked files (a new `git worktree`), from any
directory:

    middle_end/flambda2/rocq/simplify_port/tools/gate.sh ROOT

`ROOT` is as for `make`, and must be a build of the compiler from the
sources of that tree. The command makes `decl/` again from `ROOT` and
compares it with the tree's; makes again the ported files that
`tools/portgen` writes and compares them with the tree's; asks that the
files under `extracted/` and
`runtime/` are the ones that `make` makes and the kit, and no other; that
the folder's `dune` file is the one stanza that the section above names,
and the only file of dune in the folder; that the names of the tracked
files have only letters, digits and the characters `_ . / + -`; that
ocamlformat leaves every `.ml` and `.mli` file as it is; that every shell
script begins with `set -eu`; then runs `make` from nothing, and then
`make list-of-record`, and asks that the five generated files of
`against_model/` that the latter makes again are the committed ones, and
that `git status --porcelain` is empty after them and that they left
nothing in the folder but `_build/`. It prints each thing
that it asks with the answer, one line each, and exits 0 only if every
answer is yes. The make is the long part (about 25 minutes, one process).
The head of `tools/gate.sh` has the whole list, and what the gate does
not ask; `GUIDE.md`, section 6, says when it is run.

## The tool that writes a ported file from the typed tree

`tools/portgen/` holds a tool that, from the typed tree of one file of the
compiler, writes the Rocq file that follows it, by the rules of `GUIDE.md`.

WHICH FILES ARE THE TOOL'S. `tools/portgen/FILES` names the ported files
that the tool writes; every other ported file is written by hand.
`PROGRESS.md` says of each file which it is (the column `text`), and the
first comment of a file of the tool says that `tools/portgen` wrote it. A
file of the tool is not edited by hand. `make portgen` (a part of `make`)
writes the files of the list again from the typed trees under `CMI_ROOT`,
under `_build/`, and stops if one is not, byte for byte, the file of the
folder, or if `PROVENANCE.md` has not the row of one (a row a file, with
the donor and the donor's text that the file's first comment names); the
gate asks the same of its build root. To change such a file,
change the tool, or take the file off the list and write it by hand; after
a change of the compiler or of the tool,

    tools/portgen/run.sh ROOT

writes the files of the list again in the folder (`ROOT` as for `make`).
The same command holds one more thing against a list: the places of
Simplify where a `match` takes apart a tuple that is written in place and
two parts of the tuple are not at rest: each may run a call, reads a field
that can be assigned, or is an application that answers a function
(`tools/portgen/MATCHED-TUPLES.tsv`, whose head says why). A new such
place stops `make`.

WHICH FILES ARE ON THE LIST, AND WHAT EACH STANDS ON. A file is put on
the list when four things hold. The tool writes it whole: a `Parameter`
with an OCaml text stands in the tool's file only where the hand port's
file has the same `Parameter` with the same text (white space at the two
ends of a quoted OCaml text apart: ten texts of `unboxing/Unboxers.v`).
`make` and the gate pass with it. Every file of `against_model/` compiles
with it, and the print of the theorems is the same bytes. And each
definition of the file is of one of three kinds:

1. Rocq holds the same term for it in the tool's file as in the hand
   port's file that it replaces. What was compared is Rocq's `Print` of
   the definition in the two builds, every implicit argument written: it
   is the same text once each name is written as Rocq holds it (a name
   that is reached through an abbreviation of a module, `DA.t`, is to
   Rocq the name itself, `Downwards_acc.t`), white space apart. An item
   of a module type, which Rocq does not print from outside, is held by
   its sentence, the same in the two texts; a short name for a module, by
   the module that it names. It is a comparison of prints, not a check of
   conversion by the kernel.
2. Rocq holds another term for it, and the extracted file of the tool's
   file has the same bytecode instructions as that of the hand port's
   (`tools/samecode.sh`). The extracted file is that of the identity
   build, the one that `make` extracts; the comparison is of that file,
   before and after the swap, and says nothing more. No file of the
   compiler is on either side.
3. Rocq holds another term for it, and the bytecode instructions of the
   extracted file differ too.

ONLY OF A FILE WHOSE DEFINITIONS ARE ALL OF KIND 1 is it so that no proof
of `proofs/` and `against_model/` can see a difference. The same
instructions (kind 2) say that the instructions that `ocamlc` prints for
the two extracted texts are the same text. Both sides are compiled now,
against the same compiled interfaces (`CMI_ROOT`) and the same `.mli`
files of this tree: not against the compiler as it was at the other
commit. The places of failed assertions and the texts of `__LOC__`,
which change when lines move, are made blank before the comparison, and
nothing else. The same instructions do not say that a constructor
written without its module is the constructor of the same type as
before; they say nothing of native code; and they are not a proof about
the program (the head of `tools/samecode.sh`). So a file with a
definition of kind 2 or 3 was also read against the compiler's lines by
two sessions of another model than the one that wrote the tool. One read
the tool's text whole and reported no discrepancy. The other read a copy
with one fault planted, whole, reported that fault and nothing else, and
then read the true text at that place only. A file with a definition of
kind 3 stands on those two readings alone.

The nineteen files of the list, and what each stands on:

- every definition of kind 1 (the prints of the terms that Rocq holds):
  `Loopify_state.v`, `Named_rewrite.v`, `Non_recursive_handler.v`,
  `One_recursive_handler.v`, `Simplify_coercion.v`, `Simplify_import.v`,
  `Simplify_nullary_primitive.v`, `env/Continuation_uses_env_intf.v`,
  `flow/Flow.v`, `lifting/Reification.v`, `unboxing/Unboxers.v`;
- with definitions of kind 2 and none of kind 3 (the same bytecode
  instructions of the extracted file, and the two readings):
  `Non_constructed_code.v`,
  `Simplify_quaternary_primitive.v`, `Simplify_ternary_primitive.v`,
  `Simplify_variadic_primitive.v`, `flow/Flow_acc.v`,
  `inlining/Inlining_transforms.v`, `unboxing/Is_unboxing_beneficial.v`;
- with a definition of kind 3 (the two readings alone):
  `unboxing/Build_unboxing_denv.v`.

No file of `against_model/` requires one of the eight files of the last
two groups, directly or through other files. One file of `proofs/`
requires one of them (`proofs/unboxing/Is_unboxing_beneficial_recursion.v`
requires `unboxing/Is_unboxing_beneficial.v`): it compiles against the
tool's text with its statement unchanged.

WHAT BARS THE OTHER FILES. For a file that a proof of `proofs/` or
`against_model/` reaches and in which Rocq holds another term for some
definition, the proofs that unfold the hand port's text must compile
against the tool's text first: they are repaired, or the tool comes to
write the hand port's term. A file that no proof reaches needs the
comparison of the bytecode instructions of its extracted file and its two
readings.
(Measured on the port at 93e3a0163d, with the tool of the commit
"port.ml: ret at the end of each branch": Rocq holds another term for
510 of the 1224 definitions of the 74 files that the tool writes; a type
that a definition stands for, a type parameter or fuel that the hand
port has not, another name of a bound variable.)

Its state: of the 78 files it writes 74 and refuses 4, which need the
module language (a functor defined in the file, or a module type with more
than values and abstract types). Fourteen reviews have read it, and none
has answered "no fault found": from the fourth to the thirteenth, each
ran what the tool writes on small files of its own and found functions
that ran otherwise than their source. None of those forms is in the 78
files. The twelfth
review found one such function (`lazy` of a coerced name, for which the
compiler makes no suspension), and that the check of the matched tuples
left out a part that is an application answering a function. The
thirteenth review checked the two changes that mend them (in `port.ml`,
`lazy` of a coerced name is not ported; in `run.sh`, every matched tuple
of which two parts are not at rest is held against the list) and found
them right, and it read the seven files that the list then had whole
against the compiler's files: no discrepancy. It found three small things,
which are mended (the fourteenth review read the mends: below):

- the first comment of a file said how many comments PORT-GAP the file has
  by counting the word, and a definition that is not ported has the word
  twice: `port.ml` counts the comments;
- `order.ml` took a pipe for a call where a comment before the operator
  holds a string with a comment end in it; and its head, with that of
  `MATCHED-TUPLES.tsv`, said "the last part first" without saying that for
  a call with labels and for a record the last is by the declaration;
- `compare.sh` took any line that holds the row of a file of
  `PROVENANCE.md` for that row: the row must begin the line.

It also found one limit, of an extraction of the real build (`make`
extracts the identity build only): there `let&` is Rocq's own `let`, so a
value that is built and bound with it, and used once inside a local
function, is built again at each call of the function, and `==` tells
apart two values that are one value in the compiler.

The fourteenth review read the tool as it is here but for one rule: the
tool then had a rule for an exception that a file writes bare, and has
none now, because `decl/Stdlib_.v` writes its exception with `Stdlib.`.
Its verdict: faults found. It found no function that ran otherwise than
its source in the 54 runs of each build that completed; its test held
the order of the steps, a result that is an integer and a raised
exception against the source, not a result that is a boxed value. Of the
three mends above it found the first and the third right, and the second
not whole: `order.ml` still takes a pipe for a call where the comment
before the operator holds a quoted string (`{|...|}`) with a comment end
or a comment start in it. It found two faults more, both loud. The rule
for a bare exception missed an exception of an enclosing module, and the
extracted file did not compile: that rule is gone, and the reviewer's
small file and two more of the kind now run as their source in both
builds. And a variable of a pattern that has the name of a constructor
of Rocq's own library (`left`, `right`) is written bare, so Rocq refuses
the file. THE FAULT OF `order.ml` AND THE FAULT OF THE PATTERN'S NAME ARE
NOT MENDED. A search finds neither form in the nineteen files of the
list: no quoted string in the compiler's files that they follow; and of
nineteen names of constructors of Rocq's library that begin with a small
letter (`left`, `right`, `inl`, `inr`, `pair`, `nil`, `cons`, `tt`,
`exist` and others) the tool's texts have only `true`, `false` and `tt`,
which no variable of those compiler's files is named. The review read
six of the twelve files
that came on the list after the first seven whole against the compiler's
files (the four of kind 1, `Non_constructed_code.v` and
`unboxing/Build_unboxing_denv.v`): no discrepancy. It made the twelve
again with the tool: the bytes of the files.

What stands for a file of the list is not the reviews of the tool but the
checks of that file: what the paragraph on the list says of its kind (the
prints of the terms that Rocq holds; the bytecode instructions of its
extracted file and its two readings; its two readings alone), `make`, the
gate, and the proofs that require it.

`tools/portgen/build.sh` builds it, in one process, into `_build/portgen/`
of this folder (`make portgen` and `tools/portgen/run.sh` call it; remove
`_build/` before the gate). It needs `ocamlfind`
with the compiler's library (`compiler-libs`) and `str` of the OCaml on
the path, which must be the OCaml that made the build whose typed trees
are read: OCaml 5.4.1, which compiles the first stage of the build.
