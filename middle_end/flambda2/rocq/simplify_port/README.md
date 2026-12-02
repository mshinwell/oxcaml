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

WHICH FILES ARE ON THE LIST, AND WHY ONLY THEY. A file is put on the list
only if Rocq holds the same term for every definition of the tool's file
as for the hand port's file that it replaces, so that no proof of
`proofs/` and `against_model/` sees a difference. (A name that is reached
through an abbreviation of a module, `DA.t`, is the same term to Rocq as
the name itself, `Downwards_acc.t`, and is no difference.) For most files
that is not so yet: the tool writes another term than the hand port for a
little under half of the definitions (`ret` around a whole `match` where
the hand port has it in each branch, a type that a definition stands for,
a type parameter or fuel that the hand port has not, another name of a
bound variable), and proofs that unfold the hand port's text do not go
through on the tool's.

Its state: of the 78 files it writes 74 and refuses 4, which need the
module language (a functor defined in the file, or a module type with more
than values and abstract types). Thirteen reviews have read it, and none
has answered "no fault found": from the fourth on, each ran what the tool
writes on small files of its own and found functions that ran otherwise
than their source. None of those forms is in the 78 files. The twelfth
review found one such function (`lazy` of a coerced name, for which the
compiler makes no suspension), and that the check of the matched tuples
left out a part that is an application answering a function. The
thirteenth review checked the two changes that mend them (in `port.ml`,
`lazy` of a coerced name is not ported; in `run.sh`, every matched tuple
of which two parts are not at rest is held against the list) and found
them right, and it read the seven files of the list whole against the
compiler's files: no discrepancy. It found three small things, which are
mended; the mends have no reviewer's verdict:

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

What stands for a file of the list is not the reviews of the tool but the
checks of that file: the terms that Rocq holds, `make`, the gate, and the
proofs that require it.

`tools/portgen/build.sh` builds it, in one process, into `_build/portgen/`
of this folder (`make portgen` and `tools/portgen/run.sh` call it; remove
`_build/` before the gate). It needs `ocamlfind`
with the compiler's library (`compiler-libs`) and `str` of the OCaml on
the path, which must be the OCaml that made the build whose typed trees
are read: OCaml 5.4.1, which compiles the first stage of the build.
