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
place stops `make`. And it makes again the table by which the tool
knows, of a function of the standard library, whether it runs nothing
when it is given its first arguments only (`tools/portgen/LIBRARY.tsv`,
below), and stops if that is not the table of the folder.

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
definition of kind 2 or 3 was also read against the compiler's lines
twice more, by readings made apart from the writing of the tool. One was
of the tool's text whole and reported no discrepancy. The other was of a
copy with one fault planted, whole; it reported that fault and nothing
else, and then the true text was read at that place only. A file with a
definition of kind 3 stands on those two readings alone.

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

Its state: of the 78 files it writes 72 and refuses 6. Four need the
module language: a functor that the file defines
(`flow/data_flow_graph.ml`, `simplify_unary_primitive.ml`), or a module
type with more than values and abstract types (`number_adjuncts.ml`,
`simplify_binary_primitive.ml`). Two are refused by rules that keep the
tool small, and stay written by hand:
`inlining/call_site_inlining_decision.ml`, because lines of it that must
be given as OCaml text hold a comment (THE RULE OF A COMMENT, below); and
`rebuilt_expr.ml`, because the text of a value that it computes when the
module starts calls a function of the file, and the tool copies such a
text as it is or not at all.

THE TOOL IS KEPT SMALL. What it writes is to be trusted, and one day
proved about, so it writes the translation and little else. A FILE THAT
THE TOOL WRITES CARRIES NO COMMENT OF THE COMPILER: the reader has the
compiler's file, and the note before each definition names its lines.
The first comment of such a file is fixed words, with the path of the
compiler's file and the name that Git gives its text. A note quotes
nothing of the compiler's lines. The tool has no reading of OCaml's text
of its own, no reading of the standard library, and no reading of what
it has written.

IT HAS BEEN RUN, ROUND AFTER ROUND, ON SMALL FILES WRITTEN TO MAKE IT
FAIL, AND NO ROUND HAS ENDED WITHOUT A FAULT. Most rounds found functions
that ran otherwise than their source; the others, texts that Rocq or
OCaml refused. None of the forms that were found is in the 78 files.
Every fault that wrote a text that runs otherwise than its source is
mended. A few forms for which the tool writes a text that Rocq or OCaml
refuses are not: the build stops there.

THREE FAULTS OF THE LAST TWO ROUNDS MADE THE TOOL, AS IT WAS COMMITTED
UNTIL THEN, WRITE WITH NO MARK A TEXT THAT MEANS OTHERWISE THAN ITS
SOURCE. Each came from a text that the tool does not make itself:

- the tool found the operator of a pipe (`|>`, `@@`) by reading the text
  of the source between the two parts with a scanner of its own. A
  comment there that the scanner read otherwise than OCaml's lexer (a
  name with an apostrophe before a double quote, an extension quoted
  string) hid the operator, and the two calls were written in the order
  of a plain application;
- lines of the compiler's file between `(*OCAML` and `OCAML*)` are a
  comment of Rocq, and Rocq reads strings and comments inside a comment
  by its own rules. A string or a comment in such lines that Rocq reads
  otherwise than OCaml ended the comment early, and the words after it
  were sentences of Rocq;
- the first comment names the path of the compiler's file, and a path
  with the marks of a comment in it ended that comment in the same way.

A fourth reading could answer wrongly: to know whether a function of the
standard library that is given its first arguments only runs nothing,
the tool read the library's source by patterns of its own, and a library
written for the purpose made it answer yes where the truth is no.

And A COMMENT OF THE COMPILER'S FILE DECIDED A TERM. The tool copied the
compiler's comments to their places, and a comment that stood before the
body of a branch made the tool write the whole `match` as a computation
(`let*`, and `ret` in each branch) where it is a value (`let&`). It did
so at one place of the files of the list: in `simplify_make_array` of
`Simplify_variadic_primitive.v`, the `match` that gives `element_kind`.
The two terms are equal by the monad's law of the left unit, and they are
not the same term. That file has the value now, as the file written by
hand had it; it is the one definition of the list that changed outside
comments when the copies were taken away.

NONE OF THE FIRST FOUR FORMS IS IN THE FILES OF SIMPLIFY OR IN THE
STANDARD LIBRARY OF THIS TREE. Each of the 1836 comments of the 78 files
was given to the old scanner, which read each as the compiler's lexer
does. Rocq itself was asked of each of those comments and of each
`(*OCAML` block of the 74 texts that the tool then wrote (each text
followed by a sentence; `rocq compile -time` named exactly those
sentences). No path of this tree has the marks of a comment or a double
quote in it, and no file under `middle_end/flambda2/` has a path with a
character other than letters, digits, `_`, `.`, `/` and `-`. And for each
of the 232 values of the standard library that `decl/INDEX.tsv` has, the
reading by patterns answered as the compiler's own parser does. What that
does not say: nothing about a comment, a file or a library that comes
later. So all five are mended in the tool, and where it could be done by
taking away what read or copied such a text:

- what the tool must read in the text of the source, it reads through
  the compiler's own lexer (the list below);
- the copies of the compiler's comments are gone, the first comment is
  fixed words, and the path is held to the characters above.
  `tools/portgen/comments_test.sh` asks of every file that the tool
  writes whether a comment still decides anything: it writes the text
  again from a copy of the file with the words of every comment made x,
  and from a copy with every comment taken out, and outside comments the
  texts must be the same. For the 72 they are (but for the bytes of
  comments inside texts of the file that stand in strings, in five of
  them); with the tool as it was, the test names
  `Simplify_variadic_primitive.v`;
- every comment that the tool writes is under one rule, and every string
  goes through one function (THE RULE OF A COMMENT, below);
- the standard library is not read: the tool looks the answer up in a
  table that a program made with the compiler's own parser
  (`tools/portgen/LIBRARY.tsv`, below).

Mended in the same rounds, three things that wrote no wrong text: an
optional parameter with a default that has the name of a constructor of
Rocq (Rocq refused the text); an or-pattern whose variables take another
name (the definition was left not ported, with a mark); and the note of
a record update, which named a record that the compiler's line may not
have: the note has the lines now, and no record.

Found and mended before that:

- `lazy` of a coerced name, for which the compiler makes no suspension,
  ran otherwise than its source: it is not ported;
- the check of the matched tuples left out a part that is an application
  answering a function: `run.sh` holds every matched tuple of which two
  parts are not at rest against the list;
- the first comment of a file said how many comments PORT-GAP the file
  has, and counted them wrongly: it no longer counts them;
- the head of `MATCHED-TUPLES.tsv` said "the last part first" without
  saying that for a call with labels and for a record the last is by the
  declaration;
- `compare.sh` took any line that holds the row of a file of
  `PROVENANCE.md` for that row: the row must begin the line;
- a rule for an exception that a file writes bare missed an exception of
  an enclosing module, and the extracted file did not compile: the rule
  is gone, because `decl/Stdlib_.v` writes its exception with `Stdlib.`;
- `order.ml` took a pipe for a call where a comment before the operator
  holds a string or a quoted string with a comment mark in it: it lists
  matched tuples only now, from the typed tree, and reads no text;
- a variable of a pattern that has the name of a constructor of Rocq's
  own library (`left`, `right`) was written bare, so Rocq refused the
  file: such a variable takes `_` (`GUIDE.md`, section 4).

One limit was found, of an extraction of the real build (`make` extracts
the identity build only): there `let&` is Rocq's own `let`, so a value
that is built and bound with it, and used once inside a local function,
is built again at each call of the function, and `==` tells apart two
values that are one value in the compiler.

In those rounds the first seven files of the list, and six of the twelve
that came after them (the four of kind 1, `Non_constructed_code.v` and
`unboxing/Build_unboxing_denv.v`), were also read whole against the
compiler's files: no discrepancy. The twelve were made again with the
tool: the bytes of the files.

WHAT THE TOOL READS BESIDES THE TYPED TREE, AND WHAT IT WRITES THAT IT
DID NOT MAKE. The tool works from the typed tree of the compiler's file
(with the compiled interfaces that the tree names, and the one of the
file itself, which stands beside it: what the file's interface has) and
from tables that are checked in: those of `decl/` (`INDEX.tsv`,
`ARITIES.tsv`, `VARIANTS.tsv`), and `tools/portgen/LIBRARY.tsv`. The
places below are the only ones where it decides something from another
text (the compiler's file, a file of `decl/`), or puts a text that it
did not make itself into a comment or a string of Rocq, where Rocq's
lexer reads it and not OCaml's. Whoever checks the tool should start
from this list. It was made from the code: every place of `port.ml` and
`tables.ml` that opens a file, or takes the text of the source or its
tokens.

What is read from the text. The tokens are those of the compiler's own
lexer (`Lexer.token_with_comments` of the OCaml whose typed tree is
read): the whole file once, from its first byte, and then the tokens by
the places of their bytes. A file that the lexer refuses is refused.

1. THE OPERATOR OF A PIPE, `a |> f` and `f @@ a` (`port.ml`, `apply`,
   `operator_between`). The typed tree of OCaml 5.4.1 has the
   application only, and OxCaml evaluates a pipe as one application
   (`GUIDE.md`, section 2). The tokens between the two parts, brackets
   apart, must be the operator. Checked by runs of small functions in
   both builds (the order of the calls), with comments between the parts
   that hold strings, characters and quoted strings.
2. THE `=` OF A TYPE'S DEFINITION (`definition_equal`, and the text of
   types that are defined together): the first token `=` of the
   declaration. The tool gives the definition of some types as the
   compiler's text, and the tree has the place of the declaration, not
   of its right side. `make given` compares each such text with the
   compiler's tokens.
3. THE WORDS OF THE FILE THAT CAN BE NAMES (`names_between`): the tokens
   that are words, and the labels. Used only so that a name that the
   tool makes up is none of them.
4. THE NOTICE AT THE HEAD (`Src.header` of `tools/declgen`, which finds
   it by its lines). It must be exactly the first comments of the file
   as the compiler's lexer gave them to the typed tree, each on the line
   after the one before; else the file is refused. `make comments`
   compares the notice of the ported file with the compiler's.
5. THE SPELLING OF A NUMBER: the text at the place of an integer
   constant, kept only if it reads as the number that the tree has.
6. TEXTS TAKEN WHOLE BY THE PLACES OF THE TREE, without a reading: the
   bytes from the first to the last of an item that is given as lines of
   OCaml (below), of a type's declaration, or of a value that is
   computed when the module starts.

What is read of `decl/` besides its tables. The files `decl/*.v` are
written by `tools/declgen` in one form, and the tool reads three things
in them BY THEIR LINES, WITH PATTERNS OF ITS OWN and no reading of Rocq:

1. which files there are (`decl/Foo__local.v`, for a file that makes a
   module with a functor);
2. the lines `Module A := ..` of `decl/Simplify_import.v`: the short
   names that `open! Simplify_import` brings (`port.ml`,
   `simplify_import_modules`);
3. the sentences that begin `Inductive NAME`, `with NAME`, `Record NAME`,
   `Parameter NAME : Type` and `Definition NAME .. : Type :=`, under
   their lines `Module` and `End`: the names of the types that `decl/`
   mirrors, and how many parameters each has (`tables.ml`,
   `load_types`). It decides the name that such a type has in the text.

This is the one reading by patterns that is left. It is of files that a
generator of this folder writes, not of the compiler's text, and Rocq
checks what comes of it against `decl/`; a table from the generator
would be the same answer with no pattern.

What the tool writes into a comment or a string of Rocq and did not make
itself:

1. THE NOTICE AT THE HEAD: the compiler's comments, as they are.
2. LINES OF THE COMPILER'S FILE BETWEEN `(*OCAML` AND `OCAML*)`, which
   the extraction needs as they are (an exception, an `open`, an
   abbreviation of a module, a module that a functor makes, the
   `include` of the result of a functor, a type that must stand at the
   head of the extracted file): one comment.
3. THE PATH OF THE COMPILER'S FILE, in the first comment.
4. NAMES of the compiler's file and of `decl/`, in the tool's own marks
   and notes.
5. A TEXT OF THE COMPILER'S FILE IN A STRING: the OCaml text of an
   `Extract Constant` or an `Extract Inductive` (the definition of a
   type, the text of a value, the spelling of a number), and a string
   constant of the source in a term. A name of the compiler's file (of a
   type, a field, an exception) also stands in OCaml texts that the tool
   makes itself.

THE RULE OF A COMMENT, AND THE MARKS (`rocq.ml`; `guard_test.ml` has the
small tests of this part, and `build.sh` runs them). Rocq's lexer reads
a comment otherwise than OCaml's: inside a comment it reads strings of
its own kind and counts the openings of comments. The tool has no model
of that reading. EVERY COMMENT THAT IT WRITES HAS NO OPENING AND NO END
OF A COMMENT INSIDE IT, AND AN EVEN NUMBER OF DOUBLE QUOTES. On such a
comment the two readings cannot differ: nothing in it can close it
early or keep it open. A text that is not so refuses the file, whoever
wrote the text: lines of OCaml with a comment in them, a notice with one
quote. EVERY STRING OF ROCQ IS WRITTEN BY ONE FUNCTION, which doubles the
double quotes; Rocq reads nothing else in a string of a sentence. And so
that no part of the tool can write a comment or a string past the two:
the functions that make them put a mark before and after what they make
(four characters that no source has: a file that has one is refused);
when the file is whole the marks are taken out, and a mark of a comment
or a double quote that stands outside them refuses the file.

THE TABLE OF THE STANDARD LIBRARY (`LIBRARY.tsv`, `library.ml`). A
function that is given its first arguments only runs nothing if its
definition takes more parameters before anything runs (`decl/README.md`,
the section of `ARITIES.tsv`). For a value of a unit of the standard
library itself, the table has that number, the file of the tree's
`stdlib/` that defines it, and the name that Git gives the bytes of that
file; the tool looks it up, and refuses a table that is not of the file
that is there. `library.ml` makes the table, and its head says what the
number is. It is a program apart, linked with THE PARSER OF THE TREE as
the build of the compiler has it compiled (the tool itself is linked
with the library of the OCaml that builds the tree, whose parser does
not read the language of the tree's standard library). `run.sh` checks
that the sources of that parser in the build root are those of the
tree, makes the table again, and stops if it is not the table of the
folder. The rule that the number follows is the one that `tools/papp.py`
states for the standard library; whether that rule is right is not
checked here.

WHAT THE LIST DOES NOT COVER. A variable of a pattern that Rocq reads as
a constructor: the tool has a list of such names (`pattern_constructors`
in `port.ml`), made by asking Rocq in a file with every import that a
file of the tool has. An import that is added later can bring another
such name into scope; Rocq then decides, and a text can compile and mean
another thing than its source. The texts inside strings are checked as
strings of Rocq, not as OCaml: `make given` compares a given text with
the compiler's tokens, for the files of the list.

What stands for a file of the list is not these rounds on the tool but the
checks of that file: what the paragraph on the list says of its kind (the
prints of the terms that Rocq holds; the bytecode instructions of its
extracted file and its two readings; its two readings alone), `make`, the
gate, and the proofs that require it.

`tools/portgen/build.sh` builds it, in one process, into `_build/portgen/`
of this folder (`make portgen` and `tools/portgen/run.sh` call it; remove
`_build/` before the gate), and runs the small tests of `guard_test.ml`.
It needs `ocamlfind` with the compiler's library (`compiler-libs`) and
`str` of the OCaml on the path, which must be the OCaml that made the
build whose typed trees are read: OCaml 5.4.1, which compiles the first
stage of the build. `tools/portgen/run.sh` also needs, in the build
root, the compiled parser of the tree (`ocamlcommon.cmxa` or
`ocamlcommon.cma`; `tools/typedtrees.sh` asks for the second).
