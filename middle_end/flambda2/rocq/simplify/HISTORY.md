# The port of Simplify: a record of how it came to be as it is

This page keeps the record of how parts of the port and of its tools came
about, which the pages that describe the tree as it is leave out; each of
those pages names this one where a reader would look for the record.

## README.md, the local functions of the compiler that have a name here

The first three rows of the table were older than the rule: until the
commit that brought them under it they had the compiler's local name
alone (`fields_to_or_variables`, `naked_number_array`, and `for_kind` for
the value `result` of the local functor `For_kind`), under marks `loose`.

What was read to find them, once, at that commit: the 99 definitions of
the 78 ported files that `make lines` did not judge because the
compiler's file had nothing under that name in those modules, and the 2
that it did not judge because they were in a module type. Those three
were the ones found. The 155 definitions whose OCaml text a directive
gave were not read for this.

## README.md, the tool that writes a ported file from the typed tree

### A count of the terms that differ

Measured on the port at 93e3a0163d, with the tool of the commit "port.ml:
ret at the end of each branch": Rocq held another term for 510 of the
1224 definitions of the 74 files that the tool wrote; a type that a
definition stands for, a type parameter or fuel that the hand port did
not have, another name of a bound variable.

### The rounds of tests, and the faults that they found

The tool was run, round after round, on small files written to make it
fail, and no round ended without a fault. Most rounds found functions
that ran otherwise than their source; the others, texts that Rocq or
OCaml refused. None of the forms that were found was in the 78 files.
Every fault that wrote a text that runs otherwise than its source was
mended. A few forms for which the tool writes a text that Rocq or OCaml
refuses were not: the build stops there.

Three faults of the last two rounds made the tool, as it was committed
until then, write with no mark a text that means otherwise than its
source. Each came from a text that the tool does not make itself:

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

And a comment of the compiler's file decided a term. The tool copied the
compiler's comments to their places, and a comment that stood before the
body of a branch made the tool write the whole `match` as a computation
(`let*`, and `ret` in each branch) where it is a value (`let&`). It did
so at one place of the files of the list: in `simplify_make_array` of
`Simplify_variadic_primitive.v`, the `match` that gives `element_kind`.
The two terms are equal by the monad's law of the left unit, and they are
not the same term. That file then got the value, as the file written by
hand had it; it was the one definition of the list that changed outside
comments when the copies were taken away.

None of the first four forms was in the files of Simplify or in the
standard library of the tree. Each of the 1836 comments of the 78 files
was given to the old scanner, which read each as the compiler's lexer
does. Rocq itself was asked of each of those comments and of each
`(*OCAML` block of the 74 texts that the tool then wrote (each text
followed by a sentence; `rocq compile -time` named exactly those
sentences). No path of the tree had the marks of a comment or a double
quote in it, and no file under `middle_end/flambda2/` had a path with a
character other than letters, digits, `_`, `.`, `/` and `-`. And for each
of the 232 values of the standard library that `decl/INDEX.tsv` had, the
reading by patterns answered as the compiler's own parser does. These
checks did not cover a comment, a file or a library that came later. So
all five were mended in the tool, and where it could be done by taking
away what read or copied such a text: the tool came to read the text of
the source through the compiler's own lexer; the copies of the
compiler's comments went, the first comment became fixed words, and the
path was held to the characters above; every comment that the tool
writes came under one rule, and every string under one function; and the
reading of the standard library went.

Mended in the same rounds, three things that wrote no wrong text: an
optional parameter with a default that has the name of a constructor of
Rocq (Rocq refused the text); an or-pattern whose variables take another
name (the definition was then left not ported, with a mark); and the
note of a record update, which named a record that the compiler's line
may not have: the note then got the lines, and no record.

Found and mended before that:

- `lazy` of a coerced name, for which the compiler makes no suspension,
  ran otherwise than its source: it was then no longer ported;
- the check of the matched tuples left out a part that is an application
  answering a function: `run.sh` then held every matched tuple of which
  two parts are not at rest against the list;
- the first comment of a file said how many comments PORT-GAP the file
  had, and counted them wrongly: it stopped counting them;
- the head of `MATCHED-TUPLES.tsv` said "the last part first" without
  saying that for a call with labels and for a record the last is by the
  declaration;
- `compare.sh` took any line that held the row of a file of
  `PROVENANCE.md` for that row: the row then had to begin the line;
- a rule for an exception that a file writes bare missed an exception of
  an enclosing module, and the extracted file did not compile: the rule
  went, because `decl/Stdlib_.v` came to write its exception with
  `Stdlib.`;
- `order.ml` took a pipe for a call where a comment before the operator
  held a string or a quoted string with a comment mark in it: it then
  listed matched tuples only, from the typed tree, and read no text;
- a variable of a pattern that has the name of a constructor of Rocq's
  own library (`left`, `right`) was written bare, so Rocq refused the
  file: such a variable then took `_` (`GUIDE.md`, section 4).

One limit was found, of an extraction of the real build (`README.md`
describes it).

In those rounds the first seven files of the list, and six of the twelve
that came after them (the four of kind 1, `Non_constructed_code.v` and
`unboxing/Build_unboxing_denv.v`), were also read whole against the
compiler's files: no discrepancy. The twelve were made again with the
tool: the bytes of the files.

## GUIDE.md, section 1, and tools/lines.py: the readings by hand of the notes of lines

When `tools/lines.py` was written, the following were read once by hand
against the donor (the Rocq line after the note against the donor's
lines at the two ends of its range and just outside them): each note
inside a definition that the tool judged (the notes that its line of numbers
counted); the nine notes inside definitions that it did not judge (four
in `Simplify_binary_primitive.v`, five in `Simplify_switch_expr.v`); the
lines that each mark named first (199 marks named lines), and 85 further
numbers of lines in the words of marks and notes, which a search of the
text found. The notes that scans of the layout of the donor's text
doubted (the scans were not kept in the tree) were read in full. The
nine notes were read when that work was reviewed, and again with the
notes before the definitions that were not judged.

At first the tool did not judge the definitions inside a functor of the
file either, and the notes of all that it did not judge then (202
definitions) were read once by hand, after the tool was written (two of
them, in a functor, had been found wrong when that work was reviewed,
and were mended): each note against all the lines of the donor that it
names. No number was found wrong. Two notes named a whole functor where
the definition follows the signature of the functor's argument; they
were made to name those lines. 24 definitions that the donor has at
lines of their own had no note, and were given one. 41 remained without
a note of their own: what the donor makes by `include` or by applying a
functor and the file writes out; a member of a run of `Module X := ..`,
which is under the note of its run; what the file adds of its own, and a
type that the donor does not name.

Then the tool came to judge the definitions inside a functor. Of those
202, 101 were then judged, and the tool found each of their notes right
(the member of a run was one of them). The other 101 were still not
judged: 61 of them had a note, which rested on that one reading; 40 had
none. Of the nine notes inside definitions that were not judged, the
four in `Simplify_binary_primitive.v` were inside a functor, and were
then counted; the five in `Simplify_switch_expr.v` were still compared
with nothing.

## GUIDE.md, section 1: the labels for the reader

A pilot: `inlining/Inlining_transforms.v` had labels while it was written
by hand. Once `tools/portgen` came to write that file, no ported file had
them.

## GUIDE.md, section 6: a change that only writes names otherwise

From checkpoint 5 to checkpoint 6 all 78 files had the same
instructions (and `tools/samecode.sh` said that the runtime had one file
more, the empty `port_abbreviations.ml`).

## GUIDE.md, section 7: constructors without their module

The lists of checkpoint 7 were made by a script that looked for such
places through the abbreviations that it knew, and then took off each
type with which a file did not type-check; one place of this kind
escaped it and was found by the review. At checkpoint 7 the review
compared OCaml's typed trees of the files before and after: each
constructor that lost its module was the same constructor of the same
type.

## tools/papp.py

When the paragraph on the bound for a function of the file was written,
the 15 such uses were all `papp1 f fuel`.

When the lint's rule for a declared name written with a module was
written, Rocq's `Locate`, asked at the end of each file and not at the
place of the use, gave the same names for its 121 uses.

## tools/given.py

The tool was held against the texts that the ported files had: where one
of them could pass falsely, the tool was changed.

## tools/against_model.sh

Without the flag Printing Fully Qualified, Rocq writes a name with the
fewest words that tell it from the other names that are loaded, and at
one time every Spec file of the folder was loaded there: so the text of
a theorem changed when a new file of the folder loaded a file that the
older ones did not. Without `AGAINST_MODEL_JOBS`, or at 1, the script
runs Rocq on one file after the other, as it always did.
