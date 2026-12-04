# The port of Simplify to Rocq: the guide for a porter

`simplify/DIR/foo.ml` of the compiler becomes `rocq/simplify/DIR/Foo.v`. Rocq
compiles it twice, against two files `Port_monad.v` with the same names:
`monad/real` (what the port MEANS: a computation is run with a fuel from a
state of OCaml, and returns a value, raises an exception or is out of
fuel; section 8) and `monad/id` (`M A` is `A`). From the second build
Rocq extracts OCaml in direct style, by its extraction and directives alone;
no tool changes Rocq's text. ocamlformat formats it and OCaml checks its types
against the compiler's interfaces: `extracted/DIR/foo.ml`, which is committed
and should read like the compiler's file. `Simplify_expr.v` and
`Simplify_apply_cont_expr.v` are the models: read them and their extracted
files beside the donors first. Points marked HUMAN are the human's to judge.

## 1. The file

- First the donor's header, copied whole (by a copy, not typed), then one
  comment that begins `(* This file follows PATH (Git blob ID)`: the
  donor's path from the root of the repository, and the name that Git
  gives the donor's text (`git hash-object` prints it); then what the file
  does not follow. `make follows` compares the name with the donor of the
  tree: WHEN A DONOR CHANGES, `make` stops until the change is carried
  over to the file and the new name is written, in the file and in the
  file of its abbreviations. Then
  `From Simplify Require Import Port_monad.` (the kit),
  `From Simplify.decl Require Import Simplify_import.` (the compiler's
  short module names: `DA`, `UA`, `T`, ...) and `From Simplify.decl
  Require` (without `Import`) of each other module that the file names;
  never of the file's own module.
- A FILE THAT `tools/portgen/FILES` NAMES IS NOT WRITTEN BY HAND.
  `tools/portgen` writes it from the compiler's typed tree of its donor, by
  the rules of this guide, with its file of abbreviations; its first
  comment says that the tool wrote it. `make portgen` and the gate hold the
  file of the folder against what the tool writes, byte for byte. To change
  such a file, change the tool, or take the file off the list and write it
  by hand. When its donor changes, `tools/portgen/run.sh ROOT` writes it
  again, with the new name of the donor's text. The rest of this guide is
  written for the files that a person writes; it is also what the tool is
  held to.
- NAMES OF OTHER MODULES: write each as the compiler's file writes it at
  that place, with the short module name (`DA.denv`, `T.meet`, `AC.args`)
  or whole (`Downwards_acc.denv`). The extracted file prints it as you
  wrote it (section 7, ABBREVIATIONS). The short names that the compiler's
  file makes itself (`module U = Unboxing_types`) are a Rocq library of
  the file's own, `abbrev/FILE/Port_abbreviations.v` (FILE in small
  letters; it holds `Module U := Unboxing_types.` and the `Require`s that
  it needs), which the file takes by `From Simplify.abbrev.FILE Require
  Import Port_abbreviations.`; and the compiler's own lines stand in the
  OCaml head of the file, in the compiler's order (`make` stops if a line
  of the head and a line of the library do not name the same module).
- The compiler's definitions in the compiler's ORDER, each under its NAME,
  with its arguments' names; before each, a comment with the donor's lines
  (`(* 19-29 *)`): THE NOTE OF LINES. It is ONE range, from the first line
  of the donor's definition of that name to its last (not its first lines
  only); words may follow a full stop (`(* 19-29. Words. *)`; a colon
  there makes it a plain comment). For things that the donor defines
  together (`let rec f .. and g ..`), the lines of the one, or of all
  together. `make lines` (`tools/lines.py`, a part of `make check`)
  compares the note before each `Definition`, `Fixpoint`, `Inductive`,
  `Record` and `Module` with the lines that the donor's typed tree has
  for the thing of that name and kind in that module
  (`decl/DONOR-ITEMS.tsv`), as tokens, so that lines of comment at either
  end are free; a definition that the donor has and that has no note is
  an error. The note counts for all the sentences of its group (an
  `Inductive t_` and the `Definition t` after it). `Module X := ..`
  sentences that follow one another may have one note, the lines of all
  of them (the donor has nothing else between them). A CLAUSE of a
  `Fixpoint`, `with f (..`, is written AT THE MARGIN of its `Fixpoint`
  and has its own note directly before it (a mark may stand between):
  the lines of the donor's `and f ..`, not those of the whole `let rec`.
  `make lines` compares it as it does the note of a definition, and a
  clause without a note is an error. A definition INSIDE A FUNCTOR of
  the file (`Module F (X : S).` .. `End F.`) is judged as any other,
  against what the donor has inside its own `F` (a functor or a module)
  in that place. Write the first sentence of a functor plainly: its
  parameters `(X : S)`, and then nothing, `<: T` or `: T`; else what is
  inside it is not judged. NOT JUDGED, and listed by `LINES_ALL=1 make
  lines`: a definition in a module type of the file; a name that the
  donor does not have (a helper); a `Definition` whose text a directive
  gives (`make given`).
- A note INSIDE a definition names WHOLE LINES of the part that the Rocq
  text after it follows, from the line where the part begins to the line
  where it ends (parts that follow one another: from the first line of
  the first to the last line of the last). A `let .. in` goes from the
  line of its `let` to the line of its `in`, also when the `in` stands
  alone on its line; an arm of a match is named with the lines of its
  pattern, or its body alone. A comment that speaks of one piece of the
  text (`(* 12: words *)`: a pattern, the parameters of a function, one
  argument) names the lines where that piece stands. `make lines` checks
  a note inside a definition (the note of a clause is not one) ONLY to
  lie inside the lines of its item. Whether it begins and ends where a
  part does is checked by NO TOOL. When `tools/lines.py` was written,
  these were read once by hand against the donor (the Rocq line after
  the note against the two ends of its range): each note inside a
  definition that the tool judges (the notes that its line of numbers
  counts); the nine notes inside definitions that it does not judge;
  the lines that each mark names first, and the further numbers of
  lines in the words of marks and notes that a search of the text
  found. Read once by hand after that: the notes BEFORE the definitions
  that the tool did not judge then (in a functor or a module type of
  the file; with no item of that name in the donor), each against all
  the lines that it names. Nothing repeats these readings. Since then
  the tool judges the definitions inside a functor and compares their
  notes (101 definitions; it found each right). The notes of the
  definitions that are still not judged (61 notes) rest on that one
  reading.
- A definition that `make lines` does not judge has a note all the same
  if the donor has it at lines of its own (a member of the module that
  the donor writes as the argument of an application; a value of a
  signature that the file defines). It has none if the donor has no
  lines for it alone: what the donor makes by `include` or by applying
  a functor, and the file writes out (the note or the mark before the
  first of them, or before their module, names that line), and what
  the file adds of its own.
- In a file written by hand, the donor's COMMENTS stay at their places,
  in the donor's words (one that begins `CR` may be left out): `make
  comments` lists the ones that are missing and the headers that differ.
  A file that `tools/portgen/FILES` names carries no comment of the
  donor: for it, `make comments` checks the header alone.
- Arguments are BY PLACE, in the order of the `.mli` (of the definition,
  if the function is not exported): no label says where an argument
  goes; the check compiles with `-nolabels`. HUMAN: the extracted
  definitions have no labels.
- A LABEL FOR THE READER may stand before an argument of a call:
  `~body:expr`. The kit's notation `~l:x` is `x`: Rocq throws the label
  away, and the extracted text is the same bytes. A PILOT:
  `inlining/Inlining_transforms.v` had them while it was written by hand;
  since `tools/portgen` writes that file, no ported file has them (the
  tool writes none). NOTHING CHECKS A LABEL: a
  wrong one, or one before the wrong argument, passes Rocq and every
  tool here. The lint and `make papp` read a call as if its labels were
  not there (`tools/papp.py`, LABELS). The rule:
  - write the labels that the compiler's call names at that place, each
    before its own argument; the arguments stay in the Rocq order,
    whatever order the compiler writes. Which label a place of a declared
    function has: read its interface (`decl/INDEX.tsv` names the file and
    the line), not the name of a variable;
  - no pun: the compiler's `~body` is `~body:body`, or `~body:tmp1` where
    the argument has another name;
  - an argument that is an application is in brackets (`~l:(Some x)`); a
    name, a field `v.(f)` and a constant need none;
  - `by` cannot be a label (a word of Rocq): that argument stays bare;
  - an optional argument that the compiler gives by `~l:v` is
    `~l:(Some v)`; one that it gives by `?l:v`, or does not give (`None`),
    has no label;
  - an argument that the compiler's call does not give at that place
    (where the port gives at once what the compiler gives in two steps)
    has no label;
  - only arguments: the parameters of a `Definition`, a `fun` or a `fix`
    have none. A term that BEGINS with a label (`(~l:x)`, the right side
    of a `let*`) is NO LABEL: Rocq reads its negation of `l`, with a cast
    to `x`. It refuses that where `l` is no proposition, and takes it, as
    that negation, where it is one. Never write a label there.
- Everything that the file calls is declared in `decl/` (search
  `decl/INDEX.tsv`; `decl/README.md` has the form), also the other files of
  Simplify: port against the declarations, never against another ported
  file. If a declaration is missing or wrong, declare the thing in your own
  file in the form of `decl/`, marked `PORT-GAP(decl)`, and report it;
  never edit `decl/`.

## 2. Four ways to write OCaml's `let` and `;`

Every function, declared or ported, local or callback, has its result in
`M`. A call stands at the END of a function or branch, or is bound:

| Rocq | for | extracted |
|---|---|---|
| `let* x := f a in k` | `let x = f a in k`, the right side a CALL (also `let* '(a, b) :=`, `let* _ :=`) | `let x = f a in k` |
| `let& x := v in k` | `let x = v in k`, the right side a VALUE: a constant, a constructor, a local `fun` | `let x = v in k` |
| `e ;; k` | `e; k` (`e` of type `M unit`) | `let () = e in k` |
| `let! tmp1 := g x in f tmp1` | a call INSIDE another call: `f (g x)` | `f (g x)` |

`let!`: name each inner call `tmp1`, `tmp2`, ... (only these names), in THE
ORDER IN WHICH OCAML EVALUATES: the LAST argument first (right to left, in
the order of the Rocq arguments), inside each argument the same:

    let! tmp1 := h y in
    let! tmp2 := g x in
    f tmp2 tmp1                                  (* extracted: f (g x) (h y) *)

A `tmpN` is used EXACTLY ONCE, by the expression that follows its `let!`
directly, and not inside a `fun` or a branch of it: Rocq writes the call
where the `tmpN` is, so an unused one would vanish and one under a `fun`
would move. `make` COUNTS WORDS (`tools/lint.py`): after its `let!`,
the word `tmpN` must stand once before the next `let! tmpN`; so do not bind
a `tmpN` again before it is used, and give no other variable that name.
AND THE ORDER OF THE TEXT MUST BE THE ORDER OF THE USES: the real build
runs the call where the `let!` is written, and the extracted OCaml runs it
where the `tmpN` is used. So nothing that runs may stand between a `let!`
and the use of its `tmpN` but other `let!`s (no `let*`, no `;;`, no branch,
no `fun`: the call would run after it, or not at all), the `let!`s must be
in the order in which OCaml evaluates their uses, and a `tmpN` must not
stand where OCaml evaluates late or not at all (after the first argument
of `and_then`, `or_else`, `andb`, `orb`; to the right of `&&` or `||`)
when its `let!` is outside that late expression (a `let!` that is written
inside it, with its use, is late in both builds), nor in the right side
of Rocq's own `let x := v in` that comes after its `let!` (the extraction
writes such a `let` that is used once at that use, section 7, problem 2,
and the call goes with it; a `let&` is a match in the extracted file and
stays), nor in a proof or a type, which the extraction erases with the
call.
`make letorder` (`tools/letorder.py`, a part of `make check`) REFUSES THE
FORMS OF THIS THAT IT KNOWS; it does not show that the two orders are one.
It reads words; its head says each form and what it does not see (an
erased use; a function that it does not know to be late). The
scrutinee of a `match` or `if` that is a call is a `let!` before it; BUT in
a match on several values (`match a, f x with`) the call is a `let*`: as a
`let!` Rocq moves it into the cases of `a` and DROPS it in a case that does
not look at it. Where several of the values are calls (`match f x, g y
with`), each is a `let*`, in the order of the text, THE FIRST ONE FIRST
(below: THE MATCHED TUPLE); as two `let!` Rocq prints the tuple as one that
is BUILT, and OCaml evaluates a built tuple from its last part. A value at
the end is `ret v`. Never: a call as an
argument; Rocq's own `let x := f a in`; a `Definition x : M T` without
arguments; a computation in a pair, a list or a record, or passed as an
argument (but `or_else`, `and_then`). `a |> f b` is `f b a`.

A PIPE IS ONE APPLICATION. The compiler that compiles Simplify (OxCaml)
reads `x |> f a ~l:e`, and `f a ~l:e @@ x`, as the application of `f` to
`a`, `x` and `e`, and evaluates these like the arguments of any
application: from the last PARAMETER of `f` to the first. Where the piped
value is for the last parameter (`a |> f b`, most pipes of Simplify) it
is evaluated first. Where the right side gives an argument for a LATER
parameter (`x |> NO.diff ~without:(g y)`, with `diff : t -> without:t ->
t`), THAT ARGUMENT IS EVALUATED BEFORE THE PIPED VALUE; and a chain `x |>
f ~l:a |> f ~l:b` evaluates `b`, then `a`, then `x`. Upstream OCaml
evaluates the piped value first in these two cases: the port follows the
compiler that compiles Simplify, not upstream. `tests/order/` (not part
of `make`) has programs that show the order of labelled arguments, of
pipes and of the parts of a matched tuple (below), what each of the two
compilers prints, and the command that runs them with a compiler
(`tests/order/README.md`).

THE ORDER IS A FACT, by the human's word: "evaluation order in an oxcaml
compiler should always be right-to-left. Any occurrence otherwise in the
compiler is a bug. Note that record field order is unspecified in oxcaml
right now." So: right to left for the arguments of an application, of a
constructor and of a tuple. A RECORD (also an inline record) that has calls
in MORE THAN ONE field: the port takes the fields in the order of the TYPE,
the last field first, binds each call by `let*` (NOT `let!`: Rocq would put
the calls back inside the record, where OCaml's order is not fixed), and
the place is marked `PORT-GAP(record-order)`; a record with a call in at
most one field needs no mark. A place of the
compiler whose result depends on another order than right to left, or on
the order of the fields of a record: report it (it is a suspected bug
of the compiler, for the human).

THE MATCHED TUPLE: FROM THE FIRST PART TO THE LAST. A tuple that is written
in place as the value that a `match` looks at (`match e1, e2 with`; also in
brackets, with a type, of three parts), where the match has NO exception
case AND NO effect case: its parts are evaluated from the first to the
last, by the compiler that compiles Simplify and by upstream OCaml. The
cause: for such a match the compiler does not first evaluate a tuple that
it has built. `Matching.for_multiple_match` (`lambda/matching.ml`), which
`transl_match` (`lambda/translcore.ml`) calls for it, binds each part that
is not a variable to a name BEFORE the matching, one `let` inside the
other, the first part outermost (a case that names the whole tuple may
build the tuple again from those names: that changes no order). A match
with an effect case does not go that way (`transl_handler`): its tuple is
built, from the last part. `tests/order/match.ml` shows it, and the forms
beside it that go from the last part to the first: the same match with an
exception case, or with an effect case (that the case is written is
enough), `let x, y = e1, e2`, a tuple that is built and then matched, a
tuple that is an argument. So the port binds the calls of such a tuple by
`let*` in the order of the text, the first one first, as the compiled
compiler runs them; so too the reads of a mutable field, which are calls
in the port. The compiler's 78 files have 38 such matches, none with an
exception case or an effect case; in 7 of them two parts are calls, and in
one two parts read a mutable field.
THIS FORM, by the later word of the owner of the compiler's files (2
December 2026): "Hmm maybe I was wrong about "match e1, e2 with...". If
that is left-to-right we should follow that." So the parts of a matched
tuple go from the first to the last, and the port follows that. He asks
too that nothing depend on this
order: the port binds each part that runs by a `let*` before the match, so
no text of the port has a matched tuple whose order matters (`make
letorder` refuses a temporary in a matched tuple but as its first part
alone); the eight places of the compiler's files where two parts run are
`number_adjuncts.ml` 191, `simplify_extcall.ml` 100,
`simplify_apply_expr.ml` 975, `env/downwards_env.ml` 618, `rebuilt_expr.ml`
576, 600 and 643, and `rebuilt_static_const.ml` 514, and a change of the
compiler's own files at those places is his to make: no file of the
compiler is changed in this tree. Of the forms that the files of Simplify
have with more than one call, the matched tuple is the one found where the
compiled compiler does not go from the last to the first. (A sequence, `&&`, `||`, `if` and the guards of
a match go in the order of the text by their meaning. Three more forms were
seen to go from the first to the last with both compilers, and no file of
Simplify has one of them with two calls: `let x = e1 and y = e2`, the two
bounds of a `for`, and `let* x = e1 and* y = e2`; no program of
`tests/order/` shows these.)

Each place marked `PORT-GAP(record-order)` has a VERDICT, from a reading of
the compiler's code of the functions called, by the one sense of
`record_order/README.md`: COMMUTE; COMMUTE, FAILURES ORDERED; or REPORT. The
mark says the verdict. A new place gets its row there and its verdict in its
mark. A place whose call makes a fresh name, or where the order can change a
result, is REPORT and goes to the human.

A function OF THE FILE applied to its first arguments only (`let simplifier
= simplify_x a b in`) is a value in both builds: `let&`, no mark.

PARTIAL APPLICATION of a declared function (`~f:(Acc.exit_continuation k)`):
`let! tmp1 := papp1 Acc.exit_continuation k in` (also `papp2`..`papp4`), or
write the `fun`. In OCaml a function runs nothing while it has FEWER
ARGUMENTS THAN THE FIRST GROUP OF PARAMETERS OF ITS DEFINITION: the
parameters that the definition writes together (`let f a b = ..`), and the
cases of a `function` directly after them. A function that is the whole
body of another (`let f a = fun b -> ..`) is a second group; it counts only
if every parameter before it is a variable or `_` without a default, since
OCaml matches a pattern and computes a default as soon as the first group
is full (`decl/README.md`, last section, "The count"). The interface does
not say this number: the interface of `Typing_env.resolver` shows two
arguments, and its definition
(middle_end/flambda2/types/env/typing_env.ml:337) has one parameter and
reads a field, so it runs when it has the first. `decl/ARITIES.tsv` has the
number for each declared value, read from the compiler's typed trees, and
`tools/lint.py` checks each `pappN F` against it (`tools/papp.py` says how,
and what it does not see). Write `pappN` plain and the function as a name
(`papp1 M.f a`): the lint refuses `Port_monad.papp1`, `@papp1`, and a
function that is not a name. Write a declared function with its module: a
name without a module that the lint finds under an `Import` does not pass
if the name also stands anywhere in the file where a variable may be bound.
A use that passes has NO mark. A use that does
not pass (the first group has no more parameters than the use gives
arguments; or no definition was read; or the
function is a variable, of which nothing is known) has, before it in the
same definition, the mark `(* PORT-GAP(papp): [F] ... *)`: the function in
square brackets as the use writes it, nothing else in square brackets, and
what runs at the use (or that the definition was not read), in the port's
own words and with the place, not with a line of the compiler. The lint
prints each use that keeps its mark; a use that needs a mark and has none,
and a mark that is not needed, are errors. A partial application WITHOUT
`pappN`: the lint finds by itself A DEFINITION THAT IS ONE (`Definition g
: .. := M.f a.`: the whole body is a declared function and fewer arguments
than its declaration has), counts the arguments as words and judges it as
a `pappN`; it has the mark only if the lint asks for it. Inside a larger
term the lint sees such a place only through a mark: put the same mark
and run the lint; take the mark off if the lint says that it needs none.
There, without a mark, the lint does not see the place: write `pappN`.
`make papp` (a part of `make check`) is a second
step after the lint, and no check by itself: for each use that the lint
passes of a function of a ported file of Simplify, it looks for the
definition in `extracted/`, in the module where the compiler has it, and
wants more parameters there too; what it does not find there is an error.
A FUNCTION OF THE STANDARD LIBRARY (`papp1 Option.map f`): `decl/ARITIES.tsv`
has no number for it. The lint leaves such a use to `make papp`, which
reads the tree's own `stdlib/`, as words, and wants more parameters in the
definition there than the use gives arguments: then the use has no mark.
It looks only for a value of a unit of the library itself (`List.map` in
`stdlib/list.ml`; not for what `Set.Make` or `Map.Make` makes), and counts
only parameters that are plain names; any other use keeps the mark, with
what `make papp` says of it. THE LIMIT: a compiler of the first stage is
linked with the standard library of the compiler that builds it. That
library is not of this repository, and no tool here reads a definition of
it: such a mark goes on the reading of the tree's own library only.
A FUNCTION OF THE FILE that is given its first arguments by `pappN` (a
ported recursive function passed as a value, `~simplify_expr`, is `papp1
simplify_expr fuel`) is checked by `make papp`, not by the lint: the
definition in the file's own extracted text, in the module where the file
binds the name by `Definition`, `Fixpoint` or `with`, must have more
parameters than the use gives arguments. The fuel counts as an argument
here, though the extraction erases it: that only makes the rule stricter.
A LOCAL FUNCTION (a local `let rec`, section 3) that is given its first
arguments by `pappN` is checked by `make papp` too, in ONE shape and by
uniqueness, since the tool follows no scope: the file has one `let f`, it
is `let f := fix f (binders) .. := .. in`, no other thing of the file has
the name f, and the use stands in the same `Definition` or `Fixpoint` D,
inside the `fix` or after its `in`; the extracted definition of D has one
line `let rec f` inside it, with more parameters than the use gives
arguments. The rules below hold for it with the head of the `fix`.
A use that `make papp` cannot pass has the mark, which says what the
extracted text has: a local function that is not read so (bound by `fun`,
or twice); a definition that is another name or an application; a
function inside a functor; a function with no more parameters than it is
given. `make papp` IS NO ELABORATOR AND NO RESOLVER OF ROCQ'S NAMES: it
reads words, counts the head of the binding as it is written, and accepts
nothing that Rocq could have completed. So it also refuses the use, so
that it needs the mark, unless the words show that the OCaml use gives no
more arguments than are written, and which function is meant. Write such
a function so:
- it and its use stand outside any `Section` (after a section Rocq gives
  the function the section's variables as arguments);
- the head of its binding, from the name to `:=`, writes every parameter
  that the use gives and at least one more, each as `(names : type)` or a
  plain name, and has no brace but `{struct x}`, no square bracket, no
  backquote and no number anywhere; its types, and the type of the result
  if it writes one, are made of names, round brackets, `->`, `*`, commas
  and colons (an implicit parameter can hide in the type of the result:
  `: forall {n : nat}, ..`);
- its body is no `fun` and no `fix`, also after `let`s (a `fun {n : nat}`
  there is an implicit parameter too);
- every sentence of the file begins with one of the words that
  `tools/papp.py` lists (`Definition`, `Fixpoint`, `Inductive`, `Record`,
  `Parameter`, `Module`, `End`, `From`, `Import`, `Extract`, `Local Open
  Scope`, and a few more): no `Set Implicit Arguments`, no `Arguments` of
  the function, no `Notation`, no attribute, no proof;
- the use stands after the binding, or in its sentence, with no `Import`
  or `Require` between them, and not outside the module of the binding;
- its name is not used for a variable anywhere in the file (a parameter, a
  `let`, a pattern, a field of a record).
A use that `make papp` passes has been checked only under these shapes;
`tools/papp.py` lists what it does NOT establish (the term that Rocq
elaborates is not looked at; a coercion, a notation of the kit, or any
mechanism that the tool does not know is not implied safe). `make papp`
prints each such mark that stays, and a mark
that is not needed is an error there. The mark of a function of the file
stands before a `pappN` of it: without `pappN` a function of the file that
is given its first arguments is a `let&` value with no mark (above), and
the lint does not read such a place through a mark as it does for a
declared function.

| OCaml | Rocq |
|---|---|
| `match f x with ...` | `let! tmp1 := f x in match tmp1 with ... end` |
| `if c then a else b`, `match x with p -> a \| q -> b`, at the end of a definition, of a branch or of a block, `a` and `b` values | `if c then ret a else ret b`, `match x with \| p => ret a \| q => ret b end`: the `ret` at the end of EACH branch, not around the whole (never `ret (if c then a else b)`). Such a choice that is a part of a value (an argument, an operand) stays inside the value |
| `if c then e` (no `else`) | `(if c then e else ret tt) ;; k` |
| `a \|\| f x`, `a && f x` | `or_else a (f x)`, `and_then a (f x)`; of values: `\|\|`, `&&` |
| `x = y`, `<>`, `<`, `+` on integers; `not` | `x =? y`, `<>?`, `<?`, `+` (`Z`); `negb` |
| a literal integer other than 0 and 1 | `i2` .. `i10`, `i16`; else `Definition i255 : int := 255.` with `Extract Inlined Constant i255 => "255".` |
| `Misc.fatal_errorf "..%a.." p x` | `fatal_errorf2 "..%a.." p x` (the number of arguments; join the lines of the string) |
| `Format.fprintf ppf "..." a` | `Format.fprintf1 ppf "..." a` |
| `assert e`; `assert false` | `(let! tmp1 := e in assert_ tmp1) ;; k`; `assert_false` |
| `raise E`; `raise (E v)` | `raise_ M.E tt`; `raise_ M.E v` |
| `try e with E -> h` | `try_with (fun _ => e) M.E (fun _ => h)` |
| `match e with exception E -> h \| x -> k` | `match_exn (fun _ => e) M.E (fun _ => h) (fun x => k)` |
| `match e with exception E p -> h \| exception x -> g \| y -> k`: several exception cases, or a case for every exception | `let* next := try_with_any (fun _ => try_with (fun _ => let* result := e in ret (fun _ => match result with \| y => k end)) M.E (fun p => ret (fun _ => h))) (fun x => ret (fun _ => g)) in next tt`: one handler for each case, that of the first case innermost (`try_with` for a named exception, `try_with_any` for every exception); neither a handler nor the last case runs its body there: each answers a function that runs it, and `next tt` calls that function after, outside every handler, as OCaml runs the bodies |
| `ref v`, `!r`, `r := v`; `lazy e`, `Lazy.force l` | `mk_ref v`, `get r`, `set r v`; `lazy_ (fun _ => e)`, `force l` |
| `lazy v`, where `v` is a value (a constant, a constructor without arguments, a name, a function) | NO FORM: say it and stop. OCaml makes no suspension for it (the lazy value is made already forced: `classify_lazy_argument` in `typing/typeopt.ml`); the kit's `lazy_` makes one. The three `lazy` of the files of Simplify are of calls |
| `while c do b done` | `while_ (fun _ => c) (fun _ => b)` |
| `x == y`, `compare x y`, `x = y` not on integers | `phys_equal x y`, `poly_compare x y`, `poly_equal x y` (calls) |
| `a / b`, `a mod b` on integers | `int_div a b`, `int_mod a b` (calls: they may raise) |
| `E v` as a value (`raise_with_backtrace E bt`) | `exn_make M.E v` |
| `f ?opt:None x`, `f ~opt:v x` (optional argument) | `f None x`, `f (Some v) x` by place |
| `p when c -> e` | the pattern, then `if c then e else` the other cases; a `c` of constants and parameters only may be a second scrutinee (`match x, c with p, true => e`), marked loose |

## 3. Recursion

A recursion that Rocq sees to end (on a list): a plain `Fixpoint`. Any other:
`fuel` is the FIRST parameter, and the function is

    Fixpoint f (fuel : fuel) ... {struct fuel} : M R := recursive! fuel in BODY

Every recursive call in BODY, or use as a value, takes `fuel`. Mutual
recursion: `with`. A local `let rec`: Rocq's own `let f := fix f (fuel :
Port_monad.fuel) ... := recursive! fuel in ... in` (not `let&`). A caller
outside the recursion: `let_fuel! fuel in f fuel ...`. In the identity build
the fuel is a proposition, which the extraction erases: the extracted code
is the compiler's `let rec`. IN THE REAL BUILD the fuel of a run is the
number that the run is given. `recursive! fuel in BODY` is out of fuel
where `fuel` is `Out`, and BODY with the smaller fuel otherwise. `let_fuel!
fuel in k` is `k` with the number of the run as a `fuel`: a function that
is made there and used later (`papp1 simplify_expr fuel`) HOLDS that fuel.
`while_` runs its body at most that number of times. HUMAN: there is no
axiom in the real build; a statement of Rocq about a function can only be
about runs for which the fuel was enough, and that it holds of the OCAML
code is NOT established now (section 8).

## 4. Types

- A VARIANT of `decl/` has the compiler's constructors; one with an inline
  record takes the fields BY PLACE: `Closure_info.Closure code_id _ _ _ _`.
  Write the `match` as the compiler does. Rocq prints the constructors by
  their full names; a match on a variant that has an inline record is
  printed as the application of one function for each constructor (section
  7), and a case `_` as one function for each constructor that is left.
  A type that an interface declares EQUAL to a type of another unit and
  gives again with its constructors (`type t = Lambda.zero_alloc_attribute
  = Default_zero_alloc | ..` in `zero_alloc_attribute.mli`) has no
  constructors of its own in `decl/`: they are those of the other type,
  written by that unit (`Lambda.Default_zero_alloc`).
- A RECORD of `decl/` has the compiler's fields: `{| Simplify_simple.simples
  := a; Simplify_simple.simple_tys := b |}` in terms and patterns. Write a
  field with the module's OWN name,
  not a short name of Simplify_import: `r.(S.simples)` is printed as the
  call `S.simples r`, which OCaml refuses. And a record that is TAKEN APART
  must have its TYPE by the module's own name where the value comes from
  (the binder `(x : Simplified_expr.simplified_apply_)`, the call
  `Simplify_simple.simplify_simples`): Rocq prints the fields of the
  pattern under the name by which the type was written, and through a
  short name that is `Simplify_import.SE.apply`. A mutable field is set by
  `M.set_f r v`.
- A RECORD UPDATE `{ t with f = v }` is a SETTER of the file, defined once
  for each set of fields that the file updates, before its first use:

      (* 12, 40 and 57-59. [{ t with typing_env }] *)
      Definition update_typing_env (t : Downwards_env.t)
          (typing_env : TE.t) : Downwards_env.t :=
        {| round := t.(round); typing_env := typing_env; ... |}.
      Extract Inlined Constant update_typing_env =>
        "(fun t typing_env -> { t with typing_env = typing_env })".

  and `update_typing_env t v` at each place (a VALUE: `ret (update_.. t
  v)`, `let& t := update_.. t v in`). The Definition says in Rocq what the
  update is, with ALL the fields; the text is what OCaml reads, in exactly
  this form (`t`, then one parameter for each field, with the field's
  name, in the order of the compiler's text; `update_f_g` for two
  fields). Rocq does not compare the two:
  `tools/lint.py` does, as words (each field of the text is given its
  parameter, every other field is `g := t.(g)`). THE NOTE before the
  Definition names EVERY place of the compiler's file where a record
  update of that type gives exactly these fields, in this order: the line
  where the update begins, or its lines (`57-59`). `make given` checks the
  note both ways against `decl/UPDATES.tsv` (each place that is named is
  such an update, and each such update is named), and that the record of
  the Definition has the fields of the compiler's type in the order of
  the type. A field whose new value is a call: `let!` before the setter if
  it is the only one, else `let*` each (section 2, records). In a file of
  `tools/portgen/FILES` the note has the lines and the words `A record
  update.` (`(* 12, 40 and 57-59. A record update. *)`); `make given`
  reads only the lines.
- What `decl/` marks `PORT-GAP(type)` (a GADT, a few records): its makers
  `mk_C` and its eliminator `match_T`, as `decl/` says.
- A COERCION of a private abbreviation (`(x :> int)`, where `x` is a name
  of the type `M.t`, which is `private int`): the pure function that
  `decl/` declares after the type, `M.coerce_t_to_int x`. `decl/` has one
  for each such coercion that the files of Simplify write of a name; do
  not declare it in the file.
- A type that the file itself DEFINES: a Rocq `Inductive` or `Record` with
  the compiler's names, if it is a plain variant or record (Rocq prints the
  OCaml definition, and one function for each field of a record: a function
  of the file that only reads the field of its name IS that projection;
  mark it `PORT-GAP(loose)`). Else (inline record, GADT, mutable field,
  polymorphic variant, a field named `unit` or another name that the
  extraction changes): either the OCaml definition verbatim (below) with,
  in Rocq, what `decl/` has for it copied into the file; or, to keep the
  definition at its place (inside a module
  of the file), the Rocq type under the name `t_` with its `Extract
  Inductive t_ => "t" [...]`, then `Definition t : Type := t_.` and `Extract
  Constant t => "| A | B of { x : int }".`: Rocq prints `type t = ` and
  that text. Before it, the note of the lines of the compiler's
  definition. The strings of `Extract Inductive` are THE FORM of `decl/`
  for that definition, and no other text (`x__1 ..` for the arguments,
  `f__1 ..` for the cases, `x__0` for the value; the header of
  `tools/given.py`, R3, has it in full): `make given` makes the form again
  from the OCaml definition that the file gives, compares, and counts the
  arguments of the Rocq constructors. Mark `PORT-GAP(type)` only what it
  cannot check, and say why: a type that is written out in the directive
  (polymorphic variants, a tuple with labels); a definition that is not
  the compiler's text as it stands (the types of a recursive group in
  another order); functions that are written for the file (the maker and
  the accessors of a record with a mutable field).
- WHERE A STRING IS READ. Rocq copies the strings of a type to each use of
  the type, and OCaml reads a name of a string by what is in scope AT THE
  USE. A string that writes a constructor or a field bare, or that names
  the type by its own name, can mean another type there than at the
  definition (a later type with those names, or of that name), and the
  extracted file still type-checks: the value is then laid out as the
  other type. So `tools/portgen` writes every string of a type of the
  file (what builds a value of it, what matches one, what reads or sets a
  field) with A NAME THAT IT MAKES FOR THE TYPE: `port__`, then the
  modules of the file around the type and the type's name, each after its
  length (`port__12_Prim_rewrite_1_t` for the `t` of `Prim_rewrite`). After
  the OCaml definition of the type, and before anything that Rocq prints
  with one of its strings, it writes `Definition port__12_Prim_rewrite_1_t
  : Type := t_.` (OCaml: `type port__12_Prim_rewrite_1_t = t`), and each
  string gives the made name as the type of what it builds or takes apart:
  `(Remove_prim : port__12_Prim_rewrite_1_t)`. Read from the left, a made
  name gives back its parts, so no other type of the file has it. And NO
  TYPE THAT THE COMPILATION OF THE FILE CAN SEE may have a name that
  begins with `port__`: the tool refuses a file if the file declares such
  a type anywhere, or if a compiled interface on the load path of its
  typed tree declares one at any depth. OCaml then takes the constructor
  or the field from this type at every use, or stops: where the made name
  is not in scope (a type of a module of the file whose string is used
  outside the module) the extracted file does not compile.
- THE STRING OF THE TYPE ITSELF (after `Extract Inductive .. =>`) is the
  type's own name, and Rocq prints it bare wherever the text names the
  `Inductive`: in a later type outside the module of the type the bare
  name can be another type. A type whose name in Rocq is a `Definition`
  with the compiler's text (`Definition t : Type := t_.`) is named by that
  definition, which Rocq prints with its modules (`First.t`). A type that
  has no such definition (a type of a group, a type whose name is taken
  in Rocq, an abstract record of a group) is named, in every type after
  the definition of its made name, BY ITS MADE NAME (`Definition alias :
  Type := First.port__5_First_1_t.`).
- `tools/scope.py` looks at what was extracted: for each extracted file
  it compares what every constructor and every field means with what it
  means in the compiler's file, definition by definition, and asks that
  each made name is declared once and is that declaration wherever it is
  written (its head says how, and what it does not see). It reads the
  texts written by hand and the strings of `decl/` in the same way. NOT
  YET COMPARED, BY IT OR BY ANYTHING ELSE OF THE GATE: what a TYPE NAME in
  a type means. A text whose string names a type bare, at a place where
  the bare name is another type of the file (`type alias = First.t`
  printed as `type alias = t`), gives that type another meaning; the type
  check against the compiler's interface sees it only where the interface
  gives the type with its definition.
- OCaml text that must be in the extracted file as it is (`open!`, such a
  type, `exception E`, a functor application, a wrapper with an optional
  argument) goes between a line `(*OCAML` and a line `OCAML*)` (copied to
  the head of the extracted file) or `(*OCAML-END` and `OCAML-END*)` (to its
  end). Before it, the note of the compiler's lines that it is: `(* 17 *)`,
  `(* 18-23 and 43 *)`; with words after a full stop if it does not stand
  where the compiler has it (`(* 120. The exception stands at the head of
  the extracted file. *)`). Mark it `PORT-GAP(verbatim)` only if it is NOT
  the compiler's lines (a wrapper, text that the port itself needs), and
  say why.
- GIVEN TEXT. A block and the strings of a directive (`Extract Constant`,
  `Extract Inlined Constant`, `Extract Inductive`; write no other
  directive) are OCaml that Rocq copies and does not read. `make given`
  (`tools/given.py`, a part of `make check`) compares each of them with
  the compiler's file, as tokens. A text is the compiler's LINES that the
  note before it names (a block; the text of `Extract Constant`, which
  holds what follows `type t =` or `let x =`); or a SETTER (above); or THE
  FORM of a type whose definition the file gives (above); or the
  constant's own name, the pair of an exception, a number (any one
  number of OCaml: `32`, `0x1F`, `0.`, `1e3`, `(-1)`; an integer is that of
  the Rocq `Definition`; for a `Parameter`, as for every float, a literal
  of the compiler's lines that the note names). A NOTE OF LINES is a comment that begins with the
  lines, `(* 12-20 *)`, `(* 12-20 and 43. Words. *)`; it stands before the
  text, and only comments and sentences without a body (`Parameter`,
  `Inductive`, `Record`, the `Definition` of the directive) stand
  between. A text that is none of these needs a mark over it:
  `verbatim`, `type`, `update`, `init`, `decl` or `unported` (section 5).
  A mark `verbatim`, `type` or `update` is an error if EVERY text under it
  holds one of these (the mark is not needed: a note of lines is enough);
  a mark `init`, `decl` or `unported` may stay over text that holds.
  `GIVEN_ALL=1 make given` prints one line for each text: what holds, and
  by which of the differences that are allowed. The header of the tool
  says what it does NOT establish: above all, that the ported code USES
  the setter, the maker or the number where the compiler has the update,
  the construction or the number.
- An exception of the file: `exception E` verbatim, `Parameter E : exception
  unit.` and `Extract Inlined Constant E => "((fun () -> E), (function E ->
  Some () | _ -> None))".` WHAT IT MAY CARRY: `unit` (a constant exception)
  or `string`. In the real build an exception can be raised, made a value
  of or handled only if its argument has one of these types: Rocq refuses
  the other uses (`monad/real/Kit_refuses.v`), and `make exceptions`
  (`tools/exceptions.py`, a part of `make check`) refuses the declaration,
  so that an exception which nothing uses yet does not pass. The tool
  reads the type AS IT IS SPELT: never give the name `unit` or `string`
  to another type in a file (the tool would take the declaration; Rocq
  would still refuse each use). For an
  exception that carries another type, report it: the kit needs one
  more case. Write the sentence in this form and no other (one name, no
  `Axiom`), and never name the class `Carried` in a file. In the real
  build `E` is a parameter, and Rocq knows its type only: its NAME, by
  which it is told from every other exception, is a contract
  (`contracts/README.md` has the rule of names).
- A module that the file makes with a functor (`module SCC =
  Strongly_connected_components.Make (...)`): the OCaml line verbatim, and
  `From Simplify.decl Require Import Foo__local.`, which declares it
  (`decl/README.md` lists the seven files that have one).
- A ported function with an OPTIONAL parameter: `(x : option T)` by place,
  and at the end `(*OCAML-END let f ?x a = f x a OCAML-END*)`.
- One name space: where a type of the file has the name of a function or a
  field, the TYPE gets one `_` after it; a name that is a word of Rocq gets
  one too (`exists_`). So does a VARIABLE OF A PATTERN whose name Rocq
  would read as a constructor there (`left`, `right`, `inl`, `conj`, ...:
  a constructor of Rocq's library that is in scope without a module's name
  in a file that imports the kit); a parameter that is one name keeps it,
  since Rocq reads a binder as a variable. The tool has the list of those
  names, made by asking Rocq; it does not know a constructor with a small
  first letter that another import brings into scope: there Rocq decides.
  The word `is` gets one too. Where a parameter is named `t`, write the type
  `Foo.t`; where a variable has the name of a type, give its type by a cast
  after the `fun`, not in the binder.
- A donor that does not `open! Simplify_import` does not import
  `decl/Simplify_import` either: its own `module X = Y` lines are `Module X
  := Y.`, its `open! Flambda.Import` is `Import Flambda.Import_.` For `@` on
  lists add `Local Open Scope list_scope.` after the two scopes. A function
  that takes two pairs apart: name them and write `let* '(a, b) := ret pat
  in`. A `\n` in a format string is a real line break in the Rocq string.

- FORMS THAT PORTED FILES USE; read the file. A record with a mutable
  field (the type abstract, a maker, a getter and a setter in `M`):
  `Rebuilt_static_const.v`. Several types of one file with the same
  constructors (`Invalid`, `Invalid_`, `Invalid__`, each told its OCaml
  name): `Expr_builder.v`. A functor of the file: a Rocq `Module` with a
  `Section` whose variables are the functor's members
  (`Simplify_unary_primitive.v`), or a function of those members
  (`flow/Data_flow_graph.v`), or a Rocq functor over a module type of
  `decl/` (`Simplify_binary_primitive.v`). Polymorphic variants:
  `env/Downwards_env.v`.
- INSIDE A ROCQ FUNCTOR (facts found by trying): a directive on a
  `Parameter` of the body is not honoured, and Rocq says nothing; a module
  of `decl/` that the body names through an alias (`Module R :=
  Target_ocaml_int.`) loses its directives there (Rocq prints
  `R.Set_.cardinal`), and its value names get in the way of local
  variables (`machine_width0`): give it to the body through an identity
  functor of its module type, as `Simplify_binary_primitive.v` does. A
  module cannot be named `Set` in Rocq: `decl/` says `Set_`, and where
  Rocq must print that name (under a functor's parameter) an OCaml head
  gives the compiler's modules the name.
- A LOCAL FUNCTION USED AT TWO TYPES: `let&` gives it one type (and with
  the types as arguments Rocq prints `Obj.magic`). Write Rocq's own `let`
  of the `fun`: Rocq prints its body at each use; mark it loose. Or make
  it a definition of the module (section 5, the kind `named`).

## 5. Gaps: never hidden

A comment that BEGINS `(* PORT-GAP(kind): words *)`, at the place. The kinds:
`unported` (a function left as a parameter: the mark, `Parameter f : ... ->
M r.` and `Extract Constant f => "fun _ -> Misc.fatal_error
""PORT-GAP(unported): f""".`); `partial` (part of a body replaced by
`fatal_error "PORT-GAP(partial): ..."`); `loose` (ported, but not line
beside line: say what differs; an attribute such as `[@inline]` that is not
kept); `order` (you are not sure of the order of evaluation); `type`,
`verbatim` and `update` (OCaml text of the file, or a setter, that `make
given` cannot check: section 4; such a mark is an error if `make given`
checks EVERY text under it, and the note of lines is enough then); `papp`;
`record-order` (section 2); `init` (a top-level value
that the compiler computes with effects when the module starts: a
`Parameter`, its OCaml text verbatim, and `Extract Inlined Constant x =>
"x".`); `decl`; `named` (below). Prefer a marked
gap now to a long fight: the first version is for the structure.

A LOCAL FUNCTION OF THE COMPILER AS A DEFINITION OF THE MODULE (the kind
`named`). A function that the compiler defines inside another function (a
local `let`, a value of a local functor) stays local here where it can
(sections 2 and 3). It becomes a `Definition` of the module, just before
the function that it is local to, in two cases only: a statement (of
`contracts/`, `proofs/` or `against_model/`) must speak of it by a name;
or Rocq's local `let` will not do (section 4: it is used at two types;
or it is a value of a local functor, which is no term of Rocq).
The owner of the compiler's files allowed such names (26 November 2026).
The rule:
1. THE NAME is the function around it and the local name, as the compiler
   writes them, joined by `_`: `simplify_check_possible_results` for
   `check_possible_results` of `simplify`. A local thing inside a local
   thing has the three parts (`simplify_For_kind_result`: the value
   `result` of the local functor `For_kind` of `simplify`). No number,
   and no abbreviation that the compiler's text has not.
2. Where the compiler's local name does not say what the function does
   (`loop`, `aux`, `f`), words of the port stand in its place in the
   name, and the mark has both.
3. THE NAME IS NO NAME OF THE COMPILER: it is no word of the compiler's
   file or of its interface, and no value that `decl/` has for them. (A
   rule of words: a name that a module of the compiler gets by `include`
   or from a functor is not written in the file.) And it is the name of
   one definition only in its ported file.
4. ITS FIRST PARAMETERS in round brackets are the variables of the
   function around it that the local function uses, in the order in which
   the compiler binds them. ANOTHER LOCAL FUNCTION THAT IT CALLS is such
   a variable. It comes in as a function, as the compiler's closure has
   it (`result_invalid` for `simplify_check_possible_results`); or, where
   that cannot be (the other is used at several types, and a parameter of
   Rocq has one), the definition calls the other definition and takes the
   variables that the other one needs; the mark's words say which. Each
   variable must be a VALUE where the compiler defines the local function
   (already computed there, or a function): the calls then run what the
   compiler runs, in the same order, and no computation moves. The
   function around it keeps its local name for the definition where the
   compiler's text uses that name as a value (`let& f := fun x => NAME a b
   x in`). The other parameters follow: what the port must pass besides (what stands
   for the argument of a local functor; a member of the functor around
   it that is used at several types), and then the local function's own,
   as the compiler has them; the mark's words say what the first of
   these stand for. Types are in curly brackets (the extraction erases
   them). The body is the port's lines of the local function, and the
   function around it calls the definition with those variables.
5. THE MARK stands between the note of lines (the lines of the local
   function in the compiler's file) and the definition: `(*
   PORT-GAP(named): [LOCAL] of [ENCLOSING]; words. Its first parameters
   are [a] and [b] of [ENCLOSING]. *)`. The head of `tools/named.py` has
   the whole form.
6. THE LIST: `README.md` has one table of all of them. `make named`
   (`tools/named.py`, a part of `make check`) compares the marks with the
   table, both ways, and asks rules 1 and 3 and what a reading of words
   can ask of rules 4 and 5; its head says what it does not establish
   (that the body is the compiler's local function, that the parameters
   are the compiler's variables, all of them, and values, and that each
   use passes the right ones: a reader's part, as for every definition).
The extracted file then has a function of that name in that module, which
the compiler's file has not. Rocq writes no comment there: the table is
what tells a reader of the extracted file that the name is the port's.

## 6. The work

    # rocq, ocamlc.opt and ocamlformat 0.29.0 on the PATH;
    # CMI_ROOT: the _build/default of a dune build of the compiler
    make CMI_ROOT=ROOT extracted/DIR/foo.ml          # one file
    make CMI_ROOT=ROOT _build/check/DIR/foo.status   # its types

A SHELL SCRIPT OF THE FOLDER BEGINS WITH `set -eu`, after its comment and
before its first command. With that line the shell stops the script at a
variable that is not set, and at a command that fails WHERE THE SHELL
LOOKS AT THE STATUS OF THE COMMAND. That is not everywhere. The script
goes on after a command that fails:

- in a pipe, if it is not the last command of the pipe (`a | b` ends as
  `b` ends);
- inside `$( )`, unless the `$( )` is all that is given to a variable
  (`x=$(a)` stops; `echo $(a)`, `local x=$(a)`, `for f in $(a)` do not);
- inside `<( )`;
- in the test of an `if` or a `while`, before `&&` or `||`, after `!`,
  and anywhere in a function that is called in one of those places.

So the line alone does not make a script right. A command whose failure
must stop the script stands alone, with its output in a variable
(`x=$(a)`) or in a file, and what it wrote is read from there. A command
that may fail on purpose stands in a test (`if`, or `||`), and a variable
that may be left out is given a default or read as `${X:-}`. `make` asks
for the line, and for no more, before it compiles a file (`make shells`).
That a script is right under the line is read, and tried: the script is
run with a thing that it reads taken away, and must then end with a
status that is not 0.

One process; no `-j`. A file is committed when both builds of Rocq compile
it AND `extracted/DIR/foo.ml` type-checks (`overlay` is enough: the
compiler's module with your definitions in the place of its own has the
compiler's interface; `strict`: your file has the whole interface).
`make real` also compiles the laws of the kit, the contracts and the first
lemmas about ported files (`monad/real/Kit_laws.v`, `contracts/`,
`proofs/`; section 8). A lemma of `proofs/` is about the text of a ported
file: if you change a ported function that a lemma is about, `make` may
stop at the lemma. Report it; do not take the lemma away. One
commit a file: the `.v` and its `extracted/` file, nothing else. Read your
extracted file beside the donor before you commit: that reading is the
review. If OCaml says `Unbound record field`, `This form is not allowed as
the type of the inlined record could escape`, or a name is not the
compiler's, the cause is in section 7.

A CHANGE THAT ONLY WRITES NAMES OTHERWISE (`tools/samecode.sh REV`; not
part of `make`; CMI_ROOT set as for `make`): it compiles the extracted
files and the runtime of this folder and those of the commit REV and
compares the bytecode instructions that `ocamlc` makes of each
(`-dinstr`). The instructions hold no name of a variable and no spelling
of a module. So a mend that only respells (an abbreviation of a module, a
constructor without its module, a variable without its number) must give
`78 with the same instructions`, and the runtime the same; where the
instructions differ, or a file is on one side only, the script names the
file. From checkpoint 5 to checkpoint 6 all 78 are the same (and the
script says that the runtime has one file more, the empty
`port_abbreviations.ml`). Run it before you send such a mend, and say
the lines that it prints.
WHAT THAT LINE SAYS, AND WHAT IT DOES NOT. It says that `ocamlc`, with
the flags of `tools/check.sh`, makes the same bytecode of the two texts
of each file; both are compiled now, against the same compiled
interfaces and the same `.mli` files of this tree, not against the
compiler as it was at REV. It does NOT say that a constructor written
without its module is the constructor of the same TYPE as before:
constructors of two types can have the same instructions (read the
places, or compare OCaml's typed trees). It says nothing of native code,
and it is not a proof about the program. Two kinds of places are made
blank before the comparison, and nothing else: the place of a failed
assertion (where the instructions build it and raise `Assert_failure` at
once) and the text of a `__LOC__`, both only when they name the file
itself; they change when lines move. The last line of the script counts
them.

THE LINK TEST (`tools/linktest.sh`; not part of `make`): in a SCRATCH work
tree of the compiler, `tools/linktest.sh swap TREE` puts the extracted
files in the place of `middle_end/flambda2/simplify/*.ml`, adds
`runtime/port_monad.ml` and the empty `runtime/port_abbreviations.ml`, and
gives the library `-nolabels -w -a` in its dune file: the one change that
linking needs outside the extracted files and those two.
Build the compiler there before and after the swap (`make boot-compiler`,
`make compiler`) and compare `tools/linktest.sh sums TREE main`: after
the swap the compiler of stage 1 holds the extracted Simplify and compiles
all of stage 2, so an object file that differs is a file that the two
Simplifys do not treat alike. Never commit that tree.
TERMS THAT NO OCAML SOURCE GIVES (`tests/fl/`; not part of `make`): the
compiler's test tool `fexprc` reads a term in Flambda's text form and runs
Simplify on it. `tests/fl/run.sh` runs six such terms through a copy of
`fexprc` built with the compiler's Simplify and one built in the scratch
tree after the swap, and compares the exit status, the output and the
messages. `tests/fl/README.md` says how the copies are built, which
functions each test is for, and what to know to write another.

THE GATE (`tools/gate.sh BUILD_ROOT`; not part of `make`: it runs `make`)
is ONE COMMAND THAT ASKS WHAT A COMMIT OF THE PORT MUST HOLD. Run it in a
work tree that has only its tracked files (a new `git worktree`; `git
clean -xdn .` shows what else a tree has), with the `_build/default` of a
build of the compiler from the sources of that tree. It prints each thing
that it asks with the answer, one line each, and exits 0 only if every
answer is yes:

- `decl/` made again from the build root is the `decl/` of the tree, file
  by file (`README.md` apart), and each text that a file of `decl/` names
  is the text that the commit has;
- the `.ml` files under `extracted/` are those of `make list`, the `.ml`
  files under `runtime/` are the two of the kit, each folder has its
  `.ocamlformat`, and neither has another file, tracked or not;
- the folder's `dune` file is the one stanza `(include_subdirs no)`, and
  no other file of dune or of opam is in the folder;
- every tracked path of the folder is made only of letters, digits and
  the characters `_ . / + -` (the other things read the names by lines
  and by words);
- every `.ml` and `.mli` file for which ocamlformat is not disabled is as
  ocamlformat leaves it;
- every shell script has the line `set -eu` before its first command
  (`tools/shells.py`; `make` asks it too, before it compiles a file);
- `make` from nothing exits 0, and `git status --porcelain` is empty
  after it: the extracted files and `PROGRESS.md` are made again as they
  are committed;
- `make list-of-record` exits 0, and the five generated files of
  `against_model/` that it makes again (`tools/listgen`) have the bytes of
  the committed ones;
- the make leaves nothing in the folder but `_build/`.

The make is the long part (about 25 minutes, one process); it is not run
if an answer before it is no. The head of the script has the whole list
and what the gate does NOT ask: which paths a range of commits changes,
who made the commits and how their subjects read, which words the texts
use. RUN IT BEFORE YOU SEND A CHECKPOINT, and send its lines.

## 7. What Rocq's text looks like, and known problems to look at later

WHERE THE EXTRACTED TEXT IS NOT THE COMPILER'S (directives alone cannot):
no labels; `let () = e in` for `e;`; a variable that is bound again gets a
number (`dacc0`, `dacc1`), also one with the name of a field of a record
that the file defines; a name that a text of `decl/` holds besides its own
has the whole module name; the cases of a match are in the order of the type;
`a :: []` for `[a]`; a function or an operator of the standard library
that the kit or `decl/Stdlib_.v` gives is applied with its path
(`Stdlib.not b`, `Stdlib.( + ) a b`, `Stdlib.( && ) a b`): the kit's texts
are written with `Stdlib.` so that a name of the file cannot take their
place (problem 11); an optional argument is the applied text `(fun x__1
x__2 -> F.f ?l:x__1 x__2) None a`; a match on a variant with an inline
record, and the building of such a constructor, are applied functions (`(fun
f__1 f__2 x__0 -> match x__0 with ...) (fun a -> ...) (fun b -> ...) x`);
in EVERY match the body of a case with several patterns, or of `_`, is
written once for each constructor that it stands for (a `_` over a type of
30 constructors is 30 cases); a record that the file defines brings one
function for each field (`let name i = i.name`);
`try`, `match .. with exception`, `while` are calls of `Port_monad`
(`runtime/port_monad.ml`), `lazy e` is `Stdlib.Lazy.from_fun` (a
suspension, also where OCaml would make none: `lazy` of a value has no
form, section 2); a local function is
`let f = fun x -> ...`; each definition has a comment `(** val f : ... **)`
with its Rocq type. The only `open` lines that Rocq writes are `open
Port_monad` and, in some files, `open Port_abbreviations` (an empty module:
see ABBREVIATIONS below): each file of `decl/` ends with an empty module of
its own name, and Rocq then opens no declared unit and prints each declared
name in full (so no name of the file or of OCaml's library can be hidden by
such a line).

ABBREVIATIONS OF MODULES (`tools/aliases.py`, run by `make` for the
extraction of each file; facts found by trying). Rocq keeps the OCaml text
of a declared name under the name by which the file REACHES it, and when an
abbreviation of a module is made (`Module UA := Upwards_acc.`) the texts of
that module are copied for the new names. So `UA.uenv` and
`Upwards_acc.uenv` have each a text, and a directive given later for the
one does not change the other. The tool gives, for the extraction of one
file, the directive `Extract Inlined Constant ...Simplify_import.UA.uenv =>
"UA.uenv".` (and `Extract Inductive` likewise) for each name of each
module that has an abbreviation: the text of `decl/` with the module's
path replaced by the abbreviation. It knows three kinds of abbreviation.
(1) Those of `Simplify_import`, when the file says `Require Import
Simplify_import` and its OCaml head says `open! Simplify_import` (one of
them is left out if the OCaml head binds a module of that name). (2) Those
of the file's own library `abbrev/FILE/Port_abbreviations.v` (section 1).
What Rocq prints by its own name through such a library (a declared type
that takes a parameter, a field of a declared record, a module type), it
prints as the compiler does (`T.Join_analysis.t`), after a line `open
Port_abbreviations` that it writes at the head of the extracted file;
`runtime/port_abbreviations.ml` is that module, and it is empty. (3) Those
that the file makes itself at its left margin, outside any module (`Module
A := P.`): Rocq prints `module A = P` at that place. THIS KIND HAS A COST:
for it Rocq writes down the names of the whole module `P` (its types `t`,
the fields of its records), and then gives a number to each variable of
the file that has one of those names (`t0`, `env_extension0`). Use it
only for a file whose abbreviations are what the file gives to others
(`flow/Flow.v`, `Simplify_import.v`). In all three, the module must be one
that `decl/` declares outside functors and module types.
WHERE ROCQ CHOOSES THE NAME ITSELF (the type of a matched value, which it
takes as `decl/` wrote it: whole), the whole name gets the abbreviation
too, if the file writes that type and its constructors with ONE
abbreviation and never whole, and the abbreviation holds in the whole
extracted file (one of `Simplify_import` that the file does not bind again;
or one that the file makes before its first definition and binds once). So
write a type's constructors in one way in a file. A module that the file
opens (`Import Flambda.Import_.` before the first definition, `open!
Flambda.Import` in the OCaml head) counts as an abbreviation that is empty:
`Named.create_simple` is printed so.
THE FIELDS OF A RECORD of `decl/` have no text: Rocq prints them with the
module name by which the record's TYPE was reached, and through an
abbreviation of `Simplify_import` that is `Simplify_import.S.simples`
(OCaml takes it, but it is not the compiler's text). Where the fields of a
result are read, write the function that gives it whole
(`Simplify_simple.simplify_simples`, as `Simplify_apply_cont_expr.v` does):
the fields are then `Simplify_simple.simples`. A field READ written
through an abbreviation (`sorted.(LCS.innermost_first)`) is printed as a
call, `LCS.innermost_first sorted`, which OCaml refuses: write the field
whole (`sorted.(Lifted_constant_state.innermost_first)`).
CONSTRUCTORS WITHOUT THEIR MODULE. The compiler often writes a constructor
of another module bare (`Unary (Tag_immediate, x)`, `| Naked_float32 ->`),
and OCaml finds the type from the place. A ported file can ask for the
same, TYPE BY TYPE, in a comment before its `Local Open Scope` lines:
`(* CONSTRUCTORS-WITHOUT-MODULE: Flambda_primitive.unary_primitive
Flambda_kind.Boxable_number.t *)` (the names of the inductive types as
`decl/` has them, from the file's name). Every constructor of a listed
type whose OCaml text in `decl/` is a plain path (`M.C`) is then printed
bare in that file, whatever the Rocq text writes (the Rocq text still
needs the module). A constructor whose text is anything else (a function
that builds an inline record, an annotated form) and the text of a
type's eliminator stay as `decl/` has them. List a type when the
compiler's file never writes its constructors with a module, BY ANY
NAME OF THAT MODULE: `Apply.Result_continuation.Never_returns` is a
constructor of `Apply_expr.Result_continuation.t`, because
`Simplify_import.Apply` is `Flambda.Apply`, which is `Apply_expr`. (The
lists of checkpoint 7 were made by a script that looked for such places
through the abbreviations that it knew, and then took off each type with
which a file did not type-check; one place of this kind escaped it and
was found by the review.) If OCaml cannot find the type at some place
(the compiler's file has a type annotation there that the extracted
text has not), the file does not type-check: take the type off the
list. A bare constructor must be the SAME constructor. `tools/samecode.sh`
must say that all 78 files have the same instructions; that shows the
same bytecode, not the same type, so the places are also to be read (at
checkpoint 7 the review compared OCaml's typed trees of the files before
and after: each constructor that lost its module is the same constructor
of the same type).
AFTER THE ABBREVIATIONS, NO `open` AND NO `include` AT THE LEFT MARGIN OF
THE OCAML HEAD (after `open! Simplify_import`, after a line `module A =
P`): such a line could give `A` another meaning than Rocq's, the tool does
not follow it, and `make` stops. Nor may an abbreviation have the name of
a module of `runtime/port_monad.ml` (`Variable_`, `Stdlib_`).
What the tool cannot reach: an abbreviation that is only OCaml text in the
head of the file (Rocq does not know it: the names stay whole; put it in
the file's library); one made inside a module of the file; a name inside a
Rocq functor; a name that a text of `decl/` holds besides its own.

KNOWN PROBLEMS OF THE EXTRACTION (the human has put them off; none is
checked by a tool, but the first and the last in part). In the identity
build `M A` is
`A`, and Rocq's extraction takes every term for a pure one:
1. A `let!` that is not used is DROPPED with its call (also one that is the
   second value of a `match a, tmp1 with`, in the cases of `a` that do not
   look at it); used twice it stays a `let`; used under a `fun` or in a
   branch the call MOVES there
   (`let! tmp1 := f x in g (fun y => h tmp1 y)` gives `g (fun y -> h (f x)
   y)`). TWO MORE FORMS OF THE SAME: a `let*` or a `;;` between the
   `let!` and the use (the call runs AFTER it in the extracted file, and
   before it in the real build); and `let!`s that are not written in the
   order in which OCaml evaluates their uses. `make` counts the words
   (`tools/lint.py`) and, as words, refuses the forms of this that it
   knows (`make letorder`, `tools/letorder.py`: a use under a `fun` or in
   a branch, a binder or a `;;` in between, a use in the right side of a
   later `let` of Rocq, the order of the `let!`s over each sentence, two
   temporaries in a record or in records one inside the other, one that
   is bound outside the late expression and stands after the first
   argument of `and_then`, `or_else`, `andb` or `orb` or to the right of
   `&&` or `||`, one in a matched tuple). Neither knows scopes or
   shadowing; neither sees a use that the extraction erases (problem 5)
   nor a function of decl/ or of the kit that evaluates an argument late
   (problem 6).
2. Rocq's own `let x := f a in k` with `x` used once: the call moves to the
   use; not used: dropped. (Hence `let*`, which is a match and stays.)
   "Once" is once in EACH BRANCH of a match: a `let` whose variable
   stands once in each of two branches is printed in both.
3. A computation that is STORED (in a pair, a record, a variable, a
   top-level definition without arguments) is run when it is built and
   once, not where and as often as the real build says.
4. ETA: `fun x => f a x` may be printed `f a`; if OCaml's `f` acts when it
   has `a` only, the effect moves. The port ASSUMES that it does not; for
   `papp` (section 2) the lint checks it, for these places nothing does.
5. A function that returns a proposition or a type is erased with its call
   (`let* _ := (f x : M True)`).
6. The realisation strings of `decl/` are texts: a string that is not a
   function or constructor (a call) would run wherever Rocq puts it.
7. A variable named `program_branch_N` that is used once may be inlined
   even where an ordinary `let` is kept. Do not use `Program`. And
   `Extraction Inline f` puts the arguments of `f` where its body uses
   them, whatever the flags: with `Definition two (a b : M int) := ...`
   inlined, `two (tick 1) (tick 2)` may run the ticks in another order or
   twice. No ported file has an `Extraction Inline`; the kit has it for
   `ret` and `papp1` .. `papp4` only.
8. The identity build is NOT a model: its `fatal_error : forall A, string ->
   A` is a parameter, its fuel never ends. Nothing is proved in it;
   statements are about `monad/real`. That the extracted OCaml does what
   `monad/real` says is not established: it needs enough fuel, the order
   of evaluation that section 2 states, the assumption on partial
   application, AND an answer to the problems 1 to 7. Section 8 has the
   sentence that is trusted in its place.
9. `int` is `Z`: no overflow in Rocq. Physical equality and the contents of
   references are parameters. A value that the compiler's code builds once
   and names is not shared in `monad/real`: `let&` is Rocq's own `let`
   there, so a statement sees each use of the name as the value. Rocq's
   extraction of that build (none is made) writes the value at the one use
   of a name that is used once, also inside a local function, and drops a
   `let&` whose name is not used: `let& p := (a, a) in let& f := fun _ =>
   ret p in ..` becomes `let f = fun _ -> ret (a, a) in ..`, which builds
   the pair at each call of `f`. The value is the same; what can tell is
   its identity (a physical equality on it, a change of a mutable part of
   it: this is reasoned, not run). The extracted files come from
   `monad/id`, where `let&` is a match and stays (section 2).
   The printing of a fatal error is a parameter
   of the kit (`print_fatal_message`), and it runs before the raise: a
   printer may raise, so that a fatal error ENDS in a fatal error is a
   contract of its message (`contracts/README.md`); without it Rocq proves
   only that a fatal error never returns.
10. BACKTRACES are not in the model. OCaml's runtime keeps a record of the
   last exception that was raised; a raise writes it, and so does a handler
   that lets an exception go on. The state of the real monad does not hold
   it: a raise changes no state there. `Printexc.get_raw_backtrace` and
   `Printexc.raise_with_backtrace` are declared functions like the others,
   and what the port assumes of them (`contracts/Printexc.v`) says nothing
   of that record. No statement of Rocq speaks of a backtrace.
11. A TEXT IS READ WHERE IT STANDS. The OCaml text of a name of the kit or
   of `decl/` is put at each use as it is, and OCaml reads its names
   there. A text that is ONE NAME WITHOUT A MODULE would be the file's
   own variable or function if the file binds that name around the use,
   and the compiler's files do bind such names (a variable `max`, a
   parameter `compare`, a function `compare` of a module of the file).
   SO THE TEXTS OF THE KIT AND OF `decl/Stdlib_.v` ARE WRITTEN WITH
   `Stdlib.`: `Stdlib.not`, `Stdlib.max`, `Stdlib.compare`, `Stdlib.ref`,
   `Stdlib.fst`, `Stdlib.incr`, `Stdlib.( + )`, `Stdlib.Lazy.force` (Rocq's
   `negb`, `Z.max`, `poly_compare`, `mk_ref`, `fst`, `Stdlib_.incr`,
   `Z.add`, `force`), and the exception `Stdlib.Invalid_argument`. The
   names that stay without a module are the types that OCaml defines
   before any module (`int`, `exn`, `char`), which `Stdlib.` does not
   reach, and the keyword `assert`. A text that
   is A PATH (`List.rev`, `Int32.add`) is read in a module of the file
   if the file has one with the path's first name, and the compiler's
   files have such modules too (`module List = ListLabels`, `module
   Int32 = Numeric_types.Int32`). OCaml says nothing when the types
   agree. Rocq does not see it: there the names differ.
   The paths of the other files of `decl/` (`List.rev`) keep their
   names; Rocq's own texts of `andb` and `orb` are `(&&)` and `(||)`.
   `make names` (`tools/names.py`, a part of `make check`) reads
   each extracted file AS WORDS, with the files of the folder that it
   opens. (1) A file whose OCaml text may bind such a name does not use,
   anywhere, the Rocq name that is printed so: a file with a type `int`
   of its own has no `int` of the kit. (2) A module of the file that has
   the first name of a path of a text is one that the Rocq file has too
   (`Module U`: Rocq then reads `U.x` in the file's module, as OCaml
   does), or is
   `module U = struct include U ..`, or is inside another module in which
   no path begins with its name. Where the Rocq file has `Module U`, the
   whole path `decl.U.x` still reaches the unit in Rocq, and OCaml would
   read its text in the file's module: it is allowed only between
   `Module U.` and `End U.` (a module's name is not in sight inside its
   own definition) and before a constructor. If `make names` refuses a
   file, report it: the binding is the compiler's, and the text is
   one for all the files.
   TWO OF THESE ARE ALLOWED BY THEIR FORM ALONE: the tool checks no more.
   `module U = struct include U ..` is a test of the four words after the
   name: the tool does not check that what follows the `include` defines
   no name of the unit again (a `let rev` in a `module List` would
   replace the unit's `rev` for the rest of the file). A constructor
   `decl.U.C` is allowed wherever it stands: the tool does not check that
   the constructor of the file's module `U` is the unit's, and OCaml's
   check of the types does not tell a type and a constructor of the same
   names in that module from the unit's. Both are right today BY
   READING, and a new one needs the same reading (the last line of the
   tool counts them; its head says what was read). The three modules of
   that form, all in `extracted/simplify_binary_primitive.ml`, add
   modules `Set_` and define again modules and module types of the unit,
   each by including the unit's own, and no value, type or constructor.
   The thirteen constructors are `decl.Function_declarations.Code_id` and
   `.Deleted` in three files that open `Simplify_import`, whose
   `Function_declarations` is `Flambda.Function_declarations`, which the
   compiler's `Flambda` defines as the unit `Function_declarations`
   itself.
   NOT ESTABLISHED (the head of the tool has the list): the scopes (the
   check is by file, and so can refuse a file that is right); what
   follows the `include` of a module of that form, and that a constructor
   written with the whole path is the unit's (above); what the
   modules of the compiler bring that a file opens or includes (`open!
   Flambda.Import`, an `include` of a functor's result inside a module:
   the tool's last line names them); the texts that are operators
   and have no path (`(&&)` and `(||)` of Rocq's `andb` and `orb`), which
   a file could define; a name of Rocq that is
   reached under another name. For these, OCaml's check of the types is
   the only guard, and it is not a proof: it passes when a name is read
   in another place with types that agree.

## 8. What is proved, what is assumed, what is trusted

THE REAL MONAD (`monad/real/Port_monad.v`). `M A` is a function: given a
FUEL (a number) and a state of OCaml, it gives an END. An end is one of
three: a value and a state (`Returned`), an exception and a state
(`Raised`), or `Out_of_fuel`. A FATAL ERROR is the exception
`Misc.Fatal_error`, as in OCaml: it has no end of its own, and a handler
for `Misc.Fatal_error` takes it. An EXCEPTION is its name, and a value of
OCaml's `exn` is a name with what it carries (nothing, or a string). The
STATE is a parameter: nothing says what it holds.

WHAT A PARAMETER SAYS. `Parameter f : a -> M b.` says that `f` has that
type, and NOTHING ELSE: not that `f x` returns, not what it returns, not
that it raises nothing, not that it leaves the state alone. `Parameter E :
exception T.` says that `E` is an exception that carries a `T`, and
NOTHING ELSE: not its name, so not that it differs from any other
exception. A function or an exception that `decl/` declares is such a
parameter. So is an exception that a ported file declares, and a function
that it leaves unported. So are the kit's own: the state, the printing of
a fatal error, references, lazy values, arrays, the polymorphic
comparisons and physical equality. A statement of Rocq that needs more of
a parameter has what it needs as a premise.

WHAT IS PROVED. Rocq checks, in `make real`:

- THE LAWS of the kit, `monad/real/Kit_laws.v`: what a handler takes and
  what it lets pass; the one notion of "ends in a fatal error"; how each
  operation runs; the form of a statement about a ported function (`spec`:
  for every fuel and every state of which P holds, a value that is
  returned has Q and an exception that is raised has E) and a rule for
  each operation. They follow from the definitions of the kit: the file
  has no axiom and no parameter.
- HOW THE EXCEPTION CASES OF A MATCH RUN, `monad/real/Kit_exception_cases.v`:
  the form of section 2 for several exception cases, and for a case that
  catches every exception, runs as OCaml runs such a match (the first case
  that takes the exception; the bodies outside every handler), in three
  lemmas: two cases that each name an exception; one case for every
  exception; a case that names an exception, then a case for every
  exception. They follow from the definitions of the kit. They do not say
  that the tool writes that form.
- WHAT THE TYPES REFUSE, `monad/real/Kit_refuses.v`: a partial
  application that would store a computation; a computation used as a
  function of the fuel and the state, and such a function used as a
  computation; each use of an exception that carries a type for which the
  kit has no case.
- FIRST LEMMAS about ported files, `proofs/` (`proofs/README.md`). They
  are not a specification of Simplify.

WHAT IS ASSUMED. A CONTRACT is a statement about a parameter that a
theorem has as a premise (`contracts/README.md`): the name of a declared
exception; that a call returns or ends in a fatal error; that
`Printexc.raise_with_backtrace` does not return; that a function of OCaml's
standard library runs as a text that the contract's file gives
(`contracts/List.v`, which holds a transcription of two functions of this
tree's `stdlib/list.ml`). A contract is a definition of a proposition and
not an axiom: Rocq assumes nothing, the theorem is proved whether the
contract is true or not, and the contract stands in the theorem's
statement, where its reader sees it. Each contract has a model in Rocq,
which shows that it is no contradiction and nothing more.

WHAT IS TRUSTED. To read a theorem of Rocq as a statement about a run of
the OCaml program, a reader has to take all of this on trust. Rocq checks
none of it.

1. THE SENTENCE OF ADEQUACY. It speaks of a run of OCaml and a run of
   Rocq that CORRESPOND; the two are not the same thing. Read each
   parameter as the type, the function, the value or the exception of
   OCaml that its directive names (the same one for every fuel). A state
   of Rocq STANDS FOR the part of the state of the OCaml program that
   the model has; a value or an exception of Rocq stands for one of
   OCaml. WHERE THE TWO ARE KNOWN TO DIFFER:
   - the state leaves out OCaml's record of the last backtrace: a raise,
     and a handler that raises again, change it in OCaml and change
     nothing here (section 7, problem 10);
   - `Assert_failure` carries nothing here; OCaml's carries the file, the
     line and the column of the assertion;
   - a function that was made under `let_fuel!`, or inside a function
     that takes a fuel, holds a number: the fuel of the run, or what was
     left of it where the function was made. OCaml's function holds
     none;
   - a ported function that is recursive takes a fuel as one more
     argument, which the extracted function does not have. Whoever
     states something of it gives that argument, and says how;
   - a function of a ported module that another ported file calls is a
     declaration there, a parameter. That it is the ported definition is
     a link that nothing in this folder makes.
   THE SENTENCE. Let `f` be a ported function, with its fuel given if it
   takes one. If OCaml's run of the extracted `f x`, from a state that
   `s` stands for, returns a value in a state, then there is a number
   `n0` such that, for EVERY fuel `n` from `n0` on, the Rocq run of `f x`
   with the fuel `n` from `s` ends `Returned v' s'`, where `v'` stands
   for that value and `s'` for that state; and if OCaml's run raises an
   exception, it ends `Raised e' s'` in the same sense. So a theorem of
   Rocq is read as a statement about OCaml only if what it says of a
   state, a value or an exception does not tell apart two that stand for
   the same thing of OCaml: it must not speak of a fuel that a function
   holds, of the place of an assertion, or of a backtrace. Of a run of
   OCaml that does not end, the sentence says nothing.
   THE SENTENCE IS FALSE of a run in which one of these happens, so the
   reader trusts with it that none does:
   - an exception that the program does not raise itself:
     `Stack_overflow`, `Out_of_memory`, a signal. The model has none;
   - an assertion that is not compiled (`-noassert`): the model raises
     `Assert_failure` where OCaml would go on;
   - what section 7 lists: one of the problems 1 to 7 of the extraction,
     an order of evaluation that is not the one that section 2 states, a
     partial application that runs something, an integer that overflows.
2. THE CONTRACTS that the theorem has as premises are true of OCaml's
   functions and exceptions; among them the NAMES of the exceptions, by
   the rule of `contracts/README.md`, which gives two exceptions of OCaml
   two names.

WHY THE FIRST IS A LARGE THING TO TRUST. A statement of the form `spec`
says nothing of a run that is out of fuel: the computation that is out of
fuel with every fuel satisfies every such statement
(`out_of_fuel_has_every_spec` in `Kit_laws.v`). So a theorem alone tells
nothing about any run of OCaml. Everything that it tells comes through
the sentence of adequacy, which says that OCaml's run is among the runs
that have enough fuel and ends as they do. THE KIT HAS NO LAW "more fuel,
the same end", and Rocq could not prove one of every computation: a
computation can look at its fuel (`let_fuel!`), and a function that holds
a fuel is another function with another fuel. That is why the sentence
says "for every fuel from `n0` on" and "but for the fuel that it holds",
and why it is trusted and not proved. A statement that relates two fuels
of ONE ported function can be proved of that function, when a proof
needs it.

WHAT IS NOT IN THE MODEL AT ALL, so that no theorem and no contract
speaks of it: backtraces (section 7, problem 10); what is printed; time
and memory.
