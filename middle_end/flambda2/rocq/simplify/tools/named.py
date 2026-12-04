#!/usr/bin/env python3
#******************************************************************************
#*                                  OxCaml                                    *
#* -------------------------------------------------------------------------- *
#*                               MIT License                                  *
#*                                                                            *
#* Copyright (c) 2026 Jane Street Group LLC                                   *
#* opensource-contacts@janestreet.com                                         *
#*                                                                            *
#* Permission is hereby granted, free of charge, to any person obtaining a    *
#* copy of this software and associated documentation files (the "Software"), *
#* to deal in the Software without restriction, including without limitation  *
#* the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
#* and/or sell copies of the Software, and to permit persons to whom the      *
#* Software is furnished to do so, subject to the following conditions:       *
#*                                                                            *
#* The above copyright notice and this permission notice shall be included    *
#* in all copies or substantial portions of the Software.                     *
#*                                                                            *
#* THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
#* IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
#* FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
#* THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
#* LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
#* FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
#* DEALINGS IN THE SOFTWARE.                                                  *
#******************************************************************************



"""named.py FILE.v ... : THE LOCAL FUNCTIONS OF THE COMPILER THAT ARE
DEFINITIONS OF A MODULE HERE, with a name of the port (GUIDE.md, section
5, the kind named; README.md has the rule and the list). The Makefile's
target named, a part of check, after the extracted files are made.
named.py --self-test tries the reading on made-up texts. It follows no
file of the compiler.

A function of the compiler may define a function inside itself (a local
[let], or a value of a local functor). The port keeps it local where it
can. Where a statement must speak of it, or where Rocq's local [let] will
not do, the port has it as a [Definition] (or [Fixpoint]) of the module,
just before the function that it is local to in the compiler: its first
parameters are the variables of that function that it uses. THE COMPILER
HAS NO SUCH NAME IN THAT MODULE, and the extracted file has a function
there that the compiler's file does not have. So each one has a mark, and the
README has them all in one table.

THE MARK stands between the note of lines and the definition:

    (* 154-189 *)
    (* PORT-GAP(named): [LOCAL] of [ENCLOSING]; words. Its first
       parameters are [a] and [b] of [ENCLOSING]. *)
    Definition ENCLOSING_LOCAL (a : ..) (b : ..) ..

- [LOCAL] of [ENCLOSING]: the local name and the function around it, as
  the compiler writes them. A local thing inside a local thing has more
  parts: [INNER] of [LOCAL] of [ENCLOSING]. THE NAME OF THE DEFINITION IS
  THE PARTS FROM THE LAST TO THE FIRST, JOINED BY [_].
- [LOCAL], here [WORDS], of [ENCLOSING]: where the compiler's local name
  does not say what the function does ([loop], [aux]). The name has WORDS
  in the place of LOCAL (of the first part only: the others stand in the
  name as the compiler writes them). LOCAL is what is looked for in the
  compiler's lines; WORDS is the port's.
- After the first semicolon, words; among them, once, [its first
  parameters are [a], [b] and [c] of [ENCLOSING]] ([its first parameter
  is [a] of [ENCLOSING]] for one) or [it uses no variable of
  [ENCLOSING]]; the first letter may be a capital.

WHAT THE TOOL SAYS (each is an error; the exit status is 1 if there is
one):
 1. the words PORT-GAP(named) stand where no mark is read (inside a
    sentence, or not at the beginning of a comment), or the mark is not of
    the form above;
 2. the mark is not followed, comments apart, by a [Definition] or a
    [Fixpoint], or that definition is in a module that tools/lines.py
    does not read, or its group has no note of lines of one range; or
    two marks stand before one definition (a definition has one mark);
 3. the name of the definition is not the parts joined by [_];
 4. THE NAME IS A WORD OF THE COMPILER'S FILE or of its interface
    (comments and strings too), or the name of a value that
    decl/INDEX.tsv has for that file or its interface. So the compiler's
    file does not write it at any depth of modules, and a search of that
    file for it finds nothing. This is a rule of WORDS: a name that a
    module of the compiler gets by [include] or by applying a functor is
    not written in the file, and the tool does not see it.
 5. the lines of the note are no range (its first line is after its
    last); or
    the compiler's file does not have exactly one value ENCLOSING, in the
    modules of the definition, whose lines hold the lines of the note
    (decl/DONOR-ITEMS.tsv, as tools/lines.py reads it: none, or more than
    one); or a part of the mark other than ENCLOSING is no word of the
    lines of the note. The last is weak: it shows that the compiler has
    the word there, not that the lines are that local function's.
 6. the names of the mark's parameters are not the first names that the
    definition binds in round brackets, in that order. Binders in curly
    brackets, as [{A : Type}], are passed over: they are types, which the
    extraction erases. The variables of a Section are not binders of the
    definition and are not read.
 7. not exactly one line of the extracted file begins a definition of
    the name ([let], [let rec] or [and], at any depth of modules: so THE
    NAME IS UNIQUE IN ITS FILE), or the word stands nowhere else in the
    file, comments and strings apart. A use is a word: the tool does not
    show that the function around it is what calls it, nor with which
    arguments.
 8. the table of README.md (the first table after the one line that
    begins [## The local functions of the compiler that have a name
    here]) and the marks are not one for one: each mark has one row,
    with these six fields, no two marks have the same row, no row stands
    twice, and there is no other row:
      `NAME` | `FILE.v` | LINES | `MODULES.ENCLOSING` | the parts |
      the parameters
    where the parts are as [`LOCAL`] or [`INNER` of `LOCAL`] (with [,
    here `WORDS`] after the first), and the parameters as [`a`, `b`] or
    [none]. The tool prints the row that it wants.
 9. something that it reads is not there or is not read: the compiler's
    file (tools/given.py: the checksum of decl/DONOR-TOKENS.tsv), its
    interface if the tree has one, decl/DONOR-ITEMS.tsv, README.md with
    its table (the table's first row has six fields and its second is
    the line of dashes of six fields), the extracted file of a file that
    has a mark. None of these is taken for an empty list.
DECL/INDEX.TSV IS AN INPUT, AND THE TOOL DOES NOT GO ON WITHOUT IT. It is
read whole, before anything is judged, by the reader of tools/papp.py
(a table that is not there, is empty or was cut, a row that does not have five
columns, an empty column, no number in the fourth, a second row for one
value: an error of input). This tool adds: a row whose third column is
no kind that it knows (value, type, constructor, field, inline field,
exception, maker, eliminator, coercion), and a table that has no row of
the kind value. The tool then says so on the standard error, judges
nothing, and ENDS WITH STATUS 2, as tools/papp.py does. NOT SEEN: a
table that has lost whole rows and is still well formed.

WHAT IT DOES NOT ESTABLISH.
- That the body of the definition is the compiler's local function: a
  reader compares them, as for every definition (the note of such a
  definition is one that make lines does not judge: the compiler has no
  item of that name).
- That the parameters named are the variables of the function around it
  that the compiler's local function uses, itself or through another
  local function that it calls: that each stands for the compiler's
  variable of that name, that none is missing, and that each use gives
  the right one of two values of one type. Rocq shows only that the
  definition uses nothing but its parameters and names of its module (a
  variable of a Section among them); a body that is wrongly transcribed
  can compile. A reader compares the rest with the compiler's lines, and
  each use with the compiler's use.
- That every variable so passed is a VALUE where the compiler defines the
  local function, so that the calls run what the compiler runs, in the
  same order: a reader checks it.
- Which of the other parameters stand for what (the argument of a local
  functor, a type): the mark's words say it, and the tool does not read
  them.
- That no OTHER definition of a ported file is a local function of the
  compiler without the mark (README.md says what was read, once).
- That the name is in no interface that the compiler's module exports
  (point 4 is about the words of two files and one table).
- It is no parser of Rocq or of OCaml: the sentences, the modules and the
  groups are read as tools/given.py, tools/lines.py and tools/papp.py
  read them, as words.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TOOLS)
import given
import lines
import papp

NAME = r"[A-Za-z_][A-Za-z0-9_']*"
PART = r"\[(%s)\]" % NAME
HEAD = re.compile(r"%s(?:, here %s,)?((?: of %s)+);" % (PART, PART, PART))
OF = re.compile(r" of %s" % PART)
PARAMETERS = re.compile(
    r"[Ii]ts first (?:parameters are|parameter is) (%s(?:(?:, and | and |, )%s)*) of %s" % (PART, PART, PART)
)
NO_PARAMETERS = re.compile(r"[Ii]t uses no variable of %s" % PART)
WORDS_OF_MARK = "PORT-GAP(named)"
HEADING = "## The local functions of the compiler that have a name here"


class Named(object):
    """What a mark says: the parts from the innermost to ENCLOSING, the
    words that take the place of the first part in the name (or None),
    and the parameters."""

    def __init__(self, parts, here, parameters):
        self.parts = parts
        self.here = here
        self.parameters = parameters

    def name(self):
        first = self.here or self.parts[0]
        return "_".join(list(reversed(self.parts[1:])) + [first])

    def shown_parts(self):
        inner = self.parts[:-1]
        out = "`%s`" % inner[0]
        if self.here:
            out += ", here `%s`" % self.here
        for p in inner[1:]:
            out += " of `%s`" % p
        return out

    def shown_parameters(self):
        return ", ".join("`%s`" % p for p in self.parameters) or "none"


def read_mark(words):
    """The words of a mark (one blank between two words) as a Named, or
    the reason why they are not of the form."""
    m = HEAD.match(words)
    if not m:
        return None, "it does not begin [LOCAL] of [ENCLOSING]; (or [LOCAL], here [WORDS], of [ENCLOSING];)"
    parts = [m.group(1)] + OF.findall(m.group(3))
    rest = words[m.end():]
    with_p = PARAMETERS.findall(rest)
    without = NO_PARAMETERS.findall(rest)
    if len(with_p) + len(without) != 1:
        return None, (
            "after the semicolon it does not have, exactly once, [its first parameters are [a] and [b] of [%s]] "
            "or [it uses no variable of [%s]]" % (parts[-1], parts[-1])
        )
    if with_p:
        m2 = PARAMETERS.search(rest)
        parameters = re.findall(PART, m2.group(1))
        enclosing = m2.group(m2.lastindex)
    else:
        parameters = []
        enclosing = without[0]
    if enclosing != parts[-1]:
        return None, "it says the parameters of [%s], and the function around it is [%s]" % (enclosing, parts[-1])
    if len(set(parameters)) != len(parameters):
        return None, "it names a parameter twice"
    return Named(parts, m.group(2), parameters), None


def binders(sentence, name):
    """The names that [Definition NAME ..] or [Fixpoint NAME ..] binds in
    round brackets before its type or its body, in order; None if what
    stands there is not read. [sentence] has its comments blank."""
    m = re.match(r"(?:Definition|Fixpoint)\s+%s(?![A-Za-z_0-9'.])" % re.escape(name), sentence)
    if not m:
        return None
    i = m.end()
    n = len(sentence)
    out = []
    while True:
        while i < n and sentence[i].isspace():
            i += 1
        if i == n or sentence[i] not in "({":
            return out
        close = ")" if sentence[i] == "(" else "}"
        depth = 0
        j = i
        while j < n:
            if sentence[j] in "({":
                depth += 1
            elif sentence[j] in ")}":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j == n or sentence[j] != close:
            return None
        inside = sentence[i + 1:j]
        if sentence[i] == "(":
            head, colon, _ = inside.partition(":")
            names = head.split()
            if not colon or not names or not all(re.fullmatch(NAME, w) for w in names):
                return None
            out += names
        i = j + 1


def word_in(word, text):
    return re.search(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % re.escape(word), text) is not None


def table_of(readme):
    """The rows of the first table after the heading: a list of lists of
    six fields, or None if the heading or the table is not there; and the
    rows that have not six fields."""
    ls = readme.split("\n")
    at = [k for k, l in enumerate(ls) if l.startswith(HEADING)]
    if len(at) != 1:
        return None, []
    rows = []
    odd = []
    k = at[0] + 1
    while k < len(ls) and not ls[k].startswith("|"):
        if ls[k].startswith("## "):
            return None, []
        k += 1
    seen = 0
    while k < len(ls) and ls[k].startswith("|"):
        seen += 1
        f = [" ".join(x.split()) for x in ls[k].strip().strip("|").split("|")]
        if seen == 1:  # the head
            if len(f) != 6 or "" in f:
                return None, []
        elif seen == 2:  # the line of dashes
            if len(f) != 6 or not all(re.fullmatch(r":?-{3,}:?", x) for x in f):
                return None, []
        else:
            (rows if len(f) == 6 else odd).append(f)
        k += 1
    if seen < 2:
        return None, []
    return rows, odd


def judge(path, raw, items_of, donor_text, declared, donor_lines_words, extracted):
    """The marks of one ported file: (the rows that the table must have,
    the errors as (line, words)). [items_of(modules, name)]: the first and
    last lines of the compiler's values of that name in those modules;
    [donor_text]: the compiler's file and its interface, as text;
    [declared]: the names of the values that decl/INDEX.tsv has for them;
    [donor_lines_words(a, b)]: the words of the compiler's lines a to b;
    [extracted]: the extracted file, or None."""
    rd = lines.check(path, raw)
    errors = []
    rows = []
    marks = [m for m in rd.marks if m.kind == "named"]
    if raw.count(WORDS_OF_MARK) != len(marks):
        errors.append(
            (
                1,
                "the words %s stand %d times in the file and %d marks are read: one of them is inside a "
                "sentence, or does not begin its comment" % (WORDS_OF_MARK, raw.count(WORDS_OF_MARK), len(marks)),
            )
        )
    marked = {}  # where a definition begins -> the line of its mark
    for mark in marks:
        named, why = read_mark(mark.words)
        if named is None:
            errors.append((mark.line, "the mark %s: %s" % (WORDS_OF_MARK, why)))
            continue
        after = [d for d in rd.definitions if d.pos >= mark.end]
        d = after[0] if after else None
        between = rd.text[mark.end:d.pos] if d else ""
        if d is None or between.strip() or d.word not in ("Definition", "Fixpoint"):
            errors.append((mark.line, "the mark %s is not followed, comments apart, by a Definition or a Fixpoint" % WORDS_OF_MARK))
            continue
        here = "%s %s" % (d.word, d.name)
        if d.pos in marked:
            errors.append(
                (
                    mark.line,
                    "%s has a second mark %s (the first is at line %d): a definition has one"
                    % (here, WORDS_OF_MARK, marked[d.pos]),
                )
            )
            continue
        marked[d.pos] = mark.line
        if d.name != named.name():
            errors.append((d.line, "%s: by its mark the name is %s" % (here, named.name())))
            continue
        if d.modules is None:
            errors.append((d.line, "%s is in a module type of the file, or in a module that is not read" % here))
            continue
        if d.note is None or len(d.note) != 1:
            errors.append((d.line, "%s: no note of lines of one range stands before its mark" % here))
            continue
        a, b = d.note[0]
        modules = tuple(lines.plain(x) for x in d.modules)
        enclosing = named.parts[-1]
        if word_in(d.name, donor_text):
            errors.append((d.line, "%s: the name is a word of the compiler's file or of its interface" % here))
        if d.name in declared:
            errors.append((d.line, "%s: decl/INDEX.tsv has a value of that name for the compiler's file" % here))
        if a > b:
            errors.append((d.line, "%s: the note %d-%d is no range of lines" % (here, a, b)))
            continue
        around = [(p, q) for p, q in items_of(modules, lines.plain(enclosing)) if p <= a and b <= q]
        if len(around) != 1:
            errors.append(
                (
                    d.line,
                    "%s: the compiler's file has %s value %s %s whose lines hold %d-%d"
                    % (
                        here,
                        "no" if not around else "%d times a" % len(around),
                        enclosing,
                        "in %s" % ".".join(modules) if modules else "at its top",
                        a,
                        b,
                    ),
                )
            )
        there = donor_lines_words(a, b)
        for p in named.parts[:-1]:
            if p not in there:
                errors.append((d.line, "%s: [%s] is no word of the compiler's lines %d-%d" % (here, p, a, b)))
        bound = binders(rd.text[d.pos:d.end], d.name)
        if bound is None or bound[:len(named.parameters)] != named.parameters:
            errors.append(
                (
                    d.line,
                    "%s: its mark says that its first parameters are %s; the definition binds %s"
                    % (
                        here,
                        ", ".join(named.parameters) or "none",
                        "what the tool does not read" if bound is None else (", ".join(bound) or "nothing in round brackets"),
                    ),
                )
            )
        if extracted is None:
            errors.append((d.line, "%s: the extracted file is not there" % here))
        else:
            blank = papp.blank_ocaml(extracted)
            begins = papp.definition_of(d.name)
            found = [k for k, l in enumerate(blank.split("\n")) if begins.match(l.strip())]
            uses = len(re.findall(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % re.escape(d.name), blank))
            if len(found) != 1:
                errors.append((d.line, "%s: %d lines of the extracted file begin a definition of it" % (here, len(found))))
            elif uses < 2:
                errors.append((d.line, "%s: the extracted file defines it and does not use it" % here))
        rows.append(
            [
                "`%s`" % d.name,
                "`%s`" % path,
                "%d-%d" % (a, b) if a != b else "%d" % a,
                "`%s`" % ".".join(list(d.modules) + [enclosing]),
                named.shown_parts(),
                named.shown_parameters(),
            ]
        )
    return rows, errors


def compare(rows, table, odd):
    """What is wrong between the rows that the marks want and the table
    of README.md."""
    said = []
    if table is None:
        return [
            "README.md does not have, exactly once, the line that begins [%s] with a table after it (a first row of six "
            "fields, then the line of dashes of six fields)" % HEADING
        ]
    for f in odd:
        said.append("README.md: a row of the table has %d fields, not 6: | %s |" % (len(f), " | ".join(f)))
    for k, r in enumerate(rows):
        if r in rows[:k]:
            said.append("two marks give the same row | %s |" % " | ".join(r))
        elif r not in table:
            said.append("README.md: the table does not have the row | %s |" % " | ".join(r))
        elif table.count(r) > 1:
            said.append("README.md: the table has %d times the row | %s |" % (table.count(r), " | ".join(r)))
    for k, r in enumerate(table):
        if r not in rows and r not in table[:k]:
            said.append("README.md: no mark is read for the row | %s |" % " | ".join(r))
        elif r not in rows:
            said.append("README.md: the table has once more the row | %s |" % " | ".join(r))
    return said


KINDS_OF_INDEX = (
    "value",
    "type",
    "constructor",
    "field",
    "inline field",
    "exception",
    "maker",
    "eliminator",
    "coercion",
)


def declared_values(rows):
    """The rows of decl/INDEX.tsv, as tools/papp.py reads them (OCaml
    name, Rocq name, kind, number, interface with its line): for the name
    of a file ([foo.ml], [foo.mli]), the names of the values that the
    table has for it. Or, as a string, why the rows are not taken: a kind
    that the tool does not know, or no row of a value."""
    out = {}
    for n, f in enumerate(rows, 1):
        if f[2] not in KINDS_OF_INDEX:
            return "decl/INDEX.tsv:%d: the kind %s is none that the tool knows" % (n, f[2])
        if f[2] == "value":
            out.setdefault(f[4].split(":")[0], set()).add(f[0].split(".")[-1])
    if not out:
        return "decl/INDEX.tsv has no row of the kind value"
    return out


def main(files):
    lines.ITEMS = lines.ITEMS or lines.read_items()
    items, not_read, wrong = lines.ITEMS
    bad = 0
    rows = []
    # an error of input ends the tool there, with status 2
    index = declared_values(papp.index_rows())
    if isinstance(index, str):
        sys.stdout.flush()
        sys.stderr.write("named: %s: the tool judges nothing without the whole table\n" % index)
        sys.exit(2)
    for w in wrong:
        print("named: " + w)
        bad += 1
    for path in files:
        raw = open(path).read()
        if WORDS_OF_MARK not in raw:
            continue
        donor = given.donor_of(path)
        why = donor.why or not_read.get(donor.rel)
        if not why and donor.rel not in items:
            why = "decl/DONOR-ITEMS.tsv has no row for %s" % donor.rel
        if why or wrong:
            print("named: %s: its marks are not judged: %s" % (path, why or "see above"))
            bad += 1
            continue
        texts = [open(os.path.join(given.REPO, donor.rel), encoding="latin-1").read()]
        interface = os.path.join(given.REPO, donor.rel + "i")
        if os.path.exists(interface):
            texts.append(open(interface, encoding="latin-1").read())
        base = os.path.basename(donor.rel)
        declared = index.get(base, set()) | index.get(base + "i", set())
        d, base = os.path.split(path)
        try:
            extracted = open(os.path.join(papp.EXTRACTED, d, base[:-2].lower() + ".ml")).read()
        except IOError:
            extracted = None

        def items_of(modules, name, rel=donor.rel):
            return [
                (i.first, i.last)
                for i in items.get(rel, [])
                if i.kind == "value" and i.modules == modules and lines.plain(i.name) == name
            ]

        def donor_lines_words(a, b, donor=donor):
            return set(t for t in donor.at([(a, b)]))

        got, errors = judge(path, raw, items_of, "\n".join(texts), declared, donor_lines_words, extracted)
        rows += got
        for line, w in sorted(errors):
            print("named: %s:%d: %s" % (path, line, w))
            bad += 1
    try:
        table, odd = table_of(open(os.path.join(papp.PORT, "README.md")).read())
    except IOError:
        table, odd = None, []
    for w in compare(rows, table, odd):
        print("named: " + w)
        bad += 1
    print(
        "named: %d ported files: %d definitions under a mark %s; %s"
        % (
            len(files),
            len(rows),
            WORDS_OF_MARK,
            "%d things said above" % bad
            if bad
            else "each has its name by its mark and its row of README.md, and the table has no other row",
        )
    )
    return 1 if bad else 0


def self_test():
    """The reading on made-up texts: for each, the errors that it must
    give (a word of each), and the rows."""
    donor = "let f a b =\n  let g x = x + a in\n  let loop y = y in\n  g (loop b)\n\nlet h = 1\n"
    ocaml = "let f_g a x = x + a\n\nlet f a b = f_g a b\n"

    def run(v, extracted=ocaml, text=donor, declared=(), twice=False):
        def items_of(modules, name):
            one = [(1, 4)] if (modules, name) == ((), "f") else [(6, 6)] if (modules, name) == ((), "h") else []
            return one * 2 if twice else one

        def words(a, b):
            return set(re.findall(NAME, "\n".join(text.split("\n")[a - 1:b])))

        return judge("Foo.v", v, items_of, text, set(declared), words, extracted)

    good = (
        "(* 2 *)\n(* PORT-GAP(named): [g] of [f]; a local function. Its first parameters are\n   [a] of [f]. *)\n"
        "Definition f_g (a : nat) (x : nat) : nat := x + a.\n"
    )
    row = [["`f_g`", "`Foo.v`", "2", "`f`", "`g`", "`a`"]]
    cases = [
        ("a mark that is right", good, [], row),
        ("two parameters and no parameter",
         "(* 2 *)\n(* PORT-GAP(named): [g] of [f]; it uses no variable of [f]. *)\nDefinition f_g (x : nat) : nat := x.\n",
         [], [["`f_g`", "`Foo.v`", "2", "`f`", "`g`", "none"]]),
        ("here", "(* 3 *)\n(* PORT-GAP(named): [loop], here [identity], of [f]; it uses no variable of [f]. *)\n"
         "Definition f_identity (y : nat) : nat := y.\n", [], [["`f_identity`", "`Foo.v`", "3", "`f`", "`loop`, here `identity`", "none"]],
         "let f_identity y = y\n\nlet f a b = f_identity b\n"),
        ("a local thing inside a local thing",
         "(* 2 *)\n(* PORT-GAP(named): [x] of [g] of [f]; it uses no variable of [f]. *)\nDefinition f_g_x (y : nat) : nat := y.\n",
         [], [["`f_g_x`", "`Foo.v`", "2", "`f`", "`x` of `g`", "none"]], "let f_g_x y = y\n\nlet f a b = f_g_x b\n"),
        ("in another module than the function around it", "Module A.\n" + good + "End A.\n",
         ["has no value f in A"], [["`f_g`", "`Foo.v`", "2", "`A.f`", "`g`", "`a`"]]),
        ("in a functor of the extracted file", good, [], row,
         "module F =\nfunctor\n  (N : S)\n  ->\n  struct\n    let f_g a x = x + a\n\n    let f a b = f_g a b\n  end\n"),
        ("a value of decl/ of that name", good, ["decl/INDEX.tsv has a value"], row, ocaml, donor, ["f_g"]),
        ("two values of the compiler around the lines", good, ["has 2 times a value f"], row, ocaml, donor, [], True),
        ("a note that is no range", good.replace("(* 2 *)", "(* 3-2 *)"), ["is no range"], []),
        ("not of the form", good.replace("[g] of [f];", "[g] in [f];"), ["does not begin"], []),
        ("no sentence about the parameters", good.replace("Its first parameters are\n   [a] of [f]", "It is small"), ["after the semicolon"], []),
        ("the parameters of another function", good.replace("[a] of [f]", "[a] of [h]"), ["around it is"], []),
        ("another name", good.replace("Definition f_g", "Definition g"), ["by its mark the name is f_g"], []),
        ("no definition after it", good.replace("Definition f_g", "Parameter f_g"), ["not followed"], []),
        ("no note", good.replace("(* 2 *)\n", ""), ["no note"], []),
        ("a name of the compiler", good, ["a word of the compiler"], row, ocaml, donor + "let f_g = 2\n"),
        ("the function around it is not there", good.replace("[g] of [f];", "[g] of [k];").replace("of [f]. *)", "of [k]. *)").replace("f_g", "k_g"),
         ["has no value k"], [["`k_g`", "`Foo.v`", "2", "`k`", "`g`", "`a`"]], "let k_g a x = x + a\n\nlet f a b = k_g a b\n"),
        ("the lines are not in the function around it", good.replace("(* 2 *)", "(* 6 *)"), ["whose lines hold 6-6", "no word"], [["`f_g`", "`Foo.v`", "6", "`f`", "`g`", "`a`"]]),
        ("the local name is not on the lines", good.replace("(* 2 *)", "(* 3 *)"), ["[g] is no word"], [["`f_g`", "`Foo.v`", "3", "`f`", "`g`", "`a`"]]),
        ("the parameters are not the first", good.replace("(a : nat) (x : nat)", "(x : nat) (a : nat)"), ["the definition binds x, a"], row),
        ("a binder in curly brackets is passed over", good.replace("(a : nat)", "{A : Type} (a : nat)"), [], row),
        ("the extracted file has it twice", good, ["2 lines of the extracted file begin"], row, ocaml + "\nlet f_g = 1\n"),
        ("the extracted file has it in a comment and a string only", good, ["0 lines of the extracted file begin"], row,
         "(* let f_g a x = 1 *)\nlet f a b = \"let f_g\"\n"),
        ("the extracted file does not use it", good, ["does not use it"], row, "let f_g a x = x + a\n"),
        ("no extracted file", good, ["is not there"], row, None),
        ("the words inside a sentence", good + "Definition k := 1 (* PORT-GAP(named): x *).\n", ["stand 2 times"], row),
        ("two marks before one definition, with other parameters",
         good.replace("Definition f_g", "(* PORT-GAP(named): [g] of [f]; it uses no variable of [f]. *)\nDefinition f_g"),
         ["has a second mark"], row),
    ]
    fails = 0
    for case in cases:
        what, v, wanted, rows = case[:4]
        got_rows, errors = run(v, *case[4:])
        said = [w for _, w in errors]
        ok = got_rows == rows and len(said) == len(wanted) and all(any(x in w for w in said) for x in wanted)
        if not ok:
            print("named: self-test: %s: rows %r, said %r; wanted rows %r, and %r" % (what, got_rows, said, rows, wanted))
            fails += 1
    readme = "words\n\n%s\n\nwords\n\n| a | b | c | d | e | f |\n|---|---|---|---|---|---|\n| %s |\n\nmore\n" % (
        HEADING, " | ".join(row[0]))
    tables = [
        ("the table is right", readme, row, []),
        ("a row is missing", readme, row + [["`x`", "`Foo.v`", "1", "`f`", "`g`", "none"]], ["does not have the row"]),
        ("a row stands twice", readme.replace("\n\nmore", "\n| %s |\n\nmore" % " | ".join(row[0])), row, ["2 times the row"]),
        ("a row without a mark stands twice", readme.replace("\n\nmore", "\n| %s |\n\nmore" % " | ".join(row[0])), [],
         ["no mark is read", "once more"]),
        ("two marks give one row", readme, row + row, ["two marks give the same row"]),
        ("the heading stands twice", readme + "\n" + HEADING + "\n", row, ["does not have, exactly once"]),
        ("the first row has five fields", readme.replace("| a | b | c | d | e | f |", "| a | b | c | d | e |"), row, ["does not have, exactly once"]),
        ("no line of dashes", readme.replace("|---|---|---|---|---|---|\n", ""), row, ["does not have, exactly once"]),
        ("the line of dashes has five fields", readme.replace("|---|---|---|---|---|---|", "|---|---|---|---|---|"), row, ["does not have, exactly once"]),
        ("a row has no mark", readme, [], ["no mark is read"]),
        ("a row of five fields", readme.replace("| `a` |\n", "|\n"), row, ["5 fields", "does not have the row"]),
        ("no heading", readme.replace(HEADING, "## Other"), row, ["does not have, exactly once"]),
        ("no table before the next heading", readme.replace("words\n\n| a", "## Next\n\n| a"), row, ["does not have, exactly once"]),
    ]
    for what, text, rows, wanted in tables:
        table, odd = table_of(text)
        said = compare(rows, table, odd)
        if len(said) != len(wanted) or not all(any(x in w for w in said) for x in wanted):
            print("named: self-test: %s: said %r; wanted %r" % (what, said, wanted))
            fails += 1
    index = [
        (
            "values of two files",
            [["A.f", "A.f", "value", "1", "a.mli:3"], ["A.t", "A.t", "type", "0", "a.mli:1"], ["B.g", "B.g", "value", "2", "b.ml:9"]],
            {"a.mli": {"f"}, "b.ml": {"g"}},
        ),
        ("a kind that is not known", [["A.f", "A.f", "valeu", "1", "a.mli:3"]], "the kind valeu"),
        ("no row of a value", [["A.t", "A.t", "type", "0", "a.mli:1"]], "no row of the kind value"),
        ("no row", [], "no row of the kind value"),
    ]
    for what, table_rows, wanted in index:
        got = declared_values(table_rows)
        if not (got == wanted if isinstance(wanted, dict) else isinstance(got, str) and wanted in got):
            print("named: self-test: decl/INDEX.tsv, %s: got %r; wanted %r" % (what, got, wanted))
            fails += 1
    print(
        "named: self-test: %d texts, %d not read as wanted"
        % (len(cases) + len(tables) + len(index), fails)
    )
    return 1 if fails else 0


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        sys.exit(self_test())
    if len(sys.argv) < 2:
        sys.exit("usage: named.py FILE.v ... | named.py --self-test")
    sys.exit(main(sys.argv[1:]))
