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


"""scope.py : A NAME OF THE EXTRACTED OCAML MEANS WHAT IT MEANS IN THE SOURCE.
It follows no file of the compiler.

The extracted OCaml writes constructors and fields by name, and many of those
names come from strings: of decl/, of tools/portgen, of a text written by hand
(GUIDE.md, section 4). OCaml gives a name the declaration that is in scope at
the place where the name stands. So a string can mean, at one of its uses,
another type than the one that the compiler's file has there, and the
extracted file still type-checks, also against the compiler's interface: the
value is then laid out as the other type. Nothing else in the folder sees
that. Two checks, for each pair of a source of the compiler and its extracted
file:

(a) WARNING 41. OCaml warns (41) where a constructor or a field belongs to
    several types in scope and it has no type to choose by: it takes the last
    defined. Each such place of the extracted file must have the same name and
    the same types at a place of warning 41 of the source: then the source is
    ambiguous in the same way and OCaml chose the same.
(b) THE DECLARATIONS. tools/portgen/scope.ml lists, for a typed tree, what
    each constructor and each field resolved to, and the top-level definition
    around the place. A place of the extracted file is compared WITHIN ITS
    DEFINITION where the source has a definition of the same path that has the
    name (it writes it, or keeps the field in a record update): the declaration
    of the place must be one that the name has there, or have the shape of one
    (the same layout: a type that a unit gives again with its definition).
    Where the source has no such definition, or the definition has not the
    name, the place is compared with the whole source in the same way. A field
    of an inline record goes with its constructor. A name that the source does
    not write is not compared (the arms that the extracted file has for a [_]
    of the source).
(c) THE MADE NAMES. tools/portgen writes the strings of a type with a name
    that it makes for the type ([port__..]). The extracted file must declare
    no such name twice, and each place where it writes one must be the very
    type that the file declares under it: written bare, the same identifier of
    the typed tree; written from outside a module of the file, that module's
    identifier and the names after it. Then the name means one type, the one
    that was made for it, wherever it stands.

A place that fails is printed, and the exit status is 1, unless a row of the
list of PLACES READ BY A PERSON names it (--read FILE; tab-separated; the
first five columns are: the extracted file, "41" or "declaration", the name,
the types or the declaration, and the top-level definition of the extracted
file around the place, all as this script prints them; the other columns are
the reader's, and a line that begins with # says nothing). A failure of (c)
is never on the list.

WHAT IT DOES NOT SEE: (b) is by name within a definition, not place by
place: it passes a place where the extracted file takes a declaration that the
source also gives that name in the same definition (or, where it falls back,
elsewhere in the file); (a) is then the only part that can see the place. Two
types of the file of one shape are not told apart. A row of the list of places
read accepts every place of its definition with that name and those types or
that declaration, not one line. WHAT IT FAILS THOUGH IT IS RIGHT: a made name
written through an abbreviation of a module of the file ([module A = First],
then [A.port__..]); tools/portgen writes no such text. WHAT NO PART COMPARES:
what a type name in a type means.

    scope.py --reader BIN --out DIR [--read FILE] [--strict]
             --folder CMI_ROOT CHECK_DIR EXTRACTED_DIR
    scope.py --reader BIN --out DIR [--read FILE] [--strict]
             --pair NAME SOURCE.cmt EXTRACTED.cmt BUILD_ROOT

--folder: every file of EXTRACTED_DIR. It reads what tools/check.sh leaves
under CHECK_DIR for a file whose status is "strict" or "alone": the typed
tree NAME__port.cmt. A file without it is NOT CHECKED, and is printed.
--pair: one pair, for a test.
FOR (a) THE SCRIPT TYPES BOTH FILES AGAIN ITSELF, and reads no log that it
did not make. The source: by the compiler and with the arguments that its
typed tree records, from BUILD_ROOT. The extracted file: by the ocamlc.opt
of the PATH, from the directory where its compile ran, with those of the
recorded arguments that are on a short list (-c, -nolabels, -impl, -I DIR,
-open MODULE); ANY OTHER ARGUMENT STOPS THE CHECK (a preprocessor, a file
of arguments). For both, the arguments that say where to write and which
warnings to give are left out, and the script gives its own: warning 41 on
and every other warning off. The variables OCAMLPARAM, OCAMLLIB and CAMLLIB
are taken out of the environment, and the library of the ocamlc.opt of the
PATH must have no file of parameters (ocaml_compiler_internal_params): each
can turn a warning off after the arguments. The file that is typed must be
the file of the typed tree (the same digest). Where an interface stands
beside it, its compiled form is taken beside it too, as the compile left
it. The extracted file must have no attribute that sets warnings, and no
token that a line directive moves (the reader asks the compiler's parser,
and its lexer for the line and the file of each token: so a place is where
the compiler says. A directive that moves no token, after the last one or
one that says the line and the file as they are, is not seen). THE SAME
COMMAND MUST GIVE WARNING 41 ON A SMALL TEXT THAT HAS ONE PLACE OF IT. That
last test sees a setting
that turns warning 41 off for every file, whatever makes it; it does not
see a setting that names one file. The source may have such an attribute,
and its arguments are not sifted: a source with fewer places of warning 41
can only make the check fail. A place of warning 41 whose line lies in
several definitions of the extracted file is a failure that no row of the
list accepts: the check cannot say which definition it is of. Nor does a
row accept a place of a definition whose name the extracted file defines
more than once, or a place that is in no definition with a name (an
expression alone at the top of the file). In what the compiler
says, each message is found by OCaml's own mark; the script stops at a
message that it cannot read, where the count of the warning's number is not
the count of its name, and at a message of another file. Nothing is written
but under DIR. BIN is the program of tools/portgen/scope.ml
(tools/portgen/build.sh makes it). One ocamlc at a time. --strict: a file
that is not checked, or no CMI_ROOT, is a failure (for a gate); without it
they are printed and the status is that of the files that were checked.
"""

import collections
import csv
import hashlib
import os
import re
import subprocess
import sys

COLOUR = re.compile("\x1b\\[[0-9;]*[A-Za-z]")
MARK = re.compile(r"[Ww]arning 41\b")
PLACE = re.compile(r'^File "(.*)", lines? (\d+)(?:-\d+)?, characters', re.M)
MESSAGE = re.compile(
    r"[Ww]arning 41 \[ambiguous-name\]\)?: (.*?) belongs? to several types: (.*?)"
    r"\. The first one was selected"
)
INLINE = "inline record"
# The arguments of a recorded compile that are left out, and those of the
# compile of an extracted file that are kept; the number of words after each.
LEFT_OUT = {
    "-bin-annot": 0,
    "-bin-annot-occurrences": 0,
    "-g": 0,
    "-o": 1,
    "-w": 1,
    "-warn-error": 1,
    "-color": 1,
}
KEPT = {"-c": 0, "-nolabels": 0, "-impl": 0, "-I": 1, "-open": 1}
PARAMETERS = "ocaml_compiler_internal_params"
ONE_PLACE = (
    "type scope_one = Scope_one of int\n"
    "type scope_other = Scope_one of int\n"
    "let _ = Scope_one 0\n"
)


def run(cmd, cwd=None):
    """A command without the variables that can turn a warning off after the
    arguments: OCAMLPARAM, and the two that name the compiler's library,
    where a file of parameters can stand."""
    out = ("OCAMLPARAM", "OCAMLLIB", "CAMLLIB")
    r = subprocess.run(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        universal_newlines=True,
        cwd=cwd,
        env={k: v for k, v in os.environ.items() if k not in out},
    )
    return r.returncode, r.stdout + r.stderr


def places(log, where, source=None):
    """The places of warning 41 of a log: line, name, the types (each by its
    last name, without the /N that OCaml adds to a name that is hidden). EVERY
    message is read, or the script stops: the colour codes are taken out; a
    message is found by OCaml's own mark, "Warning 41", and there must be as
    many as the log has the warning's name; its place is the last line File
    "...", line N before it (the first line, of a place of several lines); and
    its words are read with the line breaks taken out, since OCaml breaks them
    as they fit. With [source], each message must name that file."""
    log = COLOUR.sub("", log)
    out = []
    marks = [m.start() for m in MARK.finditer(log)]
    if len(marks) != log.count("ambiguous-name"):
        raise SystemExit(
            "scope: FAIL: %d times the number of warning 41 and %d times its "
            "name in %s" % (len(marks), log.count("ambiguous-name"), where)
        )
    for k, at in enumerate(marks):
        heads = PLACE.findall(log[:at])
        m = MESSAGE.match(" ".join(log[at : (marks + [len(log)])[k + 1]].split()))
        if not heads or not m:
            raise SystemExit(
                "scope: FAIL: a message of warning 41 that this script cannot "
                "read (number %d of %s)" % (k + 1, where)
            )
        name, line = heads[-1]
        if source is not None and os.path.basename(name) != source:
            raise SystemExit(
                "scope: FAIL: message %d of %s is of the file %s, not of %s"
                % (k + 1, where, name, source)
            )
        types = [re.sub(r"/\d+$", "", t).split(".")[-1] for t in m.group(2).split()]
        out.append((int(line), m.group(1), " ".join(types)))
    return out


def rows(reader, cmt):
    """The rows of the reader for a typed tree: the places, as (constructor or
    field, name), declaration, shape, line, definition, and whether the file
    writes the name there (a field that a record update keeps is not written);
    the made names that the file declares, name -> (line, the ways in which
    the file can write it); the places where a made name is written, (name, the
    way, line); and the
    lines of the top-level definitions, (first, last, definition)."""
    status, out = run([reader, cmt])
    if status != 0:
        raise SystemExit("scope: the reader failed on %s: %s" % (cmt, out[:300]))
    found = []
    declared = collections.defaultdict(list)
    used = []
    spans = []
    for line in out.splitlines():
        kind, _written, name, declaration, shape, at, definition = line.split("\t")
        if kind == "made name":
            declared[name].append((at, declaration))
        elif kind == "made name used":
            used.append((name, declaration, at))
        elif kind == "definition":
            spans.append((int(at), int(shape), definition))
        elif declaration != INLINE:
            what = "constructor" if kind.startswith("constructor") else "field"
            written = not kind.startswith("field kept")
            found.append(((what, name), declaration, shape, at, definition, written))
    return found, declared, used, spans


def md5(path):
    return hashlib.md5(open(path, "rb").read()).hexdigest()


def typed_again(reader, cmt, root, out, what):
    """What ocamlc says of the file of a typed tree, typed again with warning
    41 on: the name of the file and the compiler's words; or no name, and why
    it was not typed. [root]: where the compiler is run, so that a directory
    or a file that the arguments name from where it stood is found; by
    default the directory where the compiler ran."""
    status, said = run([reader, "-args", cmt])
    if status != 0:
        return None, said
    said = said.splitlines()
    root = root or said[0]
    digest, args = said[1], said[2:]
    extracted = what == "extracted"
    cmd = ["ocamlc.opt" if extracted else args[0]]
    i = 1
    while i < len(args) - 1:
        x = args[i]
        if x in LEFT_OUT:
            i += 1 + LEFT_OUT[x]
        elif x in KEPT or not extracted:
            cmd += args[i : i + 1 + KEPT.get(x, 0)]
            i += 1 + KEPT.get(x, 0)
        else:
            return None, "its compile was given %s, which the check does not keep" % x
    text = os.path.join(root, args[-1])
    if not os.path.exists(text) or md5(text) != digest:
        return None, "the file %s is not the file of the typed tree" % text
    k = cmd.index("-impl") if "-impl" in cmd else len(cmd)
    added = ["-stop-after", "typing", "-w", "-a+41", "-warn-error", "-a", "-color", "never"]

    def typed(file, name, more):
        to = ["-o", os.path.join(out, name + ".cmo")]
        return run(cmd[:k] + added + to + more + cmd[k:] + [file], cwd=root)

    if extracted:
        status, lines = run([reader, "-attributes", text])
        if status != 0 or lines.strip():
            return None, (
                "the file %s sets warnings by an attribute, or a line directive "
                "moves a token of it (lines %s)"
                % (text, " ".join(sorted(set(lines.split()), key=int)))
            )
        one = os.path.join(out, "scope_one_place.ml")
        with open(one, "w") as f:
            f.write(ONE_PLACE)
        status, log = typed(one, "scope_one_place", [])
        if status != 0 or len(MARK.findall(log)) != 1:
            return None, (
                "the same command does not give warning 41 on a text that has "
                "one place of it"
            )
    more = []
    if os.path.exists(text[:-1] + "li") and "-cmi-file" not in cmd:
        more = ["-cmi-file", text[:-2] + "cmi"]
    status, log = typed(text, what, more)
    return (os.path.basename(text), log) if status == 0 else (None, log)


def check(reader, out, accepted, name, src_cmt, ext_cmt, root):
    """The failures of one pair, and what was looked at."""
    d = os.path.join(out, name.replace("/", "_"))
    os.makedirs(d, exist_ok=True)
    logs = []
    for what, cmt, where in (("source", src_cmt, root), ("extracted", ext_cmt, None)):
        text, log = typed_again(reader, cmt, where, d, what)
        if text is None:
            words = "the %s file is not typed again" % what
            return [(name, words, log[-400:])], 0, [0, 0], 0
        with open(os.path.join(d, what + ".log"), "w") as f:
            f.write(log)
        logs.append((text, log))
    failures = []
    read = 0
    source = rows(reader, src_cmt)[0]
    extracted, declared, used, spans = rows(reader, ext_cmt)
    # a definition that the extracted file has more than once: a row of the
    # list that names it does not say which, and is not looked at
    times = collections.Counter(d for (_, _, d) in spans)
    twice = set(d for d in times if times[d] > 1)
    # nor is it looked at for a place that is in no definition with a name
    twice.add("-")
    # (a)
    in_source = set(
        (n, t) for (_, n, t) in places(logs[0][1], "the source of " + name, logs[0][0])
    )
    ext_places = places(logs[1][1], "the extracted file of " + name, logs[1][0])
    for line, n, types in ext_places:
        if (n, types) in in_source:
            continue
        around = set(d for (first, last, d) in spans if first <= line <= last and d)
        if len(around) > 1:
            where = "line %d, which lies in %s" % (line, " and ".join(sorted(around)))
            failures.append((name, "41", n, types, "several definitions", where))
            continue
        failure = (name, "41", n, types, around.pop() if around else "-")
        if failure in accepted and failure[4] not in twice:
            read += 1
            continue
        failures.append(failure + ("line %d" % line,))
    # (b)
    whole = collections.defaultdict(set)
    within = collections.defaultdict(set)
    for key, declaration, shape, _at, definition, written in source:
        if written:
            whole[key].add((declaration, shape))
        if definition:
            within[(definition, key)].add((declaration, shape))
    wrong = collections.defaultdict(list)
    counts = [0, 0]
    for key, declaration, shape, at, definition, written in extracted:
        if not written or key not in whole:
            continue
        there = within.get((definition, key))
        counts[0 if there else 1] += 1
        allowed = there or whole[key]
        if (declaration, shape) in allowed or shape in set(s for (_, s) in allowed):
            continue
        text = declaration if declaration != "file" else "file: " + shape
        wrong[(key[1], text, definition or "-")].append((at, bool(there), allowed))
    for (n, text, definition), found in sorted(wrong.items()):
        row = (name, "declaration", n, text, definition)
        if row in accepted and definition not in twice:
            read += 1
            continue
        has = set()
        for _, _, allowed in found:
            has |= set(d if d != "file" else "file: " + s for (d, s) in allowed)
        failures.append(
            (
                name,
                "declaration",
                n,
                text,
                definition,
                "lines %s; the source, %s: %s"
                % (
                    " ".join(at for (at, _, _) in found[:8]),
                    "in the same definition" if found[0][1] else "in the whole file",
                    " | ".join(sorted(has)),
                ),
            )
        )
    # (c)
    for n, there in sorted(declared.items()):
        if len(there) > 1:
            lines = " ".join(at for (at, _) in there)
            failures.append((name, "made name", n, "declared twice", "-", "lines " + lines))
    other = collections.defaultdict(list)
    for n, way, at in used:
        there = declared.get(n, [])
        if len(there) != 1 or way not in there[0][1].split(" | "):
            other[n].append(at)
    for n, lines in sorted(other.items()):
        what = "written where it is not the type that this file declares under it"
        failures.append((name, "made name", n, what, "-", "lines " + " ".join(lines)))
    return failures, len(ext_places), counts, read


def main():
    a = sys.argv[1:]
    reader = out = read = None
    strict = False
    work = []
    not_checked = []
    while a:
        x = a.pop(0)
        if x == "--reader":
            reader = a.pop(0)
        elif x == "--out":
            out = a.pop(0)
        elif x == "--read":
            read = a.pop(0)
        elif x == "--strict":
            strict = True
        elif x == "--pair":
            work.append(tuple(a[:4]))
            a = a[4:]
        elif x == "--folder":
            cmi_root, check_dir, extracted = a[:3]
            a = a[3:]
            if not cmi_root or not os.path.isdir(cmi_root):
                print("scope: no compiled interfaces under CMI_ROOT=%s: skipped" % cmi_root)
                sys.exit(1 if strict else 0)
            objs = "middle_end/flambda2/simplify/.flambda2_simplify.objs/byte"
            for top, _dirs, files in sorted(os.walk(extracted)):
                for f in sorted(files):
                    if not f.endswith(".ml"):
                        continue
                    rel = os.path.relpath(os.path.join(top, f), extracted)
                    base = f[:-3]
                    there = os.path.join(check_dir, os.path.dirname(rel))
                    status = "no status"
                    if os.path.exists(os.path.join(there, base + ".status")):
                        status = open(os.path.join(there, base + ".status")).read().strip()
                    cmt = os.path.join(there, base + ".d", base + "__port.cmt")
                    if status not in ("strict", "alone") or not os.path.exists(cmt):
                        not_checked.append((rel, status))
                        continue
                    unit = "flambda2_simplify__" + base[0].upper() + base[1:] + ".cmt"
                    work.append(
                        (rel, os.path.join(cmi_root, objs, unit), cmt, cmi_root)
                    )
        else:
            raise SystemExit("scope: " + x + "?")
    accepted = set()
    if read and os.path.exists(read):
        for r in csv.reader(open(read), delimiter="\t", quoting=csv.QUOTE_NONE):
            if not r or r[0].startswith("#"):
                continue
            if len(r) < 5 or r[1] not in ("41", "declaration"):
                raise SystemExit("scope: FAIL: a row of %s is not of the list's form" % read)
            accepted.add(tuple(r[:5]))
    out = os.path.abspath(out)
    os.makedirs(out, exist_ok=True)
    status, library = run(["ocamlc.opt", "-where"])
    if status != 0 or os.path.exists(os.path.join(library.strip(), PARAMETERS)):
        raise SystemExit(
            "scope: FAIL: the library of the ocamlc.opt of the PATH has a file "
            "of parameters (%s), which can turn a warning off" % PARAMETERS
        )
    failures = []
    n41 = inside = by_file = on_list = 0
    for name, src_cmt, ext_cmt, root in work:
        f, a41, p, r = check(reader, out, accepted, name, src_cmt, ext_cmt, root)
        failures += f
        n41 += a41
        inside += p[0]
        by_file += p[1]
        on_list += r
    for rel, status in not_checked:
        print("scope: %s\tNOT CHECKED\tits status is %s, or its typed tree is not there" % (rel, status))
    for f in failures:
        print("scope: " + "\t".join(f))
    print(
        "scope: %d files checked, %d not checked; %d places of warning 41; %d "
        "places of a name compared within their definition and %d with the whole "
        "file; %d failures on the list of places read; %d FAIL"
        % (len(work), len(not_checked), n41, inside, by_file, on_list, len(failures))
    )
    sys.exit(1 if failures or (strict and not_checked) else 0)


main()
