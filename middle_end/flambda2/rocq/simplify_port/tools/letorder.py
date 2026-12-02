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

"""letorder.py FILE.v ... : forms in which a call that [let!] binds would not
run in the same order in the two builds (GUIDE.md, sections 2 and 7). Also:
letorder.py --self-test. Run in the folder of the port. It follows no file
of the compiler.

In the real monad [let! t := c in k] runs [c], then [k]. In the identity
monad it is Rocq's own [let], and the extraction writes [c] where [t] is
used: the extracted OCaml runs [c] when OCaml evaluates that place. So a
theorem about the real build speaks of the order of the TEXT, and the
compiler that is built from the extracted files runs the order of the USES.
This tool looks, as words, for the forms that it knows in which the two
differ. IT REFUSES FORMS; IT DOES NOT SHOW THAT THE TWO ORDERS ARE ONE (see
WHAT IT DOES NOT SEE). It reads each ported file with its comments, its
strings and the labels of the kit made blank. For each [let! t := c in] it
finds the one use of [t] (tools/lint.py asks that there is one) and says:

  A. if something that runs, or that chooses what runs, stands between the
     [in] of the [let!] and the use: the [in] of another binder ([let*],
     [let&], [recursive!], ..: the call of the [let!] would run after that
     binder's), [;;], [with], [then], [else], [=>], [|], [end]. Other
     [let!]s may stand there, whole. A use in the head of a [let*], of a
     [match] or of an [if] is before these words. Two things in brackets
     that close before the use are passed over, because nothing of them
     runs at that place: a function written in place, [(fun .. => ..)], and
     a choice between two values, [(if a then V else W)], where [a] is one
     name or [negb] of one, and V and W are each a name, a number, a blank
     (a string) or a constructor with names after it (a word that begins
     with a capital, after its modules). ALSO UNDER A: a use in the right
     side of Rocq's own [let] of one name, [let x := v in], whose [let!] is
     before that [let]: the extraction writes the right side of such a
     [let], with the call, where its name is used, when that is once
     (GUIDE.md, section 7, problem 2). A [let&] is not such a [let] in the
     extracted file: there it is a match, which stays where it is, as a
     [let*] does, and a temporary may stand in its right side;
  B. if the calls are not written in the order in which OCaml evaluates
     them where the extraction puts them. The tool takes each sentence. It
     puts the call of each [let!] at the use of its temporary, so that a
     [let!] with its right side is not where it is written, and the calls
     whose temporaries stand in a right side are evaluated with it, before
     its call. It cuts the words where something puts an order ([;;], the
     [in] of a binder that is not a [let!], [with], [then], [else], [=>],
     [|], [&&], [||]): what is before the cut is evaluated first. Between
     two cuts it takes the parts (a use, something in brackets, a [match]
     to its [end]) from the LAST to the first, but the first argument of
     [and_then], [or_else], [andb] or [orb] before what follows it. What
     stands under a function that is written in place, [fun .. => ..], is
     taken apart: it runs when the function is called, in the two builds.
     The order that comes out must be the order of the [in]s of the
     [let!]s, which is the order in which the real build runs the calls.
     So this is asked also of a [let!] that stands in the right side of
     another one, or in brackets after something;
  C. if two temporaries stand in one record [{| .. |}], or in records one
     inside the other, after the extraction (a temporary in the right side
     of a [let!] stands where that [let!] is used; one under a function
     that is written in the record does not count): OCaml does not fix the
     order of the fields (GUIDE.md, section 2: bind them by [let*]);
  D. if a temporary stands to the right of something that evaluates its
     right side LATE OR NOT AT ALL, in the same expression and bound
     outside it: after the first argument of [and_then], [or_else], [andb]
     or [orb] (also under the name of a module, [Port_monad.and_then], and
     where the function stands in brackets with its first argument), or to
     the right of [&&] or [||]. The first argument itself (a name with its
     projections [.( .. )], or one pair of brackets) is evaluated first,
     and a temporary may stand there. A [let!] that stands in the late
     place with its use is not said: its call is late in both builds. The
     late place stays open over such a [let!]: in [let! t := c in and_then
     a (let! u := d in k u t)] the use of [t] is said, and that of [u] is
     not;
  E. if a temporary stands in a matched tuple, [match a, t with], unless
     the first part of the tuple is that temporary and nothing else, and no
     other part has one: OCaml evaluates the parts of a matched tuple from
     the first to the last, and Rocq puts a later part into the cases of
     the first, or prints the tuple as one that is built (GUIDE.md, section
     2: bind such a call by [let*]). Brackets around the whole tuple, one
     pair or several, do not change this.

A [let!] whose [in] or whose one use it does not find, or to which B gives
no place or two, is printed as NOT READ, and the exit status is then 1
too. A place that it prints is a form that it does not take: some such
forms are right (a [let&] of a constant between a [let!] and its use
changes no order, and A refuses it; so does A a function without brackets
that ends before the use).

WHAT IT DOES NOT SEE, so that a file of which it says nothing may still
run its calls in two orders:
- A USE THAT THE EXTRACTION ERASES. The tool counts a use in the text. A
  temporary whose one use stands in a proof or in a type (the proof of a
  [exist], an argument that is a proposition) is erased by the extraction
  WITH ITS CALL (GUIDE.md, section 7, problem 5). No ported file has such
  a use today; nothing checks it.
- WHAT A FUNCTION DOES WITH ITS ARGUMENTS. It knows the six things of D
  and no other function that evaluates an argument late, or twice, or not
  at all: a realisation of decl/ or of the kit that is not a plain
  function (section 7, problem 6), an inlined definition (problem 7).
- VALUES. It takes the words between a [let!] and its use that are none of
  the words of A for values. The guide forbids a call as an argument, and
  Rocq's types refuse most (an argument of type [M A] where [A] is
  wanted); the tool does not check it.
- ROCQ. It reads words: a name that hides a temporary; a notation that is
  not the kit's; brackets and projections in forms that it was not tried
  on.
It says nothing of [let*], [let&] and [;;], which the extraction keeps
where they are, nor of the other problems of the extraction (GUIDE.md,
section 7). The order of OCaml that it assumes inside one expression (from
the last argument to the first; the left side of [&&] and [||] first; for
a matched tuple, from the first part) is the one that tests/order/ shows
for the compiler of this tree.

It prints each place, then one line of counts. The exit status is 1 if it
printed a place."""
import re, sys

WORD = r"[A-Za-z_][A-Za-z_0-9']*"
LABEL = re.compile(r"~\s*" + WORD + r"\s*:(?![=:>])")
TOKEN = re.compile(
    r"let!|let\*|let&|let_fuel!|recursive!|\{\||\|\}|;;|;|=>|:=|&&|\|\||\(|\)|\[|\]|\||,|"
    + r"[0-9]+|" + WORD + r"(?:\." + WORD + r")*")
BINDERS = ("let!", "let*", "let&", "let", "let_fuel!", "recursive!")
STOPS = (";;", "with", "then", "else", "=>", "end", "|", "in")
LATE = ("and_then", "or_else", "andb", "orb")
OPEN = ("(", "{|", "[", "match")
CLOSE = (")", "|}", "]", "end")
ORDERS = ("&&", "||", ";;", "with", "then", "else", "=>", "|")
SENTENCE = re.compile(r"\.\s*\n")


def blank(s):
    """The text with its comments and strings made blank, in the same
    length (as tools/lint.py), and the labels of the kit too."""
    out = []; depth = 0; i = 0; in_str = False
    while i < len(s):
        if depth == 0 and s[i] == '"':
            in_str = not in_str; out.append(' '); i += 1; continue
        if in_str:
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('(*', i): depth += 1; i += 2; out.append('  '); continue
        if depth and s.startswith('*)', i): depth -= 1; i += 2; out.append('  '); continue
        out.append(s[i] if depth == 0 or s[i] == '\n' else ' '); i += 1
    return LABEL.sub(lambda m: " " * len(m.group(0)), ''.join(out))


def tokens(text, start, end):
    return [(m.group(0), m.start()) for m in TOKEN.finditer(text, start, end)]


def close_of(toks, i):
    """The index of the bracket that closes the one at toks[i], or None."""
    d = 0
    for j in range(i, len(toks)):
        if toks[j][0] in ("(", "{|"): d += 1
        elif toks[j][0] in (")", "|}"):
            d -= 1
            if d == 0: return j
    return None


def close_any(toks, i):
    """As close_of, where a [match] is closed by its [end] too."""
    d = 0
    for j in range(i, len(toks)):
        if toks[j][0] in OPEN: d += 1
        elif toks[j][0] in CLOSE:
            d -= 1
            if d == 0: return j
    return None


def fun_end(toks, i):
    """toks[i] is a [fun]. The index after the last word of what stands
    under it: before the [;] that ends the field of a record or the
    element of a list, the [,] of a tuple, the [|] of the next case, the
    [in], [then] or [else] of something that began before it, or the
    bracket that closes what holds it; or the end of the words. What is in
    brackets under it ([( )], [{| |}], [[ ]], a [match] to its [end]) is
    under it whole."""
    depth = 0; binders = 0; ifs = 0
    for j in range(i + 1, len(toks)):
        tok = toks[j][0]
        if tok in OPEN: depth += 1
        elif tok in CLOSE:
            if depth == 0: return j
            depth -= 1
        elif depth == 0:
            if tok in (";", ",", "|", "with"): return j
            if tok in BINDERS: binders += 1
            elif tok == "in":
                if binders == 0: return j
                binders -= 1
            elif tok == "if": ifs += 1
            elif tok == "then":
                if ifs == 0: return j
            elif tok == "else":
                if ifs == 0: return j
                ifs -= 1
    return len(toks)


def is_name(tok):
    return re.fullmatch(WORD + r"(?:\." + WORD + r")*", tok) is not None \
        and tok not in STOPS and tok not in BINDERS \
        and tok not in ("if", "match", "fun", "fix")


def is_tmp(tok):
    return re.fullmatch(r"tmp[0-9]+", tok) is not None


def is_value(toks):
    """A name, a number, nothing (a string made blank), or a constructor
    with names and numbers after it."""
    toks = [t for t in toks if t not in ("[", "]")]  # a list of one value
    if not toks: return True
    for t in toks:
        if is_tmp(t): return False
        if not (is_name(t) or t.isdigit()): return False
    if len(toks) == 1: return True
    return toks[0].split(".")[-1][0].isupper()


def choice_of_values(toks):
    """toks: the words inside a pair of brackets. [if a then V else W]."""
    words = [t for t, _ in toks]
    if not words or words[0] != "if": return False
    if words.count("then") != 1 or words.count("else") != 1: return False
    a = words.index("then"); b = words.index("else")
    if b < a: return False
    cond = words[1:a]
    if cond[:1] == ["negb"]: cond = cond[1:]
    if len(cond) != 1 or not is_name(cond[0]) or is_tmp(cond[0]): return False
    return is_value(words[a + 1:b]) and is_value(words[b + 1:])


def late_frames(text, lo, use):
    """What is open at the use, of the text from lo: the top; each open
    bracket ("("); the right side of each binder whose [in] has not come
    ("b"); the head of each [match] whose [with] has not come ("m"). With
    each, the late things that were seen in it: (its name, where its first
    argument begins, where that ends, the place after it among the words).
    A late thing in a right side that has ended, or in brackets that have
    closed, is not open at the use; one in what holds a later [let!] and
    its use still is."""
    toks = tokens(text, lo, use)
    stack = [["top", []]]
    i = 0
    while i < len(toks):
        tok, pos = toks[i]
        if tok in ("(", "{|"): stack.append(["(", []])
        elif tok in (")", "|}"):
            while len(stack) > 1:
                kind, marks = stack.pop()
                if kind == "(":
                    # a function of LATE in brackets with its first
                    # argument and nothing more: what follows the brackets
                    # is its second argument
                    if marks and marks[-1][0] in LATE and marks[-1][3] == i:
                        stack[-1][1].append(marks[-1][:3] + (None,))
                    break
        elif tok in BINDERS: stack.append(["b", []])
        elif tok == "match": stack.append(["m", []])
        elif tok == "with":
            if stack[-1][0] == "m": stack.pop()
        elif tok == "in":
            if stack[-1][0] == "b": stack.pop()
        elif tok in ("&&", "||"): stack[-1][1].append((tok, None, None, None))
        elif tok.split(".")[-1] in LATE:
            # its first argument: one name with its projections, or one
            # pair of brackets; it is evaluated first
            j = i + 1
            if j >= len(toks): break  # the use is the first argument
            if toks[j][0] in ("(", "{|"):
                k = close_of(toks, j)
                if k is None: i += 1; continue  # the use is in the first argument
                j = k + 1
            else:
                j += 1
                while j < len(toks) and toks[j][0] == "(" \
                        and text[toks[j - 1][1] + len(toks[j - 1][0]):toks[j][1]] == ".":
                    k = close_of(toks, j)
                    if k is None: break
                    j = k + 1
                if j < len(toks) and toks[j][0] == "(" \
                        and text[toks[j - 1][1] + len(toks[j - 1][0]):toks[j][1]] == ".":
                    i += 1; continue  # the use is in a projection of the first argument
            stack[-1][1].append((tok.split(".")[-1], toks[i + 1][1],
                                 toks[j][1] if j < len(toks) else use, j))
            i = j; continue
        i += 1
    return stack


def late(text, lo, use):
    """Does the use stand to the right of something that evaluates its
    right side late or not at all (D), in an expression that is open at the
    use? The name of what does, or None. lo is the place after the [in] of
    the [let!] that binds the temporary: what is found begins after that
    [let!], so the [let!] stands outside it."""
    for _, marks in late_frames(text, lo, use):
        if marks: return marks[0][0]
    return None


def check(path, raw, say):
    """Says each place of one text; returns (let! read, texts whose order
    was asked, things passed over, not read)."""
    text = blank(raw)
    def line_of(pos): return text.count('\n', 0, pos) + 1
    binds = list(re.finditer(r"let!\s+(" + WORD + r")\s*:=", text))
    info = []; unread = 0; passed = 0
    for n, m in enumerate(binds):
        name = m.group(1)
        end = len(text)
        for m2 in binds[n + 1:]:
            if m2.group(1) == name: end = m2.start(); break
        stop = SENTENCE.search(text, m.end())
        if stop and stop.start() < end: end = stop.start()
        # the [in] that ends the right side: outside brackets, after every
        # binder that begins in the right side has had its own
        depth = 0; body = None; rhs_end = None; inner = 0
        for tok, pos in tokens(text, m.end(), end):
            if tok in ("(", "{|"): depth += 1
            elif tok in (")", "|}"): depth -= 1
            elif depth == 0 and tok in BINDERS: inner += 1
            elif depth == 0 and tok == "in":
                if inner == 0: rhs_end = pos; body = pos + 2; break
                inner -= 1
        if body is None:
            say("%s:%d: NOT READ: no [in] is found for let! %s" % (path, line_of(m.start()), name)); unread += 1
            continue
        uses = [u.start() for u in re.finditer(r"(?<![A-Za-z_0-9'.])%s(?![A-Za-z_0-9'])" % re.escape(name), text[body:end])]
        if len(uses) != 1:
            say("%s:%d: NOT READ: %s is used %d times after its let!" % (path, line_of(m.start()), name, len(uses))); unread += 1
            continue
        info.append((name, m.start(), m.end(), rhs_end, body, body + uses[0]))
    by_start = {i[1]: i for i in info}
    # A
    for (name, start, rhs_start, rhs_end, body, use) in info:
        toks = tokens(text, body, use)
        i = 0; why = None
        while i < len(toks):
            tok, pos = toks[i]
            if tok == "let!" and pos in by_start and by_start[pos][4] <= use:
                nxt = by_start[pos][4]
                while i < len(toks) and toks[i][1] < nxt: i += 1
                continue
            if tok == "(" and i + 1 < len(toks) and toks[i + 1][0] in ("fun", "if"):
                j = close_of(toks, i)
                if j is not None and (toks[i + 1][0] == "fun" or choice_of_values(toks[i + 1:j])):
                    i = j + 1; passed += 1; continue
            if tok in STOPS: why = tok; break
            i += 1
        if why:
            say("%s:%d: A: [%s] stands between let! %s and its use (line %d): a form in which the extracted file may not run the call where the let! is" % (path, line_of(start), why, name, line_of(use)))
    # A, also: a use in the right side of Rocq's own [let] of one name,
    # where the let! is before that [let] ([let x := v in], [let x : T := v
    # in]; not a pattern, which is a match, and not [let&], which is one in
    # the extracted file)
    alltoks = tokens(text, 0, len(text))
    for i, (tok, pos) in enumerate(alltoks):
        if tok != "let" or i + 2 >= len(alltoks): continue
        name, at = alltoks[i + 1]
        if re.fullmatch(WORD, name) is None or name == "fix": continue
        if re.match(r"\s*:", text[at + len(name):]) is None: continue
        depth = 0; inner = 0; end = None
        for tok2, pos2 in alltoks[i + 1:]:
            if tok2 in OPEN: depth += 1
            elif tok2 in CLOSE:
                depth -= 1
                if depth < 0: break
            elif depth == 0 and tok2 in BINDERS: inner += 1
            elif depth == 0 and tok2 == "in":
                if inner == 0: end = pos2; break
                inner -= 1
        if end is None: continue
        for (tmp, start, _, _, _, use) in info:
            if start < pos < use < end:
                say("%s:%d: A: %s stands in the right side of Rocq's own [let %s] (line %d), and its let! is before that: the extraction writes the right side of such a let, with the call, where %s is used, if that is once" % (
                    path, line_of(start), tmp, name, line_of(pos), name))
    # B: the order in which OCaml evaluates the calls where the extraction
    # puts them, against the order of the [in]s of their let!s; and C: two
    # temporaries in one record
    by_use = {i[5]: k for k, i in enumerate(info)}
    own_ins = set(i[3] for i in info)
    delayed = []  # what stands under each function that is written in place
    rhs_orders = {}
    def rhs_order(k):
        if k not in rhs_orders:
            rhs_orders[k] = None  # (a let! is not used in its own right side)
            rhs_orders[k] = evaluate(tokens(text, info[k][2], info[k][3]))
        return rhs_orders[k] or []
    def uses_in(toks):
        """How many temporaries stand in these words after the extraction:
        not in the right side of a [let!], which stands at its use, and not
        under a function written in place."""
        count = 0; i = 0
        while i < len(toks):
            tok, pos = toks[i]
            if tok == "let!" and pos in by_start:
                body = by_start[pos][4]
                while i < len(toks) and toks[i][1] < body: i += 1
                continue
            if tok == "fun": i = fun_end(toks, i); continue
            if pos in by_use: count += 1
            i += 1
        return count
    def evaluate(toks):
        """The let!s whose calls OCaml evaluates when it evaluates these
        words of the extracted file, in its order. A [let!] with its right
        side is not there: its call stands at its use, with the calls whose
        temporaries stand in that right side before it. The words are cut
        where something puts an order (ORDERS, and the [in] of a binder that
        is not a [let!]): what is before it is evaluated first. Between two
        cuts the parts (a use, something in brackets, a [match] to its
        [end]) are evaluated from the LAST to the first; but after a
        function of LATE its first argument is evaluated first. What is
        under a function written in place, [fun .. => ..], is not evaluated
        here: its order is asked apart."""
        out = []; parts = []; late_at = [None]
        def cut():
            if late_at[0] is None or late_at[0] >= len(parts):
                order = list(reversed(parts))
            else:
                order = [parts[late_at[0]]] + list(reversed(parts[late_at[0] + 1:])) \
                    + list(reversed(parts[:late_at[0]]))
            for part in order: out.extend(part)
            del parts[:]; late_at[0] = None
        i = 0
        while i < len(toks):
            tok, pos = toks[i]
            if tok == "let!" and pos in by_start:
                body = by_start[pos][4]
                while i < len(toks) and toks[i][1] < body: i += 1
                continue
            if tok in OPEN:
                j = close_any(toks, i)
                inner = toks[i + 1:j] if j is not None else toks[i + 1:]
                got = evaluate(inner)
                if tok == "{|":
                    count = uses_in(inner)
                    if count > 1:
                        say("%s:%d: C: %d temporaries stand in one record: OCaml does not fix the order of its fields" % (path, line_of(pos), count))
                if tok == "(" and parts and i > 0 \
                        and text[toks[i - 1][1] + len(toks[i - 1][0]):pos] == ".":
                    parts[-1] = got + parts[-1]  # a projection of the part before
                else: parts.append(got)
                i = j + 1 if j is not None else len(toks)
                continue
            if tok == "fun":
                j = fun_end(toks, i)
                delayed.append(evaluate(toks[i + 1:j])); i = j
                continue
            if tok in ORDERS or (tok == "in" and pos not in own_ins): cut()
            elif pos in by_use: parts.append(rhs_order(by_use[pos]) + [by_use[pos]])
            elif tok.split(".")[-1] in LATE and late_at[0] is None:
                late_at[0] = len(parts)
                # its first argument, where that is one word: a part
                if i + 1 < len(toks) and toks[i + 1][1] not in by_use \
                        and toks[i + 1][0] not in OPEN + CLOSE + ORDERS + ("in", "let!"):
                    parts.append([]); i += 1
            i += 1
        cut()
        return out
    sentences = [0] + [m.end() for m in SENTENCE.finditer(text)] + [len(text)]
    starts = sorted(i[1] for i in info)
    orders = []
    for lo, hi in zip(sentences, sentences[1:]):
        if any(lo <= st < hi for st in starts):
            orders.append(evaluate(tokens(text, lo, hi)))
    orders.extend(delayed)
    met = {}
    for order in orders:
        for k in order: met[k] = met.get(k, 0) + 1
        for x, y in zip(order, order[1:]):
            if info[x][3] > info[y][3]:
                say("%s:%d: B: let! %s is written after let! %s (line %d), and OCaml evaluates its call, where its use is (line %d), before the call of %s (line %d)" % (
                    path, line_of(info[x][1]), info[x][0], info[y][0], line_of(info[y][1]),
                    line_of(info[x][5]), info[y][0], line_of(info[y][5])))
    for k in range(len(info)):
        if met.get(k, 0) != 1:
            say("%s:%d: NOT READ: the place of let! %s in the order of OCaml is not found" % (path, line_of(info[k][1]), info[k][0])); unread += 1
    # D: a temporary to the right of what evaluates its right side late
    for (name, start, rhs_start, rhs_end, body, use) in info:
        # from the [in] of its own let!: a late thing that is open at the
        # use and began after that does not hold the let!
        what = late(text, body, use)
        if what:
            say("%s:%d: D: %s, bound at line %d, stands to the right of %s: what is there runs after its left side, or not at all" % (path, line_of(use), name, line_of(start), what))
    # E: a temporary in a matched tuple
    def unwrapped(t):
        """t without the pairs of brackets that are around the whole of it,
        and how many they were."""
        n = 0; t = t.strip()
        while t.startswith("(") and t.endswith(")"):
            d = 0; whole = True
            for k, ch in enumerate(t):
                if ch == "(": d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and k != len(t) - 1: whole = False; break
            if not whole: break
            n += 1; t = t[1:-1].strip()
        return t, n
    for m in re.finditer(r"(?<![A-Za-z_0-9'.])match(?![A-Za-z_0-9'])", text):
        depth = 0; stop = None
        for tok, pos in tokens(text, m.end(), len(text)):
            if tok in ("(", "{|"): depth += 1
            elif tok in (")", "|}"): depth -= 1
            elif tok == "match": depth += 1
            elif tok == "end": depth -= 1
            elif tok == "with" and depth == 0: stop = pos; break
            if depth < 0: break
        if stop is None: continue
        probe = text[m.end():stop]
        _, lead = unwrapped(probe)
        # the commas of the tuple stand inside the brackets that are around
        # the whole of it, and in no other
        d = 0; first = None  # where the first part ends, in the text
        for k, ch in enumerate(probe):
            if ch == "(": d += 1
            elif ch == ")": d -= 1
            elif ch == "," and d == lead: first = m.end() + k; break
        if first is None: continue
        inside = [(name, start, use) for (name, start, _, _, _, use) in info
                  if m.end() <= use < stop and start < m.start()]
        part, _ = unwrapped(text[m.end():first].strip().lstrip("("))
        if len(inside) == 1 and part == inside[0][0]: continue
        for name, start, use in inside:
            say("%s:%d: E: %s stands in a matched tuple, and is not alone its first part: OCaml evaluates the parts from the first, and Rocq does not keep a later part at the head of the match" % (path, line_of(use), name))
    return len(info), sum(1 for order in orders if order), passed, unread


SELF = [
    # (the text of a body, the letters that must be said)
    ("let! tmp1 := h y in\n  let! tmp2 := g x in\n  f tmp2 tmp1.\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := h tmp1 in\n  let! tmp3 := k z in\n  f tmp3 tmp2.\n", ""),
    ("let! tmp1 := g x in\n  let* y := f tmp1 in\n  k y.\n", ""),
    ("let! tmp1 := g x in\n  match tmp1 with\n  | A => ret 1\n  | B => ret 2\n  end.\n", ""),
    ("let! tmp1 := g x in\n  if tmp1 then ret 1 else ret 2.\n", ""),
    ("let! tmp1 := g x in\n  f (fun y => h y) tmp1.\n", ""),
    ("let! tmp1 := g x in\n  f (if b then Some c else None) tmp1.\n", ""),
    ("let! tmp2 :=\n    match o with\n    | Some s => name s\n    | None => other c\n    end\n  in\n  let! tmp3 := rel code in\n  f tmp3 tmp2.\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := and_then tmp1 (no_conts names) in\n  if tmp2 then ret 1 else ret 2.\n", ""),
    # a temporary in the right side of Rocq's own let that comes after its
    # let!: the extraction writes that right side where the name is used.
    # A let& is a match in the extracted file, and stays
    ("let! tmp1 := g x in\n  let v := Some tmp1 in\n  k v.\n", "A"),
    ("let! tmp1 := g x in\n  let v : option t := Some tmp1 in\n  let! tmp2 := h y in\n  k v tmp2.\n", "A"),
    ("let! tmp1 := g x in\n  let& v := Some tmp1 in\n  k v.\n", ""),
    ("let! tmp1 := g x in\n  let& v := Some tmp1 in\n  let! tmp2 := h y in\n  k v tmp2.\n", ""),
    ("let! tmp1 := g x in\n  let& v := Some tmp1 in\n  let! tmp2 := h y in\n  k tmp2 v.\n", ""),
    ("let! tmp1 := g x in\n  let Some v := tmp1 in\n  k v.\n", ""),
    ("let& f := fun y => let! tmp1 := g y in k tmp1 in\n  f x.\n", ""),
    ("let! tmp1 := g x in\n  let '(a, b) := tmp1 in\n  k a b.\n", ""),
    # the call is overtaken by a later let*
    ("let! tmp1 := g x in\n  let* y := h z in\n  k tmp1 y.\n", "A"),
    ("let! tmp1 := g x in\n  e ;;\n  k tmp1.\n", "A"),
    # the call moves into a branch, under a fun
    ("let! tmp1 := g x in\n  if b then f tmp1 else ret 0.\n", "A"),
    ("let! tmp1 := g x in\n  match v with\n  | A => f tmp1\n  | B => ret 0\n  end.\n", "A"),
    ("let! tmp1 := g x in\n  f (fun y => h tmp1 y).\n", "A"),
    ("let! tmp1 := g x in\n  f (if b then h c else None) tmp1.\n", "A"),
    ("let! tmp1 := g x in\n  f (if tmp0 then Some c else None) tmp1.\n", "A"),
    # the order of the text is not the order of the uses
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  f tmp1 tmp2.\n", "B"),
    ("let! tmp1 := g x in\n  let! tmp2 := k z in\n  let! tmp3 := h tmp1 in\n  f tmp3 tmp2.\n", "B"),
    # a record
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret {| a := tmp2; b := tmp1 |}.\n", "C"),
    # a lazy argument
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  or_else tmp2 (and_then tmp1 (k z)).\n", "BD"),
    ("let! tmp1 := g x in\n  or_else tmp1 (let! tmp2 := h y in k tmp2 z).\n", ""),
    # a matched tuple
    ("let! tmp1 := g x in\n  match a, tmp1 with\n  | A, B => ret 1\n  | _, _ => ret 2\n  end.\n", "E"),
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  match (tmp2, tmp1) with\n  | (A, B) => ret 1\n  | _ => ret 2\n  end.\n", "E"),
    ("let! tmp1 := g x in\n  match f2 a tmp1 with\n  | A => ret 1\n  | B => ret 2\n  end.\n", ""),
    ("let! tmp1 := g x in\n  match tmp1, a with\n  | A, B => ret 1\n  | _, _ => ret 2\n  end.\n", ""),
    ("let! tmp1 := g x in\n  match (tmp1, a && negb b) with\n  | (A, true) => ret 1\n  | _ => ret 2\n  end.\n", ""),
    # brackets around what follows a let! do not end the run of let!s
    ("let! tmp1 := g x in\n  (let! tmp2 := h y in\n   f tmp1 tmp2).\n", "B"),
    ("let! tmp1 := h y in\n  (let! tmp2 := g x in\n   f tmp2 tmp1).\n", ""),
    # late or not at all: the name with its module, a projection as the
    # first argument, the function in brackets, andb, && and ||
    ("let! tmp1 := g x in\n  Port_monad.and_then b (ret tmp1).\n", "D"),
    ("let! tmp1 := g x in\n  and_then r.(flag) (ret tmp1).\n", "D"),
    ("let! tmp1 := g x in\n  (and_then b) (ret tmp1).\n", "D"),
    ("let! tmp1 := g x in\n  ret (andb b tmp1).\n", "D"),
    ("let! tmp1 := g x in\n  ret (b && tmp1).\n", "D"),
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret (tmp2 || tmp1).\n", "BD"),
    ("let! tmp1 := g x in\n  if tmp1 && negb b then ret 1 else ret 2.\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := and_then r.(flag) (h y) in\n  f tmp2 tmp1.\n", ""),
    ("let! tmp1 := g x in\n  f (a && b) tmp1.\n", ""),
    ("let! tmp1 := g x in\n  and_then (negb tmp1) (h y).\n", ""),
    # a late thing stays open over a let! that stands inside it: the
    # temporary that is bound outside is late there, the one inside is not
    ("let! tmp1 := g x in\n  and_then b\n    (let! tmp2 := h y in\n     k tmp2 tmp1).\n", "D"),
    ("and_then b\n    (let! tmp1 := g x in\n     let! tmp2 := h y in\n     k tmp2 tmp1).\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := or_else b (let! tmp3 := h y in k tmp3 tmp1) in\n  ret tmp2.\n", "D"),
    ("let! tmp1 := g x in\n  let! tmp2 := or_else b (h y) in\n  let! tmp3 := k z in\n  f tmp3 tmp2 tmp1.\n", ""),
    ("let! tmp1 := g x in\n  f (and_then a b) tmp1.\n", ""),
    ("let! tmp1 := g x in\n  match b && tmp1 with\n  | true => ret 1\n  | false => ret 2\n  end.\n", "D"),
    # a let! in the right side of another one, or in brackets after
    # something: the order is asked over all of them
    ("let! tmp2 := (let! tmp3 := a x in b tmp3) in\n  let! tmp4 := c y in\n  f tmp2 tmp4.\n", "B"),
    ("let! tmp2 := (let! tmp3 := a x in b tmp3) in\n  let! tmp4 := c y in\n  f tmp4 tmp2.\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := (let! tmp3 := a x in b tmp1 tmp3) in\n  f tmp2.\n", "B"),
    ("let! tmp1 := g x in\n  let! tmp2 := (let! tmp3 := a x in b tmp3 tmp1) in\n  f tmp2.\n", ""),
    ("let! tmp1 := g x in\n  f (let! tmp2 := h y in k tmp1 tmp2).\n", "B"),
    ("let! tmp1 := g x in\n  f (g2 tmp1) (let! tmp2 := h y in k tmp2).\n", "B"),
    ("let! tmp1 := g x in\n  let* y := f tmp1 in\n  let! tmp2 := h z in\n  k tmp2 y.\n", ""),
    ("let! tmp1 := g x in\n  match tmp1 with\n  | A => (let! tmp2 := a x in b tmp2)\n  | B => (let! tmp3 := c y in d tmp3)\n  end.\n", ""),
    ("let! tmp1 :=\n    match o with\n    | A => (let! tmp2 := a x in b tmp2)\n    | B => (let! tmp3 := c y in d tmp3)\n    end\n  in\n  let! tmp4 := h z in\n  f tmp4 tmp1.\n", ""),
    # a matched tuple in two pairs of brackets; a first part that is more
    # than the temporary; records one inside the other
    ("let! tmp1 := g x in\n  match ((a, tmp1)) with\n  | (A, B) => ret 1\n  | _ => ret 2\n  end.\n", "E"),
    ("let! tmp1 := g x in\n  match (a, tmp1), b with\n  | (A, B), C => ret 1\n  | _, _ => ret 2\n  end.\n", "E"),
    ("let! tmp1 := g x in\n  match ((tmp1, a)) with\n  | (A, B) => ret 1\n  | _ => ret 2\n  end.\n", ""),
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret {| a := {| c := tmp2 |}; b := {| d := tmp1 |} |}.\n", "C"),
    # two temporaries in one record, where one let! stands in the right
    # side of another one; a record of functions is not one
    ("let! tmp2 := (let! tmp3 := a x in b tmp3) in\n  let! tmp4 := c y in\n  ret {| p := tmp4; q := tmp2 |}.\n", "C"),
    ("let! tmp1 := g x in\n  ret {| p := (fun y => let! tmp2 := h y in k tmp2); q := tmp1 |}.\n", ""),
    ("let! tmp1 := g x in\n  ret {| q := tmp1; p := fun y => let! tmp2 := h y in k tmp2 |}.\n", ""),
    # what is under a function goes on over the [;] of a list, and ends at
    # the [;] of the record, at the [,] of the tuple
    ("ret (fun y =>\n    let! tmp1 := g y in\n    let! tmp2 := h y in\n    ret [tmp1; tmp2]).\n", "B"),
    ("ret (fun y =>\n    let! tmp1 := g y in\n    let! tmp2 := h y in\n    ret [tmp2; tmp1]).\n", ""),
    ("ret {| p := fun y => let! tmp1 := g y in let! tmp2 := h y in ret [tmp1; tmp2]; q := c |}.\n", "B"),
    ("ret {| p := fun y => let! tmp1 := g y in let! tmp2 := h y in ret [tmp2; tmp1]; q := c |}.\n", ""),
    # (the second is right, and A does not take it: the brackets of the
    # function do not close before the use)
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret (fun z => k z, f tmp1 tmp2).\n", "AB"),
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret (fun z => k z, f tmp2 tmp1).\n", "A"),
    ("let! tmp1 := g x in\n  let! tmp2 := h y in\n  ret [tmp1; tmp2].\n", "B"),
    ("let! tmp1 := g x in\n  ret (tmp1, (fun y => let! tmp2 := h y in ret [0; tmp2])).\n", ""),
    ("ret (fun y =>\n    let! tmp1 := g y in\n    let! tmp2 := h y in\n    ret (tmp1 :: tmp2 :: nil)).\n", "B"),
    ("let! tmp1 := g x in\n  let! tmp3 := c z in\n  ret {| q := tmp3; r := tmp1; p := fun y => let! tmp2 := h y in k tmp2 |}.\n", "C"),
    # (right, and A does not take it: the function is not in brackets)
    ("let! tmp1 := g x in\n  ret {| p := fun y => let! tmp2 := h y in k tmp2; q := tmp1 |}.\n", "A"),
    ("let! tmp1 := g x in\n  let! tmp2 := f {| p := tmp1 |} in\n  ret {| q := tmp2 |}.\n", ""),
    # not read
    ("let! tmp1 := g x in\n  f tmp1 tmp1.\n", "N"),
    ("let! tmp1 := g x in\n  f a.\n", "N"),
]


def self_test():
    wrong = 0
    for n, (body, want) in enumerate(SELF):
        said = []
        check("made-up-%d" % (n + 1), "Definition d : M t :=\n  " + body, said.append)
        got = "".join(sorted(set("N" if "NOT READ" in s else s.split(": ")[1] for s in said)))
        if got != "".join(sorted(set(want))):
            wrong += 1
            print("letorder --self-test: made-up text %d: wanted [%s], said [%s]:" % (n + 1, want, got))
            for s in said: print("  " + s)
    faults = sum(1 for _, w in SELF if w)
    print("letorder --self-test: %d made-up texts, %d of them with a fault: %s" % (
        len(SELF), faults, "each fault is said, and nothing else" if wrong == 0 else "%d ARE NOT JUDGED AS THEY SHOULD BE" % wrong))
    return 1 if wrong else 0


def main(paths):
    said = []; n = c = p = u = 0
    for path in paths:
        a, b, d, e = check(path, open(path).read(), said.append)
        n += a; c += b; p += d; u += e
    for s in said: print(s)
    places = len(said) - u
    print("letorder: %d files; %d let! read; their order asked in %d texts (a sentence, or what stands under a function written in place); %d things in brackets passed over (a function, a choice of two values); %s; %d not read" % (
        len(paths), n, c, p,
        "none of the forms A to E is there (the head of the tool says what that does not show)" if not said else "%d places in a form that the tool does not take" % places, u))
    return 1 if said else 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    if sys.argv[1:] == ["--self-test"]: sys.exit(self_test())
    sys.exit(main(sys.argv[1:]))
