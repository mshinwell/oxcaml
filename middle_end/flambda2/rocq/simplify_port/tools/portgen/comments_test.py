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

"""comments_test.py BASE.v NEW.v MODE : the comparison of
tools/portgen/comments_test.sh. NEW is what the tool writes from a copy of
the compiler's file in which the words of every comment are made x (MODE
words) or every comment is taken out (MODE out); BASE, what it writes from
the file. Outside the comments of Rocq the two texts must be the same (each
run of white space is taken as one space), and the blocks of OCaml text,
(*OCAML .. OCAML*), the same bytes. Where a text of the file stands in a
string of Rocq and holds a comment, the two may differ there by the letter
x (or the space) in the place of the comment's bytes, byte for byte. The
texts are the tool's: a comment of Rocq in them holds no comment, and a
string ends at a double quote that is not doubled. The exit status is 0 if
the two are the same; 3 if they are the same but for such bytes inside
strings; 1 if they differ. It follows no file of the compiler."""
import sys
def split(t):
    # the pieces outside comments: ("c", text) and ("s", string); and the comments
    pieces = []; comments = []; i = 0; n = len(t); depth = 0; start = 0; buf = []
    while i < n:
        c = t[i]
        if c == '"':
            j = i + 1
            while j < n:
                if t[j] == '"':
                    if j + 1 < n and t[j + 1] == '"': j += 2; continue
                    break
                j += 1
            if depth == 0:
                pieces.append(("c", " ".join("".join(buf).split()))); buf = []; pieces.append(("s", t[i:j + 1]))
            i = j + 1; continue
        if t.startswith("(*", i):
            if depth == 0: start = i
            depth += 1; i += 2; continue
        if depth > 0 and t.startswith("*)", i):
            depth -= 1; i += 2
            if depth == 0: comments.append(t[start:i])
            continue
        if depth == 0: buf.append(c)
        i += 1
    pieces.append(("c", " ".join("".join(buf).split())))
    return pieces, comments
a, ca = split(open(sys.argv[1]).read()); b, cb = split(open(sys.argv[2]).read())
blocks = lambda cs: [c for c in cs if c.startswith("(*OCAML")]
if blocks(ca) != blocks(cb): print("THE BLOCKS OF OCAML TEXT DIFFER"); sys.exit(1)
if len(a) != len(b): print("DIFFER outside comments (%d and %d pieces)" % (len(a), len(b))); sys.exit(1)
xs = 0; strings = 0
for (ka, xa), (kb, xb) in zip(a, b):
    if ka != kb: print("DIFFER outside comments"); sys.exit(1)
    if xa == xb: continue
    if ka == "c": print("DIFFER outside comments and strings: %r | %r" % (xa[:80], xb[:80])); sys.exit(1)
    if len(xa) != len(xb): print("A STRING DIFFERS in length"); sys.exit(1)
    d = [(p, q) for p, q in zip(xa, xb) if p != q]
    fill = "x" if sys.argv[3] == "words" else " "
    if any(q != fill for p, q in d): print("A STRING DIFFERS by more than the bytes of comments"); sys.exit(1)
    xs += len(d); strings += 1
if xs: print("the same but for %d bytes of comments in %d strings" % (xs, strings)); sys.exit(3)
print("outside comments the same"); sys.exit(0)
