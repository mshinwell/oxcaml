# Tests of the order of evaluation

Three small OCaml programs in which each argument, or each part of a tuple,
prints its name when it is evaluated, and what they print with two
compilers. The guide's rules for the order of `let!` and of the parts of a
matched tuple (GUIDE.md, section 2) rest on these facts. Not part of
`make`: the port's `make` has no compiler of OxCaml.

    tests/order/run.sh oxcaml COMPILER [ARGUMENT ...]
    tests/order/run.sh upstream COMPILER [ARGUMENT ...]

`COMPILER` is a native compiler (`ocamlopt.opt`); the first word says which
answer is expected of it. An installed compiler needs no argument. The
compiler that `make boot-compiler` builds in a tree of OxCaml is not
installed, and is told where the standard library of the tree is:

    tests/order/run.sh oxcaml TREE/_build/_bootinstall/bin/ocamlopt.opt \
      -nostdlib -I TREE/_build/default/stdlib/build -I TREE/_build/default/runtime

## The facts

| | OxCaml | upstream OCaml |
|---|---|---|
| a total application, the labelled arguments written in any order (`labels.ml`) | from the last PARAMETER to the first | the same |
| `x \|> f ~l:e`, the piped value is the parameter BEFORE `l` | `e`, then `x`: it is the one application `f x ~l:e` | `x`, then `e` |
| `f ~l:e @@ x`, the same `f` | `e`, then `x` | `x`, then `e` |
| `x \|> f ~l:a \|> f ~l:b`, the same `f` | `b`, `a`, `x` | `x`, `a`, `b` |
| `x \|> g a`, the piped value is the LAST parameter | `x`, then `a` | the same |
| `x \|> g a \|> g b`, the same `g` | `x`, `a`, `b` | the same |
| `match e1, e2 with ..`, a tuple written in place, NO exception case and NO effect case (`match.ml`); also of three parts, in brackets with a type, with a guard, with a case that names the tuple | `e1`, then `e2`: from the FIRST part to the last | the same |
| `match (e1, e2), e3 with ..`: a part that is itself a tuple | `e2`, `e1`, `e3`: the inner tuple is built | the same |
| `match e1, e2 with .. \| exception E -> ..`: an exception case | `e2`, then `e1` | the same |
| `match e1, e2 with .. \| effect E, k -> ..`: an effect case (no effect is performed) | `e2`, then `e1` | the same |
| `let x, y = e1, e2` | `e2`, then `e1` | the same |
| a tuple that is built and then matched (`let t = e1, e2 in match t with`, `match Some (e1, e2) with`), or that is an argument | `e2`, then `e1` | the same |

So the two compilers differ only where the right side of a pipe gives an
argument for a parameter that comes AFTER the piped one. OxCaml types a
pipe whose right side is an application as one application, and evaluates
its arguments from the last parameter to the first, as it does for every
application. The port follows OxCaml: it is the compiler that compiles
Simplify.

THE MATCHED TUPLE. Both compilers evaluate the parts of a tuple from the
last to the first where the tuple is built. Where the tuple is written in
place as the value that a `match` looks at, and the match has no exception
case and no effect case, the compiler of this tree does not first evaluate
a tuple that it has built: it binds the parts one after the other before
the matching, the first part first (`Matching.for_multiple_match`, in
`lambda/matching.ml`, called by `transl_match` in `lambda/translcore.ml`);
a case that names the whole tuple may build it again from those names. A
match with an effect case goes another way in the compiler
(`transl_handler`), and its tuple is built.
Upstream OCaml prints the same: the two compilers agree on every line of
`match.ml`.

## With which compilers this was seen

- `expected.oxcaml.txt`: the compiler that `make boot-compiler` builds from
  the sources of this tree (`ocamlopt.opt -config`: version 5.4.1,
  `flambda2: true`), native code, on x86-64 Linux.
- `expected.upstream.txt`: upstream OCaml 5.4.1 (`flambda: false`), native
  code, on x86-64 Linux. `labels.ml` and `match.ml` gave the same with
  its bytecode compiler.

The compiler of this tree gave the same for all three programs with `-O3`
and with `-Oclassic`. `run.sh` given the other compiler's name exits 1 and
shows the three lines that differ (they are of `pipe.ml`).
