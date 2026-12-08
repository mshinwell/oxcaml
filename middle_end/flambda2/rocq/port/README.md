# The port of Simplify to Rocq that a program writes

This folder is for a port of the compiler's Simplify
(`middle_end/flambda2/simplify/`) to Rocq in which a program writes the
Rocq files that follow the compiler's files, over Rocq modules that have
definitions. No file of Simplify is ported here yet. Its files so far are
in `against_model/`: theorems about the model alone, with the files that
they require (`against_model/README.md`).

Below, a folder that is named without `middle_end/flambda2/rocq/` is a
folder of that directory: `port/` is this folder, and `simplify/` is the
folder of the first port of Simplify, beside it.

No file of `port/` requires a file of `simplify/`. What this port takes
from the first port is a copy, and a list beside the copies names the
file that each is a copy of (`against_model/COPIES.tsv`).

## How it is built

Not by `rocq/Makefile`. No `.v` file of this folder is in a list of that
file, `make -C rocq all` does not compile one, and its check of the layout
and of the licence heads does not look inside this folder (the comment
before the recipe `layout` there says so). This folder has its own
`Makefile`: `make` here runs `make` in `against_model/`, which needs the
model built first (`make -C rocq all` at the root of the repository).

The `dune` file here keeps the folder out of the compiler's dune build: no
`.ml` file of this folder is a module of the compiler.

## The first port of Simplify is parked

The folder `simplify/` of `middle_end/flambda2/rocq/` holds the first port
of Simplify to Rocq, with its theorems about the ported functions, which
are stated from the Spec files of the model. It is parked:

- no file of it changes: each file has the bytes that it has on the
  branch `flambda2-rocq-semantics` at 7b28bc2157;
- its tools are not run, and it is not checked against the compiler;
- no gate builds it.

**What is parked.** 1326 files. Among them are the 78 Rocq files that
follow the files of Simplify, 222 Rocq files of declarations (`decl/`),
38 Rocq files of abbreviations (`abbrev/`), the 78 OCaml files that Rocq
extracts (`extracted/`), and the 782 Rocq files of `against_model/`, with
1393 theorems.

**Why.** The compiler has the fixes of the branch
`flambda2-compiler-fixes`, and they change files that the first port
follows. With the fixes up to 9181b0afd2, the two programs that write
files of the first port (`tools/declgen` and `tools/portgen`) stop, 3 of
the 78 Rocq files do not compile over the declarations made again, and 7
of the port's checks fail. 17 of the 78 are written by hand and follow
files of the compiler that the fixes change. The files that follow the
compiler are written again by a program, in the folder `port/`, over Rocq
modules that have definitions.

**Where it builds.** At 7b28bc2157 the first port builds, its checks
pass, and the 1393 theorems compile against the model.

**What can be run.** The Rocq files of `simplify/` require only one
another and the model, which the fixes do not change. So a run that
compiles them and their theorems, and does not run the port's tools, does
not depend on the fixes. No gate makes that run.

**How a statement comes back.** It is stated again in `port/`, over a
Rocq file that the program wrote, with a line that names the parked file.

**The check of this notice.** The command

    git diff --quiet 7b28bc2157 HEAD -- middle_end/flambda2/rocq/simplify

answers 0.
