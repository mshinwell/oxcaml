# Theorems about the model alone

This folder holds statements about the Flambda 2 model of
`middle_end/flambda2/rocq/`, with their proofs, that load no file of a
port: only the model and one another. They are about the judgement of a
right rebuilding, the exits and the answers of a term, the runs of
primitives, the contract of a join, and other parts of the model.

There are 121 files: 61 Spec files and other files that state, and 60
Proofs files that prove. The Proofs files hold 455 theorems, and each of
them is closed under the global context: Print Assumptions lists nothing
for it.

Each file is a copy of the file of the same name in
`../../simplify/against_model/`, byte for byte but for one comment of
`FlambdaModelFitsKeptSpec.v`, which says how the choices of the compiler
differ from those of the model. `COPIES.tsv` names each source, its Git
blob at 7b28bc2157 and how the copy differs from it. The logical root of
the files is `SimplifyAgainstModel`, the root of those files, so no line
of code of a copy differs from its source. `FILES` lists the 121 files
in an order in which each file comes after the files that it requires.

The long account of the terms, of how a statement is written and of what
a proof rests on is `../../simplify/against_model/README.md`.

## How to build

First build the model: `make -C rocq all` from the root of the tree.
Then, in this folder:

    make

`make` copies the files of `FILES` into `_build/` and compiles them there
in that order, one at a time, with the flags of the model's `_CoqProject`
and `-Q . SimplifyAgainstModel`. It writes nothing beside the sources.
At the end it prints the counts, and it fails unless 121 files compiled
and the 60 Proofs files have 455 lines that begin `Theorem `.

`MODEL=ROOT` names another tree in which the model is built; `ROCQ=PROG`
names another Rocq. `make clean` removes `_build/`.
