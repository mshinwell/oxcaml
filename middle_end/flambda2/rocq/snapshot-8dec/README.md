NOT FOR PUBLICATION: a snapshot of the team's records for the owner

# A snapshot for reading: work on Flambda 2 in Rocq that is in scratch folders

This directory holds copies of files from the scratch folders of the Flambda 2 Rocq project. It is here so that the work that is not yet in the repository can be opened in one place. `PROVENANCE.md` says when the copies were made and on which commit the branch stands.

- NOTHING UNDER `snapshot-8dec/` IS BUILT by the build of the tree. The `dune` file beside this page keeps the directory out of the build of the compiler.
- NO BUILD WAS RUN AT THE HEAD OF THIS BRANCH: not of the compiler, and not of the Rocq model.
- THE BRANCH IS FOR READING. It is not for landing as it is.
- NO WITNESS OF THE CONTRACT OF THE TYPES LIBRARY WAS COMPILED ON THE COMMIT THAT THIS BRANCH STANDS ON (a5a06d4cff, the head of the branch `flambda2-rocq-rearrange`). A witness is a set of Rocq files that prove that a model of the types library satisfies the contract. `types/README-TYPES.md` says on which tree each witness was compiled.
- A COPY IS BYTE FOR BYTE ITS SOURCE, EXCEPT WHERE THE SOURCE NAMES A PATH OF THE MACHINE on which the project works. There the copy has a fixed word in the place of the path: `TEAM-FOLDER` for the scratch folder of the project, `SCRATCH-FOLDER` for the folder that holds it, and `HOME-FOLDER` for the home folder of the machine. A copy changed so does not have the sha256 that the sums file of its sealed folder names. `FILES.tsv` of each part has the sha256 of the source and of the copy, and the count of the lines changed; the table of the parts below has the count of such files for each part.
- SOME FILES OF THE LISTS ARE NOT TAKEN. `NOT-TAKEN.tsv` of a part names each of them and its source.
- THE SCRIPTS AMONG THE COPIED FILES ARE RECORDS of the commands that were run on the machine of the project. They do not run in this directory.

## Pages to read before the others

- `pages/FOR-THE-OWNER-4C.md`, by the architect: how to read the port in Rocq of the terms of Flambda 2.
- `pages/STATE-OF-THE-FIRST-THEOREM-2.md`, by the lead of the Simplify proofs: the state of the first theorem about Simplify, and what the theorem assumes.
- `types/README-TYPES.md`, by the planner of the types part: the contract of the types library and its witnesses.

## The parts

The branch grows part by part, with a commit for each part. A part is in the branch when its directory is here; the row of a part that is not here yet says so.

| part | what it holds | files | files in which a path of the machine was replaced | files not taken |
|---|---|---|---|---|
| `pages/` | the pages for the owner, the page of the rearrangement, the state page that each working session of the project keeps, the index of the fixes of the compiler, and the findings on hash order | 13 | 3 | 0 |
| `types/` | the contract of the types library (draft 32) with its corrections, its witnesses, the tables of evidence and the plan | still to come | | |
| `tool/` | the source of the tool that writes Rocq texts from the sources of the compiler | still to come | | |
| `terms/` | sealed folders of the architect: the port of the terms and the lemmas about it | still to come | | |
| `simplify/` | folders of the lead of the Simplify proofs: the statement of the first theorem and the sealed lemmas about the text of Simplify | still to come | | |
| `tree/` | the tree of Rocq texts that the tool made, with the scripts and tables that made it and the Rocq files written by hand that it loads | still to come | | |

The last commit of the branch completes this page: it says what each part holds, what was left out, and where the rest stands.

## How a part records where its files came from

Most of the folders copied are sealed. A sealed folder has a sums file, which names the sha256 of each of its files, and a file `SEAL.txt`, which records the seal. Before the copy, every line of every sums file was checked against the files.

- `FILES.tsv` in a part has a row for each file of the part: its path in the part, its path in the scratch folder of the project, its size, its lines, the sha256 of the source, the sha256 of the copy, and the count of the lines in which a path of the machine was replaced.
- `MANIFEST.tsv` in a part has a row for each source. A source is a sealed folder, with its sums file, the sha256 of the sums file and the sha256 of its `SEAL.txt`, or a single file with its sha256. In `types/`, `MANIFEST.tsv` is the list of the planner and has a row for each file.
- ONLY TEXTS ARE COPIED. Compiled files and the outputs of runs (files whose names end `.out`, `.log` or `.err`) are left out. So a sums file of a sealed folder names files that are not in this directory.
- A state page, the page of the rearrangement, the index of the fixes and the findings on hash order are not sealed. Each was copied as it stood, and `MANIFEST.tsv` records its sha256 at the copy.

## The part `types/`

- THE CONTRACT is the file `types/contract/draft32/TypesContractDraft32Spec.v`. The pages of corrections to its words are in `types/contract/draft32-correction-1/` and `types/contract/draft32-correction-2/`.
- THE WITNESSES are the Rocq files of the folders below. Beside each folder is the command that checked it, by the page of the planner.
  - `types/contract/draft32/`: the command `all.sh` of `types/contract/draft32-commands/`.
  - `types/witnesses/b6-witness32-strict/`: the command `chain.sh` of `types/witnesses/b6-witness32-strict-commands/`.
  - `types/witnesses/b6-nway32-fast/` and `types/witnesses/b6-examples-cut-and-add-32/`: the command `chain.sh` of each folder.
  - `types/witnesses/b2s-range-wide-c/` and `types/witnesses/b2s-aliases-nway/`: the command `all.sh` of each folder.
- THE MODEL that the witnesses stand on is the model of the types library in `middle_end/flambda2/rocq/types`. It is not copied here, and the witnesses were not compiled on it as this branch has it. `types/model/` has a patch of the model and a table: the witnesses of `types/witnesses/` were compiled on the model that the patch gives, and the table names the files in which that model differs from the model of this branch. `types/README-TYPES.md` names the tree to which the patch applies.
- A WARNING, FROM THE PLANNER: the Rocq files of this part are of the model and of its witnesses. No file of this part proves a law of the types library of the compiler. The pages of `types/plan/` say what each count is a count of.

## What a reader of the first theorem must know

The first theorem is a statement about `Simplify.run` on a class of terms that the page of the lead defines. That page says what the theorem states.

- The statement, and its proof from declared layers, compile over an older port of the terms. The lemmas about the text of Simplify compile over the tree of the tool. Scripts that compare statements join them; no file of Rocq does. So the first theorem is not yet one theorem of Rocq.
- No test with controls compares the translation of terms that the lemmas use with the tool. For that reason no lemma about the text of Simplify is called a result about the compiler.
- The premise on the loader of .cmx files is stated in the comment of FLAGS in the frozen file `First_theorem.v`, and in a note of the lead on the loader. They come with `simplify/`.
