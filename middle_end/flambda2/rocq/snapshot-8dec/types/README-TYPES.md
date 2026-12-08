# The types library: the contract and its witnesses
The planner of the types part; 8 Dec 2026, 12:07 UTC. Each number here
was printed by a command of mine today. `MANIFEST.tsv` lists every file
of this part; `MAP.tsv` says where each folder comes from.
## 1. READ THIS FIRST: NO WITNESS WAS COMPILED ON THE HEAD OF THE LINE
- The model is `rocq/types` at the head of the line, a5a06d4cff (314
  files, by hand). No witness was tried there; none is known to compile.
- DRAFT 32 (`contract/draft32/`) was compiled on the line at 7b28bc2157.
- B6's AND B2S's WITNESSES (`witnesses/`) were compiled on that tree with
  56 model files changed. The patch of the 56 is in this part:
  `model/MODEL-OF-THE-WITNESSES-ON-7b28bc2157.patch`.
- THE HEAD OF THE LINE DIFFERS FROM THAT PATCHED TREE IN 39 FILES. The
  table is `model/MODEL-FILES-THAT-DIFFER.tsv`.
## 2. The contract
- THE FILE: `contract/draft32/TypesContractDraft32Spec.v` (6373 lines,
  161 laws; sealed). Two corrections of its words stand beside it.
- THE CONTRACT IS FOUR RECORDS: `guarded_first_slice` (104 fields),
  `guarded_join_slice` (11), `guarded_first_class_slice` (66) and
  `guarded_second_class_slice` (41). `guarded_witness`: an
  implementation has a meaning with the first two.
- Six laws have the premise `resolves_nothing M`: no type is loaded
  from another unit. A result about the compiler must name it.
## 3. What each witness shows (the command that checks it)
- `contract/draft32/` (B1; `all.sh`): the model with the join that
  forgets is a guarded witness. 23 of 23 files have status 0.
- `witnesses/b6-witness32-strict/` (`chain.sh`): the strict model, and
  the model with `cut_and_add` inside the meet, are guarded witnesses and
  have both guarded classes. 36 of 36 files have exit 0.
- `witnesses/b6-nway32-fast/` (`chain.sh`): the model with the n-way
  join inside the meet has both guarded classes. 35 of 35 have exit 0.
- `witnesses/b2s-range-wide-c/` (`all.sh`): the range laws; 62 of 62
  close in its audit. No audit log has a line of axioms (19 logs).
## 4. Limits, and what has no evidence
- NO MODEL LOADS A TYPE, so no witness is evidence for the six guarded
  laws where types are loaded. There, five of the six are false of the
  compiler, each by a run of B4. The join law is not shown to hold.
- AGAINST THE COMPILER (`evidence/`): of the 66 laws of the guarded
  first class, 32 have a run, 13 a reading only, 21 nothing.
- Nothing is proved for the default flags. By B6's reading the guarded
  head has `cut_and_add` inside its meet, not the n-way join (`plan/`).
