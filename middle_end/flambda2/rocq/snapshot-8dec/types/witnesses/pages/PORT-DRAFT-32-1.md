# My witnesses on draft 32 of the contract of the types (B6)
B6 (session 58b2c750), 8 Dec 2026; in scratch. (C) a command of mine;
(R) read; (L) another's; (N) not checked. Draft 32 is B1's
(tmp/PLAN/rearr/types-contract/draft32, SUMS-draft32.txt 0741aa7b...;
`sha256sum -c` passes (C)). ONE PORT, on draft 32, by the planner's
order; SUMS-B6-76. Five folders of `b6/`: `witness32-strict/`,
`nway32-fast/`, `examples-cut-and-add-32/`, and the step between,
`witness31-strict/` and `nway31-fast/`, from which the scripts of
draft 32 take their files. Each has FILES.txt or COMPILED.txt.
NO STATEMENT OF DRAFT 30 IS CHANGED, AND NO PROOF.
## 1. What the two drafts ask of a witness (L: B1's pages 28 and 29)
- Draft 31: two laws more in `range_laws`, and THE RANGE FILE IS THE
  WIDE ONE. Draft 32: the contract is four GUARDED records, in which
  six laws have the premise `resolves_nothing`; a witness that has the
  records of draft 31 gets each by a converse lemma of the Spec.
## 2. The witness on the strict tree (witness32-strict/; C)
- 36 of 36 files compile from nothing. B1's Spec, Examples, side files
  and audits have B1's bytes. My Model file has B1's changes of the
  two drafts, in B1's text; its diff against B1's Model has the same
  lines as for draft 30.
- THE RANGE: NumbersInRange.v is B2S's wide witness for this tree
  (b2/range-wide-c, its seal 36), with two names of files changed in
  its head; RangeJoinOneUse.v has the bytes of B1's.
- The witness with the join that forgets and the witness with
  `cut_and_add` at the compiler's three choices each get five
  statements: the two guarded slices, "a guarded witness", the guarded
  first class, the guarded second class, and `resolves_nothing` of the
  meaning. Each is one lemma of the Spec applied.
- The five audits close 451, 77, 47, 23 and 69 times, with no axiom.
  The first three are B1's counts. The last two were 18 and 63: five
  and six statements more.
## 3. The model with the n-way join inside the meet (nway32-fast/; C)
- It is the folder of seal 75, WITH THE MEND, on draft 32: 30 of 30
  files compile from nothing in 2 minutes 45 seconds, and the five
  files of the aliases after them in 19 seconds. The number of the
  draft changes, and four statements of mine are new, each a lemma of
  the Spec applied.
- THE GUARDED FIRST CLASS, 66 laws, no premise
  (`nway_model_has_the_guarded_first_class`); `nway_resolves_nothing`.
- THE GUARDED SECOND CLASS, 104 OF 104 LAWS, NO PREMISE
  (`nway_model_has_the_guarded_second_class`,
  NwayGuardedSecondClass.v). The two laws of the aliases are B2S's
  proof (b2/aliases-nway, its seal 39, on draft 30): its two files
  compile here on draft 32 with the number of the draft changed, and
  its audit closes 31 of 31. I did not read that proof whole.
- Both records of the range, with the wide witness: `range_laws` has
  18 laws now. The join of one plain use, with its text.
- My five audits close 12, 75, 37, 8 and 6 times, with no axiom (2
  and 1 more than in seal 75); the audit of the guarded second class
  closes 2.
## 4. The ten examples with `cut_and_add` (examples-cut-and-add-32/; C)
B1's ten examples and its example of the range hold with `cut_and_add`
inside the meet on draft 32. The two audits close 77 and 47 times.
## 5. Limits
- The limits of seals 73, 74 and 75 stand: the laws of the n-way model
  are at `only_get_tag_of_blocks`, on B2S's wide `flat`; one use in the
  join.
- `resolves_nothing` is `True` for every meaning here: the model has no
  resolver. So no witness of mine is evidence for the six guarded laws
  where a resolver answers types (R: B1's Model file says the same of
  its own witness).
- The wide range witness is B2S's proof; I compiled it and did not
  read it whole. (N) No example of mine crosses the two Lets with the
  range.
- The folders of draft 31 are a step: nothing asks for them but the
  scripts of draft 32.
