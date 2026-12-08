# The evidence for the compiler, law by law: the first class of draft 32
B1 (session 2363c784), 8 Dec 2026; in scratch; for the lead, the
orchestrator and the planner. The table is
`EVIDENCE-OF-THE-LAWS-1.tsv`: 86 rows, 15 columns, MADE BY
`make_table.py` (C). One row for each field of
`Contract.guarded_first_class_slice` (the Record at line 3537 of the
Spec of sealed draft 32; 66 fields), for the two laws that a class
with an arm takes beside it, and for each of the 18 fields of
`range_laws`. NOTHING IS PROVED HERE AND NOTHING WAS RUN.

## 1. THE LAWS WITH NO EVIDENCE (the value NONE)
- In the record, 21 of 66:
  `law_more_creators_usable`, `law_more_creators_kind`, `law_arity_of_list`,
  `law_admits_valid_statics`, `law_in_terms_known`, `law_create_in_terms`,
  `law_add_variable_in_terms`, `law_add_symbol_definition_in_terms`,
  `law_add_equation_in_terms`, `law_meet_in_terms`, `law_plain_mild`,
  `law_plain_env_kept`, `law_untyped_equation`, `law_passed_over_made`,
  `law_call_keeps_passed_over`, `law_passed_over_not_answered`,
  `law_kind_returns`, `law_tagged_immediate_alias_to_kind`,
  `law_tagged_immediate_alias_to_usable`, `law_tag_immediate_kind`,
  `law_tag_immediate_usable`.
- Beside the record: `law_this_naked_immediate`.
- In `range_laws`: no law has NONE, and no law has a run (section 5).

## 2. The three values of the column EVIDENCE_FOR_THE_COMPILER
- RUN: a row of B4's sealed tables of runs names the law (round 3;
  else round 2), or the comment of the law in the Spec names a page of
  a run of B3 or of B4. The cell has the file and its sum, the tree,
  the test file, the counts, and B4's words for what was checked.
- READING: no run, and the comment of the law names lines of the
  library, or a sealed note. For a law of the range it is the comment
  of `range_meaning`. Lines of Simplify alone are not counted: they
  show where Simplify calls, and not what the library does.
- NONE: no run and no such reading. THE MODEL'S WITNESS IS NEVER
  COUNTED: a law that rests on it alone has NONE.
- THE COUNTS (C). The record: RUN 32, READING 13, NONE 21.
  Beside: RUN 0, READING 1, NONE 1. `range_laws`:
  RUN 0, READING 18, NONE 0.
- READING, and no run, in the record:
  `law_type_simple_in_term_in_terms`, `law_create_plain`, `law_meet_one_kind`,
  `law_machine_width_returns`, `law_create_at`, `law_create_at_width`,
  `law_find_kind_stored`, `law_in_terms_stored`, `law_meet_shape`,
  `law_tagged_immediate_alias_to`, `law_tag_immediate`,
  `law_tag_immediate_plain`, `law_agree_quiet`.

## 3. WHAT A RUN IS WORTH, ROW BY ROW
- NO RUN HAS A FAIL (C).
- THE STATEMENT THAT WAS RUN IS NOT THAT OF DRAFT 32, in each row of
  the run, for 4 laws (C: the text of the law in the draft that
  the test file names, against draft 32):
  `law_find_kind`, `law_meet_bottom`, `law_new_variable_equation`,
  `law_plain_creators`.
- For 6 laws B4 ran A STATEMENT OF ITS OWN for the function, which
  had no law then:
  `law_these_tagged_immediates`, `law_any_tagged_immediate`,
  `law_these_naked_immediates`, `law_unknown_with_subkind`,
  `law_add_symbol_definition`, `law_machine_width`.
- For 2 laws the run is a page of B3 that the comment of the law
  names, and no table of B4; no statement is compared:
  `law_meet_binder_states_nothing`, `law_tagged_immediate_alias_to_plain`.
- THE TREE IS NOT WITH THE STABLE TIP for 6 laws (round 2):
  `law_new_variable_equation`, `law_plain_creators`, `law_add_equation_plain`,
  `law_meet_plain`, `law_meet_ok_one_kind`, `law_type_simple_in_term_alias`.
- Each other run of B4's tables is on B4's OWN TREE r3t: the model
  line merged with the stable tip d61b54f41d, local and never pushed
  (L). It is not 98737d9332, the compiler that the readings are of.
  The tree of a page of B3 is in that page; I did not read it here.
- `law_start` is not run alone: its counts are those of `law_create`.
- Four rows of B4 name a domain and no law. I attached them to
  `law_add_equation` and `law_meet`; the cell has it in capitals.
- Not checked by me: which resolver the tests of B4 were given.

## 4. The guarded laws, and `law_find_fits`
- Two fields of the record are guarded laws (C):
  `law_guarded_add_equation_keeps` and
  `law_guarded_meet_keeps`.
  The column `mark_of_the_guard` has: without the premise the first
  is FALSE THERE BY A RUN (L: B4), the second FALSE THERE BY A READING.
- The evidence of a guarded law is the evidence of its statement
  where the loader answers nothing.
- The four other guarded laws are not fields of this record: three
  are false there by a reading; the law of the join is not shown to
  hold there (`../draft32-correction-1/`).
- `law_find_fits` IS NOT A FIELD OF THE RECORD (C). It is in
  `first_slice` only, and is not settled for a loader that answers
  types.

## 5. The laws of the range rest on ONE READING
- Each of the 18, and `law_range_meet`: the comment of
  `range_meaning` (Spec lines 5583 to 5625), "for the compiler, by a
  reading (not proved)": no constant of the compiler is out of range.
- The comment has its own limit: "that each of these functions
  answers a number of its width has not been checked".

## 6. Three columns more, NOT COUNTED AS EVIDENCE
- `the_reading_on_the_resolver`: the row of the law in my sealed
  tables `resolver-laws-1` and `-2`.
- `the_reading_on_a_marked_environment`: its row in my sealed table
  `marked-env-laws-1`.
- `other_sealed_notes_that_name_the_law`.
Each is a reading of the law on ONE QUESTION. None shows that the law
holds. A law with NONE can have a row there.

## 7. What a command checked, and what is weak
- (C): the fields and the lines are read from the Spec. Each guarded
  law is `resolves_nothing M -> law_X`. The sums of B4's two tables
  are in its `SUMS-2.txt` and `SUMS-3.txt`. The 239 ranges that the
  readings name are inside their files in the copy of the compiler
  at 98737d9332. NO CELL IS TYPED IN FROM MEMORY OF A PAGE, but the
  words for four trees of B4, which the script checks against B4's
  pages.
- WEAK: a READING is as good as the comment. The script does not
  judge whether the lines show the law.
- WEAK: a run of B4 decides `fits` by the compiler's own checks of
  an invariant, and a value by B4's converter (L: the words in each
  cell).
- WEAK: NONE is strict. Some laws with NONE are of creators or of
  kinds, and have a row in the tables of section 6.
