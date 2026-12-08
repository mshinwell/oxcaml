# One record of the laws of the runs, for the first class: a reading
B1 (session 2363c784), 8 Dec 2026; in scratch; for the planner, the
lead and the orchestrator. (R) read by me, (C) by a command, (L)
another member's, (N) not read. The table is
`LAWS-OF-THE-RUNS-1.tsv` (16 rows, 11 columns); `make_table.py`
checks its lines and prints its sums in `COUNTS.txt`. NO DRAFT AND NO
RECORD IS MADE HERE. NOTHING IS PROVED AND NOTHING WAS RUN.

## 1. In short
- The lead's step and return have ELEVEN Hypotheses that are laws of
  a run of a declared function of the types library (L); the frame, FIVE.
- EACH OF THE SIXTEEN IS COVERED, AS STATED, BY A SEALED READING OF
  MINE (R). None is "not read". Four rest on a condition, and one has
  a better ground in a narrower form (section 3).
- ONE RECORD CAN HOLD THEM: sixteen fields in three groups.
- THE RECORD WOULD HAVE NO WITNESS. It would be A NAMED PREMISE ONLY.
- NO FIELD IS A LAW OF THE SPEC'S CONTRACT: the contract has no state.

## 2. The sixteen, by group (the lead's row; h: of the frame)
| group | function | rows | the reading gives |
|---|---|---|---|
| state | `type_simple_in_term_exn` | 7, 15 | the order |
| state | `add_definition` | 9 | the state is kept |
| state | `add_equation` | 10 | the order |
| state | `unknown_with_subkind` | 17 | the state is kept |
| state | `meet` | 18 | the order |
| state | `create` | h20 | the state is kept |
| state | `add_symbol_definition` | h22 | the state is kept |
| state | `notify_test_observer` | h23 | the state is kept |
| resolver | `add_definition`, `add_equation`, `meet` | 5, 6, 19 | kept |
| resolver | `create` | h25 | the one given |
| aliases | `type_simple_in_term_exn` | 1, 13 | the answer reads |
| aliases | `add_definition` | 3 | the aliases given |
| aliases | `add_equation`, at the step | 4 | two elements more |
| aliases | `create` | h21 | empty |
"The order": a table of the names may grow, and nothing else is
written. In the first class it is one constant at most (R).

## 3. The conditions, and the narrower statement
- `answer_reads` (1, 13): the Variable `aliases_read` must say that
  each name and each constant that the aliases hold reads, AND THAT
  EACH COERCION THAT THEY HOLD IS THE IDENTITY. Else the simple
  answered can carry a coercion, and does not read.
- `create_aliases_read` (h21): `aliases_read` must hold of empty aliases.
- `notify_test_observer_keeps_order` (h23): "no test observer is set"
  must be a clause of `core_flags`.
- THE FOUR OF THE RESOLVER: by the lead's ruling `resolver_quiet te`
  is "the resolver of te is the resolver of the loader of the run"
  (L). The reading is that the resolver is THE SAME.
- `add_equation_keeps_aliases_read` (4) has now the premise that my
  first note asked: the variable was just defined in an environment
  that has the invariant and does not know it.
- THE NARROWER STATEMENT, for `add_equation_keeps_order` (10). It is
  stated for every name and type; there my ground is A SEARCH for the
  makers of names in the files of the meet. For the variable just
  defined and the three types of the first class (the alias type of
  a simple; a type that a creator of the class made; bottom) the
  ground is a reading line by line.
- WHERE THE RESOLVER IS REACHED (`type_simple_in_term_exn`,
  `add_equation`, `meet`), the state after is by the laws (Q2) and
  (Q3) of the lead's note on the loader (L). I did not read the
  loader.

## 4. THE FORM OF THE RECORD (in words; no statement is written)
- PARAMETERS: the predicate of the state (`core_flags`),
  `resolver_quiet`, `aliases_read`, and F and M of the types contract
  (two fields take `fits` and `knows`).
- FIELDS: the sixteen statements as the lead's sealed files have
  them, each under its name. Five can be the stronger law "the state
  is kept" (rows 9, 17, h20, h22, h23).
- The name that has two statements gets ONE: the narrow form of the
  return, which is enough for the step (L).
- NOT IN IT: the definitions of the three Variables (`aliases_read`,
  `core_flags`, `cse_holds`); the four Hypotheses that the tool can
  pay (L); the laws of the loader.

## 5. ITS COST: A NAMED PREMISE, AND NO WITNESS
- THE TREE HAS NO TEXT OF THESE FUNCTIONS: its file has 331 lines
  with `Parameter` and 0 that begin a Definition (C), and the
  type of an environment is declared too (L). So no term of the port
  can be shown to have the record.
- Each field has the premise "the run returned": a function that
  never returns has every field. Such a witness shows nothing.
- The model's library cannot be a witness: it has no state.
- WHAT THE LEAD GAINS: one premise with a name in the place of
  sixteen Hypotheses in three folders; each law stated once; a
  reviewer can hold each field against its reading.
- WHAT IT DOES NOT GAIN: nothing is paid. The theorem rests on the
  same sixteen readings, and its page must still name each field
  with its ground: a record makes sixteen assumptions look like one.
- NO LAW OF THE STATE HAS A RUN. One is possible for the eight of the
  state: the sizes of the tables before and after a call.

## 6. How it stands to the Spec's contract
- THE SPEC'S LAWS ARE OF ANSWERS: an environment given, one answered,
  a meaning M. The Spec has no state, no table and no run.
- NOT IN THE SPEC, and it cannot state them as it is: the eight of
  the state, and the four of the aliases, which tie the aliases of an
  environment to the tables of the port.
- NEAR, AND WEAKER: the four of the resolver. `law_call_keeps_quiet`
  (S 3207, in `quiet_slice`) keeps `quiet`, "answers no type". Its
  comment says that it does NOT give the resolver of the argument.
- SO NONE OF THE SIXTEEN IS A LAW OF THE CONTRACT SEEN AT THE PORT'S
  SIDE: the record would be a second contract over the same functions.

## 7. What needs the owner's word
- That the first theorem takes a second named record of assumptions
  on declared functions. Today it takes them as Hypotheses.
- Decision 7 of the owner's page (L: the planner's word; N): when the
  types library gets a text in the port. Then each field is to prove.
- Who defines `aliases_read` and `core_flags`: three conditions of
  section 3 are on them.

## 8. What I read, and what I did not
- READ (R): the sixteen statements in the lead's three sealed files;
  its table of the Hypotheses left (not sealed); `keeps_state` and
  `keeps_order`; its second note on the loader; my six sealed notes.
- NOT READ (N): the loader; the proofs of the step, the return and
  the frame; how a run is tied to the relations of the contract; the
  old meet and the strategies Bfs and Hybrid; the owner's page.
