# Draft 30: `%untag_imm`, `%tag_imm`, and when `agree` holds
B1 (session 2363c784), 8 Dec 2026; in scratch. (R) read by me, (C) by
a command of mine, (L) another member's, (N) not checked by me. S and
D are `TypesContractDraft30Spec.v` and `...Model.v`. The statement
was sealed first (`draft30-statement-1`); the lead and the model-side
writer said that their steps can use it (L). The planner ruled what
the draft has (choices 255, 256, 257, 260). NO STATEMENT OF A LAW OF
DRAFT 29 IS CHANGED.

## 1. `let u = %untag_imm o`: two functions, five laws
`tagged_immediate_alias_to` makes the SHAPE of u (mli 595);
`meet_shape` takes the environment, the type and the shape (mli 300).
- `law_meet_shape` (S 1798), no premise: IT IS THE MEET. `Ok te'`
  gives a meet of the same arguments that answers `Ok (t', te')`;
  `Bottom` gives `Bottom` (R: types/meet.ml 37-40;
  types/meet_and_n_way_join.ml 3166-3168). So each law of the meet is
  a law of it, and its answer is a step of `call_step`
  (`meet_shape_is_a_call`, S 4615).
- `law_tagged_immediate_alias_to` (S 1123): a value has the shape
  exactly if it is the tagged immediate i and u is the naked
  immediate i. `..._kind` (S 1264): Value. `..._usable` (S 1202):
  where the environment has u at the kind of naked immediates.
- `..._plain` (S 2431): THE SHAPE IS PLAIN. This is the domain: the
  Let's meet is in the plain part of `meet_in_domain`, its answer is
  plain, and so is the meet at an arm of a Switch on u.
- `untag_let_step` (S 4642) and `switch_arm_in_plain_environment`
  (S 4771), from the laws: where o is the tagged immediate i, the
  answer is not bottom and admits the valuation with the naked
  immediate i for u. THE ANSWER HOLDS THAT IN ONE OF THREE WAYS
  (`untag-imm-read-1`); no law says which, and no client needs it.

## 2. The layer of `let x = %tag_imm n`: one function, four laws
`tag_immediate` (mli 597) takes the type of n in a term, an alias
type. The lines are those of `untag-imm-read-1`, sections 3 and 6:
- `law_tag_immediate` (S 1136), `..._kind` (S 1269): a value
  that is not null, a variant with no block whose immediates are the
  type given (types/grammar/type_grammar.ml 4709-4720).
- `..._usable` (S 1213) asks that the type given is of the kind of
  naked immediates: for another kind the function stops (4721-4724).
- `..._plain` (S 2446): of an alias type it is plain. For a
  variable it is the shape (4726-4728); for a naked constant the
  equation makes x an alias of the tagged constant
  (types/env/meet_env.ml 78-107).
- `tag_let_step` (S 4868): the equation is in its domain because
  x is new (simplify/simplify_unary_primitive.ml 208-216).

## 3. THE RANGE DOES NOT CROSS THESE TWO LETS YET
- NO LAW OF THE RANGE IS ADDED. `law_range_meet` and
  `law_range_add_equation` ask `type_numbers_in_range` of the types,
  and no law gives it of a type that these functions make. A CLIENT
  LOSES `env_numbers_in_range` of the environment after such a Let.
- WHY (R: NumbersInRange.v 168-198, 1019-1035): the model's range
  witness lists five forms that a canonical name may store, and the
  shape is none of them. Its proof rests on `keeps_shapes`: a meet of
  two heads keeps the environment. A meet with the shape writes in it.
- `RangeAtTheShape.v`, beside S, has the two statements that are
  missing. THEY ARE NO LAWS, AND THEY ARE FALSE OF THE MODEL'S
  PRESENT RANGE WITNESS; of the compiler they are true by the reading
  at `range_meaning`. The model side leaves the range out for a unit
  with such a Let (choice 257); the lead takes that form on both its
  sides (L). The wider witness is B2S's work (its statement: seal 33).

## 4. `law_agree_quiet` (S 950), and words (comments only)
- `resolves_nothing M -> forall statics, agree M statics` (R:
  `frame-three-items-1`, section 2). THE LEAD CAN DROP the premise
  `Contract.agree M (imports_statics imports)` under
  `resolves_nothing M`. For the model `agree` is `True`: THE WITNESS
  IS NO EVIDENCE. Weak: the compiler has no definition of which
  values a type holds.
- NO LAW "a first environment knows no variable": it is false of the
  compiler (the same page, section 1).
- `admits` (S 765): a marked environment admits no valuation.
  `fits` (S 795): an eighth condition, no stored type is bottom.
  `quiet` (S 3029): no TYPE for a name of another unit.
  `law_call_keeps_quiet` (S 3055) keeps `quiet` and nothing else.
- Row 16 of `state-laws-owed-1` has a wrong reason for `any_value`:
  its binder's type may be null (`first-class-calls-state-1`).

## 5. What the others found (L: B2S's seal 32, sha256 ed042a93...)
- LAW 5 IS PROVED OF THE N-WAY MODEL: one line of `flat` changed (the
  immediates of a flat variant may be the alias type of any simple);
  its files of the domain close, and B6's 56 laws of the first class
  of draft 29 compile on it. `tag_immediate` of an alias type is flat.
- THE JOIN OF ONE USE WHERE THE USE STORES A SHAPE, by computation
  on the model (ten joins) and by B3's run on the compiler (the same
  ten): the answer is plain; its names are names of the use, each
  with the use's type; u is in types only. B6's seal 72 has three
  more, where the join of the witness beside answers the same. NOT
  PROVED for every such use (B6 begins it).

## 6. The examples, the build, the check (C)
- The tenth example (module `Untag`): the Let with o the tagged
  immediate 5; the arm of 5; `%tag_imm` of u, which gives the value
  of o again, and of the constant 7. The witness stores the shape on o.
- `./all.sh` from clean: 23 of 23 files, status 0. `Print
  Assumptions`: 425, 77 and 47 results, each "Closed under
  the global context"; no log has "Axioms".
- `check30.py`: 153 law definitions, 10 new, none changed;
  `first_slice` 104 laws, `first_class_slice` 66; the 13 side
  files have the bytes of draft 29.

## 7. What is weak
- The two laws of what is plain rest, for the compiler, on a reading
  and on B3's run at the stable tip (L, its seal 38): no variable in
  26,576 calls, in my 13 cases and in 88 arms. Two rows of my table
  were wrong (13 and 10; `untag-imm-read-1-correction-1`): neither
  touches a law.
- For the answer bottom there is no lemma: Simplify gives u the
  bottom type, and the Let drops that environment.
- No law says that a function returns. CSE and reification are off.
  In the witness every type is plain: no evidence for what is plain.

## 8. What each witness owes
| witness | owes |
|---|---|
| the model's, of the draft | paid: ten proofs (D 3692 to 3819) |
| B6's, on the strict tree | the same ten, ported; three functions |
| the n-way first class | the ten; the two of "plain" by seal 32 |
| the second class | nothing more |
| the range | nothing: no law; the wider witness is B2S's |
