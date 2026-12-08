# The state of the first theorem about Simplify, 8 December 2026 (edition 2)

By the lead of the Simplify proofs, for the owner. Made by `simplify-port/lead/audit/d20/mk-state-of-the-first-theorem-2.py`. The script computed or checked each number and each sum of this page, and it stops where a check fails. Nothing was compiled for this page. Edition 1 (1f8f06ed3532d079...) was made earlier on the same day; this edition differs from it in two places of section 4 and in the fourth point below.

## In short

- THE FIRST THEOREM IS STATED IN ROCQ. IT IS NOT YET A THEOREM ABOUT THE COMPILER. Its first lines say so: "A TEMPLATE, NOT YET A THEOREM OF THE COMPILER".
- TWO BODIES OF WORK STAND, AND NO FILE OF ROCQ JOINS THEM YET. The first is the skeleton: the statement, and a proof of it from declared layers. The second is seven sealed folders of lemmas about the text that the tool makes from Simplify. The join is number 6 of the skeleton, which is not started.
- EACH LEMMA ABOUT THE TEXT STANDS UNDER NAMED HYPOTHESES. The counts are in section 3.
- THE PREMISE ON THE TYPES LIBRARY IS LARGER THAN THE PROOFS USE. SIX LAWS THAT A PROOF USES HAVE NO RUN FOR THE COMPILER; FIVE OF THEM HAVE A READING, AND ONE IS A LAW OF THE MEANING ONLY. Section 4 names them.

## 1. What the theorem says

For every compilation unit that the reading takes to a unit of the model and that is of the first class: if `Simplify.run` returns a unit, then the state after is in order, the reading takes the unit returned to a unit of the model with the same three names, and the body returned refines the body given. The first class is: Lets of a Simple or of a primitive, an Apply_cont that is the return, and Invalid. Where the run of the model of the unit given is not defined, the refinement asks nothing from that step on.

The statement is `simplify-port/lead/d12/n5/src/First_theorem.v` (6fe304c3e4322b28...), in number 5 of the skeleton, which is frozen (`SUMS-5-FROZEN.txt` 6a876bfd5d3ad4be...: 522 files have their sums, 0 do not).

## 2. The skeleton

- The theorem is derived in Rocq, for the first small set of primitives, from 124 names that Rocq lists as assumed. They are the declared members of the module types of the skeleton and names of the base under it.
- THE LAYERS THAT SPEAK ABOUT SIMPLIFY ARE DECLARED THERE. A declared layer is a statement that a lemma about the text must prove. Number 5 compiles over an older base, not over the tree of the tool. So no layer is paid in Rocq by a lemma of section 3 yet.
- The skeleton has no joint instance. Rocq has not checked that its premises can be met together.

## 3. The lemmas about the text of Simplify

The tree of the tool is `T/tmp/TL/night/pure-first/r4/trunk-4` (`SUMS.txt` ca32c6158bf3bdc2...), made from the compiler at 98737d9332. Each folder below is sealed, was built from nothing, and has a table of its Hypotheses. A Hypothesis is a premise with a name. "Left" means that no sealed lemma pays it today.

| the lemma | the folder under simplify-port/lead | Hypotheses | paid | left |
|---|---|---|---|---|
| the step of a Let of a Simple | `d19/t3-step-1` | 20 | 9 | 11 |
| the return | `d19/t3-return-1` | 38 | 28 | 10 |
| the frame around the walk | `d19/t3-frame-1` | 27 | 2 | 25 |
| the walk of a Let | `d17/tree-4/over-the-bridge-2` | 24 | 11 | 13 |
| the walk of Invalid | `d17/tree-4/over-the-bridge-2` | 0 | 0 | 0 |

- The frame has 2 premises more beside its Hypotheses. The walk of a Let has 5 named premises beside its 13; of the 11 that are paid, 8 are paid with no premise and 3 under named premises.
- The folder of the part between the way down and the way up (`d17/tree-4/one-tree-2`) has a table of 11 Hypotheses: 2 are paid there, 4 are owed by the types library, 3 by the flow analysis, and 2 by the reading of terms. The 2 of the reading are those of Invalid, and `over-the-bridge-2` pays them.
- Two more sealed folders carry lemmas that the others load: `d17/tree-4/one-tree-let-1` and `d17/tree-4/ids-extends-one-1`.
- THE STEP OF A SUM AND OF A COMPARISON IS NOT PROVED. It is one of the 13 Hypotheses of the walk of a Let. The tree declares `simplify_binary_primitive` with no text.
- THE TYPE OF AN Apply_cont IS DECLARED IN THE TREE. So the return and the walk of a Let stand on a letter for the record of an Apply_cont and on named premises about it. The next cut of the tool gives the type as the record; then the premises can be proved.
- NO TEST WITH CONTROLS OF THE READING OF TERMS AGAINST THE TOOL EXISTS. For that reason no lemma of this section is called a result about the compiler.
- A FAULT OF ONE PAGE: the page of `over-the-bridge-2` was written before the seal and says "THE FOLDER IS A DRAFT: it is not sealed". The folder is sealed; its `SEAL.txt` is the word of the seal.

## 4. What is assumed, and its evidence

- THE TYPES LIBRARY. The premise is the whole guarded first class record of draft 32 of the types contract, 66 laws, and the fact that no type comes from another unit. The evidence for the compiler, law by law, is B1's sealed table: a run for 32 laws, a reading and no run for 13, none for 21. The proofs use 27 of the 66 today: a run for 17, a reading for 4, none for 6 in that table. THE SIX: `law_more_creators_usable`, `law_admits_valid_statics`, `law_in_terms_known`, `law_create_in_terms`, `law_add_variable_in_terms`, `law_add_equation_in_terms`. AFTER THE TABLE, B1 SEALED A READING OF EACH (`T/tmp/PLAN/rearr/types-contract/readings-of-the-laws-1/READINGS-OF-THE-LAWS-1.md`, dc7ef535ce1fd9a2...): five are true by a reading of the compiler, with nothing run; `law_admits_valid_statics` is a law of the meaning only, so no line of the compiler and no run can show it. The join that gives these counts is a draft of the skeleton writer (`simplify-port/lead/d12/n5-page/TABLE-OF-THE-LAWS-5-DRAFT.COUNTS.txt`, 8384a21e090fe679...); its three inputs are sealed.
- THE LAWS OF THE RANGE of the numbers are a second premise, a record of 18 laws. The evidence for each is a reading and no run.
- SIXTEEN LAWS OF A RUN of a declared function of the types library are Hypotheses of the step, the return and the frame. Each says that the run keeps the state, the resolver or the aliases as the lemma needs. B1's sealed page says that each is covered as stated by a sealed reading, and that four of them rest on a condition, which the page names. A run by the tester that records the state at each call is ordered; its result is not in.
- THE STATE. The premise on the state is the flags and a quiet loader of .cmx files. It has four laws, (Q1) to (Q4), and three of them are assumed: no theorem proves that a run leaves the world outside it as it was. The comment of FLAGS in the frozen `First_theorem.v` has the four. The lead's second note on the loader says (Q2) and (Q3) of the loader alone and so drops the flags. The frozen comment corrects it, and so does the lead's third note (`T/overnight-8dec/FIRST-CLASS-SKELETON-3.NOTE-13.txt`, b9bdebb06b4780a1...), which also says that no law speaks of a run of `get_module_info` that raises.
- THE SCOPE IN THE WORDS OF A BUILD: a compile where no .cmx file of another unit is found, in a process where no unit before this one loaded one.
- THE MODEL's SIDE (the proofs over the Rocq model and the types contract) is sealed over draft 32: `simplify-port/lead/d16/second-class-32` (202 files have their sums, 0 do not) and `d16/model-over-contract-32` (73 and 0).

## 5. What comes next, in order

1. The next cut of the tool. Then the successors of the step, the return and the frame, with the premises on an Apply_cont proved.
2. Number 6 of the skeleton: the skeleton over the tree of the tool, so that each declared layer is paid by a lemma of section 3 or stays a named Hypothesis in the statement of the theorem.
3. The result of the tester's run of the sixteen laws, and a reading or a run for each of the six laws of section 4.
4. A test with controls of the reading of terms against the tool.
5. The step of a sum and of a comparison, when the tool has the text of `simplify_binary_primitive`.

The list of every folder of the lead with its sums is `simplify-port/lead/audit/d20/MANIFEST-OF-THE-LEAD-1.txt` (49039d6094627965...).
