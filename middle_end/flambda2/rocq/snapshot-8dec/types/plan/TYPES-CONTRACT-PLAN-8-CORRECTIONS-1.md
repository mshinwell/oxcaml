# Number 8 of the types plan: corrections 1

The planner, for the owner, 8 December, 11:33 UTC (a time that a
command printed). `TYPES-CONTRACT-PLAN-8.md` (sealed, sha256
ad2ccd4c) is not changed; this page stands beside it. Where the two
differ, this page is right. A reviewer checked sections 1, 3, 4
and 7 of number 8 (R: `REVIEW-TYPES-PLAN-8-SECTIONS-1-3-4-7.md` in
the folder of the reviews, 29 lines, read whole, sha256 f99de6f5).
Part A has the places that say more than their sources; each is a
fault of mine. Part B has what was sealed after number 8. No
decision of section 10 changes.

## A. Words that say too much

1. SECTION 1, POINT 5 (lines 32 to 35): "an ordinary compile
   breaks an invariant of the aliases". NOBODY LOOKED INSIDE A
   COMPILE WITHOUT THE FLAG. What the sources show (L: B4's two
   pages): a compile of a source WITH the heavy checks reaches a
   violation of the order of the aliases; calls of the library
   WITHOUT the checks return such aliases. For this failure no
   wrong output has been shown without the flag. That the two have
   one cause is a reading.
2. SECTION 1, POINT 6 (lines 36 to 37), AND THE TABLE OF HEADS IN
   SECTION 7 (line 362). "One head passes every program check that
   was run" is not right now: failure H stops on the guarded head
   too. Read: no failure was found on the guarded head in the
   program checks of failures A to F; H still stops it with the
   heavy checks. The column of the table is of those checks.
3. SECTION 3 (lines 94 to 96): "0 lines out, 84 in". The 84 counts
   lines of my own script, which puts one sentence of Rocq on a
   line. The reviewer's count of code lines is 372 added, 0
   removed. Read: my diff found no old statement changed.
4. SECTION 3 (lines 129 to 131): "fails in 26 of 26". The 26 are
   the 24 calls on real files that make the alias, and the 2
   calls made by hand.
5. SECTION 4 (line 196): "each compiled at the first try". Read:
   all three ported pieces compiled from clean. The second and the
   third record a first try; the first does not.
6. SECTION 7, FAILURE D ON REAL CODE (lines 299 to 307). For "the
   final terms" read "the normalised texts of the final terms".
   Add: data and debug sections were not compared. The comparison
   is no proof of a whole object, or that a program is right.
7. SECTION 2 (line 64) AND DECISION 6 (line 483): "ordinary
   compilation against other units". That is too wide: to name
   another unit does not by itself give its types to the loader.
   Read: runs whose loader gives types of other units are outside
   the first theorem.

## B. What was sealed after number 8

1. THE SECOND CLASS OF THE N-WAY MODEL IS WHOLE: 104 OF 104 LAWS,
   with no premise (L: B2S's seal 39, `b2/ALIASES-NWAY-1.md`; 31
   results closed, no axiom (C)). B2S proved the two laws of the
   aliases that were left: 715 lines. So section 1, point 4, and
   section 5 are out of date where they say "102 of 104" and "B2S
   proves them". The count 104 is of different laws, by a script
   of mine on the Spec: the record has the 66 laws of the first
   class and 40 other fields, of which two are laws that the first
   class has too.
2. THE N-WAY MODEL IS ON DRAFT 32 (L: B6's seal 76,
   `b6/PORT-DRAFT-32-1.md`; no audit log has an axiom (C)). It has
   the guarded record of the first class (66 laws) and the guarded
   record of the second class (104 laws), with no premise, and
   both records of the range. The witness with the mended meet is
   a guarded witness of draft 32. So "the port to draft 32 is in
   work" of section 5 is done.
3. THE LIMITS STAND. The n-way laws are at one choice of the meet
   and on the wide "flat"; the join law is for one use; no model
   has a loader, so none is evidence for the six guarded laws
   where types are loaded. It is a model. B6 writes a page on that
   one choice: whether the compiler makes it at the flags of the
   first theorem.
4. B6 mended the compile time of the n-way files (L: its seal 75):
   two files went from 13 and 9 minutes to seconds; no statement
   changed.

Sums files (C, sha256sum -c at 11:33 UTC, no line that is not OK):
`b2/SUMS-B2S-39.txt` (786710de); `b6/SUMS-B6-75.txt` (0e4be11e);
`b6/SUMS-B6-76.txt` (70be3f27); `SUMS-8.txt` (6e6c0a4f).
