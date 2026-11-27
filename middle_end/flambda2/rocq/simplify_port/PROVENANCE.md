# The port of Simplify: where each file comes from

One line for each file or family of files of this folder. Kinds:
`transcribed` (follows a file of the compiler, named in the second column,
function by function; it carries that file's header), `generated` (made by a
program from files of this repository), `copy`, `original` (written for the
port; follows no file of the compiler; MIT header of
`middle_end/flambda2/rocq/`). No commit is named for the texts that the
port follows. The first comment of a transcribed file names the text of
its donor that the file was written to follow, by the name that Git gives
that text (its blob), and `make follows` asks that it is the text of the
tree (`tools/follows.py`; GUIDE.md, section 1). A file
of `decl/` names no commit: each names the text that it was made from, by
the name that Git gives that text, and the generator stops if the build
that it reads was not made from the texts of the tree (`decl/README.md`,
the section "What a file says that it was made from"). ONE THING
HERE DOES NOT COME FROM THIS REPOSITORY: the types of the standard
library's values in 20 files of `decl/`. The last section says what is
read, what is taken, for how many declarations and in which files. ONE
FILE IS OF NONE OF THESE KINDS: `contracts/List.v` is `mixed`. Four of
its definitions follow lines of a file of this repository, and the rest
is written for the port; its row says which, and which header it has.

| file | donor or source | kind |
|---|---|---|
| `monad/real/Port_monad.v`, `monad/real/Kit_refuses.v`, `monad/real/Kit_laws.v`, `monad/id/Port_monad.v` | none | original |
| `contracts/*.v` EXCEPT `contracts/List.v` (the next row), `contracts/ported/*.v`, `contracts/ported/DIR/*.v`, `contracts/README.md` | none; they name functions, exceptions and files of the compiler and of the port | original |
| `contracts/List.v` | MIXED. FOUR DEFINITIONS FOLLOW this tree's `stdlib/list.ml` (Git blob f99dc3f8e3b8374c6376efb1ca2031565b1d1a06): the TEN lines that are not blank of its lines 25 to 29 and 283 to 288. `length_aux_text` (lines 25 to 27), `length_text` (line 29) and `filter_map_text` (lines 283 to 288) are those lines written in the kit's monad under names of their own, with the port's forms (`ret`, `let!`, a `Fixpoint` on the list) and without the attribute of the library's `filter_map`. `kept` is the same recursion as the library's `filter_map` (lines 283 to 288), written as a pure function of Rocq. WRITTEN FOR THE PORT: the two contracts, which say that the declared `List.length` and `List.filter_map` run as those texts, with their models; the lemmas with their proofs; the comments. THE HEAD OF THE FILE is the header of `stdlib/list.ml`, its 14 lines byte for byte, taken from that blob; the file has no MIT header. Under the header stands a QUESTION FOR A HUMAN about it (the paragraph on a question about a header, below), and then a note of adaptation, dated 26 November 2026: which definition follows which lines, what is written for the port, where the definitions are not the lines, and that the file LICENSE that the header names is the file LICENSE at the root of this repository. No tool compares the four definitions with the donor. `make follows` stops if one byte of `stdlib/list.ml` has changed since the name of its text (the Git blob) was written in the note of the file (`tools/follows.py`); it compares that name and nothing else. | mixed: four definitions follow the donor; contracts, proofs and prose written for the port |
| `proofs/*.v`, `proofs/DIR/*.v`, `proofs/README.md` | none; statements and proofs about ported files, written for the port. `proofs/env/Continuation_uses_handlers.v` holds two format strings of `env/Continuation_uses.v` WITH THE TERMS OF THEIR CALLS (the printers and the arguments of the two formatter calls), which that file has from `middle_end/flambda2/simplify/env/continuation_uses.ml`, 45-58: two of its premises (`message_ok`, `context_ok`) name a call by its format and its arguments; the file has a `CR mshinwell` under its head that asks whether more credits are needed | original |
| `against_model/*.v`, `against_model/README.md` | none; statements and proofs about ported files against Spec files of the model (the other folders of `middle_end/flambda2/rocq/`), written for the port. They name definitions and theorems of the model, and functions, types and files of the compiler and of the port. The proofs of `against_model/FlambdaPortIntArithOtherSideProofs.v` also name one lemma of a Proofs file of the model (`type_simple_in_term_alias` of `simplify/FlambdaSimplifyProjectionsProofs.v`); no line of that file is taken. The head of `against_model/FlambdaPortIntArithOtherSideResultSpec.v` and `against_model/README.md` NAME two files of this repository that are no files of Simplify, as where a claim about a declared function was read: `middle_end/flambda2/terms/flambda.ml` (one line of its module `Named`) and `stdlib/list.ml` (two functions, by their lines). No line of them is taken: what each does is said in words of the head's own. ONE PAIR OF FILES, `against_model/FlambdaPortListClaimsSpec.v` and `against_model/FlambdaPortListClaimsProofs.v`, says nothing of the model: it has those two claims about `List` from the two contracts of `contracts/List.v`, which it names. The four definitions of `contracts/List.v` that follow `stdlib/list.ml` are not written again in the pair: no line of `stdlib/list.ml` is in it. The head of `against_model/FlambdaPortIntArithExactlyKernelSpec.v` and `against_model/README.md` NAME, by their lines, six more files of this repository as where three claims about declared functions were read: `middle_end/flambda2/simplify/number_adjuncts.ml` (the donor of the ported `Number_adjuncts.v`), `middle_end/flambda2/algorithms/container_types.ml`, `middle_end/flambda2/numbers/target_ocaml_int.ml`, `middle_end/flambda2/identifiers/int_ids.ml`, `middle_end/flambda2/identifiers/reg_width_const.ml` and `stdlib/set.ml`. No line of them is taken: what each line does is said in words of the head's own. The head of `against_model/FlambdaPortIntArithBothKnownSpec.v` and `against_model/README.md` NAME, by their lines, four of those six again as where one claim about two declared functions was read (`middle_end/flambda2/numbers/target_ocaml_int.ml`, `middle_end/flambda2/simplify/number_adjuncts.ml`, `middle_end/flambda2/algorithms/container_types.ml` and `stdlib/set.ml`), and five lines of `middle_end/flambda2/simplify/simplify_binary_primitive.ml` (the donor of the ported `Simplify_binary_primitive.v`) as where the bound on each of the two sets is. No line of them is taken: what each line does is said in words of the head's own. Each line of the four that is named as evidence was read by the writer of the head and by a second reader; lines 19 to 24 of `container_types.ml`, which the head names as read by the writer only, are no evidence of the claim. The head of `against_model/FlambdaPortIntArithTwoNumbersSpec.v` and `against_model/README.md` NAME, by their lines, as where ten claims about ten declared functions of the numbers were read, `middle_end/flambda2/simplify/number_adjuncts.ml` and `middle_end/flambda2/numbers/target_ocaml_int.ml` again, and one file more, `middle_end/flambda2/numbers/one_bit_fewer.ml`; and line 52 of `utils/target_system.mli`, as where the constructor is that the port's extraction puts in the place of the declared maker `Target_system.Machine_width.mk_Sixty_four`, which the statements of that pair name. No line of them is taken: what each line does is said in words of the head's own. Each line that is named as evidence was read by the writer of the head and by two second readers, each in its own bounds, which the head says. The maker stands in the lists of what two of the three theorems of the pair rest on (`Print Assumptions`), as a declared value. `against_model/FlambdaPortIntArithTwoNumbersResultSpec.v` and its Proofs file make no new claim about the compiler, and the head of that Spec file names no line of a file of the compiler as evidence: the statements are made of definitions of the files before them, and the proofs use three theorems of those files as they are. `against_model/README.md` names, for that pair, lines 780 and 783 of the ported `Simplify_binary_primitive.v`, as where two names are defined that the target prints; no line of it is taken. The maker stands in the lists of what the two theorems of that pair rest on, as a declared value. The head of `against_model/FlambdaPortIntArithExactlyResultSpec.v` and `against_model/README.md` NAME, by their lines, two files as where the evidence of a premise about relations of the reader was read: `middle_end/flambda2/simplify/number_adjuncts.ml` again, and `type_converter.ml` of the folder of the model's tests (its lines 172 to 173, 388, 451 and 546 to 556). They name, as NOT READ, `Simple.pattern_match'` of the compiler, `Target_ocaml_int.to_int64`, the table of constants, and what one function of `model_numbers.ml` of that folder calls. No line of those files is taken. The lines were read by the writer of the head and by two second readers (lines 546 to 556 by the writer and by one of the two). The head of `against_model/FlambdaPortIntArithInvalidTermSpec.v` and `against_model/README.md` also NAME files of the model's tests (the folder `middle_end/flambda2/tests/semantics/types/`, with its README of the replay) and the model's ledger of what is trusted (`rocq/TRUST-LEDGER.md`, at the root of the repository), as where the evidence of a contract is. No line of those files is taken, and what is said of the tests is not from a reading of those files: it is written from an account of the tests, of which their owner read and corrected the parts on the evidence of the prover's contract and on what the reading leaves out. ONE EXCEPTION: the head of `against_model/FlambdaPortIntArithOtherSideResultSpec.v` and `against_model/README.md` NAME the function `simple_to_model` of `type_converter.ml` of that folder as the reading of a simple that is meant, and what they say of it IS from a reading of that file (its lines 336 to 343, 383 to 401 and 437 to 451), after an account of it by the owner of the model's statement; no line of it is taken. The sentence on the evidence of `well_formed_input` is in the words of the tests' owner, with one count of units left out, and its figure is the one of the expected file of that test (`types_of_compilations.expected`). THE FILES OF A DIRECT PROOF, whose names begin `Simplify`. `against_model/SimplifyContractsSpec.v` NAMES, by their lines, as where each of its claims about the compiler was read or tested, files that this row names above and these more: `middle_end/flambda2/terms/flambda_primitive.ml`, `middle_end/flambda2/term_basics/simple.ml`, `middle_end/flambda2/simplify/simplify_primitive_result.ml`, `middle_end/flambda2/simplify/simplified_named.ml`, `middle_end/flambda2/simplify/env/downwards_acc.ml`, `middle_end/flambda2/simplify/env/downwards_env.ml`, `middle_end/flambda2/types/env/meet_env.ml`, `middle_end/flambda2/types/env/typing_env.ml`, `middle_end/flambda2/types/grammar/type_grammar.ml`, and, of the model's tests, `types_difftest.ml`, `types_difftest.expected`, `prover_answers.ml` and `type_converter.ml` of the folder `middle_end/flambda2/tests/semantics/types/`. No line of them is taken: what each does is said in words of that file's own, and a field says where a reading stopped. ONE DEFINITION OF THE MODEL IS STATED AGAIN: `outcome_right` of `against_model/SimplifyOutcomeSpec.v` is `outcome_sound` of `simplify/FlambdaSimplifyPassProofs.v` (lines 79 to 102), branch for branch, with a comment on each branch, as the owner of that file asked; `against_model/SimplifyOutcomeProofs.v` proves that the two say the same. FOUR FILES NAME THE MODEL ONLY AND ARE WRITTEN BY THE OWNER OF THE MODEL'S `simplify/FlambdaSimplifyArithSpec.v`: `against_model/FlambdaModelIntArithOtherPrimitiveSpec.v`, `against_model/FlambdaModelIntArithTheseTypedSpec.v` and their two Proofs files. They follow no file; their heads name `middle_end/flambda2/simplify/simplify_binary_primitive.ml`, the first of them by six of its lines, as where Simplify does what they speak of, and no line of it is taken. They move to the model's folder later. `against_model/SimplifyTactics.v` has lemmas and tactics for the proofs and follows no file; it names two theorems of a Proofs file of the model (`this_const_satisfied` and `must_be_singleton_satisfied` of `types/grammar/FlambdaTypeMeaningProofs.v`), and no line of that file is taken. `against_model/SimplifyIntArithTaggedSpec.v` and its Proofs file make no claim about the compiler of their own: the statement has the five groups of `against_model/SimplifyContractsSpec.v` as premises. The Proofs file steps through the text of `Simplify_binary_primitive.v` by the names of that text and writes out no function of it. It names lemmas of two Proofs files of the model (`simplify/FlambdaSimplifyPassProofs.v` and `simplify/FlambdaSimplifyArithProofs.v`); no line of them is taken. `against_model/SimplifyPhysEqualSpec.v` and its Proofs file are the theorem of the whole function `simplify_phys_equal`; `against_model/SimplifyPhysEqualContractsSpec.v` and `against_model/SimplifyAccumulatorContractsSpec.v` have its four claims about the compiler, and NAME, by their lines, as where each was read or tested, files that this row names above and these more: `middle_end/flambda2/types/provers.ml`, `middle_end/flambda2/types/grammar/more_type_creators.ml`, and, of the model's tests, `prover_table.ml`, `provers_difftest.ml` and `provers_difftest.expected` of the folder `middle_end/flambda2/tests/semantics/types/`; and the model's `types/provers/FlambdaProvers.v` and `DECISIONS.md`. No line of them is taken. The Proofs file unfolds `simplify_phys_equal` by its name and writes out no function of the text; three of its lemmas are of the model and adapt the model's proof of its own function for the answer that is not known (`simplify/FlambdaSimplifyPassProofs.v`). `against_model/SimplifyUnaryPrimitivesSpec.v` and its Proofs file are four theorems of four whole functions of `Simplify_unary_primitive.v`; `against_model/SimplifyUnaryContractsSpec.v` has their claims about the compiler and NAMES, by their lines, as where each was read or tested, files that this row names above and these more: `middle_end/flambda2/kinds/flambda_kind.ml`, `middle_end/flambda2/types/env/typing_env_level.ml`, `middle_end/flambda2/types/flambda2_types.ml`, `middle_end/flambda2/types/grammar/type_grammar.ml` and `prover_table.ml` of the folder of the model's tests. No line of them is taken. The Proofs file unfolds each function by its name and writes out no function of the text; ONE FIELD of the contracts is of two declared names in sequence (`Target_ocaml_int.bool_`, then `T.this_naked_immediate` of its answer), as `Simplify_unary_primitive.v` calls them at its lines 369 to 370: it is a claim about those two calls, not a copy of the text. TWO MORE FILES NAME THE MODEL ONLY AND ARE WRITTEN BY THE OWNER OF THE MODEL'S `simplify/FlambdaSimplifyPrimitivesSpec.v`: `against_model/FlambdaModelIsIntProvedSpec.v` and its Proofs file; they follow no file and move to the model's folder later. `against_model/SimplifySimpleSpec.v` and its Proofs file are two theorems of `simplify_simple` and `simplify_simples` of `Simplify_simple.v`; the Proofs file unfolds them by their names and writes out no function of the text. `against_model/SimplifySimpleContractsSpec.v` has their four claims about the compiler and NAMES, by their lines, as where each was read or tested, `middle_end/flambda2/types/env/typing_env.ml`, `middle_end/flambda2/nominal/name_mode.ml`, and `provers_of_compilations.ml` and `type_converter.ml` of the folder of the model's tests; no line of them is taken. IT IS A MIXED FILE IN ONE DEFINITION: `fold_right_text` FOLLOWS the four lines 131 to 134 of this tree's `stdlib/list.ml` (Git blob f99dc3f8e3b8374c6376efb1ca2031565b1d1a06), the library's `fold_right`, written in the kit's monad, as `contracts/List.v` does for two other functions of that file; the file has the MIT head, and under it a QUESTION FOR A HUMAN about the notice of such a mixed file. `against_model/SimplifyIntCompContractsSpec.v` NAMES, by their lines, as where each of its claims about the compiler was read or tested, files that this row names above and one more: `middle_end/flambda2/types/grammar/more_type_creators.ml`. No line of them is taken: what each does is said in words of that file's own. `against_model/SimplifyIntCompTaggedSpec.v` and its Proofs file make no claim about the compiler of their own: the statement has four groups of `against_model/SimplifyContractsSpec.v` and the three groups of `against_model/SimplifyIntCompContractsSpec.v` as premises. The Spec file names eight lines of `Simplify_binary_primitive.v` as where Simplify asserts that a set is not empty. The Proofs file steps through the text of `Simplify_binary_primitive.v` by the names of that text and writes out no function of it; it names four theorems of `against_model/FlambdaModelIntCompPossibleProofs.v`. FOUR FILES NAME THE MODEL ONLY AND ARE WRITTEN BY THE OWNER OF THE MODEL'S `simplify/FlambdaSimplifyPrimitivesSpec.v`: `against_model/FlambdaModelIntCompPossibleSpec.v` and its Proofs file, `against_model/FlambdaModelUnsignedCompareSpec.v` and its Proofs file. The first, the second and the fourth follow no file; the head of the first names `middle_end/flambda2/simplify/simplify_binary_primitive.ml` as where Simplify does what they speak of, and no line of it is taken. THE THIRD IS A MIXED FILE: the right-hand side of its one statement writes out, in the model's operations, the cases of `compare_unsigned_generic` of `middle_end/flambda2/simplify/number_adjuncts.ml` (187 to 195), a file under the LGPL 2.1 with the exception on linking, and a `CR mshinwell` under the head asks which notice the file should carry. They move to the model's folder later. `against_model/SimplifyUnaryKindsSpec.v` and its Proofs file are thirty-six theorems of functions of `Simplify_unary_primitive.v`; the Proofs file unfolds each function by its name and writes out no function of the text. `against_model/SimplifyUnaryKindsContractsSpec.v` has their claims about the compiler, each of one declared name, and NAMES, by their lines, as where each was read, files that this row names above; no line of them is taken. `against_model/SimplifyBinaryPrimitiveSpec.v` and its Proofs file make no claim about the compiler of their own: the statement has the groups of the three theorems that it uses as premises. The Spec file has a table by the constructors of the compiler's binary primitives, which says for each what the theorem concludes; it names `simplify_binary_primitive` and `recover_comparison_primitive` of `Simplify_binary_primitive.v` and writes out neither. The Proofs file steps through the text of the two by their names. No other implementation of the compiler or of the port is transcribed in the files of a direct proof. They are made of the definitions and forms of their own statements and proofs and of the kit, of names that they share with the port and the compiler, and of routine syntax: so a line of them can be the same as a line of the port or of the compiler without being taken from it. They hold FOUR QUOTATIONS OF THE MODEL, each named as one where it stands. The head of `against_model/FlambdaPortIntArithInvalidSpec.v` quotes the model's comment at `eval_int_arith` (`semantics/FlambdaPrimitiveSpec.v`, lines 256-263: decision D14, that `Div` and `Mod` have no value on a zero divisor), without the mark that begins that comment and with the lines wrapped again. The head of `against_model/FlambdaPortIntArithInvalidTermSpec.v` quotes three passages of comments of the model, with the lines wrapped again: one sentence of the head of `simplify/FlambdaSimplifyPrimitivesSpec.v` (lines 60-62: decision D26, that after the unboxing of variants the model's statements do not apply); two sentences of the first comment of `types/env/FlambdaTypingEnvSpec.v` (lines 146-148: to be strictly satisfied is not to be free of poison); and one sentence of the head of `simplify/FlambdaSimplifyArithSpec.v` (lines 60-61: where a prover answers that the type has no tagged immediate, the term is `Invalid`). Those Spec files are not transcriptions | original |
| `runtime/port_monad.ml`, `runtime/port_abbreviations.ml` (empty) | none | original |
| `abbrev/FILE/Port_abbreviations.v` | the lines `module A = P` of the compiler's file that the ported file FILE follows (its abbreviations of modules), as Rocq's `Module A := P.` | transcribed |
| `Makefile`, `GUIDE.md`, `PROVENANCE.md`, `README.md`, `.gitignore` | none | original |
| `dune` | none; its one stanza, `(include_subdirs no)`, is a stanza of dune that dune files of the compiler also have (`middle_end/flambda2/tests/dune`) | original |
| `tools/assemble.sh`, `tools/progress.sh`, `tools/lint.py`, `tools/comments.py`, `tools/linktest.sh`, `tools/aliases.py`, `tools/samecode.sh`, `tools/papp.py`, `tools/given.py`, `tools/lines.py`, `tools/gate.sh`, `tools/shells.py`, `tools/exceptions.py`, `tools/follows.py`, `tools/names.py`, `tools/against_model.sh`, `tools/named.py` | none | original |
| `tools/check.sh` | none; its list of include directories and `-open` flags is after `middle_end/flambda2/simplify/dune` | original |
| `tools/typedtrees.sh` | none; its list of directories is the load path of the library of `middle_end/flambda2/simplify`: the libraries that `middle_end/flambda2/simplify/dune` names, and those that they need | original |
| `tools/declgen/*` | none; it reads the compiled interfaces and typed trees of a build of the compiler, with the compiler's own library (`compiler-libs`); for the standard library it reads the compiled interfaces of the library of the OCaml that made the build (last section) | original |
| `decl/*.v` | written by `tools/declgen` from the compiled interface of the compiler's module of the same name; each begins with the header of that interface and names the text of that interface by its Git blob (`decl/README.md`). For the 18 files of units of the standard library that declare something the compiled interface is NOT made from this tree (last section); the header is that of the tree's own `stdlib/NAME.mli` (also in `Lazy.v`, which declares nothing). Two files of the compiler's own modules (`Numeric_types.v`, `Rebuilt_expr__local.v`) also hold declarations whose types come from those interfaces, through what the module includes or applies of the library; they keep the header of the compiler's file. A maker `mk_C` of these files is a name of the generator, realised by a constructor of the interface that the file follows: it is no `val` of that interface (`decl/README.md` has the rule). One maker, `Target_system.Machine_width.mk_Sixty_four`, is declared for the statements of `against_model/`; no file of Simplify uses it, and the comment GENERATED of its file says so | generated |
| `decl/INDEX.tsv`, `decl/NOT-DECLARED.tsv`, `decl/FUNCTOR-ARGUMENTS.tsv`, `decl/VARIANTS.tsv` | written by `tools/declgen` with the `.v` files, from the compiled interfaces and the typed trees of the compiler (`decl/README.md` says what each holds) | generated |
| `decl/ARITIES.tsv` | written by `tools/declgen` from the typed trees of the implementations of the compiler's modules (`decl/README.md`, last section) | generated |
| `decl/UPDATES.tsv`, `decl/DONOR-TOKENS.tsv`, `decl/DONOR-ITEMS.tsv` | written by `tools/declgen` (`donors.ml`) about the 78 files of `middle_end/flambda2/simplify/`: the first and the third from their typed trees (names and numbers of lines, no text), the second from their text as the compiler's lexer reads it (for each file a number and a digest, no text) (`decl/README.md`, the section before the last) | generated |
| `decl/README.md` | none | original |
| `extracted/.ocamlformat`, `runtime/.ocamlformat` | `middle_end/flambda2/.ocamlformat` | copy |
| `Simplify_import.v` | `middle_end/flambda2/simplify/simplify_import.ml` | transcribed |
| `Simplify_expr.v` | `middle_end/flambda2/simplify/simplify_expr.ml` | transcribed |
| `Simplify_apply_cont_expr.v` | `middle_end/flambda2/simplify/simplify_apply_cont_expr.ml` | transcribed |
| `extracted/DIR/foo.ml` | written by `make` from `DIR/Foo.v`: Rocq's extraction, then ocamlformat; the header is that of `middle_end/flambda2/simplify/DIR/foo.ml`; the text between `(*OCAML` lines of the `.v` file is copied as it is | generated |
| `PROGRESS.md` | written by `tools/progress.sh` | generated |
| `tests/fl/*.fl`, `tests/fl/run.sh`, `tests/fl/README.md` | none. The six terms were written for the port, by hand. Their syntax was learnt from the compiler's parser of the text form (`middle_end/flambda2/parser/`: the grammar and the names of the parameters of primitives) and from what a compiler prints with `-drawfexpr` and `-dfexpr` for three small OCaml files written for the purpose; the code of the tests follows the form of that printed text. Five `.fl` files of the compiler's tests were read (`middle_end/flambda2/tests/new_syntax*.fl`, `formatting_test.fl`); no line was taken from them, only the names `k` and `e` of the two continuations of a piece of code and the form of the last two lines. The other `.fl` files of the tests were not read before the terms were written. Two messages of the compiler are quoted in quotation marks ("Symbol .. not bound in typing environment", "Kind .. doesn't match expected kind"). | original |
| `tests/order/labels.ml`, `tests/order/pipe.ml`, `tests/order/run.sh`, `tests/order/README.md` | none; two small programs written for the port, in which each argument prints its name when it is evaluated | original |
| `tests/order/expected.oxcaml.txt`, `tests/order/expected.upstream.txt` | what the two programs print when they are compiled by the compiler of this tree and by upstream OCaml 5.4.1 (`tests/order/README.md`) | generated |
| `record_order/*.md` | none; written from a reading of the compiler's files (names of functions, modules and files, numbers of lines, and facts in the reader's words; no line of the compiler's code or comments) | original |

A file `DIR/Foo.v` that is not in this table follows
`middle_end/flambda2/simplify/DIR/foo.ml` (`make list` prints the pairs) and
is `transcribed`: its first comment after the header says so.

The header of a transcribed file, and of its extracted file, is the donor's
byte for byte: it is copied, not corrected. So `lifting/Reification.v` and
`extracted/lifting/reification.ml` have the misspelling `LICENSDE` that the
header of `middle_end/flambda2/simplify/lifting/reification.ml` has.

A QUESTION ABOUT A HEADER that a human must decide is written in the file
itself, under its header (or under the words that stand in its place), as
a comment that begins `CR mshinwell:`; the header is not changed on a
guess. Four files of `decl/` carry one, and the generator writes it
(`decl/README.md`): `Dwarf_flags.v` and `Target_system.v` (the interface
that they follow has no header: which header does the generated file
take?); `Numeric_types.v` and `Rebuilt_expr__local.v` (declarations whose
names and types come from the standard library stand under the header of
the compiler's file: are more credits owed? See the last section). One
file of `proofs/` carries one, written by hand:
`proofs/env/Continuation_uses_handlers.v` (two of its premises carry two
format strings and the terms of two formatter calls of a ported file,
under the MIT header of an original file: are more credits owed?). One
file of `contracts/` carries one, written by hand: `contracts/List.v`
(four of its definitions follow lines of the tree's `stdlib/list.ml`,
under the header of that file, and the rest is written for the port: are
more notices or credits owed for what is written for the port?).

## What is read that is not made from this tree's sources

`tools/declgen` finds compiled interfaces through the load path that the
build of the compiler recorded. For the compiler's own modules they are
compiled from this tree's sources. FOR THE STANDARD LIBRARY THEY ARE NOT.
The first stage of a build is compiled by the OCaml of the machine, and
reads and links THAT compiler's standard library (when `decl/` was made:
OCaml 5.4.1). The tree's own `stdlib/` is compiled by the tree's own
compiler at the second stage, in a format that the OCaml which builds
`tools/declgen` does not read.

WHAT IS TAKEN from those interfaces: the names and the TYPES of the values
and of the types of the standard library that `decl/` declares, written
as Rocq declarations. No body of a function, no text of an interface, no
comment. In a file of `decl/` that is named after a unit of the standard
library the header is that of the tree's own `stdlib/NAME.mli`. The
comment before such a declaration, in whatever file it stands, names
that file, without a line (a family of a function of formats, such as
`Format.fprintf`, has one comment for its members: 165 comments for the
247 rows). The words of that comment are NOT that file's text: they
are the name and the type as the generator prints them from the compiled
interface (for a type, the name only). So a type there may be written as
the tree's file does not write it: without the kinds that the tree's
library gives its type variables, or with a name such as
`Stdlib__Format.formatter`.

THE HEADERS of the 19 files of `decl/` that are named after a unit of the
standard library (the 18 that have rows, and `Lazy.v`, which declares
nothing) are those of the tree's own `stdlib/NAME.mli`, though the names
and types were read from the other library; the comment under the header
of each file says so. Is the tree's header also the header of what was
read? The complete notice at the head of each of the 19 interfaces was
compared once, for the audit of the origin of the port at checkpoint 11:
in the tree's `stdlib/NAME.mli` and in the installed `.mli` file of that
name that was inspected for that audit, it is the same bytes for all 19
(14 lines; 15 for `Float`). That compares the two sets of files as they
were inspected then. Each of the 19 files now names the compiled
interface that `tools/declgen` read, by its digest (`decl/README.md`);
that does not show from which sources it was compiled. And `make` does
not repeat the comparison, since the other library is not here.

HOW MANY: the rows of `decl/INDEX.tsv` whose place is under `stdlib/`.

    awk -F'\t' '$5 ~ /^stdlib\// {n[$3]++; u[$5]++}
      END {for (k in n) print n[k], k; c = 0; for (k in u) c++; print c, "files"}' decl/INDEX.tsv

prints `232 value`, `15 type` and `18 files`: 247 of the 8,893 rows. The
18 are the interfaces `stdlib/NAME.mli` that the rows name as their
place, NOT the files of `decl/` that hold them. Those are 20:

    awk -F'\t' '$5 ~ /^stdlib\// {split($2, a, "."); n[a[1]]++}
      END {c = 0; for (k in n) {c++; print n[k], k}; print c, "files of decl/"}' decl/INDEX.tsv

- 200 rows in the 18 files of `decl/` named after a unit of the library:
  `Array`, `ArrayLabels`, `Bool`, `Float`, `Format`, `Hashtbl`, `Int`,
  `Int32`, `Int64`, `List`, `ListLabels`, `Option`, `Printexc`, `Printf`,
  `Queue`, `Seq`, `Stdlib_` (the library's `Stdlib`) and `String`. These
  carry the header of `stdlib/NAME.mli`; so does a nineteenth file,
  `Lazy.v`, which declares nothing (`Lazy.force` is in the kit) and has
  no row.
- 42 rows in `Numeric_types.v`: what the compiler's `Numeric_types.Int32`
  and `Numeric_types.Int64` include of the library's `Int32` and `Int64`
  (19 and 23 rows; places `stdlib/int32.mli` and `stdlib/int64.mli`).
- 5 rows in `Rebuilt_expr__local.v`: the module `HV` of
  `rebuilt_expr.ml`, which is `Hashtbl.Make` applied (place
  `stdlib/hashtbl.mli`).

The last two files are of the compiler's own modules and KEEP THEIR OWN
HEADERS (that of `numeric_types.mli` and of `rebuilt_expr.ml`); only the
comments before the 47 declarations name the library's files.

COULD THE TREE'S OWN INTERFACES BE READ INSTEAD? Not by this generator,
for the reason of the format; a second generator, built with the tree's
own compiler library, would be needed. What would differ, as far as
words tell: the declarations of the 232 values in the tree's
`stdlib/*.mli` and in the `.mli` files of that other library were
compared once, in scratch (the other library is not here, so `make` does
not repeat it). 91 have the same words. 140 more have the same words once
the modes, the kinds of type variables and the brackets that this
compiler's library adds are taken out; the Rocq declarations carry none
of these. 1 names a type otherwise (`String.length` takes `t` here and
`string` there; `t` is `string`). And the extracted files ARE compiled
against the tree's own standard library when the link test builds the
second stage (GUIDE.md, section 6): each use of these values there has a
type that the tree's library takes.

THE LIMIT: `decl/` is not made from the tree's standard library, and
`make` does not compare the two. No DEFINITION of either library is in
`decl/`; `make papp` reads two definitions of the tree's own `stdlib/` as
words (`tools/papp.py`).

THE BODIES OF TWO FUNCTIONS of the tree's `stdlib/list.ml` (`length`,
with its `length_aux`, and `filter_map`) stand as transcriptions in
`contracts/List.v`, and not in `decl/List.v`; a fourth definition of
that file, `kept`, has the recursion of `filter_map` as a pure function
of Rocq. THE DECLARED `List.length` AND `List.filter_map` STAY
PARAMETERS, declared from the compiled interface of the library of the
OCaml that built the compiler. The definitions of `contracts/List.v` do
not implement them and do not replace them. The two contracts of that
file, which say that the declared functions run as those texts, are
ASSUMPTIONS where a theorem uses them: nothing says that the library
that a build links is that text.

Also read, with nothing of it in this folder: the OCaml of the PATH,
which type-checks the extracted files (`tools/check.sh`) with its own
standard library and builds `tools/declgen`; Rocq; `ocamlformat`.

