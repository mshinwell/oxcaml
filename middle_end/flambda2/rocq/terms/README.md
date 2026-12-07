# terms/: the terms of Flambda 2

The terms of Flambda 2 as the semantics sees them, written as Rocq data
with the compiler's names. Each file is named after the module of the
compiler that it is written after, holds definitions only, and requires
only the files above it here. Read them in this order:

1. `FlambdaKind.v`: kinds and subkinds (`kinds/flambda_kind.ml`).
2. `FlambdaIdentifiers.v`: the six kinds of name, the constants and the
   simples (`identifiers/`).
3. `FlambdaArity.v`: arities (`kinds/flambda_arity.ml`).
4. `FlambdaPrimitive.v`: the primitives, without their arguments
   (`terms/flambda_primitive.ml`).
5. `FlambdaApplyContExpr.v`: trap actions and the application of a
   continuation (`terms/apply_cont_expr.ml`).
6. `FlambdaApplyExpr.v`: call kinds and the application of a function
   (`terms/apply_expr.ml`).
7. `FlambdaCodeMetadata.v`: what code is annotated with
   (`terms/code_metadata.ml`).
8. `FlambdaTermLanguage.v`: the term language (`terms/flambda.mli`). It
   exports 1 to 7, so a file that requires it has the whole syntax.
9. `FlambdaCode.v`: the projections of code (`terms/code0.ml`).

The other files are about terms and are not syntax:
`FlambdaBindersSpec.v` (what each binder binds, the names that occur in
a term, and the three conditions on names), `FlambdaClosureTermsSpec.v`
(the terms for a set of closures of several functions),
`FlambdaTermInductionProofs.v` (induction on terms), and the proofs. The
finite maps and sets are `../algorithms/`.

How the model's term differs from the compiler's, in short: names are
plain numbers and a binder shadows, where the compiler works up to
renaming (`Name_abstraction`); a `Let` binds one variable, and the `Let`
of a set of closures and that of static constants are forms of their
own; a set of closures has two presentations, of one function and of
several; a number has no range in its type; and the fragment leaves out
much of the compiler's terms. `DIFFERENCES.md` has what the fragment has,
what it leaves out and each difference. `PROVENANCE.md` says which parts
of the files are written after which files of the compiler. The
decisions (D25 and so on) are in `../DECISIONS.md`.
