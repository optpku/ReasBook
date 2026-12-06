# A Computational Introduction to Number Theory and Algebra

This project formalizes parts of Victor Shoup's textbook *A Computational Introduction to Number Theory and Algebra*. The reference is the electronic Version 2, dated 2008, corresponding to the second print edition. Its bibliographic author is Victor Shoup. The author of the book-local Lean formalization is Yankun Wang (@yankunwang1028). The exact Lean toolchain is `leanprover/lean4:v4.32.0`. The mathlib revision is `81a5d257c8e410db227a6665ed08f64fea08e997`.

The book entry is `Book.lean`. Definitions and results are represented with their chapter-based local proofs and library dependencies. The local alignment corpus has 2,699 entries. The contribution is staged, with remaining Lean placeholders, including the two item-level gaps for the executable machine and complexity claims in §10.4 (Job #1595 and #1597).

## Authorship and licensing

Yankun Wang (`@yankunwang1028`) confirmed authorship of this Lean project and, on 2026-12-05, confirmed authority to publish the 118 original M2F-exported Lean modules in the general `ReasLib` portion under Apache-2.0. The remaining three general library files were added by this project. The original export is identified by `m2f-export-v1-bc0783e6d5bb0da8`. An export-to-source audit and a comparison against the pinned Mathlib source and the checked ReasBook revisions found no third-party copyright notice or copied code requiring a separate attribution in those 121 files. The source of the mathematical text is Victor Shoup's book. Build dependencies retain their own licenses.

## Source snapshot

The namespaced staging tree includes 6,663 Lean files and 475,494 Lean source lines. Its lexical scan counts 10,648 `sorry` tokens and 0 `admit` tokens. Several declarations can depend on one placeholder. The relocated `Book.lean` imports 42,058 project-owned Lean constants, including 26,107 theorem constants and their generated helpers. 15,205 / 26,107 (58.24%) of those theorem constants use at most the three standard Lean axioms. 10,902 depend on `sorryAx`.

The full pre-migration project gate passed 6,661 local modules. The subsequent follow-up verified 33 modules and 20 selected declarations and was written back locally before migration. Its 20 named declarations used only standard axioms. The relocated book passed scoped Lean compilation of all 6,663 project modules and the `Book.lean` check from the ReasBook Lake environment on upstream `v4.32.0` at `af770e90ea20dc31b794cb6da9b2ccec9c34d929`.

## Book entry

Build the namespaced source with the exact toolchain from the ReasBook directory.

```sh
cd ReasBook
lake build AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008
lake env lean Books/AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008/Book.lean
```

[Reference edition and errata](https://www.shoup.net/ntb/)
