# Convex Analysis and Monotone Operator Theory in Hilbert Spaces

Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
Theory in Hilbert Spaces*, 2nd edition, Springer, 2017, ISBN 978-3-319-48310-8.

Lean 4 formalization of Chapters 1–30, from the Hilbert-space background through convex
functions, conjugation, duality, subdifferentials, monotone operators, and resolvents to
proximal, projection, and splitting algorithms.

This version extends and revises the `v4.30.0` source of the same project, which covers
Chapters 1–20.

## Contributors

- Yifan Bai (@TTony2019)
- Zichen Wang
- Zaiwen Wen

This is the project-level roster of the
[`v4.30.0` project README](https://github.com/optpku/ReasBook/blob/27b1884b425e21534fa998f6ea571f578671cc34/ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md#contributors).
It credits the Lean formalization and is separate from the authors of the book.

## Statistics

- **Lean toolchain:** `leanprover/lean4:v4.32.0`
- **Lean code:** 1,378 `.lean` files, 362,418 lines
- **Declarations:** 12,429 (theorem/lemma/example: 11,074; other: 1,355)
- **Proof completion:** 12,429 / 12,429
- **Remaining placeholders:** `sorry`: 0; `admit`: 0
- **Axioms:** only `propext`, `Classical.choice`, and `Quot.sound`

"Proof completion" means that every declaration in the source is proved. It does not mean
that every item of the book is formalized; see the next section.

## Coverage and known gaps

The statements of the numbered items of Chapters 1–30 were compared with the text of the book.
That comparison did not cover the exercises or most of the unnumbered `Text_*` files.

- **No file of their own (27 numbered items).** Seven of these have mathematical content that is
  still to be added: 3.18, 4.45, 5.25, 6.11, 7.7, 7.9, and 7.10.
- **Weaker or partial statements (10 items):** 1.9, 1.12, 2.1, 2.11, 2.19, 2.42, 2.55, 4.34(ii),
  9.14, and 17.46.
- **Deliberate deviations.** Some statements differ from the printed text because the literal
  reading is false or ambiguous in Lean, for example 5.33(iii), 10.10, 16.23, 18.7, and 24.58(iv).
- **References to existing results.** Some items are already in Mathlib or in another file; their
  files, or parts of them, point to that declaration with `#check` or `recall`.

Convexity of a function `f : H → EReal` (Definition 9.2) means Jensen's inequality for points of
`dom f`, which agrees with convexity of the epigraph.

## Layout

- [`Book.lean`](Book.lean) imports every item and supporting module.
- `ChapNN.lean` imports every module of Chapter `NN`.
- `ChapNN/<Kind>_N_M.lean` contains item `N.M` of the book, for example
  [`Chap09/Definition_9_2.lean`](Chap09/Definition_9_2.lean).
- Files with descriptive names, and the subdirectories, contain supporting results.

## Build

```bash
cd ReasBook
lake exe cache get
lake build ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017
```

See [`book.yml`](book.yml) for the machine-readable metadata.
