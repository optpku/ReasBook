# Number Fields

[Result index](RESULTS.md) · [Statement and notation notes](NOTES.md) · [Root module](Book.lean) · [Metadata](book.yml)

This Lean library formalizes **359 selected results** from Frans Keune’s *Number Fields*. The first chapters develop rings of integers, discriminants and ideal arithmetic. Later chapters use local fields, Galois actions and characters to study ramification, class field theory and zeta functions. The final chapters cover inverse limits, adèles and idèles.

The selection spans all 20 chapters. It contains 99 theorems, 132 propositions, 90 lemmas and 38 corollaries, counted by printed number. The library supplies the definitions and lemmas these results use, drawing on examples and exercises where needed. The remaining textbook statements, most exercises and unfinished work are outside this release. A result can require several Lean declarations.

**Reference**  Frans Keune, *Number Fields*, version 2023-01. Radboud University Press, Nijmegen, 2023. ISBN 978-94-9329-603-9. [Publisher record](https://doi.org/10.54195/IPVU4488).

**Lean contributor**  Yankun Wang (王彦焜, [@yankunwang1028](https://github.com/yankunwang1028)). The development used M2F exports and AI-assisted local proof work. Source credits for adapted code appear in the file headers and [attribution notes](NOTES.md#code-attribution).

## Build the library

Use the ReasBook `v4.32.0` branch with `leanprover/lean4:v4.32.0` and the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997). Run these commands from the repository root with Elan installed.

```sh
cd ReasBook
lake exe cache get
lake build NumberFields_Keune_2023
lake env lean Books/NumberFields_Keune_2023/Book.lean
```

`lake exe cache get` is optional. It fetches precompiled mathlib dependencies. The named build target selects this book. [Book.lean](Book.lean) brings the 359 entry modules together and re-exports the project modules they use.

## Use a result in Lean

Theorem 1.9 describes integral elements of a quadratic field. For squarefree `m` with `m ≠ 1`, the residue of `m` modulo four determines which formula applies. When `m % 4 ≠ 1`, an integral element can be written as `a + b √m` with integer coefficients. The example applies the forward implication (`.mp`) of `integralClosure_mem_iff_exists_add_sqrt` to the hypothesis `hx`. The other case uses `integralClosure_mem_iff_exists_half_add_sqrt`.

Save the following code as `UseNumberFields.lean` in the `ReasBook` directory and run `lake env lean UseNumberFields.lean` there.

```lean
import NumberFields_Keune_2023.Book

#check NumberField.Quadratic.integralClosure_mem_iff_exists_half_add_sqrt
#print axioms NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt

example (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (h : m % 4 ≠ 1)
    (x : QuadraticField m) (hx : x ∈ integralClosure ℤ (QuadraticField m)) :
    ∃ a b : ℤ, x = algebraMap ℤ (QuadraticField m) a +
      algebraMap ℤ (QuadraticField m) b * QuadraticField.sqrt m :=
  (NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt m h x).mp hx
```

For just this example, use `import NumberFields_Keune_2023.Ch1.Theorem_1_29`. To find another result, search [RESULTS.md](RESULTS.md) by its printed number. Follow the link to the module, then use `#check` to see the hypotheses or `#print axioms` to inspect its transitive dependencies. File suffixes follow the Lean development’s original numbering, which can differ from the printed numbers.

## Coverage

| Chapters 1–10 | Results | Chapters 11–20 | Results |
| --- | ---: | --- | ---: |
| [1. Integers in number fields](RESULTS.md#chapter-1) | 11 | [11. Local fields](RESULTS.md#chapter-11) | 9 |
| [2. Dedekind domains](RESULTS.md#chapter-2) | 3 | [12. Galois modules](RESULTS.md#chapter-12) | 17 |
| [3. Rings of integers](RESULTS.md#chapter-3) | 6 | [13. Ray class groups and Dirichlet characters](RESULTS.md#chapter-13) | 23 |
| [4. Quadratic fields](RESULTS.md#chapter-4) | 24 | [14. Artin reciprocity](RESULTS.md#chapter-14) | 16 |
| [5. Geometry of numbers](RESULTS.md#chapter-5) | 15 | [15. Classification](RESULTS.md#chapter-15) | 39 |
| [6. Localization](RESULTS.md#chapter-6) | 4 | [16. Local class fields and symbols](RESULTS.md#chapter-16) | 22 |
| [7. Extensions of Dedekind domains](RESULTS.md#chapter-7) | 31 | [17. Conductors and discriminants](RESULTS.md#chapter-17) | 21 |
| [8. Analytic methods](RESULTS.md#chapter-8) | 13 | [18. Zeta function relations](RESULTS.md#chapter-18) | 29 |
| [9. Abelian number fields](RESULTS.md#chapter-9) | 33 | [19. Infinite extensions](RESULTS.md#chapter-19) | 14 |
| [10. Completions](RESULTS.md#chapter-10) | 14 | [20. Idèlic class field theory](RESULTS.md#chapter-20) | 15 |

[NOTES.md](NOTES.md) records corrected formulas and hypotheses, including the sign in Proposition 1.55, the orbit count in 7.54 and the nonempty index set in 19.58–19.59. The formal statements in the linked modules specify the exact scope of the proofs.

## Source and proof counts

| Measure | Count |
| --- | ---: |
| Selected printed results with checked proofs | 359 / 359 |
| Lean files including the root | 1,311 |
| Source lines including comments and blank lines | 133,189 |
| Explicit declarations | 6,196 |
| `theorem`, `lemma` and `example` commands | 4,754 |
| Other declarations | 1,442 |
| Completed proof commands | 4,754 / 4,754 |
| `sorry` / `admit` occurrences in Lean files | 0 / 0 |
| Selected results depending on `sorryAx` | 0 |

Counts include local supporting declarations and private lemmas. The proof count covers 2,754 theorems, 1,993 lemmas and 7 examples. Other declarations include definitions, abbreviations, instances, structures, classes and the explicit alias. Notation and compiler-generated declarations are excluded. The completion ratio in `book.yml` counts proof commands in this library. The 359-item count refers to the printed results in this selection.

## License

The Lean development uses the repository’s [Apache License 2.0](../../../LICENSE). Adapted mathlib material retains its original notices. The [book](https://doi.org/10.54195/IPVU4488) has separate terms. The source distribution contains the Lean code and project documentation.
