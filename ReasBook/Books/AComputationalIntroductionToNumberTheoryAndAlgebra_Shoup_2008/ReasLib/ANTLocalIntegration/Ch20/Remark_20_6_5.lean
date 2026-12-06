/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_4_Stage2Cost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_6_2_B2IterCost
public import Mathlib.Data.Nat.Size

/-!
# Remark 20.6.5: the quick-and-dirty expected running time of Algorithm B2

Source entry for the pipeline item labeled `Remark 20.6.5` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, §20.5, subsection "Stage 2: Splitting with a basis for `B`"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 560.











Here `ℓ` is the degree of the monic square-free input `f ∈ F[X]`, `r` is the number of distinct
irreducible factors of `f`, `q = |F|` is the field size, and `len` is the bit length `len (a)` of
§3.3.5, owned in the repository by `Nat.size`. The `k = 1` of the source's `O (r k ℓ² len (q))`
total is absorbed into the unit factor degree, so `r k = r ≤ ℓ`, matching `hr : r ℓ ≤ ℓ` of
`EdFComplexity.b2Stage2Cost_isBigO`.

The quick-and-dirty derivation is the composition of existing owners, which this item reuses rather
than re-declares:

* the per-iteration inequality `perIterTotal ≤ 2 ℓ² + len (q) (Σ deg h)² ≤ O (ℓ² len (q))`,
  owned by `EdFComplexity.perIterTotal_bound` and `EdFComplexity.perIterTotal_isBigO` in
  `Ch20/Proposition_20_6_2_B2IterCost.lean`;
* the `O (1)` expected iterations until a nontrivial split, owned by
  `EdFComplexity.expected_split_iters_isBigO`, and the `r - 1` splits, owned by
  `EdFComplexity.splitCount_eq`, both in `Ch20/Remark_20_5_6.lean`;
* the concrete total count `EdFComplexity.b2ExpectedOps ℓ lenr lenq = lenr · ℓ² · lenq` and its
  asymptotics in `Ch20/Theorem_20_6_4_Stage2Cost.lean`.

The sharper Theorem 20.11 bound `O (len (r) ℓ² len (q))` is owned by
`EdFComplexity.b2Stage2Cost_isBigO` in `Ch20/Theorem_20_6_4.lean` and is not restated here.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Remark 20.6.5 (1) (source: "the total expected cost is `O (r ℓ² len (q))`, or
`O (ℓ³ len (q))`, operations in `F`"): for a degree-`ℓ` monic square-free input `f` with `r ℓ`
distinct irreducible factors, field size `q`, and expected number `Eops ℓ` of `F`-operations, if
`Eops` is dominated by the Stage-2 expected count `b2ExpectedOps ℓ (len (r ℓ)) (len (q))` of
Theorem 20.11 (equivalently, by the quick-and-dirty total obtained from the per-iteration bound,
the `O (1)` split-wait and the `r - 1` splits), then as the degree `ℓ → ∞` with `len (q)` fixed,
`Eops` is `=O[atTop]` of `len (r ℓ) · ℓ² · len (q)`. -/
theorem b2QuickDirtyCost_isBigO (r : ℕ → ℕ) (q : ℕ) (Eops : ℕ → ℝ)
    (hB2 : (fun ℓ : ℕ ↦ Eops ℓ) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (b2ExpectedOps ℓ (Nat.size (r ℓ)) (Nat.size q) : ℝ))) :
    (fun ℓ : ℕ ↦ Eops ℓ) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (Nat.size (r ℓ) : ℝ) * (ℓ : ℝ) ^ 2 * (Nat.size q : ℝ)) :=
  sorry

/-- Remark 20.6.5 (2) (source: "or `O (ℓ³ len (q))`"): with `r ℓ ≤ ℓ` — the source's equal-degree
relation `r k ≤ ℓ` at the unit factor degree `k = 1`, since the algorithm finishes after `r - 1`
nontrivial splits — the quick-and-dirty Stage-2 count `b2ExpectedOps ℓ (len (r ℓ)) (len (q))`,
viewed as a function of the degree `ℓ` with `len (q)` fixed, is `=O[atTop]` of `ℓ³ · len (q)`. -/
theorem b2QuickDirtyCost_isBigO_cubic (r : ℕ → ℕ) (q : ℕ) (hr : ∀ ℓ : ℕ, r ℓ ≤ ℓ) :
    (fun ℓ : ℕ ↦ (b2ExpectedOps ℓ (Nat.size (r ℓ)) (Nat.size q) : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 * (Nat.size q : ℝ)) :=
  sorry

end EdFComplexity

end

public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.Berlekamp
namespace EdFComplexity
theorem b2_crude_actual_source_cost :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X]),
        f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f::List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) :=
  ANTLocal.Ch20.Berlekamp.crude_b2_expected_cost_counted
end EdFComplexity
end
