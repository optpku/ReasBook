/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_6_4_CostModel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_5

/-!
# Exercise 20.6.4: comparison of Berlekamp and Cantor–Zassenhaus factoring

Comparison paragraph of §20.5 of Shoup, *A Computational Introduction to Number Theory and
Algebra*.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 561.







Here `ℓ` is the degree of the input polynomial over the finite field `F` with `q` elements and
`len q = Nat.size q` is the chapter's notation. The concrete bound functions and the bundled
`CostModel` live in `Ch20/Exercise_20_6_4_CostModel.lean`; the entries below are the atomic
asymptotic comparisons as `ℓ → ∞` at the fixed field cardinality `q`.
-/

open Filter Asymptotics

public section

namespace BerlekampCZ

/-- Exercise 20.6.4 (1): at a fixed field cardinality `q ≥ 2`, the Berlekamp bound
`ℓ^3 + ℓ^2 len (ℓ) len (q)` of Theorem 20.12 is dominated by the Cantor–Zassenhaus expected
operation count bound `ℓ^3 len (q)`, so Berlekamp's algorithm is faster in the chapter's bound
comparison (a comparison of the two bounds as `ℓ → ∞`, not a pointwise inequality). -/
theorem berlekamp_isBigO_cz {q : ℕ} (hq : 2 ≤ q) :
    fixedQIsBigO q berlekampCost czCost := sorry

/-- Exercise 20.6.4 (1), explicit constant: for `q ≥ 2` there is a constant `C` such that the
Berlekamp bound is eventually at most `C` times the Cantor–Zassenhaus bound `ℓ^3 len (q)`. -/
theorem berlekamp_isBigO_cz_isBigOWith {q : ℕ} (hq : 2 ≤ q) :
    fixedQIsBigOWith q berlekampCost czCost := sorry

/-- Growth of the speed advantage: for a fixed positive degree `ℓ`, the ratio of the Berlekamp
bound to the Cantor–Zassenhaus bound `ℓ^3 len (q)` is `1 / len (q) + len (ℓ) / ℓ`, whose limit as
the field cardinality `q` grows is `len (ℓ) / ℓ`; this quantifies "the speed advantage of
Berlekamp's algorithm grows as `q` gets large". -/
theorem berlekamp_cz_bound_ratio {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Tendsto
        (fun q : ℕ ↦ berlekampCost ℓ q / czCost ℓ q)
        atTop (nhds ((Nat.size ℓ : ℝ) / (ℓ : ℝ))) := sorry

/-- Exercise 20.6.4 (2): Berlekamp's algorithm "requires space for `Θ (ℓ^2)` elements of `F`",
upper bound: its space usage is `O (ℓ^2)`. -/
theorem berlekampSpace_isBigO_sq :
    berlekampSpace =O[atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2 := sorry

/-- Exercise 20.6.4 (2): Berlekamp's algorithm "requires space for `Θ (ℓ^2)` elements of `F`",
matching lower bound: a positive constant `c` with `c · ℓ^2 ≤ berlekampSpace ℓ` for all `ℓ`. -/
theorem berlekampSpace_isBigOmega_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, c * (ℓ : ℝ) ^ 2 ≤ berlekampSpace ℓ := sorry

/-- Exercise 20.6.4 (3): "the Cantor–Zassenhaus algorithm requires space for only `O (ℓ)`
elements of `F`". -/
theorem czSpace_isBigO_ell : czSpace =O[atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) := sorry

/-- Exercise 20.6.4 (4), operation count: the Cantor–Zassenhaus variant of Exercise 20.13 "uses
`O (ℓ^3 + ℓ^2 len (q))` operations in `F`", i.e. at fixed `q ≥ 2` its operation count
`czVariantCost` is `O` of the bound `ℓ^3 + ℓ^2 len (q)` appearing in the source. -/
theorem czVariant_isBigO_cost {q : ℕ} (hq : 2 ≤ q) :
    fixedQIsBigO q czVariantCost czVariantCost := sorry

/-- Exercise 20.6.4 (4), comparison with Berlekamp: the Cantor–Zassenhaus variant's operation
count `ℓ^3 + ℓ^2 len (q)` is dominated by the Berlekamp bound `ℓ^3 + ℓ^2 len (ℓ) len (q)` at fixed
`q ≥ 2`, both being `O (ℓ^3)`. -/
theorem czVariant_isBigO_berlekamp {q : ℕ} (hq : 2 ≤ q) :
    fixedQIsBigO q czVariantCost berlekampCost := sorry

/-- Exercise 20.6.4 (4), space: the Cantor–Zassenhaus variant uses "space for only `O (ℓ^1.5)`
elements of `F`", written as `O (ℓ · sqrt ℓ)`. -/
theorem czVariantSpace_isBigO_sqrt :
    czVariantSpace =O[atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) * Real.sqrt (ℓ : ℝ) := sorry

end BerlekampCZ


/-! The arithmetic comparisons above refer to the stated budgets. These
owners tie those budgets to the actual programs and reachable stores. -/
#check ANTLocal.Ch20.Berlekamp.matrix_berlekamp_space
#check ANTLocal.Ch20.Berlekamp.cantor_zassenhaus_linear_space
#check ANTLocal.Ch20.Berlekamp.cantor_zassenhaus_variant_bound
