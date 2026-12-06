/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_6_EDFBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_12

/-!
# The per-main-loop-iteration cost of Algorithm B2's Stage 2 (Berlekamp)

Reusable foundation for `Ch20/Proposition_20_6_2.lean` (source Proposition 20.6.2, §20.5
"Factoring polynomials: Berlekamp's algorithm", subsection "Stage 2: Splitting with a basis for
`B`"). The passage is the quick-and-dirty running-time paragraph of Algorithm B2's Stage 2, the
analogue of the Algorithm EDF analysis of `Ch20/Remark_20_5_6_EDFBound`:

* generating `g := c₁ g₁ + ⋯ + c_r g_r` in each loop iteration costs `O (r ℓ)` operations in `F`;
* for a given partial factor `h`, computing `β := [g]_h ∈ F[X]/(h)` costs `O (ℓ deg (h))`
  operations in `F`, and computing `M₁ (β)` costs `O (deg (h)² len (q))` operations in `F`.

Hence the number of operations in `F` performed in each iteration of the main loop is at most a
constant times `r ℓ + ℓ Σ_{h ∈ H} deg (h) + len (q) Σ_{h ∈ H} deg (h)²`, which is at most
`2 ℓ² + len (q) (Σ_{h ∈ H} deg (h))² = O (ℓ² len (q))`.

The three source ingredients are owned here as concrete `ℕ`-valued cost owners — `generatorCost`
for the `r ℓ` generation step, `reductionCost` for the `ℓ deg (h)` reduction step, and the reused
`EdFComplexity.mkCost 1 (deg h) lenq = deg (h)² len (q)` of `Ch20.Remark_20_5_6_EDFBound` for the
`M₁ (β)` step — bundled by the structure `B2IterCost`, with the aggregate `perIterTotal` and the
per-iteration step `perIterTotal_le` and its `O (ℓ² len (q))` asymptotic `perIterTotal_isBigO`. The
latter bridges to the existing per-iteration asymptotic owner
`EdFComplexity.iterationCost_isBigO` of `Ch20.Proposition_20_5_12` rather than introducing a second
asymptotic owner. The source works over the Berlekamp subalgebra `B ⊆ F[X]/(f)` with `H` the
current collection of partial factors of the monic square-free input `f` of degree `ℓ`; the
cost arithmetic below abstracts `ℓ`, `r`, the field-size logarithm `lenq`, and the partial-factor
degrees `deg`, matching the existing Ch20 cost-module style.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- The number of operations in `F` used to generate the Berlekamp combination
`g := c₁ g₁ + ⋯ + c_r g_r` in one iteration of Algorithm B2's main loop, where `r` is the number of
distinct irreducible factors of the input `f` and `ℓ = deg f`: `r · ℓ` operations. This is the
source's "the cost of generating `g` in each loop iteration is `O (r ℓ)` operations in `F`" written
with the concrete leading constant `1`. -/
def generatorCost (r ℓ : ℕ) : ℕ :=
  r * ℓ

/-- The defining formula of the generator cost: `generatorCost r ℓ = r * ℓ`. -/
theorem generatorCost_def (r ℓ : ℕ) : generatorCost r ℓ = r * ℓ :=
  sorry

/-- Nonnegativity of the generator cost in `F`. -/
theorem generatorCost_nonneg (r ℓ : ℕ) : 0 ≤ generatorCost r ℓ :=
  Nat.zero_le _

/-- The number of operations in `F` used to compute the residue `β := [g]_h ∈ F[X]/(h)` for a
partial factor `h` of degree `d`, where `ℓ = deg f`: `ℓ · d` operations. This is the source's "the
cost of computing `β := [g]_h ∈ F[X]/(h)` is `O (ℓ deg (h))` operations in `F`" written with the
concrete leading constant `1` and `d = deg (h)`. -/
def reductionCost (ℓ d : ℕ) : ℕ :=
  ℓ * d

/-- The defining formula of the reduction cost: `reductionCost ℓ d = ℓ * d`. -/
theorem reductionCost_def (ℓ d : ℕ) : reductionCost ℓ d = ℓ * d :=
  sorry

/-- Nonnegativity of the reduction cost in `F`. -/
theorem reductionCost_nonneg (ℓ d : ℕ) : 0 ≤ reductionCost ℓ d :=
  Nat.zero_le _

/-- The three concrete per-main-loop-iteration cost ingredients of Algorithm B2's Stage 2, for the
monic square-free input `f` of degree `ℓ` with `r` distinct irreducible factors and partial
factorization `H` of degrees `deg`:

* `generator` — the cost `r ℓ` of generating `g` (`generatorCost`);
* `reduction h` — the cost `ℓ · deg (h)` of computing `β := [g]_h` (`reductionCost`);
* `mOne h` — the cost `deg (h)² · len (q)` of computing `M₁ (β)` (`mkCost 1 (deg h) lenq`).

The fields `generator_eq`, `reduction_eq`, and `mOne_eq` record that the stored counts are exactly
these source formulas, so downstream Stage-2 cost proofs can project the individual ingredients.
-/
structure B2IterCost (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ) where
  /-- The cost `r ℓ` of generating `g := c₁ g₁ + ⋯ + c_r g_r` in one loop iteration. -/
  generator : ℕ
  /-- The cost `ℓ · deg (h)` of computing `β := [g]_h ∈ F[X]/(h)` for a partial factor `h`. -/
  reduction : ℕ → ℕ
  /-- The cost `deg (h)² · len (q)` of computing `M₁ (β)` for a partial factor `h`. -/
  mOne : ℕ → ℕ
  /-- `generator` is the source generator cost `r ℓ`. -/
  generator_eq : generator = generatorCost r ℓ
  /-- `reduction h` is the source reduction cost `ℓ · deg (h)`. -/
  reduction_eq : ∀ h ∈ H, reduction h = reductionCost ℓ (deg h)
  /-- `mOne h` is the source `M₁ (β)` cost `deg (h)² · len (q)`. -/
  mOne_eq : ∀ h ∈ H, mOne h = mkCost 1 (deg h) lenq

/-- The companion constructor `B2IterCost.ofCosts` builds the per-iteration cost bundle from the
three source operation counts `generator`, `reduction`, and `mOne`, with the defining equations of
`generatorCost`, `reductionCost`, and `mkCost 1 · lenq` supplied as the required source-cost
identities. -/
def B2IterCost.ofCosts (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ)
    (generator : ℕ) (reduction mOne : ℕ → ℕ)
    (hgen : generator = generatorCost r ℓ)
    (hred : ∀ h ∈ H, reduction h = reductionCost ℓ (deg h))
    (hmOne : ∀ h ∈ H, mOne h = mkCost 1 (deg h) lenq) :
    B2IterCost r ℓ lenq H deg :=
  ⟨generator, reduction, mOne, hgen, hred, hmOne⟩

/-- The source's total-degree term `Σ_{h ∈ H} deg (h)` over the current partial-factorization
degrees `deg`, the coefficient of `ℓ` in the per-iteration operation count. -/
def perIterDegSum (H : Finset ℕ) (deg : ℕ → ℕ) : ℕ :=
  ∑ h ∈ H, deg h

/-- The defining formula of the per-iteration degree sum: `perIterDegSum H deg = ∑ h ∈ H, deg h`. -/
theorem perIterDegSum_def (H : Finset ℕ) (deg : ℕ → ℕ) :
    perIterDegSum H deg = ∑ h ∈ H, deg h :=
  sorry

/-- The source's per-main-loop-iteration operation count of Algorithm B2's Stage 2 as a concrete
`ℕ`-valued total: the generator cost `r ℓ` plus the sum over the partial factors
`h ∈ H` of the reduction cost `ℓ · deg (h)` and the `M₁` cost `deg (h)² · len (q)`, i.e.
`r ℓ + Σ_{h ∈ H} (ℓ · deg (h) + deg (h)² · len (q))`. This is the left-hand side of the source's
per-iteration estimate. -/
def perIterTotal (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ) : ℕ :=
  generatorCost r ℓ + ∑ h ∈ H, (reductionCost ℓ (deg h) + mkCost 1 (deg h) lenq)

/-- The defining formula of the per-iteration operation count:
`perIterTotal r ℓ lenq H deg
  = generatorCost r ℓ + ∑ h ∈ H, (reductionCost ℓ (deg h) + mkCost 1 (deg h) lenq)`. -/
theorem perIterTotal_def (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ) :
    perIterTotal r ℓ lenq H deg
      = generatorCost r ℓ + ∑ h ∈ H, (reductionCost ℓ (deg h) + mkCost 1 (deg h) lenq) :=
  sorry

/-- The reusable per-iteration bound behind Proposition 20.6.2 (1) (source: "the number of
operations in `F` performed in each iteration of the main loop is at most a constant times
`r ℓ + ℓ Σ_{h ∈ H} deg (h) + len (q) Σ_{h ∈ H} deg (h)²
≤ 2 ℓ² + len (q) (Σ_{h ∈ H} deg (h))²`"): the concrete per-iteration operation count
`perIterTotal r ℓ lenq H deg` is at most `2 ℓ² + len (q) · (Σ_{h ∈ H} deg (h))²`. The hypotheses
`hrl : r ≤ ℓ`, `hcard : H.card ≤ r` (the current partial factorization `H` is drawn from the `r`
distinct irreducible factors, each of positive degree) and `hdegsum : Σ_{h ∈ H} deg (h) ≤ ℓ` (the
partial factors have total degree at most `deg f = ℓ`) supply the source absorption
`r ℓ + ℓ Σ_{h ∈ H} deg (h) ≤ 2 ℓ²`; the sum-of-squares step is
`EdFComplexity.sum_deg_sq_le_sq_sum_deg` of `Ch20.Remark_20_5_6_EDFBound`. The source condition
`r ≤ ℓ` holds because `f` has degree `ℓ` and each of its `r` distinct irreducible factors has
positive degree. -/
theorem perIterTotal_bound (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ)
    (hrl : r ≤ ℓ) (hcard : H.card ≤ r) (hdegsum : perIterDegSum H deg ≤ ℓ) :
    perIterTotal r ℓ lenq H deg ≤ 2 * ℓ ^ 2 + lenq * (perIterDegSum H deg) ^ 2 :=
  sorry

/-- The reusable per-iteration asymptotic behind Proposition 20.6.2 (2) (source:
"`= O (ℓ² len (q))`"): the per-iteration operation count `perIterTotal r ℓ lenq H deg` of
Algorithm B2's Stage 2, viewed as a function of the field-size logarithm `lenq` as `lenq → ∞` with
the degree `ℓ`, the number `r` of distinct irreducible factors, and the partial-factor data `H`,
`deg` held fixed, is `=O[atTop]` of `len (q)`; here `lenq` is the field-size constant `len (q)`,
which is the bit length of `q = |F|` and hence satisfies the intrinsic side condition
`hlenq : 1 ≤ lenq`. This is the source's asymptotic reading of clause (1) and the Stage-2
per-iteration bound consumed by the Stage-2 cost owner `EdFComplexity.b2ExpectedOps` of
`Ch20.Theorem_20_6_4_Stage2Cost`; it is the B2 counterpart of the Algorithm EDF per-iteration
asymptotic `EdFComplexity.iterationCost_isBigO` (`Ch20.Proposition_20_5_12`), and grows the same
variable `lenq`. The per-iteration total is `(r ℓ + ℓ Σ_{h ∈ H} deg (h)) + len (q) · Σ_{h ∈ H}
deg (h)²`, so with `r`, `ℓ`, `H`, `deg` fixed it is the fixed coefficient `Σ_{h ∈ H} deg (h)²`
times `len (q)` up to a bounded term; the source side conditions `hrl : r ≤ ℓ`,
`hcard : H.card ≤ r`, and `hdegsum : Σ_{h ∈ H} deg (h) ≤ ℓ` control that bound constant. -/
theorem perIterTotal_bound_isBigO (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ)
    (hrl : r ≤ ℓ) (hcard : H.card ≤ r) (hdegsum : perIterDegSum H deg ≤ ℓ) (hlenq : 1 ≤ lenq) :
    (fun lenq : ℕ ↦ (perIterTotal r ℓ lenq H deg : ℝ)) =O[Filter.atTop]
      (fun lenq : ℕ ↦ (lenq : ℝ)) :=
  sorry

end EdFComplexity
