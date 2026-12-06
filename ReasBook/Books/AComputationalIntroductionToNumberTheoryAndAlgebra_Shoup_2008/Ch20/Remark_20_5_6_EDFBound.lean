/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The quick-and-dirty expected running-time bound for Algorithm EDF

This module is the reusable foundation for `Ch20/Remark_20_5_6.lean` (source Remark 20.5.6, the
paragraph preceding Theorem 20.7 in §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus
algorithm"). The source analyses Algorithm EDF on a monic `f ∈ F[X]` of degree `ℓ > 0` that is the
product of `r := ℓ / k` distinct monic irreducibles, each of degree `k`, and derives a
"quick-and-dirty" upper bound on the expected number of operations in `F`.

The two deterministic quantities the bound rests on are owned here:

* `mkCost k d lenq` — the number of operations in `F` used to compute
  `Mₖ (α) = rep (Σ_{j<k} α^{2^j})` for a given partial factor `h` and `α ∈ F[X]/(h)`, where
  `d = deg h` and `lenq` is the bit length of `q = |F|`: the source's `O (k · deg (h)² · len (q))`.
* `iterationCost k lenq H deg` — `k · len (q) · Σ_{h ∈ H} deg (h)²`, the per-main-loop-iteration
  operation count of Algorithm EDF, summed over the current partial factorizations `h ∈ H`. The
  source's inequality `Σ_{h ∈ H} deg (h)² ≤ (Σ_{h ∈ H} deg h)² = ℓ²` (`deg h ≥ 0`) then bounds it by
  `k · ℓ² · len (q)`; `iterationCost_le` records that step, taking the identity
  `Σ_{h ∈ H} deg h = ℓ` as a hypothesis for a partial factorization of the degree-`ℓ` input `f`.

The random quantity `S = Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²` and the loop length `L` of the Theorem 20.7
analysis live in the sibling foundation `Ch20/Exercise_20_5_3_StepCount`; the counting data
`splitCount r = r - 1` (the algorithm stops after the `r - 1`-st nontrivial split) and the explicit
sharp-budget surface `quickDirtyOps` are owned here.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- The number of operations in `F` used to compute `Mₖ (α)` for `α ∈ F[X]/(h)`, where `h` has
degree `d` and `lenq` is the bit length of `q = |F|`. This is the source's per-`h` cost
`O (k · deg (h)² · len (q))` written with the concrete constant `1`, i.e. `k · d² · len (q)`
operations. -/
def mkCost (k d lenq : ℕ) : ℕ :=
  k * d ^ 2 * lenq

/-- The total degree `Σ_{h ∈ H} deg (h)` of a partial factorization `H` of `f`, where `deg` returns
the degree of a partial factor. For a partial factorization of the degree-`ℓ` input `f` this is
`ℓ`, the identity supplied as a hypothesis to `iterationCost_le`. -/
def totalDegree (H : Finset ℕ) (deg : ℕ → ℝ) : ℝ :=
  H.sum deg

/-- The per-main-loop-iteration operation count of Algorithm EDF:
`k · len (q) · Σ_{h ∈ H} deg (h)²`, the sum of the per-`h` costs `k · deg (h)² · len (q)`
over the current partial factorizations
`h ∈ H`. This is the source's "the number of operations in `F` performed in each iteration of the
main loop is at most a constant times `k · len (q) · Σ_{h ∈ H} deg (h)²`". -/
def iterationCost (k lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ) : ℝ :=
  (k : ℝ) * (lenq : ℝ) * ∑ h ∈ H, (deg h) ^ 2

/-- The number `r - 1` of nontrivial splits performed by Algorithm EDF before it terminates (the
source's "the algorithm finishes after getting `r - 1` non-trivial splits"), where `r := ℓ / k` is
the number of distinct monic irreducible factors of `f`. -/
def splitCount (r : ℕ) : ℕ :=
  r - 1

/-- The explicit quick-and-dirty bound `r · k · ℓ² · len (q)` on the total expected number of
operations in `F` performed by Algorithm EDF, i.e. the source's `O (r k ℓ² len (q))` written with
the running-time factors `r` (splits), `k` (`deg Mₖ`), `ℓ²` (the squared total degree), and
`len (q)` (the bit length of `q = |F|`). -/
def quickDirtyOps (r k ℓ lenq : ℕ) : ℝ :=
  (r : ℝ) * (k : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)

/-- The source's key inequality `Σ_{h ∈ H} deg (h)² ≤ (Σ_{h ∈ H} deg h)²` for nonnegative degrees,
which turns the per-iteration sum of squares into the square of the total degree: it is
mathlib's `Finset.sum_sq_le_sq_sum_of_nonneg` applied to the degrees `deg (h) ≥ 0`. -/
theorem sum_deg_sq_le_sq_sum_deg (H : Finset ℕ) (deg : ℕ → ℝ) (hdeg : ∀ h ∈ H, 0 ≤ deg h) :
    ∑ h ∈ H, (deg h) ^ 2 ≤ (∑ h ∈ H, deg h) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg hdeg

/-- The source's per-iteration bound `k · len (q) · Σ_{h ∈ H} deg (h)² ≤ k · ℓ² · len (q)`: the
per-iteration operation count `iterationCost` is at most `k · len (q)` times the squared total
degree `(totalDegree H deg)²`, and this is `k · ℓ² · len (q)` once the partial-factorization
identity `Σ_{h ∈ H} deg h = ℓ` is substituted. -/
theorem iterationCost_le (k lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ) (ℓ : ℝ)
    (hdeg : ∀ h ∈ H, 0 ≤ deg h) (hℓ : totalDegree H deg = ℓ) :
    iterationCost k lenq H deg ≤ (k : ℝ) * (lenq : ℝ) * ℓ ^ 2 :=
  sorry

/-- The arithmetic bridge `(r : ℝ) * (k : ℝ) ≤ (ℓ : ℝ)` from the equal-degree rank inequality
`r * k ≤ ℓ`, used to turn the quick-and-dirty bound `r k ℓ² len (q)` into `ℓ³ len (q)`. -/
theorem rank_mul_le (r k ℓ : ℕ) (h : r * k ≤ ℓ) :
    (r : ℝ) * (k : ℝ) ≤ (ℓ : ℝ) :=
  sorry

end EdFComplexity
