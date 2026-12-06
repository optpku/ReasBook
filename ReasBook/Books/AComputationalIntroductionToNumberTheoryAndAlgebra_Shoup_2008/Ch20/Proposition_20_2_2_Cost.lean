/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_2_OperationCost
public import Mathlib.Data.Nat.Size

/-!
# Complete worst-case operation budget for the §20.2 minimal-polynomial algorithm

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.2,
`Proposition 20.2.2`): the successive `q`-th powering computation of the conjugates of an
element `α` of an extension `E/F` with `[E : F] ≤ ℓ` and `q = #F` uses `O(k · ℓ² · len q)`
operations in `F`, where `k := deg(minpoly_F α) ≤ ℓ` is the number of powering steps. A
reasonable implementation additionally performs `O(k · ℓ²)` operations in `F` to multiply the
conjugate terms into the characteristic polynomial and `O(ℓ)` operations to recover its
coefficients in `F`, so the complete algorithm costs `O(k · ℓ² · len q)` and, in the worst case
`k = ℓ`, at most `O(ℓ³ · len q)` operations in `F`.

`productRecoveryCost` carries the `ℓ² + ℓ` allowance for these two stages and
`minpolyCost` adds it to `MinpolyFrobenius.sourceConjugateCost`, giving a concrete,
non-Prop worst-case budget. The informal comparison with the §18.5 algorithm is not
formalized. `len q = Nat.size q` is the binary length throughout this chapter.
-/

public section

open Filter Asymptotics

namespace MinpolyFrobenius

/-- The `F`-operation modeling allowance for the post-scan stages of the §20.2 algorithm:
assembling the conjugates into the characteristic polynomial over `F` costs `O(k · ℓ²)` with
`k ≤ ℓ`, and recovering the minimal polynomial coefficients costs `O(ℓ)`; the `ℓ² + ℓ` budget
covers both in the worst case `k = ℓ`. This is a worst-case budget, not an exact count. -/
def productRecoveryCost (ell : ℕ) : ℕ :=
  ell ^ 2 + ell

/-- The concrete worst-case operation count in `F` of the complete §20.2 minimal-polynomial
algorithm: the conjugate computation `sourceConjugateCost ℓ q k` plus the
`productRecoveryCost ℓ` allowance for the post-scan stages. -/
def minpolyCost (ell q k : ℕ) : ℕ :=
  sourceConjugateCost ell q k + productRecoveryCost ell

/-- The defining formula of `productRecoveryCost`. -/
theorem productRecoveryCost_def (ell : ℕ) :
    productRecoveryCost ell = ell ^ 2 + ell :=
  sorry

/-- The defining formula of `minpolyCost` as an explicit sum. -/
theorem minpolyCost_def (ell q k : ℕ) :
    minpolyCost ell q k = k * ell ^ 2 * q.size + (ell ^ 2 + ell) :=
  sorry

/-- With `q = #F` fixed and `len q ≥ 1` (so `q` is not the trivial field size `0` or `1`),
the complete cost `minpolyCost ℓ (#F) k` is `O(k · ℓ² · len q + ℓ² + ℓ)` in the scan length
`k`; the bound is the modeled budget `sourceConjugateCost` plus the post-scan allowance,
not an exact operation count of a specified implementation. -/
theorem minpolyCost_isBigO (ell q : ℕ) (hq : 0 < q.size) :
    (fun k : ℕ ↦ (minpolyCost ell q k : ℝ)) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) * (ell : ℝ) ^ 2 * (q.size : ℝ) + (ell : ℝ) ^ 2 + (ell : ℝ)) :=
  sorry

/-- Worst case of `minpolyCost`: substituting the maximal scan length `k = ℓ` from the source's
`k ≤ ℓ` scan bound, the complete algorithm uses `O(ℓ³ · len (#F))` operations in `F`, provided
`len (#F) ≥ 1` (`q` not the trivial field size `0` or `1`). The `ℓ² + ℓ` post-scan allowance is
a modeling budget absorbed into `ℓ³ · len (#F)` for `len (#F) ≥ 1`, not an exact stage count. -/
theorem worstCase_minpolyCost_isBigO (ell q : ℕ) (hq : 0 < q.size) :
    (fun ell : ℕ ↦ (minpolyCost ell q ell : ℝ)) =O[atTop]
      (fun ell : ℕ ↦ (ell : ℝ) ^ 3 * (q.size : ℝ)) :=
  sorry

end MinpolyFrobenius

end
