/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Example 16.17.6

The Gaussian integers `GaussianInt = ℤ[i] = {a + bi : a, b ∈ ℤ}` form a Euclidean
domain when equipped with the norm `N(z) = z.norm = |z|²` (via
`GaussianInt.intCast_real_norm`, `(z.norm : ℝ) = Complex.normSq (z : ℂ)`).

For `α β : GaussianInt` with `β ≠ 0`, division selects `κ = α / β` and
`ρ = α % β = α - β * κ` with `α = β * κ + ρ` and `N(ρ) < N(β)`. The source
proceeds via `α * β⁻¹ = r + si` in `ℂ` and integers `m, n` with
`|m - r| ≤ 1/2`, `|n - s| ≤ 1/2`, giving `N(δ) ≤ 1/2` and hence
`N(ρ) = N(δ) N(β) ≤ (1/2) N(β)`. The final display in the source drops the
factor `1/2`; the strict Euclidean bound `N(ρ) < N(β)` is the Euclidean condition.

All structures and the norm are the canonical mathlib owners; the declarations
below record the source's division identity and remainder bound.
-/

public section

/-- Example 16.17.6: for Gaussian integers `α, β` with `β ≠ 0`, the remainder
`ρ = α % β` of Euclidean division satisfies `N(ρ) < N(β)`, where `N` is the norm
map `N(z) = z.norm = |z|²` on `ℤ[i]`. -/
theorem gaussianInt_euclidean_remainder_lt (α β : GaussianInt) (hβ : β ≠ 0) :
    (α % β).norm < β.norm := sorry

/-- Example 16.17.6: the division-with-remainder identity for Gaussian integers,
`α = β * κ + ρ` with `κ = α / β` and `ρ = α % β`, for `β ≠ 0`. -/
theorem gaussianInt_euclidean_division (α β : GaussianInt) (hβ : β ≠ 0) :
    α = β * (α / β) + α % β := sorry

/-- Example 16.17.6: the same strict Euclidean bound expressed through the
natural-number size `natAbs` of the Gaussian norm used by the Euclidean domain
instance. -/
theorem gaussianInt_euclidean_remainder_natAbs_lt (α β : GaussianInt) (hβ : β ≠ 0) :
    (α % β).norm.natAbs < β.norm.natAbs := sorry

-- Canonical Gaussian-integer norm and Euclidean-division API.
#check @GaussianInt.norm_mod_lt
#check @GaussianInt.natAbs_norm_mod_lt
#check @GaussianInt.mod_def
#check @GaussianInt.intCast_real_norm
#check @EuclideanDomain.div_add_mod

end

/-- Gaussian quotient coordinates are the nearest integers to the components
of α/β. The resulting remainder has norm at most half the divisor norm
(printed Example 16.24, PDF p. 472). -/
public theorem gaussianInt_euclidean_division_rounding (α β : GaussianInt) (hβ : β ≠ 0) :
    let κ := α / β
    let ρ := α % β
    let z := (α : ℂ) / (β : ℂ)
    let δ := z - (κ : ℂ)
    |(κ.re : ℝ) - z.re| ≤ 1 / 2 ∧ |(κ.im : ℝ) - z.im| ≤ 1 / 2 ∧
      Complex.normSq δ ≤ 1 / 2 ∧ (ρ : ℂ) = δ * (β : ℂ) ∧
      2 * ρ.norm ≤ β.norm := sorry
