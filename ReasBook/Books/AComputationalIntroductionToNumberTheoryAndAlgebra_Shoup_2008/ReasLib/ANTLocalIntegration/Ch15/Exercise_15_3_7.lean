/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_7_Exponents
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Exercise 15.3.7: the modified second stage of Algorithm SEF

Shoup, §15.3 *An algorithm for factoring integers*. This exercise modifies Stage 2 of Algorithm
SEF to `k + 2` shifted relations (15.7),
`αᵢ² δ = π₁^{eᵢ₁} ⋯ πₖ^{eᵢₖ}`, `i = 1, …, k + 2`. For each `i` set
`vᵢ = (eᵢ₁, …, eᵢₖ, 1) ∈ ℤ^{k+1}` and let `v̄ᵢ` be its image in `(ZMod 2)^{k+1}`. Since
`(ZMod 2)^{k+1}` has dimension `k + 1` over `ℤ₂`, the `k + 2` images are linearly dependent, so
Gaussian elimination produces `c₁, …, c_{k+2} ∈ {0, 1}`, not all zero, with
`(e₁, …, e_{k+1}) := c₁ v₁ + ⋯ + c_{k+2} v_{k+2} ∈ 2ℤ^{k+1}`. Raising (15.7) to the powers `cᵢ`
and multiplying gives `α² δ^{e_{k+1}} = π₁^{e₁} ⋯ πₖ^{eₖ}` for `α := ∏ᵢ αᵢ^{cᵢ}`; since the
combined exponents are even, `β := π₁^{e₁/2} ⋯ πₖ^{eₖ/2} δ^{-e_{k+1}/2}` satisfies
`α² = β²`, so `γ := α / β` is a square root of `1` in `Zₙ*`.

Translation. The exponent vectors, their images, the dependence predicate and the combined
exponent are the reusable layer `Ch15.Exercise_15_3_7_Exponents`. The claims below are the
dependence-existence statement, the evenness display, `α² = β²`, and `γ² = 1`. The relations are
taken as explicit equality hypotheses on `αᵢ ∈ Zₙ*`, so the results apply directly to the Stage-1
witnesses `SefShiftedWitness` of `Ch15.Exercise_15_3_8_Stages`.
-/

public section

namespace Ch15

open Finset

/-- Exercise 15.3.7: the `k + 2` image vectors `v̄₁, …, v̄_{k+2}` of
`vᵢ = (eᵢ₁, …, eᵢₖ, 1)` in the `(k + 1)`-dimensional `ZMod 2`-space `Fin (k + 1) → ZMod 2`
are linearly dependent. There are binary coefficients `c₁, …, c_{k+2} ∈ {0, 1}`, not all zero,
with `∑ᵢ cᵢ v̄ᵢ = 0`. -/
theorem exercise_15_3_7_dependence (k : ℕ) (e : Fin (k + 2) → Fin k → ℕ) :
    ∃ c : Fin (k + 2) → ZMod 2, sefShiftedCoefficientDependence k c e :=
  sorry

/-- Exercise 15.3.7: the combined exponent `(e₁, …, e_{k+1}) := ∑ᵢ cᵢ vᵢ` of a dependence
`∑ᵢ cᵢ v̄ᵢ = 0` lies in `2ℤ^{k+1}`, i.e. `2 ∣ eⱼ` for every coordinate `j`. -/
theorem exercise_15_3_7_even (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ)
    (hdep : ∑ i, c i • sefShiftedExponentImage k (e i) = 0) (j : Fin (k + 1)) :
    2 ∣ sefShiftedDualExponent k c e j :=
  sorry

/-- Exercise 15.3.7, the square root: if the `k + 2` shifted relations (15.7) hold,
`∏ⱼ πⱼ^{eᵢⱼ} = αᵢ² δ` for all `i` (with `πⱼ` reducing to the prime `pⱼ` in `ZMod n`), and `c` is a
dependence `∑ᵢ cᵢ v̄ᵢ = 0`, then `α := ∏ᵢ αᵢ^{cᵢ}` and
`β := π₁^{e₁/2} ⋯ πₖ^{eₖ/2} δ^{-e_{k+1}/2}` satisfy `α² = β²`. The source's `αᵢ ∈ Zₙ*` is
encoded by `[NeZero n]`, so that `(ZMod n)ˣ` is the unit group of `ℤ/nℤ` with `n ≠ 0` as
established in this repository. -/
theorem exercise_15_3_7_alpha_sq_eq_beta_sq {n : ℕ} [NeZero n] (primes : List ℕ)
    (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ) (k : ℕ) (hk : k = primes.length)
    (αs : Fin (k + 2) → (ZMod n)ˣ)
    (e : Fin (k + 2) → Fin k → ℕ) (c : Fin (k + 2) → ZMod 2)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n))
    (hrel : ∀ i, sefShiftedBeta primes π δ
      (fun j ↦ ((e i (Fin.cast hk.symm j)) : ℤ)) 0 = αs i ^ 2 * δ)
    (hdep : ∑ i, c i • sefShiftedExponentImage k (e i) = 0) :
    sefShiftedAlpha αs c ^ 2 = sefShiftedHalfBeta primes π δ k hk c e ^ 2 :=
  sorry

/-- Exercise 15.3.7: `γ := α / β`, where `α := ∏ᵢ αᵢ^{cᵢ}` and
`β := π₁^{e₁/2} ⋯ πₖ^{eₖ/2} δ^{-e_{k+1}/2}` for the combined exponents of the dependence `c`,
is a square root of `1` in `Zₙ*`. The source's `αᵢ ∈ Zₙ*` is encoded by `[NeZero n]`. -/
theorem exercise_15_3_7_square_root {n : ℕ} [NeZero n] (primes : List ℕ)
    (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ) (k : ℕ) (hk : k = primes.length)
    (αs : Fin (k + 2) → (ZMod n)ˣ)
    (e : Fin (k + 2) → Fin k → ℕ) (c : Fin (k + 2) → ZMod 2)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n))
    (hrel : ∀ i, sefShiftedBeta primes π δ
      (fun j ↦ ((e i (Fin.cast hk.symm j)) : ℤ)) 0 = αs i ^ 2 * δ)
    (hdep : ∑ i, c i • sefShiftedExponentImage k (e i) = 0) :
    sefShiftedGamma (sefShiftedAlpha αs c) (sefShiftedHalfBeta primes π δ k hk c e) ^ 2 = 1 :=
  sorry

end Ch15

end
