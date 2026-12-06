/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_4_Reduction
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Exercise 15.2.4: Gaussian elimination over `ℤ_q` in the second stage of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. For `i = 1, …, k + 1` let
`vᵢ = (eᵢ₁, …, eᵢ_k) ∈ ℤ^k` be Stage-1 exponent vectors, and let
`v̄ᵢ := ([eᵢ₁]_q, …, [eᵢ_k]_q)` be their images in `(ℤ_q)^k`. Since `(ℤ_q)^k` has dimension `k`
over `ℤ_q`, the `k + 1` vectors `v̄₁, …, v̄_{k+1}` are linearly dependent, and Gaussian elimination
over `ℤ_q` yields coefficients `c₁, …, c_{k+1} ∈ ℤ_q`, not all zero, with `∑ᵢ cᵢ v̄ᵢ = 0`.

The reduced vectors are `redExponent q k (e i)` and the dependence predicate is
`redCoefficientDependence q k`, both from `Ch15.Exercise_15_2_4_Reduction`. The integer
representatives `cᵢ ∈ {0, …, q - 1}` are read off as the canonical `ZMod` representatives
`ZMod.val`, and the congruence `∑ᵢ cᵢ vᵢ ∈ qℤ^k` is exposed as `exercise_15_2_4_integer_dependence`.
-/

public section

namespace Ch15

/-- Exercise 15.2.4 (1): the `k + 1` reduced exponent vectors `redExponent q k (e i)` in the
`k`-dimensional `ZMod q`-space `Fin k → ZMod q` are linearly dependent, i.e. there are coefficients
`c : Fin (k + 1) → ZMod q`, not all zero, with `∑ᵢ cᵢ • v̄ᵢ = 0`. Here `q` is prime, so that
`ZMod q` is the field `ℤ_q` of the source. The canonical coefficients `cᵢ ∈ {0, …, q - 1}` of the
source are the `ZMod.val` representatives and are stated in clause (2). -/
theorem exercise_15_2_4_dependence (k q : ℕ) (hq : q.Prime) (e : Fin (k + 1) → Fin k → ℤ) :
    ∃ c : Fin (k + 1) → ZMod q,
      redCoefficientDependence q k c (fun i ↦ redExponent q k (e i)) :=
  sorry

/-- Exercise 15.2.4 (2): the dependence from (1) has integer representatives
`cint : Fin (k + 1) → ℤ` with `0 ≤ cint i < q` and `(cint i : ZMod q) = c i`, and the
corresponding congruence `∑ᵢ cintᵢ vᵢ ∈ qℤ^k` for the integer vectors `vᵢ = (eᵢ₁, …, eᵢ_k)`, i.e.
`c₁v₁ + ⋯ + c_{k+1}v_{k+1} = q • w` for some `w : Fin k → ℤ`. The nonzero
residue condition is `c ≠ 0`, transported to the `cint` through `(cint i : ZMod q) = c i`. -/
theorem exercise_15_2_4_integer_dependence (k q : ℕ) (hq : q.Prime)
    (e : Fin (k + 1) → Fin k → ℤ) :
    ∃ (c : Fin (k + 1) → ZMod q) (cint : Fin (k + 1) → ℤ) (w : Fin k → ℤ),
      c ≠ 0 ∧
      (∀ i, 0 ≤ cint i ∧ cint i < q ∧ (cint i : ZMod q) = c i) ∧
      (∀ j, (∑ i, cint i * e i j : ℤ) = q * w j) :=
  sorry

end Ch15
