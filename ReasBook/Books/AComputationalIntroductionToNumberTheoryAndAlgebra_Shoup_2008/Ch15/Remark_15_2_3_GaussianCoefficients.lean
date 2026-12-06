/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_2_2_Assembled
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_2_3_ExponentCosets

/-!
# Gaussian-elimination coefficients of the second stage of Algorithm SEDL

Shoup, §15.2, Remark 15.2.3. The second stage of Algorithm SEDL performs Gaussian elimination over
`ZMod q` on the `k + 1` reduced relation vectors `v̄ᵢ ∈ (ZMod q)^k` and produces integer
coefficients `c₁, …, c_{k+1} ∈ {0, …, q - 1}`, not all zero, such that
`∑ᵢ cᵢ v̄ᵢ = 0`. This module owns that coefficient datum as a concrete `Type` structure with
its bound, nontriviality, and dependence conditions, and exposes the combined exponent vector
`(e₁, …, e_k) := ∑ᵢ cᵢ vᵢ` as `Ch15.sedlCombinedExponent`.
-/

open Finset

public section

namespace Ch15

variable {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- The Gaussian-elimination coefficients of Remark 15.2.3: an integer coefficient family
`c : Fin (P.k + 1) → ℤ` whose entries lie in `{0, …, q - 1}`, are not all zero, and which
satisfy the Gaussian-elimination dependence `∑ᵢ [cᵢ] • v̄ᵢ = 0` among the reduced relation
vectors `v̄ᵢ = ([eᵢ₁], …, [eᵢ_k])` in `(ZMod q)^k`. -/
structure SedlGaussianCoefficients (q : ℕ)
    (R : Fin (P.k + 1) → SedlRelation p γ α H P π) where
  /-- The coefficient family `(c₁, …, c_{k+1})` of the integer linear combination. -/
  c : Fin (P.k + 1) → ℤ
  /-- The Gaussian-elimination bound `cᵢ ∈ {0, …, q - 1}`. -/
  bound : ∀ i, 0 ≤ c i ∧ c i < q
  /-- The coefficients are not all zero. -/
  nontrivial : c ≠ 0
  /-- The defining dependence of the reduced Stage-1 relation vectors:
  `∑ᵢ [cᵢ] • v̄ᵢ = 0` in `(ZMod q)^k`. -/
  dependence_modEq : ∑ i, (c i : ZMod q) • (fun j ↦ ((R i).exp j : ZMod q)) = 0

/-- The coefficient family of a Gaussian-elimination datum. -/
def SedlGaussianCoefficients.coeff {q : ℕ}
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) : Fin (P.k + 1) → ℤ :=
  g.c

/-- Explicit construction of Gaussian-elimination coefficients from the primitive data: an
integer family `c`, its bounds, its nontriviality, and the reduced dependence
`∑ᵢ [cᵢ] • v̄ᵢ = 0` over `ZMod q`. -/
def sedlGaussianCoefficients (q : ℕ)
    (R : Fin (P.k + 1) → SedlRelation p γ α H P π) (c : Fin (P.k + 1) → ℤ)
    (hbound : ∀ i, 0 ≤ c i ∧ c i < q) (hnonzero : c ≠ 0)
    (hcover : ∑ i, (c i : ZMod q) • (fun j ↦ ((R i).exp j : ZMod q)) = 0) :
    SedlGaussianCoefficients q R :=
  ⟨c, hbound, hnonzero, hcover⟩

/-- The congruence carried by a Gaussian-elimination datum: its combined exponent vector lies in
`qℤ^k`. -/
theorem SedlGaussianCoefficients.mem_exponentCosets {q : ℕ} (hq : 0 < q) [Fact q.Prime]
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) :
    sedlCombinedExponent R g.c ∈ sedlExponentCosets (q : ℤ) P.k :=
  sorry

/-- Coordinate form of the congruence carried by `Ch15.SedlGaussianCoefficients`: for every prime
index `j`, the integer `∑ᵢ cᵢ eᵢⱼ` is divisible by `q`. -/
theorem SedlGaussianCoefficients.dependence_apply {q : ℕ} [Fact q.Prime]
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) (j : Fin P.k) :
    (q : ℤ) ∣ ∑ i, g.c i * (R i).exp j :=
  sorry

/-- Reduction modulo `q` of a Gaussian-elimination dependence: `∑ᵢ[cᵢ]_q • v̄ᵢ = 0` among the
reduced relation vectors `v̄ᵢ = ([eᵢ₁]_q, …, [eᵢ_k]_q)` in `(ZMod q)^k`. -/
theorem SedlGaussianCoefficients.dependence {q : ℕ}
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) :
    ∑ i, (g.c i : ZMod q) • (fun j ↦ ((R i).exp j : ZMod q)) = 0 :=
  g.dependence_modEq

/-- The combined exponent vector `(e₁, …, e_k) := c₁ v₁ + ⋯ + c_{k+1} v_{k+1}` attached to a
Gaussian-elimination coefficient family; it is `Ch15.sedlCombinedExponent R g.c`. -/
def SedlGaussianCoefficients.combinedExponent {q : ℕ}
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) : Fin P.k → ℤ :=
  sedlCombinedExponent R g.c

/-- Coordinate `j` of the combined exponent vector is `∑ᵢ cᵢ eᵢⱼ`. -/
theorem SedlGaussianCoefficients.combinedExponent_apply {q : ℕ}
    {R : Fin (P.k + 1) → SedlRelation p γ α H P π}
    (g : SedlGaussianCoefficients q R) (j : Fin P.k) :
    g.combinedExponent j = ∑ i, g.c i * (R i).exp j :=
  sedlCombinedExponent_apply R g.c j

end Ch15

end
