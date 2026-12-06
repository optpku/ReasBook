/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_6_HornerStep
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Exercise 18.4.2: the Horner-like pairing scheme of Algorithm MP

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Exercise 18.4.2 (see the discussion preceding it).

In the test at the bottom of the main loop of Algorithm MP, for
`g = ∑_{j=0}^{k} a_j X^j` one computes `ν := g ⋆ Ψ ∈ V` by the Horner-like scheme
`ν ← 0`; then for `j ← k` down to `0` do `ν ← τ(ν) + a_j • β`, where `β = α_0` is the
initial vector of the sequence `Ψ` and `τ` is its generating endomorphism.

Remark 18.4.4 already owns the variant indexed by the polynomial `g` itself
(`hornerScheme τ β g`, over `j ≤ g.natDegree`). This exercise is the explicit finite form
with an arbitrary length `k + 1` and coefficient vector `a : Fin (k + 1) → K`; it is the
`List.foldr` of the loop body `hornerStep τ β (a j)` over `j = k, …, 0`. The companion
theorems record the mathematical content used downstream: the scheme computes
`τ(ν) + a_k • β` after one step on an empty tail, and it computes the direct sum
`∑_{j≤k} a_j • (τ^j β) = (aeval τ g) • β`.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Exercise 18.4.2: the value of the Horner-like scheme for the length-`k + 1` coefficient
list `a`, run from `j = k` down to `j = 0` starting from `ν ← 0`:
`a k ↦ τ(a k • β) + a (k-1) • β ↦ … ↦ τ(·) + a_0 • β`. Concretely it is the right fold of
the loop body `hornerStep τ β (a j)` over the index list `[0, 1, …, k]`. -/
noncomputable def hornerPairing (τ : V →ₗ[K] V) (β : V) {k : ℕ} (a : Fin (k + 1) → K) : V :=
  (List.finRange (k + 1)).foldr (fun j acc ↦ hornerStep τ β (a j) acc) 0

/-- Exercise 18.4.2: the polynomial with coefficients `a` over `j = 0, …, k`, i.e. the source's
`g = ∑_{j=0}^{k} a_j X^j`. -/
noncomputable def polynomialOfCoeffs {k : ℕ} (a : Fin (k + 1) → K) : K[X] :=
  ∑ j : Fin (k + 1), C (a j) * X ^ (j : ℕ)

/-- Exercise 18.4.2 (1): one pass of the loop body on the last coefficient, `k`:
starting from `ν ← 0`, the first execution `ν ← τ(ν) + a_k • β` gives `a_k • β`. -/
theorem hornerPairing_apply_last (τ : V →ₗ[K] V) (β : V) {k : ℕ} (a : Fin (k + 1) → K) :
    hornerPairing τ β a
      = (List.finRange k).foldr
          (fun (j : Fin k) acc ↦ hornerStep τ β
            (a ⟨(j : ℕ), Nat.lt_succ_of_lt j.2⟩) acc)
          (a ⟨k, Nat.lt_succ_self k⟩ • β) :=
  sorry

/-- Exercise 18.4.2 (2): correctness of the scheme — the value accumulated by the loop
`ν ← 0`; `ν ← τ(ν) + a_j • β` for `j = k` down to `0` is the warehouse pairing
`g ⋆ Ψ = ∑_{j≤k} a_j • (τ^j β) = (aeval τ g) • β`, where `g = polynomialOfCoeffs a` and
`τ^j β` is the sequence term `α_j = τ^j(β)`. -/
theorem hornerPairing_eq_aeval (τ : V →ₗ[K] V) (β : V) {k : ℕ} (a : Fin (k + 1) → K) :
    hornerPairing τ β a = (aeval τ (polynomialOfCoeffs a)) • β :=
  sorry

/-- Exercise 18.4.2 (3): the direct-sum form of the pairing computed by the scheme,
`∑_{j≤k} a_j • (τ^j β)`, the zero-set of the source's `τ(ν) + a_j • β` loop. -/
theorem hornerPairing_eq_sum (τ : V →ₗ[K] V) (β : V) {k : ℕ} (a : Fin (k + 1) → K) :
    hornerPairing τ β a
      = ∑ j : Fin (k + 1), a j • (τ ^ (j : ℕ)) β :=
  sorry

end GeneratingPolynomial

end
