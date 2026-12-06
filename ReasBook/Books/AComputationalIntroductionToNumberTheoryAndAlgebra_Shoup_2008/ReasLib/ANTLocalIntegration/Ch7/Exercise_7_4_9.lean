/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_9

/-!
# Exercise 7.4.9: a multivariate zero-count bound

Shoup, §7.2.4 "Multi-variate polynomials" (printed as Exercise 7.24): over an integral
domain `D`, a polynomial `g ∈ D[X₁,…,Xₙ]` of total degree `k ≥ 0` vanishes at at most
`k |S|^(n-1)` points of `S ×n` for every finite nonempty `S ⊆ D`. This generalizes
Theorem 7.4.6 (the one-variable case).

The tuple set `S ×n` is `Fintype.piFinset (fun _ : Fin n ↦ S)`, and `g(x₁,…,xₙ)` is the
canonical `MvPolynomial.eval` and, through the bridge `exercise_7_4_9_evalAt`, the project
evaluation `Ch7.evalAt` of Definition 7.4.9.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open MvPolynomial

/-- Exercise 7.4.9. Let `D` be an integral domain and let `g ∈ D[X₁,…,Xₙ]` be nonzero with
`totalDegree g = k`, and `S : Finset D` finite and nonempty. Then the number of tuples
`(x₁,…,xₙ) ∈ S ×n` with `g(x₁,…,xₙ) = 0` is at most `k |S|^(n-1)`; in particular a
nonzero constant `g` has no zero in `S ×n`. -/
theorem exercise_7_4_9 {D : Type u} [CommRing D] [IsDomain D] [DecidableEq D]
    {n k : ℕ} {g : MvPolynomial (Fin n) D} {S : Finset D}
    (hdeg : MvPolynomial.totalDegree g = k) (hg : g ≠ 0) (hS : S.Nonempty) :
    ({x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) | MvPolynomial.eval x g = 0}.card ≤
      k * S.card ^ (n - 1)) :=
  sorry

/-- Exercise 7.4.9. Under the hypotheses of the source exercise, the number of tuples
`(x₁,…,xₙ) ∈ S ×n` at which `g` vanishes, with vanishing expressed through the project
evaluation `Ch7.evalAt` of Definition 7.4.9 (i.e. `g(x₁,…,xₙ) = 0`), is at most
`k |S|^(n-1)`. The coefficients are transported into `↥(⊤ : Subring D)` by
`MvPolynomial.mapEquiv`. -/
theorem exercise_7_4_9_evalAt {D : Type u} [CommRing D] [IsDomain D] [DecidableEq D]
    {n k : ℕ} {g : MvPolynomial (Fin n) D} {S : Finset D}
    (hdeg : MvPolynomial.totalDegree g = k) (hg : g ≠ 0) (hS : S.Nonempty) :
    ({x ∈ Fintype.piFinset (fun _ : Fin n ↦ S) |
        Ch7.evalAt (⊤ : Subring D) (fun i ↦ (x i : D))
          (MvPolynomial.mapEquiv (Fin n) Subring.topEquiv.symm g) = 0}.card ≤
      k * S.card ^ (n - 1)) :=
  sorry

/-- Definition 7.4.9 bridge: for a tuple `x : Fin n → D`, the project evaluation
`Ch7.evalAt (⊤ : Subring D) x g` of `g : MvPolynomial (Fin n) D`, with coefficients moved into
`↥(⊤ : Subring D)` by the canonical coefficient map `MvPolynomial.mapEquiv`, vanishes exactly
when the canonical multivariate evaluation `MvPolynomial.eval x g` vanishes. -/
theorem evalAt_zero_iff {D : Type u} [CommRing D] {n : ℕ} (x : Fin n → D)
    (g : MvPolynomial (Fin n) D) :
    Ch7.evalAt (⊤ : Subring D) (fun i ↦ (x i : D))
        (MvPolynomial.mapEquiv (Fin n) Subring.topEquiv.symm g) = 0 ↔
      MvPolynomial.eval x g = 0 :=
  sorry

end Ch7

end
