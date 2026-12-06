/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Remark 18.4.6: the one-step update of the Horner-like scheme

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Remark 18.4.6.

Remark 18.4.4 determines the "just in time" pairing `g ⋆ Ψ` as the Horner-like scheme
`ν ← 0`; then for `j ← k` down to `0` do `ν ← τ(ν) + a_j • β`, where `g = ∑_{j≤k} a_j X^j`.
Remark 18.4.6 isolates the single loop body `v ← τ(v) + a_j • β` of that scheme.

This module owns the reusable update map `hornerStep τ β a`: the running value `v` is
sent to `τ v + a • β` for a fixed coefficient `a`. The scheme of Remark 18.4.4 is the
`List.foldr` of this update over the coefficient index range of `g`.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- The loop body `v ← τ(v) + a • β` of the Horner-like "just in time" scheme for the
pairing `g ⋆ Ψ` in Algorithm MP, for a fixed coefficient `a` (the coefficient `a_j` of the
source) and current accumulator `v`. Each application performs one evaluation of `τ` and
adds the contribution `a • β`. -/
def hornerStep (τ : V →ₗ[K] V) (β : V) (a : K) (v : V) : V := τ v + a • β

/-- Unfolding lemma for `hornerStep`: the update `v ↦ τ(v) + a • β` is the linear part
`τ` applied to the accumulator plus the fixed contribution `a • β`. -/
theorem hornerStep_def (τ : V →ₗ[K] V) (β : V) (a : K) (v : V) :
    hornerStep τ β a v = τ v + a • β :=
  sorry

end GeneratingPolynomial

end
