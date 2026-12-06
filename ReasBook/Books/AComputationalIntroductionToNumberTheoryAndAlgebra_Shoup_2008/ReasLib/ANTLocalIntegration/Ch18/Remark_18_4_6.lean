/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_6_HornerStep

/-!
# Remark 18.4.6: the loop body of the Horner-like scheme for `g ⋆ Ψ`

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Remark 18.4.6.

The "just in time" pairing computation of Algorithm MP, described in Remark 18.4.4, runs the
Horner-like scheme `ν ← 0`; then, for `j ← k` down to `0`, the single line

`v ← τ(v) + a_j • β`.

This item records that line as the update `hornerStep τ β (g.coeff j)`, and that the full
scheme of Remark 18.4.4 is the `List.foldr` of these updates over the coefficient range
`0 … g.natDegree`. The source's descending loop `j ← k` down to `0` corresponds to
`List.foldr` on `List.range (k + 1)`, which folds from the highest index first.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Remark 18.4.6 (1): the loop body `v ← τ(v) + a • β` for a fixed coefficient `a` is the
update `hornerStep τ β a` of the Horner-like scheme. In the scheme of Remark 18.4.4 the
coefficient is `a_j`, i.e. the update is `hornerStep τ β (g.coeff j)` applied to the current
accumulator `v`. -/
theorem remark_18_4_6_step_contribution (τ : V →ₗ[K] V) (β : V) (a : K) (v : V) :
    hornerStep τ β a v = τ v + a • β :=
  sorry

/-- Remark 18.4.6 (2): the Horner-like scheme `ν` of Remark 18.4.4 is the fold of the
one-step update of this remark. Starting from `ν ← 0` and running the loop body for
`j ← k` down to `0` with coefficients `a_j = g.coeff j` (here `k = g.natDegree`) gives
`hornerScheme τ β g`, which is `List.foldr (fun j acc ↦ hornerStep τ β (g.coeff j) acc)` over
`List.range (g.natDegree + 1)`; `List.foldr` visits the highest index `k` first, matching the
descending loop. -/
theorem remark_18_4_6_hornerScheme_eq_fold (τ : V →ₗ[K] V) (β : V) (g : K[X]) :
    hornerScheme τ β g
      = (List.range (g.natDegree + 1)).foldr (fun j acc ↦ hornerStep τ β (g.coeff j) acc) 0 :=
  sorry

end GeneratingPolynomial

end

/- Remark 18.4.6 (canonical reuse): the full Horner-like scheme whose loop body is formalized
above is `GeneratingPolynomial.hornerScheme` from Remark 18.4.4; its value is the pairing
`(aeval τ g) • β`. -/
#check GeneratingPolynomial.hornerScheme
