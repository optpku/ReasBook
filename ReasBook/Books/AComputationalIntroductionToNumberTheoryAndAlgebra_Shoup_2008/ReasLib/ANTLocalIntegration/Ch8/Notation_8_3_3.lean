/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_3_ApplyRV

/-!
# Notation 8.3.3

If `f : S 1 × ⋯ × S n → T` is a function, then `f(X₁, …, Xₙ)` denotes the random variable that
maps `ω ∈ Ω` to `f (X₁ ω, …, Xₙ ω)`. In Lean this is `ProbabilityTheory.applyRV f X : Ω → T` for
a family `X : (i : Fin n) → Ω → S i`, characterized by the defining equation
`applyRV_def : applyRV f X ω = f (fun i ↦ X i ω)`, with companions `applyRV_eq_comp` and the
law bridge `applyRV_map`.
-/

@[expose] public section

open ProbabilityTheory

namespace ProbabilityTheory

universe uΩ v w

/-- Notation 8.3.3 (1): `f(X₁, …, Xₙ)` maps `ω ∈ Ω` to `f (X₁ ω, …, Xₙ ω)`, the `Fin n`
specialization of `applyRV`. -/
theorem applyRV_of_fin_apply {Ω : Type uΩ} {n : ℕ} {S : Fin n → Type v} {T : Type w}
    (f : ((i : Fin n) → S i) → T) (X : (i : Fin n) → Ω → S i) (ω : Ω) :
    applyRV f X ω = f (fun i ↦ X i ω) := sorry

end ProbabilityTheory

-- Companion API checks for the defining equation and the law bridge.
#check @applyRV
#check @applyRV_def
#check @applyRV_eq_comp
#check @applyRV_map
#check @rvFamily
#check @rvDist
