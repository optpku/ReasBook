/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_26
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Definition_26_19

open scoped InnerProductSpace

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem inner_sub_rev_eq_inner_sub
    (x y z : H) :
    ⟪y - x, z - x⟫_ℝ = ⟪x - y, x - z⟫_ℝ := by
  have hyx : y - x = -(x - y) := by
    abel_nf
  have hzx : z - x = -(x - z) := by
    abel_nf
  calc
    ⟪y - x, z - x⟫_ℝ = ⟪-(x - y), -(x - z)⟫_ℝ := by rw [hyx, hzx]
    _ = ⟪x - y, x - z⟫_ℝ := by
      simpa using inner_neg_neg (x - y) (x - z)

/-- Internal bridge from Proposition 12.26 to the Chapter 26 singleton-valued operator
`x ↦ ({x - z} : Set H)`. -/
private theorem eq_proximityOperator_iff_forall_inner_sub_add_le
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z x : H} :
    x = Prox[f, hf] z ↔
      ∀ y : H, (⟪x - y, x - z⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) := by
  have hconv : ConvexOn f (effectiveDomain f) := (mem_gammaZero_iff.mp hf).2
  have hunique : HasUniqueProxPoint f := hasUniqueProxPoint_of_mem_gammaZero f hf
  constructor
  · intro hx
    rw [hx]
    have hprox :=
      (isProxPoint_iff_forall_inner_add_le f hconv z (Prox[f, hf] z)).mp <|
        proximityOperator_isProxPoint f hunique z
    intro y
    simpa [inner_sub_rev_eq_inner_sub (Prox[f, hf] z) y z] using hprox y
  · intro h
    have hx_prox : IsProxPoint f z x := by
      refine (isProxPoint_iff_forall_inner_add_le f hconv z x).mpr ?_
      intro y
      simpa [inner_sub_rev_eq_inner_sub x y z] using h y
    simpa using eq_proximityOperator_of_isProxPoint f hunique hx_prox

/-- Membership in the Example 26.20 specialization of `variationalInequalityProblem` is exactly
the statement that the point equals the proximal point `Prox_f z`. -/
@[simp] theorem mem_variationalInequalityProblem_proximalPoint_iff
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {z x : H} :
    x ∈ variationalInequalityProblem f (fun y ↦ ({y - z} : Set H)) ↔
      x = Prox[f, hf] z := by
  rw [mem_variationalInequalityProblem_iff]
  constructor
  · rintro ⟨u, hu, hvar⟩
    have hu' : u = x - z := Set.mem_singleton_iff.mp hu
    have hx : ∀ y : H, (⟪x - y, x - z⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) := by
      intro y
      simpa [hu'] using hvar y
    exact (eq_proximityOperator_iff_forall_inner_sub_add_le hf).2 hx
  · intro hx
    refine ⟨x - z, by simp, ?_⟩
    exact (eq_proximityOperator_iff_forall_inner_sub_add_le hf).1 hx

/-- Example 26.20: for `z ∈ H`, the variational inequality associated with
`B x = ({x - z} : Set H)` is the singleton consisting of the proximal point `Prox_f z`. -/
theorem variationalInequalityProblem_eq_singleton_proximityOperator
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (z : H) :
    variationalInequalityProblem f (fun y ↦ ({y - z} : Set H)) =
      ({Prox[f, hf] z} : Set H) := by
  ext x
  rw [mem_variationalInequalityProblem_proximalPoint_iff hf]
  simp

end ERealFunction
