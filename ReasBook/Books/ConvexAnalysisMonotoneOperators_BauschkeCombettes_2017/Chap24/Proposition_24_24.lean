/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_56
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap23.Proposition_23_34

open scoped InnerProductSpace Pointwise SetValuedOperator

universe u

namespace ERealFunction

noncomputable section

section MetricProximityOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → Set.Ioi (⊥ : EReal)}

omit [CompleteSpace H] in
/-- Helper for Proposition 24.24: composing a `Γ₀(H)` function with a continuous linear
equivalence preserves `Γ₀(H)`. -/
private theorem mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero
    (hf : f ∈ Γ₀(H)) (L : H ≃L[ℝ] H) :
    f ∘ L ∈ Γ₀(H) := by
  simpa [Function.comp] using mem_gammaZero_comp_continuousLinearEquiv hf L

/-- Helper for Proposition 24.24: for a symmetric equivalence `M`, the point
`y = M (Prox_(g ∘ M) (M⁻¹ x))` is characterized by the inclusion `M⁻¹ (M⁻¹ (x - y)) ∈ ∂ g(y)`. -/
private theorem eq_comp_prox_comp_symm_iff
    {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H)) (M : H ≃L[ℝ] H)
    (hM : ∀ a b : H, ⟪M a, b⟫_ℝ = ⟪a, M b⟫_ℝ) (x y : H) :
    y = M (Prox[g ∘ M, mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hg M]
        (M.symm x)) ↔
      M.symm (M.symm (x - y)) ∈ (∂ g) y := by
  have hsymm : ∀ a b : H, ⟪M.symm a, b⟫_ℝ = ⟪a, M.symm b⟫_ℝ := fun a b ↦ by
    have h := hM (M.symm a) (M.symm b)
    rw [M.apply_symm_apply, M.apply_symm_apply] at h
    exact h.symm
  rw [← M.symm_apply_eq]
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hg M)
    (x := M.symm x) (p := M.symm y)).trans ?_
  -- Move both occurrences of `M⁻¹` to the subgradient.
  have hinner : ∀ z : H, ⟪M.symm z - M.symm y, M.symm x - M.symm y⟫_ℝ =
      ⟪z - y, M.symm (M.symm (x - y))⟫_ℝ := fun z ↦ by
    rw [← map_sub, ← map_sub, hsymm]
  rw [mem_subdifferential_iff, mem_subdifferential_iff]
  constructor
  · intro h z
    have hz : ((⟪M.symm z - M.symm y, M.symm x - M.symm y⟫_ℝ : ℝ) : EReal) +
        (g (M (M.symm y)) : EReal) ≤ (g (M (M.symm z)) : EReal) := h (M.symm z)
    rwa [hinner, M.apply_symm_apply, M.apply_symm_apply] at hz
  · intro h z
    have hz : ((⟪M z - y, M.symm (M.symm (x - y))⟫_ℝ : ℝ) : EReal) + (g y : EReal) ≤
        (g (M z) : EReal) := h (M z)
    change ((⟪z - M.symm y, M.symm x - M.symm y⟫_ℝ : ℝ) : EReal) + (g (M (M.symm y)) : EReal) ≤
      (g (M z) : EReal)
    rwa [← hinner, M.symm_apply_apply, ← M.apply_symm_apply y, M.symm_apply_apply] at hz

/-- Helper for Proposition 24.24: a subgradient relation for `f` is inverted by `f*`. -/
private theorem mem_subdifferential_gammaZeroConjugate_of_mem
    (hf : f ∈ Γ₀(H)) {p v : H} (hv : v ∈ (∂ f) p) : p ∈ (∂ (f∗[hf])) v := by
  have hFY := (mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ hf.2.nonempty p v).1 hv
  refine (mem_subdifferential_iff_fenchel_young_eq_of_nonempty_effectiveDomain
    _ (gammaZeroConjugate_mem_gammaZero hf).2.nonempty v p).2 ?_
  have hbi : conjugate (f∗[hf]).asEReal p = (f p : EReal) :=
    congrFun (biconjugate_eq_of_mem_gammaZero hf) p
  rw [hbi, gammaZeroConjugate_apply, add_comm, hFY, real_inner_comm]

/-- Helper for Proposition 24.24: if `L ∘ L = U⁻¹`, then `U = L⁻¹ ∘ L⁻¹`. -/
private theorem metric_apply_eq_symm_symm
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (L : H ≃L[ℝ] H)
    (hL_sq :
      L.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.inverse U)
    (v : H) : U v = L.symm (L.symm v) := by
  have hU_inv := ContinuousLinearMap.isInvertible_of_isSelfAdjoint_of_isStronglyMonotone
    U hU_self hU_strong
  have h : L (L (U v)) = ContinuousLinearMap.inverse U (U v) :=
    congrArg (fun T : H →L[ℝ] H ↦ T (U v)) hL_sq
  rw [hU_inv.inverse_apply_self] at h
  rw [L.eq_symm_apply, L.eq_symm_apply]
  exact h

/-- Helper for Proposition 24.24: membership in the resolvent `J_B`. -/
private theorem mem_resolvent_iff_sub_mem
    {B : SetValuedOperator H H} {x p : H} : p ∈ J[B] x ↔ x - p ∈ B p := by
  simpa using (SetValuedOperator.mem_resolvent_smul_iff_sub_mem_smul B (1 : PosReal) x p)

namespace metricProximityOperator

/-- Proposition 24.24 (1): for `f ∈ Γ₀(ℋ)` and a self-adjoint strongly monotone
`U : ℋ → ℋ`, an explicit positive square-root witness `L` for `U⁻¹` realizes the metric
proximity operator as the singleton-valued resolvent of `U⁻¹ ∘ ∂ f`. -/
theorem toSetValuedOperator_eq_resolvent_inverse_subdifferential
    (hf : f ∈ Γ₀(H)) (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (L : H ≃L[ℝ] H)
    (hL_pos : L.toContinuousLinearMap.IsPositive)
    (hL_sq :
      L.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.inverse U) :
    (L ∘
        Prox[f ∘ L,
          mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hf L] ∘
        L.symm).toSetValuedOperator =
      J[((ContinuousLinearMap.inverse U).toSetValuedOperator.comp
        (∂ f : SetValuedOperator H H))] := by
  have hU_inv := ContinuousLinearMap.isInvertible_of_isSelfAdjoint_of_isStronglyMonotone
    U hU_self hU_strong
  have hU := metric_apply_eq_symm_symm U hU_self hU_strong L hL_sq
  ext x y
  rw [Function.toSetValuedOperator_apply, Set.mem_singleton_iff, mem_resolvent_iff_sub_mem]
  refine (eq_comp_prox_comp_symm_iff hf L (fun a b ↦ hL_pos.isSymmetric a b) x y).trans ?_
  rw [← hU, SetValuedOperator.mem_comp]
  -- Pass between `U (x - y) ∈ ∂ f(y)` and `x - y ∈ U⁻¹ (∂ f(y))`.
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [ContinuousLinearMap.toSetValuedOperator, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff]
    exact (hU_inv.inverse_apply_self (x - y)).symm
  · rintro ⟨v, hv, hxy⟩
    rw [ContinuousLinearMap.toSetValuedOperator, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff] at hxy
    rw [hxy]
    exact (hU_inv.self_apply_inverse v).symm ▸ hv

/-- Proposition 24.24 (2): if `L` is a positive square-root equivalence witness for `U⁻¹`, then
the witness-based metric proximity formula also satisfies the Moreau identity
`Id - U⁻¹ ∘ Prox^(U⁻¹)_(f*) ∘ U`. The conjugate is taken in the inverse metric `U⁻¹`, so its
square-root witness is `L.symm`, since `L.symm ∘ L.symm = U`. -/
theorem eq_comp_proximityOperator_and_sub
    (hf : f ∈ Γ₀(H)) (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (L : H ≃L[ℝ] H)
    (hL_pos : L.toContinuousLinearMap.IsPositive)
    (hL_sq :
      L.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.inverse U) :
    L ∘
        Prox[f ∘ L,
          mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hf L] ∘
        L.symm =
      id - (ContinuousLinearMap.inverse U ∘
        (L.symm ∘
          Prox[(f∗[hf]) ∘ L.symm,
            mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero
              (gammaZeroConjugate_mem_gammaZero hf) L.symm] ∘
          L) ∘
        U) := by
  have hU_inv := ContinuousLinearMap.isInvertible_of_isSelfAdjoint_of_isStronglyMonotone
    U hU_self hU_strong
  have hU := metric_apply_eq_symm_symm U hU_self hU_strong L hL_sq
  have hsymm : ∀ a b : H, ⟪L a, b⟫_ℝ = ⟪a, L b⟫_ℝ := fun a b ↦ hL_pos.isSymmetric a b
  have hsymm' : ∀ a b : H, ⟪L.symm a, b⟫_ℝ = ⟪a, L.symm b⟫_ℝ := fun a b ↦ by
    have h := hsymm (L.symm a) (L.symm b)
    rw [L.apply_symm_apply, L.apply_symm_apply] at h
    exact h.symm
  funext x
  -- The point `p` on the left satisfies `U (x - p) ∈ ∂ f(p)`.
  have hp := (eq_comp_prox_comp_symm_iff hf L hsymm x _).1 rfl
  change L (Prox[f ∘ L, mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hf L]
      (L.symm x)) = x - ContinuousLinearMap.inverse U (L.symm (Prox[(f∗[hf]) ∘ L.symm,
        mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero
          (gammaZeroConjugate_mem_gammaZero hf) L.symm] (L (U x))))
  generalize L (Prox[f ∘ L, mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero hf L]
    (L.symm x)) = p at hp ⊢
  rw [← hU] at hp
  -- Hence `U (x - p)` is the metric proximal point of `f*` at `U x`.
  have hr := (eq_comp_prox_comp_symm_iff (gammaZeroConjugate_mem_gammaZero hf) L.symm hsymm'
    (U x) (U (x - p))).2 (by
      change L (L (U x - U (x - p))) ∈ (∂ (f∗[hf])) (U (x - p))
      rw [← map_sub, sub_sub_cancel, hU p, L.apply_symm_apply, L.apply_symm_apply]
      exact mem_subdifferential_gammaZeroConjugate_of_mem hf hp)
  have hr' : L.symm (Prox[(f∗[hf]) ∘ L.symm,
      mem_gammaZero_comp_continuousLinearEquiv_of_mem_gammaZero
        (gammaZeroConjugate_mem_gammaZero hf) L.symm] (L (U x))) = U (x - p) := hr.symm
  rw [hr', hU_inv.inverse_apply_self, sub_sub_cancel]

end metricProximityOperator

end MetricProximityOperator

end

end ERealFunction
