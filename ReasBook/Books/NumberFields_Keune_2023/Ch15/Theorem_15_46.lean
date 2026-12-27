/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_46_Vanishing
public import NumberFields_Keune_2023.Ch15.Theorem_15_40
public import NumberFields_Keune_2023.Ch13.Proposition_13_97

/-! # Theorem 15.31 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField.Modulus

universe u
open NFDensity
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
/-- The analytic continuation of the Dirichlet series of a nonprincipal
character has nonzero value at one. The series defines the continuation
on the open half-plane of absolute convergence. -/
theorem exists_analytic_dirichletSeries_nonzero_at_one {K : Type u} [Field K]
    [NumberField K] {m : Modulus K} {χ : DirichletChar K m} (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ,
      AnalyticOn ℂ F {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      (∀ s : ℂ, 1 < s.re → F s = dirichletCharLSeries m χ s) ∧ F 1 ≠ 0 := by
  classical
  obtain ⟨F,hF,hEq⟩ := exists_analyticOn_dirichletCharLSeries_halfPlane hχ
  refine ⟨F,hF,hEq,?_⟩
  let c := NFExist.toGlobal m χ
  letI : Finite m.RayClassGroup := NFRay.finite_ray m
  letI : Finite (DirichletChar K m) := inferInstance
  let Y := (Subgroup.zpowers χ).map (NFExist.toGlobal m)
  have hY : Finite Y := NFDescent.finite_map _ _ inferInstance
  obtain ⟨E,hE,_,dE,gE,hk⟩ := NFExist.exists_global Y hY
  letI := NFBound.finite_level m E
  have hc : c ∈ DirichletCharKernel K E := by
    rw [hk]
    exact ⟨χ,Subgroup.mem_zpowers χ,rfl⟩
  have hmem : χ ∈ NFBound.subgroup m E := (NFTransport.trivial c m χ rfl (L := E)).mp hc
  obtain ⟨δ,hd,hp⟩ := positive_at_norm m E
  have hm : (1 : ℂ) ∈ {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} := by
    change 1 - (Module.finrank ℚ K : ℝ)⁻¹ < 1
    exact sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  have ho : IsOpen {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact nonzero_of_positive m _ hd hp χ hmem hχ F (ho.analyticOn_iff_analyticOnNhd.mp hF 1 hm)
    (fun s hs => hEq s (by simpa using hs))

end NumberField.Modulus
