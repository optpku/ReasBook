/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_99_Order

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFDensity
open Filter Topology
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open NFRay

set_option maxHeartbeats 1300000 in
lemma local_expansion (χ : DirichletChar K M) :
    ∃ (F : ℂ → ℂ) (a : ℂ), AnalyticAt ℂ F 1 ∧
      (∀ s : ℝ, 1 < s → dirichletCharLSeries M χ s = F s + a * riemannZeta s) ∧
      (χ ≠ 1 → a = 0) := by
  letI : Finite M.RayClassGroup := finite_ray M
  letI : Fintype M.RayClassGroup := @Fintype.ofFinite _ (finite_ray M)
  obtain ⟨c,h⟩ := uniform_rate M
  have h' := h
  unfold rayClassCountLe at h'
  choose F hd hf using fun C => regular _ _ _ Module.finrank_pos (h' C)
  refine ⟨fun s => ∑ C, (χ C : ℂ) * F C s,(∑ C, (χ C : ℂ)) * (c : ℂ),?_,?_,?_⟩
  · have ho : IsOpen {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hd' : DifferentiableOn ℂ (fun s => ∑ C, (χ C : ℂ) * F C s)
        {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} :=
      DifferentiableOn.fun_sum fun C _ => (hd C).const_mul _
    apply hd'.analyticOnNhd ho
    change 1 - (Module.finrank ℚ K : ℝ)⁻¹ < (1:ℂ).re
    rw [Complex.one_re]
    exact sub_lt_self _ (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  · intro s hs
    have hsr : 1 < (s:ℂ).re := hs
    rw [expand M χ hsr,Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [group_norm M C hsr,← hf C s hsr,mul_add,mul_assoc]
  · intro hne
    rw [character_cancel M hne,zero_mul]

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma limit_one (χ : DirichletChar K M) :
    ∃ a : ℝ, a ≤ (if χ = 1 then 1 else 0) ∧
      Tendsto (fun s => (primes M χ s).re / D s) (𝓝[>] 1) (𝓝 a) := by
  obtain ⟨F,c,hf,he,hc⟩ := local_expansion M χ
  by_cases h : c = 0
  · obtain ⟨a,ha,hl⟩ := analytic_limit M χ F hf (fun s hs => by simp [he s hs,h])
    exact ⟨a,ha.trans (by split <;> norm_num),hl⟩
  · have hχ : χ = 1 := Classical.byContradiction fun hn => h (hc hn)
    refine ⟨1,by simp [hχ],pole_limit M χ c h ?_⟩
    have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨real_one,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (show (s:ℂ) ≠ 1 from by exact_mod_cast (show 1 < s from hs).ne')
    have hl := ((real_one.sub_const 1).mul (hf.continuousAt.tendsto.comp real_one)).add
      ((riemannZeta_residue_one.comp ht).const_mul c)
    simp only [sub_self,zero_mul,mul_one,zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply,he s hs]
    ring

end NumberField.Modulus.NFDensity
