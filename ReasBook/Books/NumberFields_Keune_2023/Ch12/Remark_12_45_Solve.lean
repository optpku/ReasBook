/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_OpenUnits

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

variable (L : ℕ → AddSubgroup E) (ha : Antitone L)
    (hs : ∀ n x, x ∈ L n → ∀ g : G, g • x ∈ L n)
    (hm : ∀ n x, x ∈ L n → ∀ y, y ∈ L 0 → x * y ∈ L (n + 1))
    (P : E →+ E) (hp : ∀ n x, x ∈ L n → P x ∈ L n)
    (hP : ∀ x, ∑ g : G, g • P (g⁻¹ • x) = x)

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible]
    (hv : ∀ g : G, ∀ x : E, v (g • x) = v x)
    (ho : ∀ n, IsOpen (L n : Set E)) (hi : ∀ x, x ∈ L 0 → v x < 1)
    (hz : ∀ x, (∀ n, x ∈ L n) → x = 0)

set_option maxHeartbeats 1200000 in
include ha hs hm hp hP hv ho hi hz in
lemma solve_both (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) (x : E) (hx : x-1 ∈ L 0) :
    (prodG G x = 1 → ∃ z,z-1 ∈ L 0 ∧ σ • z = x*z) ∧
    (σ • x = x → ∃ z,z-1 ∈ L 0 ∧ prodG G z = x) := by
  constructor
  · intro hn
    have hc := (action_continuous v hv σ).sub ((show Continuous (fun _ : E => x) from continuous_const).mul continuous_id)
    obtain ⟨z,he,hz⟩ := exact_limit v L ha ho hi hz (fun y => σ • y - x*y) hc
      (by simpa [smul_one] using (L 0).neg_mem hx)
      (step_diff L ha hs hm P hp hP σ hσ x hx hn)
    exact ⟨z,he,sub_eq_zero.mp hz⟩
  · intro he
    have hfix (g : G) : g • x = x := by
      obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hσ g)
      exact MulAction.mem_fixedBy_zpow he j
    have hn : Continuous (fun y : E => prodG G y) :=
      continuous_finsetProd _ (fun g _ => action_continuous v hv g)
    obtain ⟨z,he',hz⟩ := exact_limit v L ha ho hi hz (fun y => x - prodG G y)
      (continuous_const.sub hn) (by simpa [prodG,smul_one] using hx)
      (step_norm L ha hs hm P hp hP x hfix)
    exact ⟨z,he',(sub_eq_zero.mp hz).symm⟩

end NFLocal
