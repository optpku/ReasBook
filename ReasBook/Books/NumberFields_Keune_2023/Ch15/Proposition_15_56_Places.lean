/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_29

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFPowersGlobal
variable (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (m : Modulus K)
  (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K))

set_option maxHeartbeats 1800000 in
/-- Local powers at the selected finite places and positivity at selected real places. -/
def side : Subgroup Kˣ where
  carrier := {x | (∀ p : s, p.val ∈ R → diag s n x p = 1) ∧
    (∀ v : m.realPlaces, v.val ∈ V → m.unitSignAtModulus x v = 1)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    exact ⟨fun p hp => by rw [map_mul,Pi.mul_apply,hx.1 p hp,hy.1 p hp,one_mul],
      fun v hv => by rw [map_mul,Pi.mul_apply,hx.2 v hv,hy.2 v hv,one_mul]⟩
  inv_mem' := by
    intro x hx
    exact ⟨fun p hp => by rw [map_inv,Pi.inv_apply,hx.1 p hp,inv_one],
      fun v hv => by rw [map_inv,Pi.inv_apply,hx.2 v hv,inv_one]⟩

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma side_sup (hf : Function.Surjective (diag s n))
    (hk : (diag s n).ker = (Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart)) :
    side s n m R V ⊔ side s n m Rᶜ Vᶜ = ⊤ := by
  apply top_unique
  intro x _
  let y : LocalProduct s n := fun p => if p.val ∈ R then 1 else diag s n x p
  let z : m.realSignGroup := fun v => if v.val ∈ V then 1 else m.unitSignAtModulus x v
  obtain ⟨a,ha⟩ := hf y
  obtain ⟨b,hb⟩ := oneModSubgroupSign_surjective m (z / m.unitSignAtModulus a)
  let c := b.val * a
  have hb' : diag s n b.val = 1 := MonoidHom.mem_ker.mp (by
    rw [hk]
    exact (show m.oneModSubgroupFinitePart ≤ Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart
      from le_sup_right) b.property)
  have hc : diag s n c = y := by unfold c; rw [map_mul,hb',one_mul,ha]
  have hc' : m.unitSignAtModulus c = z := by
    unfold c
    rw [map_mul,show m.unitSignAtModulus b.val = _ from hb,div_mul_cancel]
  refine Subgroup.mem_sup.mpr ⟨c,⟨fun p hp => ?_,fun v hv => ?_⟩,x/c,
    ⟨fun p hp => ?_,fun v hv => ?_⟩,mul_div_cancel _ _⟩
  · rw [hc];exact if_pos hp
  · rw [hc'];exact if_pos hv
  · rw [map_div,hc,Pi.div_apply,show y p = _ from if_neg (show p.val ∉ R from hp),div_self']
  · rw [map_div,hc',Pi.div_apply,show z v = _ from if_neg (show v.val ∉ V from hv),div_self']

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma side_inf (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (hk : (diag s n).ker = (Modulus.nthPowerSubgroup n ⊔ m.oneModSubgroupFinitePart)) :
    side s n m R V ⊓ side s n m Rᶜ Vᶜ = nthPowerOneMod n m := by
  have h : side s n m R V ⊓ side s n m Rᶜ Vᶜ =
      (diag s n).ker ⊓ m.unitSignAtModulus.ker := by
    ext x
    rw [Subgroup.mem_inf,Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker]
    constructor
    · intro h
      exact ⟨funext fun p => if hp : p.val ∈ R then h.1.1 p hp else h.2.1 p hp,
        funext fun v => if hv : v.val ∈ V then h.1.2 v hv else h.2.2 v hv⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨fun p _ => congrFun h1 p,fun v _ => congrFun h2 v⟩,
        ⟨fun p _ => congrFun h1 p,fun v _ => congrFun h2 v⟩⟩
  rw [h,hk,sup_inf_assoc_of_le _ (sign_power m hn hζ),nthPowerOneMod,
    oneModSubgroup_inf_oneModSubgroupFinitePart]

end NumberField.NFSplit
