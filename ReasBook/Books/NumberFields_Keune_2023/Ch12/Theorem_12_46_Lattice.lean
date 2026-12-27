/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Indices
public import Mathlib.Algebra.Group.Torsion

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open Subgroup
variable {A : Type u} [CommGroup A]

lemma cross (v : A →* Multiplicative ℤ) (H : Subgroup A) (hv : H ≤ v.ker)
    (y : A) (hy : v y ≠ 1) : (H ⊔ zpowers y) ⊓ v.ker = H := by
  refine le_antisymm ?_ (le_inf le_sup_left hv)
  rintro x ⟨hx,hxv⟩
  obtain ⟨z,hz,w,hw,rfl⟩ := Subgroup.mem_sup.mp hx
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  change v (z*y^k) = 1 at hxv
  rw [map_mul,show v z = 1 from hv hz,one_mul,map_zpow,
    IsMulTorsionFree.zpow_eq_one_iff_right hy] at hxv
  simpa [hxv] using hz

set_option maxHeartbeats 1200000 in
lemma lattice (v : A →* Multiplicative ℤ) (hs : Function.Surjective v)
    (H : Subgroup A) (hv : H ≤ v.ker)
    (y : A) (hy : v y ≠ 1) :
    (H ⊔ zpowers y).index = H.relIndex v.ker * (v y).toAdd.natAbs := by
  rw [decompose_index _ v.ker, ← inf_relIndex_right (H ⊔ zpowers y) v.ker, cross v H hv y hy]
  congr 1
  have he := index_map (H ⊔ zpowers y) v
  rw [MonoidHom.range_eq_top.mpr hs,index_top,mul_one,Subgroup.map_sup,
    show H.map v = ⊥ from le_bot_iff.mp (map_le_iff_le_comap.mpr hv),bot_sup_eq,MonoidHom.map_zpowers] at he
  rw [← he]
  exact Int.index_zmultiples (v y).toAdd

end NFLocal
