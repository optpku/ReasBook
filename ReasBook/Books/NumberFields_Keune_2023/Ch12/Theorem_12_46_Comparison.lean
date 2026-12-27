/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Lattice

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open Subgroup
variable {A : Type u} [CommGroup A]

lemma pull (f : A →* A) (U W : Subgroup A) (h : U.map f ≤ W)
    (e : W ⊓ f.range ≤ U.map f) : W.comap f = U ⊔ f.ker := by
  rw [← comap_map_eq]
  exact le_antisymm (fun x hx => e (show f x ∈ W ⊓ f.range from ⟨hx,x,rfl⟩)) (comap_mono h)

set_option maxHeartbeats 1200000 in
lemma compare_norm_index (D N : A →* A) (H : Subgroup A) (y : A) (n : ℕ)
    (v : A →* Multiplicative ℤ) (hs : Function.Surjective v)
    (hv : H ≤ v.ker) (hy : v y ≠ 1) (hn : 0 < n) (hi : H.relIndex v.ker ≠ 0)
    (hD : D y = 1) (hN : N y = y ^ n) (hDv : D.range ≤ v.ker)
    (hHD : H.map D ≤ H) (hHN : H.map N ≤ H)
    (h0 : H ⊓ D.ker ≤ H.map N) (h1 : H ⊓ N.ker ≤ H.map D)
    (hd : D.range = N.ker) (hf : N.range ≤ D.ker) : N.range.relIndex D.ker = n := by
  let W := H ⊔ zpowers y
  let U := H ⊔ zpowers (y^n)
  have hu : W.map N ≤ U := by
    unfold W U
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,hN]
    exact sup_le_sup_right hHN _
  have hit : U ⊓ D.ker ≤ W.map N := by
    unfold W
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,hN]
    rintro x ⟨hx,hfx⟩
    obtain ⟨z,hz,w,hw,rfl⟩ := Subgroup.mem_sup.mp hx
    refine Subgroup.mem_sup.mpr ⟨z,h0 ⟨hz,?_⟩,w,hw,rfl⟩
    obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hw
    change D (z * (y^n)^k) = 1 at hfx
    change D z = 1
    simpa [map_mul,map_zpow,map_pow,hD] using hfx
  have hb : (v y).toAdd ≠ 0 := hy
  have hc : (v (y^n)).toAdd = (n:ℤ)*(v y).toAdd := by
    rw [map_pow,← Int.nsmul_eq_mul]; rfl
  have hw := lattice v hs H hv y hy
  apply compare_index D N W U n _ _ hd hf _ _ (le_trans hit (W.map_le_range N))
  · rw [hw]
    exact mul_ne_zero hi (Int.natAbs_ne_zero.mpr hb)
  · have hne : v (y^n) ≠ 1 := by
      change (v (y^n)).toAdd ≠ 0
      rw [hc]
      exact mul_ne_zero (by omega) hb
    rw [lattice v hs H hv _ hne,hw,hc,Int.natAbs_mul,Int.natAbs_natCast]
    ac_rfl
  · apply pull
    · unfold U
      rw [Subgroup.map_sup,MonoidHom.map_zpowers,map_pow,hD,one_pow,zpowers_one_eq_bot,sup_bot_eq]
      exact le_trans hHD le_sup_left
    · have hcross : W ⊓ D.range ≤ H := (inf_le_inf_left W hDv).trans (cross v H hv y hy).le
      exact le_trans (le_inf hcross (inf_le_right.trans hd.le)) (h1.trans (map_mono le_sup_left))
  · exact pull N W U hu ((inf_le_inf_left U hf).trans hit)

end NFLocal
