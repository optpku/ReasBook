/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_27_FiniteProduct

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise WithZero
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFResidue
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFExist
open InfinitePlace MulAction
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- At a ramified real place a representative of the nontrivial
stabilizer element has negative sign. Positivity would put its
principal ideal in the kernel at the full modulus. -/
lemma negative_representative (m : Modulus K) (hm : m.IsArtinMapFor L (full K L))
    (v : InfinitePlace K) (hv : v ∈ m.infinitePart) (hr : v.IsReal)
    (σ : Gal(L/K)) (hs : σ ≠ 1)
    (hw : ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v ∧
      σ ∈ stabilizer Gal(L/K) w) :
    ∃ c ∈ (m.removeInfinitePlace v).oneModSubgroup,
      v.embedding_of_isReal hr (c:K) < 0 ∧
      (full K L (toPrincipalIdeal (𝓞 K) K c))⁻¹ = σ := by
  obtain ⟨w,hw,hw'⟩ := hw
  letI : w.1.LiesOver v.1 := by rw [← hw]; exact ⟨rfl⟩
  have hg : σ ∈ (shiftedArtin (m.removeInfinitePlace v) none (full K L)).range := by
    rw [shiftedArtin_range_eq_infiniteDecomposition m v hv w _ hm,
      infiniteArtinDecomposition_eq_stabilizer]
    exact hw'
  obtain ⟨c,hc⟩ := hg
  change (full K L (toPrincipalIdeal (𝓞 K) K c.val))⁻¹ = σ at hc
  refine ⟨c.val,c.property,?_,hc⟩
  have h0 : v.embedding_of_isReal hr (c.val:K) ≠ 0 := (map_ne_zero _).mpr c.val.ne_zero
  by_contra! h
  have hp : c.val ∈ m.oneModSubgroup := by
    refine ⟨c.property.1,?_⟩
    intro u hu hu'
    by_cases e : u = v
    · subst u; exact lt_of_le_of_ne h (Ne.symm h0)
    exact c.property.2 u ⟨hu,e⟩ hu'
  have he : full K L (toPrincipalIdeal (𝓞 K) K c.val) = 1 := hm.1.2 ⟨c.val,hp,rfl⟩
  exact hs (hc.symm.trans (by rw [he,inv_one]))

variable (m : Modulus K) (hm : m.IsArtinMapFor L (full K L))
  (hram : ∀ v, v ∈ m.infinitePart ↔ ¬ v.IsUnramifiedIn L)
  (frob : InfinitePlace K → Gal(L/K))
  (hf : ∀ v, frob v = 1 ↔ v.IsUnramifiedIn L)
  (hw : ∀ v, ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v ∧
    frob v ∈ stabilizer Gal(L/K) w)
include hm hram hf hw

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma infinite_factor (a : Kˣ) (v : InfinitePlace K) :
    ∃ c ∈ (m.removeInfinitePlace v).oneModSubgroup,
      (∀ _ : v ∈ m.infinitePart, ∀ hr : v.IsReal,
        0 < v.embedding_of_isReal hr ((c / a : Kˣ) : K)) ∧
      (full K L (toPrincipalIdeal (𝓞 K) K c))⁻¹ =
        (if hr : v.IsReal then
          if v.embedding_of_isReal hr (a:K) < 0 then frob v else 1
         else 1) := by
  by_cases hv : v ∈ m.infinitePart
  · by_cases hr : v.IsReal
    · have hn : v.embedding_of_isReal hr (a:K) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
      rcases lt_or_gt_of_ne hn with h|h
      · obtain ⟨c,hc,hneg,he⟩ := negative_representative m hm v hv hr (frob v)
          (fun hx => (hram v).mp hv ((hf v).mp hx)) (hw v)
        refine ⟨c,hc,fun _ _ => ?_,by rw [dif_pos hr, if_pos h,he]⟩
        rw [Units.val_div_eq_div_val,map_div₀]
        exact div_pos_of_neg_of_neg hneg h
      · refine ⟨1,Subgroup.one_mem _,fun _ _ => ?_,by simp [hr,not_lt.mpr h.le]⟩
        rw [Units.val_div_eq_div_val,Units.val_one,map_div₀,map_one]
        exact div_pos zero_lt_one h
    · exact ⟨1,Subgroup.one_mem _,fun _ h => (hr h).elim,by simp [hr]⟩
  · have he : frob v = 1 := (hf v).mpr (not_not.mp (fun h => hv ((hram v).mpr h)))
    exact ⟨1,Subgroup.one_mem _,fun h => (hv h).elim,by simp [he]⟩

end NumberField.NFResidue
