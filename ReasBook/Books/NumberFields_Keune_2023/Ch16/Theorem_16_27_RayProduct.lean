/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_27_InfinitePlace
public import NumberFields_Keune_2023.Ch16.Theorem_16_27_Support
public import Mathlib.Algebra.BigOperators.Finprod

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
/-- The quotient of the product of the approximations by the original
element belongs to the full ray subgroup, including its sign conditions. -/
lemma put_together (m : Modulus K) (a b : Kˣ) (c : InfinitePlace K → Kˣ)
    (hb : b / a ∈ m.oneModSubgroupFinitePart)
    (hb' : ∀ v ∈ m.infinitePart, ∀ hr : v.IsReal, 0 < v.embedding_of_isReal hr (b:K))
    (hc : ∀ v, c v ∈ (m.removeInfinitePlace v).oneModSubgroup)
    (hc' : ∀ v ∈ m.infinitePart, ∀ hr : v.IsReal, 0 < v.embedding_of_isReal hr ((c v / a : Kˣ) : K)) :
    (∏ v, c v) * (b / a) ∈ m.oneModSubgroup := by
  constructor
  · apply (mem_oneModSubgroupFinitePart m).mp
    apply m.oneModSubgroupFinitePart.mul_mem _ hb
    exact Subgroup.prod_mem _ fun v _ => (mem_oneModSubgroupFinitePart m).mpr (hc v).1
  · intro v hv hr
    let ρ := v.embedding_of_isReal hr
    let s : Finset (InfinitePlace K) := Finset.univ
    have hp : 0 < ρ ((∏ w ∈ s.erase v, c w : Kˣ) : K) := by
      rw [Units.coe_prod,map_prod]
      refine Finset.prod_pos fun w hw => ?_
      exact (hc w).2 v ⟨hv,(Finset.ne_of_mem_erase hw).symm⟩ hr
    have he : (∏ w, c w) * (b / a) = (∏ w ∈ s.erase v, c w) * (c v / a) * b := by
      rw [← Finset.prod_erase_mul s c (Finset.mem_univ v)]
      simp only [div_eq_mul_inv]
      ac_rfl
    rw [he,Units.val_mul,Units.val_mul,map_mul,map_mul]
    exact mul_pos (mul_pos hp (hc' v hv hr)) (hb' v hv hr)

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma product (A : ∀ p : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L p)
    (frob : InfinitePlace K → Gal(L/K))
    (hf : ∀ v, frob v = 1 ↔ v.IsUnramifiedIn L)
    (hw : ∀ v, ∃ w : InfinitePlace L, w.comap (algebraMap K L) = v ∧
      frob v ∈ stabilizer Gal(L/K) w)
    (a : Kˣ) :
    (∏ v : InfinitePlace K, if hr : v.IsReal then
        if v.embedding_of_isReal hr (a:K) < 0 then frob v else 1
      else 1) *
    (∏ᶠ p : HeightOneSpectrum (𝓞 K), (A p).toFun (Units.map (algebraMap K (p.adicCompletion K)) a)) = 1 := by
  obtain ⟨m,s,hm,hr,hs,hu,ha⟩ := common_modulus L a
  obtain ⟨b,hb,hb',he⟩ := finite_product m s hs A a ha
  choose c hc hc' hσ using infinite_factor m hm hr frob hf hw a
  have h := put_together m a b c hb hb' hc hc'
  have hz : full K L (toPrincipalIdeal (𝓞 K) K ((∏ v, c v) * (b / a))) = 1 :=
    hm.1.2 ⟨_,h,rfl⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ (support_bound s hu A a ha),he]
  simp_rw [← hσ]
  rw [Finset.prod_inv_distrib,← map_prod,← map_prod,← mul_inv,← map_mul,← map_mul,hz,inv_one]

end NumberField.NFResidue
