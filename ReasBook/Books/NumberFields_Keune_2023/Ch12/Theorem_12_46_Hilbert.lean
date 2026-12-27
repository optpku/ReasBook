/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Cyclic

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

attribute [local instance] Units.mulDistribMulActionRight
set_option maxHeartbeats 1200000 in
lemma weights (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) (x : Eˣ)
    (hx : prodNorm G x = 1) : ∃ a : G → Eˣ,∀ g : G, a (σ * g) = x * (σ • a g) := by
  classical
  let e : Fin (orderOf σ) ≃ G :=
    (finEquivZPowers (isOfFinOrder_of_finite σ)).trans
      ⟨Subtype.val,fun g => ⟨g,hσ g⟩,fun _ => rfl,fun _ => rfl⟩
  let b (n : ℕ) := ∏ i ∈ Finset.range n, (σ ^ i) • x
  have ht : b (orderOf σ) = 1 := by
    unfold b
    rw [← Fin.prod_univ_eq_prod_range]
    exact (Equiv.prod_comp e (fun g => g • x)).trans hx
  let a (g : G) := b (e.symm g)
  have ha (n : ℕ) (hn : n ≤ orderOf σ) : a (σ ^ n) = b n := by
    rcases hn.eq_or_lt with rfl|h
    · rw [pow_orderOf_eq_one,ht]
      have he : (e.symm 1).val = 0 := by
        have he : e ⟨0,orderOf_pos σ⟩ = 1 := pow_zero _
        exact congrArg Fin.val (e.symm_apply_eq.mpr he.symm)
      simp [a,he,b]
    · exact congrArg b (congrArg Fin.val (e.symm_apply_apply ⟨n,h⟩))
  refine ⟨a,fun g => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective g
  change a (σ * σ ^ i.val) = x * (σ • a (σ ^ i.val))
  rw [← pow_succ',ha _ i.isLt,ha _ i.isLt.le]
  unfold b
  rw [Finset.prod_range_succ',Finset.smul_prod']
  simp only [pow_succ',mul_smul,pow_zero,one_smul,mul_comm]

set_option maxHeartbeats 1200000 in
include G in
lemma hilbert (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    (delta (E := E) σ).range = (prodNorm G).ker := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    change prodNorm G ((σ • x) / x) = 1
    rw [map_div,div_eq_one]
    change (∏ g : G,g • σ • x) = ∏ g : G,g • x
    simp_rw [← mul_smul]
    exact Equiv.prod_comp (Equiv.mulRight σ) (fun g : G => g • x)
  · intro x hx
    letI := IsGaloisGroup.finiteDimensional G F E
    obtain ⟨a,ha⟩ := weights σ hσ x hx
    let e := IsGaloisGroup.mulEquivAlgEquiv G F E
    let f (g : E ≃ₐ[F] E) := a (e.symm g)
    obtain ⟨z,hz⟩ := not_forall.mp (fun h => groupCohomology.Hilbert90.aux_ne_zero f (funext h))
    let t := ∑ g : G,(a g:E) * (g • z)
    have he : groupCohomology.Hilbert90.aux f z = t := by
      have he : groupCohomology.Hilbert90.aux f z = ∑ g, (f g:E) * g z := by
        simp [groupCohomology.Hilbert90.aux,Finsupp.linearCombination,Finsupp.sum_fintype]
      rw [he,← Equiv.sum_comp e.toEquiv]
      change (∑ g : G, (a (e.symm (e g)):E) * (g • z)) = t
      simp only [MulEquiv.symm_apply_apply]
      rfl
    have ht : t ≠ 0 := he ▸ hz
    have hs : (x:E) * (σ • t) = t := by
      unfold t
      rw [Finset.smul_sum,Finset.mul_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft σ) (fun g => (a g:E) * (g • z)))
      apply Finset.sum_congr rfl
      intro g _
      change _ = (a (σ*g):E) * ((σ*g) • z)
      rw [ha,Units.val_mul,mul_smul,smul_mul',← mul_assoc]
      rfl
    refine ⟨(Units.mk0 t ht)⁻¹,?_⟩
    rw [map_inv]
    change ((σ • Units.mk0 t ht)/Units.mk0 t ht)⁻¹ = x
    rw [inv_div,div_eq_iff_eq_mul]
    exact Units.ext hs.symm

end NFLocal
