/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_IntegerUnits
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Trace.Basic

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

set_option maxHeartbeats 1200000 in
lemma projection (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (v : Valuation E ℤᵐ⁰) (hv : ∀ (g : G) (x : E), v (g • x) = v x) :
    ∃ (P : E →+ E) (C : ℤᵐ⁰), 1 ≤ C ∧
      (∀ x, v (P x) ≤ C * v x) ∧
      (∀ (g : G) x, v (P (g • P x)) ≤ v (P x)) ∧
      ∀ x, ∑ g : G, g • P (g⁻¹ • x) = x := by
  classical
  letI := IsGaloisGroup.finiteDimensional G F E
  letI := IsGaloisGroup.isGalois G F E
  let e := IsGaloisGroup.mulEquivAlgEquiv G F E
  let b := (IsGalois.normalBasis F E).reindex e.symm.toEquiv
  have hb (g : G) : b g = g • b 1 := by
    simp only [b,Module.Basis.reindex_apply]
    change IsGalois.normalBasis F E (e g) = g • IsGalois.normalBasis F E (e 1)
    rw [map_one,IsGalois.normalBasis_apply (e g)]
    simp [e]
  let P := (b.coord 1).smulRight (b 1)
  let d := b.traceDual 1
  let C := max 1 (v d * v (b 1))
  have hp (x : E) : P x = (b.repr x 1) • b 1 := rfl
  have hg (g : G) (a : F) : g • (a • b 1) = a • b g := by
    rw [hb g]; exact (e g).toLinearMap.map_smul a (b 1)
  have hpb (g : G) : P (b g) = if g = 1 then b 1 else 0 := by
    by_cases h : g = 1 <;> simp [hp,Module.Basis.repr_self, h]
  refine ⟨P.toAddMonoidHom,C,le_max_left _ _,?_,?_,?_⟩
  · intro x
    have hd : b.repr x 1 = Algebra.trace F E (x*d) := by
      have h := b.traceDual.traceDual_repr_apply x 1
      rw [b.traceDual_traceDual] at h
      exact h
    change v (P x) ≤ _
    rw [hp,hd,Algebra.smul_def,trace_eq_sum_automorphisms,map_mul]
    have he : v (∑ σ : Gal(E/F), σ (x*d)) ≤ v x * v d := by
      apply v.map_sum_le
      intro σ _
      obtain ⟨g,rfl⟩ := e.surjective σ
      change v (g • (x*d)) ≤ _
      rw [hv,map_mul]
    exact (mul_le_mul_of_nonneg_right he zero_le).trans (by
      rw [mul_assoc,mul_comm (v x)]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  · intro g x
    change v (P (g • P x)) ≤ v (P x)
    rw [hp x,hg,map_smul,hpb]; split <;> simp
  · let a (g : G) : E →ₗ[F] E :=
      (e g).toLinearMap.comp (P.comp (e g⁻¹).toLinearMap)
    have ha : ∑ g : G, a g = LinearMap.id := by
      apply b.ext
      intro i
      rw [LinearMap.sum_apply,Finset.sum_eq_single i]
      · change i • P (i⁻¹ • b i) = b i
        rw [hb i,inv_smul_smul,hpb,if_pos rfl]
      · intro g _ h
        change g • P (g⁻¹ • b i) = 0
        rw [hb i,← mul_smul,← hb,hpb,if_neg (mt inv_mul_eq_one.mp h),smul_zero]
      · simp
    intro x
    have he := DFunLike.congr_fun ha x
    rw [LinearMap.sum_apply,LinearMap.id_apply] at he
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) he
    simp [a,e]

end NFLocal
