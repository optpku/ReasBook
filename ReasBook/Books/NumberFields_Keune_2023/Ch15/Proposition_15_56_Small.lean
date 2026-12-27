/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Transfer
public import NumberFields_Keune_2023.Ch15.Theorem_15_40

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus _root_.IntermediateField Polynomial
open scoped IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L] {q : ℕ}

lemma cyclotomic_bound (K : Type u) [Field K] [NumberField K] (hq : q.Prime)
    (z : AlgebraicClosure K) (hz : IsPrimitiveRoot z q) :
    finrank K K⟮z⟯ < q := by
  have h : aeval z (cyclotomic q K) = 0 := by
    rw [aeval_def,← eval_map,map_cyclotomic]
    exact hz.isRoot_cyclotomic hq.pos
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) z)]
  apply lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd K z h) (cyclotomic_ne_zero q K))
  rw [natDegree_cyclotomic]
  exact Nat.totient_lt q hq.one_lt

set_option maxHeartbeats 1800000 in
lemma composite_degree (A B : IntermediateField K L) (hs : A ⊔ B = ⊤)
    (hq : q.Prime) (ha : finrank K A = q) (hb : finrank K B < q) :
    finrank B L = q := by
  have he := finrank_mul_finrank K B L
  have hd : q ∣ finrank K L := ⟨finrank A L, by rw [← ha,finrank_mul_finrank]⟩
  have h₁ : q ∣ finrank B L := (hq.dvd_mul.mp (he.symm ▸ hd :
      q ∣ finrank K B * finrank B L)).resolve_left
    (fun h => hb.not_ge (Nat.le_of_dvd finrank_pos h))
  have h₂ := A.finrank_sup_le B
  rw [hs,IntermediateField.finrank_top',ha,← he,mul_comm q] at h₂
  exact le_antisymm (le_of_mul_le_mul_left h₂ finrank_pos) (Nat.le_of_dvd finrank_pos h₁)

set_option maxHeartbeats 1800000 in
/-- Adjoining the primitive q-th roots is of degree strictly smaller than q.
Thus the prime extension retains its degree in the compositum. -/
lemma auxiliary (hq : q.Prime) (hl : finrank K L = q) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : IsAbelianGalois K E) (A B : IntermediateField K E) (_ : L ≃ₐ[K] A),
      A ⊔ B = ⊤ ∧ finrank K B < q ∧ finrank B E = q ∧ (primitiveRoots q B).Nonempty := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) q
  let V := K⟮z⟯
  letI := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) z)
  letI : NumberField V := NumberField.of_module_finite K V
  let x : V := ⟨z,mem_adjoin_simple_self K z⟩
  have hx : IsPrimitiveRoot x q := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  letI := hz.intermediateField_adjoin_isCyclotomicExtension K
  letI := IsCyclotomicExtension.isAbelianGalois {q} K V
  obtain ⟨E,fe,ne,ae,ge,A,B,⟨a⟩,⟨b⟩,hs⟩ := NFDescent.joint K L V
  have ha : finrank K A = q := a.toLinearEquiv.finrank_eq.symm.trans hl
  have hb : finrank K B < q := b.toLinearEquiv.finrank_eq.symm.trans_lt
    (cyclotomic_bound K hq z hz)
  exact ⟨E,fe,ne,ae,ge,A,B,a,hs,hb,composite_degree A B hs hq ha hb,
    b x,(mem_primitiveRoots hq.pos).mpr (hx.map_of_injective b.injective)⟩

end NumberField.NFSplit
