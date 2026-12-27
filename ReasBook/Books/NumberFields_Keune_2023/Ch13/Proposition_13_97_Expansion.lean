/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Majorant

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open scoped Classical in
def indicator (C : M.RayClassGroup) (a : (Ideal (𝓞 K))⁰) : ℂ :=
  if h : FractionalIdeal.mk0 K a ∈ M.coprimeSubgroup then
    (if idealClass M a h = C then 1 else 0) else 0

variable [Fintype M.RayClassGroup]

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma expand (χ : DirichletChar K M) {s : ℂ} (hs : 1 < s.re) :
    dirichletCharLSeries M χ s = ∑ C, (χ C : ℂ) * partialZeta M C s := by
  let f := fun (C : M.RayClassGroup) (a : (Ideal (𝓞 K))⁰) =>
    (χ C : ℂ) * (indicator M C a / (Ideal.absNorm a.val : ℂ) ^ s)
  have hf : ∀ C ∈ Finset.univ, Summable (f C) := by
    intro C _
    refine (weighted (K := K) (indicator M C) ?_ hs).mul_left _
    intro a
    unfold indicator
    split
    · split <;> simp
    · simp
  calc
    _ = ∑' a, ∑ C, f C a := by
      apply tsum_congr
      intro a
      by_cases h : FractionalIdeal.mk0 K a ∈ M.coprimeSubgroup
      · simp [f,indicator,dirichletCharCoeff,h,ite_div]; rw [div_eq_mul_inv]
      · simp [f,indicator,dirichletCharCoeff,h]
    _ = ∑ C, ∑' a, f C a := Summable.tsum_finsetSum hf
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      unfold f
      rw [tsum_mul_left]
      rfl

set_option maxHeartbeats 1300000 in
lemma character_cancel {χ : DirichletChar K M} (hχ : χ ≠ 1) :
    ∑ C, (χ C : ℂ) = 0 := by
  obtain ⟨a,ha⟩ : ∃ a, (χ a : ℂ) ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun a => _root_.Units.ext (h a))
  have he : (χ a : ℂ) * ∑ C, (χ C : ℂ) = ∑ C, (χ C : ℂ) := by
    rw [Finset.mul_sum]
    simpa only [show ∀ i, Equiv.mulLeft a i = a*i from fun _ => rfl,map_mul,_root_.Units.val_mul] using
      (Equiv.sum_comp (Equiv.mulLeft a) (fun C => (χ C : ℂ)))
  exact (mul_eq_zero.mp (show ((χ a : ℂ)-1) * ∑ C, (χ C : ℂ) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr ha)

end NumberField.Modulus.NFRay
