/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Notation_13_75

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open _root_.Ideal
set_option maxHeartbeats 1300000 in
lemma count (C : M.RayClassGroup) (N : ℕ) :
    rayClassCountLe M C N = Nat.card (rayClassIdealsLe M C N) := by
  classical
  let s := Finset.Icc 1 N
  let F := fun m : ↥s =>
    {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = m.val ∧ (∃ h,idealClass M I h = C)}
  let T := {I : (Ideal (𝓞 K))⁰ //
    absNorm (I : Ideal (𝓞 K)) ≤ N ∧ (∃ h,idealClass M I h = C)}
  letI : ∀ m : ↥s, Fintype (F m) := fun m =>
    (Set.Finite.fintype ((Ideal.finite_setOf_absNorm_le₀ m.val).subset (fun I h => h.1.le)))
  let e : (Σ m : ↥s, F m) ≃ T :=
    { toFun := fun x =>
        ⟨x.2.val, by
          refine ⟨?_, x.2.property.2⟩
          exact x.2.property.1.le.trans
            (Finset.mem_Icc.mp x.1.property).2⟩
      invFun := fun x =>
        ⟨⟨absNorm (x.val : Ideal (𝓞 K)), by
            apply Finset.mem_Icc.mpr
            refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, x.property.1⟩
            intro h
            exact (mem_nonZeroDivisors_iff_ne_zero.mp x.val.property)
              (Ideal.absNorm_eq_zero_iff.mp h)⟩,
          ⟨x.val, rfl, x.property.2⟩⟩
      left_inv := by
        rintro ⟨⟨m, hm⟩, ⟨I, hI, hC⟩⟩
        change absNorm (I : Ideal (𝓞 K)) = m at hI
        subst m
        rfl
      right_inv := by
        rintro ⟨I, hI, hC⟩
        rfl }
  change (∑ n ∈ s, rayClassCoeff M C n) = Nat.card T
  calc
    (∑ n ∈ s, rayClassCoeff M C n) =
        ∑ m : ↥s, Nat.card (F m) := by
      exact (Finset.sum_attach s (rayClassCoeff M C)).symm
    _ = Nat.card (Σ m : ↥s, F m) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = Nat.card T := Nat.card_congr e
end NumberField.Modulus.NFRay
