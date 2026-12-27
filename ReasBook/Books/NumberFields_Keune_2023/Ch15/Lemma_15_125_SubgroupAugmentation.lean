/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.Tactic.NoncommRing
public import NumberFields_Keune_2023.Ch15.Lemma_15_123_Augmentation
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.RestrictScalars

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u

namespace MonoidAlgebra

variable (G : Type u) [Group G]

/-- The image `I(H)` in `ℤ[G]` of the augmentation ideal of the subgroup `H ≤ G`: the
`ℤ`-submodule of `ℤ[G]` spanned by the elements `σ - 1`, `σ : H`. -/
def augmentationSubmodule (H : Subgroup G) : Submodule ℤ ℤ[G] :=
  Submodule.span ℤ (Set.range fun τ : H => MonoidAlgebra.of ℤ G (τ : G) - 1)

/-- The generator `σ - 1` of `I(H)` lies in `augmentationSubmodule H`. -/
theorem of_sub_one_mem_augmentationSubmodule (H : Subgroup G) (τ : H) :
    MonoidAlgebra.of ℤ G (τ : G) - 1 ∈ augmentationSubmodule G H := by
  exact Submodule.subset_span ⟨τ, rfl⟩

/-- The image `I(H)` of the subgroup augmentation ideal is the `ℤ`-span of the elements
`σ - 1`, `σ : H`. -/
theorem augmentationSubmodule_eq_span (H : Subgroup G) :
    augmentationSubmodule G H
      = Submodule.span ℤ (Set.range fun τ : H => MonoidAlgebra.of ℤ G (τ : G) - 1) := by
  rfl

/-- The image `I(H)` of the subgroup augmentation ideal is contained in the augmentation ideal
`I(G)` of `ℤ[G]`, regarded as a `ℤ`-submodule by restriction of scalars. -/
theorem augmentationSubmodule_le_augmentationIdeal (H : Subgroup G) :
    augmentationSubmodule G H ≤ (augmentationIdeal G).restrictScalars ℤ := by
  unfold augmentationSubmodule
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨τ, rfl⟩
  exact of_sub_one_mem_augmentationIdeal G (τ : G)

def augmentationSubmoduleMul (H : Subgroup G) : Submodule ℤ ℤ[G] :=
  augmentationSubmodule G H * (augmentationIdeal G).restrictScalars ℤ

def augmentationSubmoduleSup (H : Subgroup G) : Submodule ℤ ℤ[G] :=
  augmentationSubmodule G H ⊔ augmentationSubmoduleMul G H

/-- The square `I(H)²` is contained in the product `I(H)I(G)`, because `I(H) ≤ I(G)`. This is
the well-definedness input for the map on cotangents induced by the inclusion
`I(H) ↪ I(H) + I(H)I(G)`. -/
theorem augmentationSubmodule_sq_le_mul (H : Subgroup G) :
    (augmentationSubmodule G H) ^ 2 ≤ augmentationSubmoduleMul G H := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ' _ one_ne_zero, Submodule.pow_one]
  have hin : augmentationSubmodule G H ≤ (augmentationIdeal G).restrictScalars ℤ := by
    unfold augmentationSubmodule
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    exact of_sub_one_mem_augmentationIdeal G (τ : G)
  unfold augmentationSubmoduleMul
  refine Submodule.mul_le.mpr ?_
  intro x hx y hy
  exact Submodule.mul_mem_mul hx (hin hy)

/-- The product `I(H)I(G)` is contained in the sum `I(H) + I(H)I(G)`. -/
theorem augmentationSubmoduleMul_le_sup (H : Subgroup G) :
    augmentationSubmoduleMul G H ≤ augmentationSubmoduleSup G H := by
  exact le_sup_right

theorem augmentationSubmodule_le_sup (H : Subgroup G) :
    augmentationSubmodule G H ≤ augmentationSubmoduleSup G H := by
  exact le_sup_left

/-- The cotangent `I(H) ⧸ I(H)²` of the image of the subgroup augmentation ideal: the quotient
of the type `I(H)` by the `ℤ`-submodule of those `x ∈ I(H)` whose image in `ℤ[G]` lies in
`I(H)²`. -/
abbrev augmentationSubmoduleCotangent (H : Subgroup G) : Type u :=
  ↥(augmentationSubmodule G H) ⧸
    Submodule.comap (augmentationSubmodule G H).subtype ((augmentationSubmodule G H) ^ 2)

/-- The quotient map `I(H) → I(H) ⧸ I(H)²`; its kernel is computed by
`toAugmentationSubmoduleCotangent_eq_zero`. -/
def toAugmentationSubmoduleCotangent (H : Subgroup G) :
    augmentationSubmodule G H →ₗ[ℤ] augmentationSubmoduleCotangent G H :=
  Submodule.mkQ _

/-- The kernel of the quotient map `I(H) → I(H) ⧸ I(H)²`: the class of `x ∈ I(H)` vanishes if
and only if `x ∈ I(H)²`. -/
theorem toAugmentationSubmoduleCotangent_eq_zero (H : Subgroup G)
    (x : augmentationSubmodule G H) :
    toAugmentationSubmoduleCotangent G H x = 0 ↔
      (x : ℤ[G]) ∈ (augmentationSubmodule G H) ^ 2 := by
  exact Submodule.Quotient.mk_eq_zero _

abbrev augmentationSubmoduleSupQuotient (H : Subgroup G) : Type u :=
  ↥(augmentationSubmoduleSup G H) ⧸
    Submodule.comap (augmentationSubmoduleSup G H).subtype (augmentationSubmoduleMul G H)

/-- The quotient map `I(H) + I(H)I(G) → (I(H) + I(H)I(G)) ⧸ I(H)I(G)`; its kernel is computed by
`toAugmentationSubmoduleSupQuotient_eq_zero`. -/
def toAugmentationSubmoduleSupQuotient (H : Subgroup G) :
    augmentationSubmoduleSup G H →ₗ[ℤ] augmentationSubmoduleSupQuotient G H :=
  Submodule.mkQ _

/-- The kernel of the quotient map of `(I(H) + I(H)I(G)) ⧸ I(H)I(G)`: the class of `x` vanishes
if and only if `x ∈ I(H)I(G)`. -/
theorem toAugmentationSubmoduleSupQuotient_eq_zero (H : Subgroup G)
    (x : augmentationSubmoduleSup G H) :
    toAugmentationSubmoduleSupQuotient G H x = 0 ↔
      (x : ℤ[G]) ∈ augmentationSubmoduleMul G H := by
  exact Submodule.Quotient.mk_eq_zero _

theorem augmentationSubmodule_inf_mul_eq_sq (H : Subgroup G) [Finite G] :
    augmentationSubmodule G H ⊓ augmentationSubmoduleMul G H
      = (augmentationSubmodule G H) ^ 2 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ' _ one_ne_zero, Submodule.pow_one]
  have hgen (h : H) : MonoidAlgebra.of ℤ G (h : G) - 1 ∈ augmentationSubmodule G H :=
    Submodule.subset_span ⟨h, rfl⟩
  have hin : augmentationSubmodule G H ≤ (augmentationIdeal G).restrictScalars ℤ := by
    unfold augmentationSubmodule
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact of_sub_one_mem_augmentationIdeal G (h : G)
  let q : G → Quotient (QuotientGroup.rightRel H) := Quotient.mk _
  have hex : ∀ a : Quotient (QuotientGroup.rightRel H), ∃ g : G, q g = a := by
    intro a
    exact Quotient.exists_rep a
  choose s hs using hex
  let r : Quotient (QuotientGroup.rightRel H) → G := fun a => if a = q 1 then 1 else s a
  have hr (a : Quotient (QuotientGroup.rightRel H)) : q (r a) = a := by
    dsimp [r]
    split
    · exact ‹a = q 1›.symm
    · exact hs a
  have hq (h : H) (x : G) : q ((h : G) * x) = q x := by
    symm
    apply Quotient.sound
    change QuotientGroup.rightRel H x ((h : G) * x)
    rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
    exact h.property
  let p : G → G := fun x => x * (r (q x))⁻¹
  have hp_mem (x : G) : p x ∈ H := by
    have e : QuotientGroup.rightRel H (r (q x)) x := Quotient.exact (hr (q x))
    rw [QuotientGroup.rightRel_apply] at e
    exact e
  have hp_mul (h : H) (x : G) : p ((h : G) * x) = (h : G) * p x := by
    dsimp [p]
    rw [hq, mul_assoc]
  have hp_one : p 1 = 1 := by
    simp [p, r]
  have hp_fix (h : H) : p (h : G) = (h : G) := by
    simpa [hp_one] using hp_mul h 1
  let C : ℤ[G] →ₗ[ℤ] (G →₀ ℤ) :=
    { toFun := fun x => x.coeff, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let P : ℤ[G] →ₗ[ℤ] ℤ[G] := (Finsupp.linearCombination ℤ (fun g : G => MonoidAlgebra.of ℤ G (p g))).comp C
  have ho (g : G) : P (MonoidAlgebra.of ℤ G g) = MonoidAlgebra.of ℤ G (p g) := by
    change Finsupp.linearCombination ℤ (fun t : G => MonoidAlgebra.of ℤ G (p t)) (Finsupp.single g (1 : ℤ)) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hP_one : P 1 = 1 := by
    simpa only [hp_one, map_one] using ho 1
  have hfix (x : ℤ[G]) (hx : x ∈ augmentationSubmodule G H) : P x = x := by
    unfold augmentationSubmodule at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      rw [map_sub, ho, hp_fix, hP_one]
    | zero => exact map_zero P
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  have haug (x : ℤ[G]) : P x - augmentation G x • (1 : ℤ[G]) ∈ augmentationSubmodule G H := by
    induction x using MonoidAlgebra.induction_on with
    | hM g =>
      rw [ho, augmentation_of, one_smul]
      exact hgen ⟨p g, hp_mem g⟩
    | hadd x y hx hy =>
      rw [map_add, map_add, add_smul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | hsmul a x hx =>
      rw [map_smul, map_zsmul, smul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ a hx
  have hI (x : ℤ[G]) (hx : x ∈ (augmentationIdeal G).restrictScalars ℤ) : P x ∈ augmentationSubmodule G H := by
    change x ∈ augmentationIdeal G at hx
    rw [mem_augmentationIdeal_iff] at hx
    simpa [hx] using haug x
  have hleft (h : H) (x : ℤ[G]) : P (MonoidAlgebra.of ℤ G (h : G) * x) = MonoidAlgebra.of ℤ G (h : G) * P x := by
    induction x using MonoidAlgebra.induction_on with
    | hM g => rw [← map_mul, ho, hp_mul, map_mul, ho]
    | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | hsmul a x hx => simp only [mul_smul_comm, map_smul, hx]
  have hprod (y : ℤ[G]) (hy : y ∈ augmentationSubmodule G H) (x : ℤ[G]) : P (y * x) = y * P x := by
    unfold augmentationSubmodule at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      rw [sub_mul, one_mul, map_sub, hleft, sub_mul, one_mul]
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul, map_add, hy, hz, add_mul]
    | smul a y _ hy => simp only [smul_mul_assoc, map_smul, hy]
  have hclosed (y : ℤ[G]) (hy : y ∈ augmentationSubmodule G H) (x : ℤ[G]) (hx : x ∈ augmentationSubmodule G H) : y * x ∈ augmentationSubmodule G H := by
    unfold augmentationSubmodule at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      unfold augmentationSubmodule at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨k, rfl⟩ := hz
        have hm := Submodule.sub_mem (augmentationSubmodule G H) (Submodule.sub_mem _ (hgen (h * k)) (hgen h)) (hgen k)
        convert hm using 1
        simp only [Subgroup.coe_mul, map_mul, sub_mul, mul_sub, one_mul, mul_one]
        abel
      | zero => simp
      | add x z _ _ hx hz => rw [mul_add]; exact Submodule.add_mem _ hx hz
      | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ augmentationSubmodule G H * (augmentationIdeal G).restrictScalars ℤ := hx.2
    have hm : P x ∈ augmentationSubmodule G H * augmentationSubmodule G H := by
      refine Submodule.mul_induction_on hx' ?_ ?_
      · intro y hy z hz
        rw [hprod y hy z]
        exact Submodule.mul_mem_mul hy (hI z hz)
      · intro y z hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz
    rwa [hfix x hx.1] at hm
  · apply le_inf
    · exact Submodule.mul_le.mpr hclosed
    · unfold augmentationSubmoduleMul
      refine Submodule.mul_le.mpr ?_
      intro x hx y hy
      exact Submodule.mul_mem_mul hx (hin hy)

end MonoidAlgebra
