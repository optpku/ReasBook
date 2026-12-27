/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Translate
public import NumberFields_Keune_2023.Ch15.Exercise_15_98_Transfer

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false

variable {G : Type u} [Group G] {H : Subgroup G}
open MulAction

/-- The element used in mathlib's difference of left transversals. -/
def delta (T : H.LeftTransversal) (g : G) (x : G ⧸ H) : H :=
  let α := T.2.leftQuotientEquiv
  let β := (g • T).2.leftQuotientEquiv
  ⟨(α x : G)⁻¹ * β x,
    QuotientGroup.leftRel_apply.mp <|
      Quotient.exact' ((α.symm_apply_apply x).trans (β.symm_apply_apply x).symm)⟩

lemma delta_mul (T : H.LeftTransversal) (g h : G) (x : G ⧸ H) :
    delta T (g*h) x = delta T g x * delta T h (g⁻¹ • x) := by
  apply Subtype.ext
  simp only [delta,Subgroup.coe_mul,smul_apply_eq_smul_apply_inv_smul,
    smul_eq_mul,mul_inv_rev,mul_smul,mul_assoc,mul_inv_cancel_left]

set_option maxHeartbeats 2000000 in
/-- Vanishing of the transfer from a finite group into its derived group,
tested through any homomorphism from the latter to an abelian group. -/
lemma transfer_one [Finite G] {B : Type v} [CommGroup B]
    (φ : _root_.commutator G →* B) (g : G) : MonoidHom.transfer φ g = 1 := by
  let D := _root_.commutator G
  let T : D.LeftTransversal := default
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (Abelianization G) := D.fintypeQuotientOfFiniteIndex
  let d : G → Abelianization G → Additive B :=
    fun y a => Additive.ofMul (φ (delta T y a))
  have hd (y z : G) (a : Abelianization G) :
      d (y*z) a = d y a + d z ((Abelianization.of y)⁻¹ * a) := by
    change Additive.ofMul (φ (delta T (y*z) a)) = _
    rw [delta_mul,map_mul]
    have he (b : G ⧸ D) : y⁻¹ • b = (Abelianization.of y)⁻¹ * (show Abelianization G from b) := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D b
      rfl
    rw [he]
    rfl
  have hz := sum_zero d hd g
  rw [MonoidHom.transfer_def φ T]
  apply Additive.ofMul.injective
  unfold leftTransversals.diff
  rw [ofMul_prod]
  exact hz

end Subgroup.NFTransfer
