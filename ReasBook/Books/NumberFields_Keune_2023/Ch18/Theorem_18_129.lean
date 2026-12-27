/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_124_InducedCharacter
public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation

/-! # Theorem 18.64 · Keune, *Number Fields* -/

@[expose] public section

open scoped BigOperators

namespace NumberField

open scoped Classical in
theorem normRelation_sum_induced_trivialCharacter_eq_zero_18_129
    {G : Type*} [Group G] [Fintype G] (n : Subgroup G →₀ ℤ) (hn : IsNormRelation n) :
    ∑ H ∈ n.support,
      (n H * (Nat.card H : ℤ)) • Representation.inducedCharacter H (fun _ => 1) = 0 := by
  classical
  change (∑ H ∈ n.support, n H • normElement H) = 0 at hn
  have hcoeff (x : G) :
      (∑ H ∈ n.support, n H * (if x ∈ H then (1 : ℤ) else 0)) = 0 := by
    let c : MonoidAlgebra ℤ G →+ ℤ :=
      { toFun := fun f => f.coeff x
        map_zero' := by simp
        map_add' := by intro a b; simp }
    have hz (k : ℤ) (f : MonoidAlgebra ℤ G) :
        (k • f).coeff x = k • f.coeff x :=
      c.map_zsmul k f
    calc
      _ = ∑ H ∈ n.support, (n H • normElement H).coeff x := by
        apply Finset.sum_congr rfl
        intro H _
        rw [hz, normElement_coeff]
        by_cases h : x ∈ H <;> simp [h]
      _ = 0 := by
        change (∑ H ∈ n.support, c (n H • normElement H)) = 0
        rw [← map_sum, hn, map_zero]
  have hcomplex (x : G) :
      (∑ H ∈ n.support, (n H : ℂ) * (if x ∈ H then (1 : ℂ) else 0)) = 0 := by
    calc
      _ = ∑ H ∈ n.support,
          ((n H * (if x ∈ H then (1 : ℤ) else 0) : ℤ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro H _
        by_cases h : x ∈ H <;> simp [h]
      _ = 0 := by
        simpa only [Int.cast_sum, Int.cast_zero] using
          congrArg (fun z : ℤ => (z : ℂ)) (hcoeff x)
  funext g
  simp only [Finset.sum_apply, Pi.zero_apply]
  have hterm (H : Subgroup G) :
      ((n H * (Nat.card H : ℤ)) •
        Representation.inducedCharacter H (fun _ => (1 : ℂ))) g =
      ∑ t : G, (n H : ℂ) * (if t⁻¹ * g * t ∈ H then (1 : ℂ) else 0) := by
    have hcard : (Nat.card H : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Nat.card_pos (α := H)))
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      Representation.inducedCharacter, ← Nat.card_eq_fintype_card]
    rw [← mul_assoc, mul_assoc (n H : ℂ), mul_inv_cancel₀ hcard, mul_one,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t⁻¹ * g * t ∈ H <;> simp [ht]
  calc
    _ = ∑ H ∈ n.support, ∑ t : G,
        (n H : ℂ) * (if t⁻¹ * g * t ∈ H then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl (fun H _ => hterm H)
    _ = ∑ t : G, ∑ H ∈ n.support,
        (n H : ℂ) * (if t⁻¹ * g * t ∈ H then (1 : ℂ) else 0) :=
      Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero (fun t _ => hcomplex (t⁻¹ * g * t))

end NumberField
