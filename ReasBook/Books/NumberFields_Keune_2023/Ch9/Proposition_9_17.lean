/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Square
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_QuadraticDiscriminant
public import NumberFields_Keune_2023.Ch9.Definition_9_13
public import NumberFields_Keune_2023.Ch9.Proposition_9_17_Abelian

/-! # Proposition 9.13 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace IsCyclotomicExtension.Rat
open Polynomial
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1700000 in
lemma quadraticField_level (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] (n : ℕ) (hn : 0 < n) :
    n ∈ cyclotomicLevels (QuadraticField m) ↔ (quadraticDiscriminant m).natAbs ∣ n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let L := CyclotomicField n ℚ
  letI : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  rw [← NFQuad.all_square n L m Fact.out]
  constructor
  · rintro ⟨_,⟨f⟩⟩
    exact ⟨f (QuadraticField.sqrt m),by rw [← map_pow,QuadraticField.sqrt_sq,map_intCast]⟩
  · rintro ⟨x,hx⟩
    let f : ℚ[X] := X^2-C (m:ℚ)
    have hroot : eval₂ (Algebra.ofId ℚ L).toRingHom x f = 0 := by
      unfold f
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hx]
      simp
    exact ⟨hn,⟨AdjoinRoot.liftAlgHom (p := f) (Algebra.ofId ℚ L) x hroot⟩⟩

set_option maxHeartbeats 1700000 in
theorem quadraticField_conductor (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)] :
    conductor (QuadraticField m) = (quadraticDiscriminant m).natAbs := by
  have hp : 0 < (quadraticDiscriminant m).natAbs := by
    have h := (Fact.out : Squarefree m).ne_zero
    apply Int.natAbs_pos.mpr
    unfold quadraticDiscriminant
    split <;> simp [h]
  have h := (quadraticField_level m _ hp).mpr (dvd_refl _)
  unfold conductor
  apply le_antisymm (Nat.sInf_le h)
  have hs := Nat.sInf_mem (show (cyclotomicLevels (QuadraticField m)).Nonempty from ⟨_,h⟩)
  exact Nat.le_of_dvd hs.1 ((quadraticField_level m _ hs.1).mp hs)

end IsCyclotomicExtension.Rat
