/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Relations

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M]

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Determinant trick for a crossed homomorphism. The augmentation of the
annihilator is nonzero and at most the order of the abelianization in absolute value. -/
lemma determinant (ε : R →+* ℤ) (d : G → M) (t : G → R)
    (he : ∀ g, ε (t g) = 1) (hd : ∀ g h, d (g * h) = d g + t g • d h) :
    ∃ r : R, (∀ g, r • d g = 0) ∧
      0 < (ε r).natAbs ∧ (ε r).natAbs ≤ Nat.card (Abelianization G) := by
  letI : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ _root_.commutator G))
  let P := relations ε d
  obtain ⟨f,hf⟩ := covers P (basic_relation ε d t he hd)
  letI : Finite ((G → ℤ) ⧸ P) := Finite.of_surjective f hf
  letI : P.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨b,hb,hi⟩ := relation_basis P
  have lift (j : G) : ∃ a : G → R, (∀ i, ε (a i) = b j i) ∧ ∑ i, a i • d i = 0 := hb j
  choose a ha hz using lift
  let A : Matrix G G R := Matrix.of (fun i j => a j i)
  have h : (ε A.det).natAbs = P.index := by
    rw [ε.map_det,← hi]
    have hm : ε.mapMatrix A = Matrix.of (fun i j => b j i) := by
      ext i j
      exact ha j i
    rw [hm]
  refine ⟨A.det,adjoint A d hz,?_⟩
  rw [h,AddSubgroup.index_eq_card]
  exact ⟨Nat.card_pos,Nat.card_le_card_of_surjective f hf⟩

end Subgroup.NFTransfer
