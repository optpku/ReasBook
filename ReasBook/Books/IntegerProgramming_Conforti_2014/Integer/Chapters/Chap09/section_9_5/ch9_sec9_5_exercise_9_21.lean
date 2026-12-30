/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

open scoped Pointwise

section Exercise_9_21

open MulAction

variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (S : Set (Fin n))

/- Exercise 9.21 is a `core/canonical` recall in the permutation-action domain.

The owner abstraction for the stabilizer of a subset is `MulAction.stabilizer`; the bundled
subgroup and its induced group structure are already provided upstream, with set-level supporting
API such as `mem_stabilizer_set` living in the pointwise stabilizer file. -/
recall MulAction.stabilizer
#check (stabilizer G S : Subgroup G)
#synth Group ↥(stabilizer G S)

end Exercise_9_21

namespace Exercise921

variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (S : Set (Fin n))

/-- The pointwise action on *sets* takes the direct image. Membership only
requires preservation of the set as a whole. -/
theorem action (g : G) : g • S = (g.val '' S) := rfl

/-- Forget the subtype tag on the permutations in the setwise stabilizer. -/
def stabil : Subgroup (Equiv.Perm (Fin n)) :=
  (MulAction.stabilizer G S).map G.subtype

theorem mem (π : Equiv.Perm (Fin n)) :
    π ∈ stabil G S ↔ π ∈ G ∧ π '' S = S := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.property, (action G S g).symm.trans (MulAction.mem_stabilizer_iff.mp hg)⟩
  · rintro ⟨hG, hS⟩
    exact ⟨⟨π, hG⟩, MulAction.mem_stabilizer_iff.mpr ((action G S ⟨π, hG⟩).trans hS), rfl⟩

theorem empty : stabil G ∅ = G := by
  ext π
  simp [mem]

theorem univ : stabil G Set.univ = G := by
  ext π
  simp [mem, Set.image_univ, π.surjective.range_eq]

end Exercise921

/-- Exercise 9.21. The displayed set in the book is the carrier of a subgroup
of the permutation group, with multiplication and inverses inherited from G. -/
theorem exercise_9_21 {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (S : Set (Fin n)) :
    ∃ H : Subgroup (Equiv.Perm (Fin n)), H ≤ G ∧
      (H : Set (Equiv.Perm (Fin n))) = {π | π ∈ G ∧ π '' S = S} := by
  refine ⟨Exercise921.stabil G S, fun π h => ((Exercise921.mem G S π).mp h).1, ?_⟩
  exact Set.ext (Exercise921.mem G S)
