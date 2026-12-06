/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 1: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem cyclic_generated_multiple {G : Type*} [AddCommGroup G]
    (a : G) (ha : AddSubgroup.zmultiples a = ⊤) (m : ℤ) :
    AddSubgroup.zmultiples (m • a) = integerImage m := by
      ext x
      change (x ∈ AddSubgroup.zmultiples (m • a)) ↔ ∃ t : G, m • t = x
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n • a, by rw [smul_comm]⟩
      · rintro ⟨t, rfl⟩
        have ht : t ∈ AddSubgroup.zmultiples a := by
          rw [ha]
          exact AddSubgroup.mem_top _
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
        exact ⟨n, by rw [smul_comm]⟩

end ANT.Ch6

end
