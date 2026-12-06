/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_3

/-! # Theorem 6 5 5: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem infinite_cyclic_classification (G : Type*) [AddCommGroup G] [IsAddCyclic G]
    [Infinite G] :
    Nonempty (G ≃+ ℤ) ∧
      (∃ e : ℕ ≃ AddSubgroup G, ∀ m, e m = integerImage (G := G) (m : ℤ)) ∧
      (∀ m : ℕ, IsAddCyclic (integerImage (G := G) (m : ℤ))) ∧
      (∀ m m' : ℕ, integerImage (G := G) (m : ℤ) ≤ integerImage (m' : ℤ) ↔ m' ∣ m) := by
        classical
        let φ : ℤ ≃+ G := intCyclicAddEquiv
        let image (m : ℕ) : AddSubgroup G := integerImage (G := G) (m : ℤ)
        have hmap (m : ℕ) : (AddSubgroup.zmultiples (m : ℤ)).map φ.toAddMonoidHom = image m := by
          ext x
          change (∃ z ∈ AddSubgroup.zmultiples (m : ℤ), φ z = x) ↔ ∃ y : G, (m : ℤ) • y = x
          constructor
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp hz
            refine ⟨φ k, ?_⟩
            rw [← map_zsmul]
            apply congrArg φ
            simpa only [Int.zsmul_eq_mul] using hk.symm
          · rintro ⟨y, rfl⟩
            refine ⟨(m : ℤ) * φ.symm y, Int.mem_zmultiples_iff.mpr ⟨φ.symm y, rfl⟩, ?_⟩
            rw [← Int.zsmul_eq_mul, map_zsmul, AddEquiv.apply_symm_apply]
        have hdiv (m n : ℕ) : image m ≤ image n ↔ n ∣ m := by
          rw [← hmap m, ← hmap n, ← Ch6.zmultiples_subset_iff_nat]
          constructor
          · intro h z hz
            obtain ⟨w, hw, he⟩ := h ⟨z, hz, rfl⟩
            have he' : w = z := φ.injective he
            exact he' ▸ hw
          · exact AddSubgroup.map_mono
        have hbij : Function.Bijective image := by
          constructor
          · intro m n h
            exact Nat.dvd_antisymm ((hdiv n m).mp (le_of_eq h.symm)) ((hdiv m n).mp (le_of_eq h))
          · intro H
            obtain ⟨m, hm, _⟩ := Ch6.eq_zmultiples_of_nonneg (H.comap φ.toAddMonoidHom)
            refine ⟨m, ?_⟩
            rw [← hmap, ← hm]
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact hy
            · intro hx
              refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
              change φ (φ.symm x) ∈ H
              simpa only [φ.apply_symm_apply] using hx
        exact ⟨⟨φ.symm⟩, ⟨Equiv.ofBijective image hbij, fun m => rfl⟩, fun m => inferInstance, hdiv⟩

end ANT.Ch6

end
