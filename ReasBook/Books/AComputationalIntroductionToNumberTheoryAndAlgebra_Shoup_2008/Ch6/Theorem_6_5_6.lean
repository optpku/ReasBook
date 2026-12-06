/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 6: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem finite_cyclic_classification (G : Type*) [AddCommGroup G] [IsAddCyclic G]
    [Finite G] (n : ℕ) (hn : Nat.card G = n) (hnpos : 0 < n) :
    Nonempty (G ≃+ ZMod n) ∧
    (∃ e : {d : ℕ // 0 < d ∧ d ∣ n} ≃ AddSubgroup G,
      ∀ d, e d = integerImage (G := G) (d.val : ℤ)) ∧
    (∀ d : ℕ, 0 < d → d ∣ n →
      IsAddCyclic (integerImage (G := G) (d : ℤ)) ∧
      Nat.card (integerImage (G := G) (d : ℤ)) = n / d ∧
      integerImage (G := G) (d : ℤ) = integerKernel ((n / d : ℕ) : ℤ)) ∧
    (∀ d d' : ℕ, 0 < d → 0 < d' → d ∣ n → d' ∣ n →
      (integerImage (G := G) (d : ℤ) ≤ integerImage (d' : ℤ) ↔ d' ∣ d)) ∧
    (∀ d : ℕ, 0 < d → d ∣ n → Nat.card {a : G // addOrderOf a = d} = d.totient) ∧
    (∀ m : ℤ, integerImage (G := G) m = integerImage (Nat.gcd m.natAbs n : ℤ) ∧
      integerKernel (G := G) m = integerKernel (Nat.gcd m.natAbs n : ℤ)) := by
        classical
        obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic G)
        have hord : addOrderOf g = n := (addOrderOf_eq_card_of_zmultiples_eq_top hg).trans hn
        have hann (x : G) : (n : ℤ) • x = 0 := by
          rw [natCast_zsmul, ← hn]
          exact card_nsmul_eq_zero'
        have hmultiple (m : ℤ) {x : G} :
            x ∈ integerImage (G := G) m ↔ ∃ y : G, m • y = x := by
          rfl
        have hzero (m : ℤ) (x : G) : x ∈ integerKernel (G := G) m ↔ m • x = 0 := by
          rfl
        have hhom (d : ℕ) : integerMultiplication (G := G) (d : ℤ) = nsmulAddMonoidHom d := by
          ext x
          change (d : ℤ) • x = d • x
          exact natCast_zsmul x d
        have hcardI (d : ℕ) (hd : d ∣ n) : Nat.card (integerImage (G := G) (d : ℤ)) = n / d := by
          rw [integerImage, hhom, IsAddCyclic.card_nsmulAddMonoidHom_range, hn, Nat.gcd_eq_right hd]
        have hcardK (d : ℕ) (hd : d ∣ n) : Nat.card (integerKernel (G := G) (d : ℤ)) = d := by
          rw [integerKernel, hhom, IsAddCyclic.card_nsmulAddMonoidHom_ker, hn, Nat.gcd_eq_right hd]
        have hdiv (d : ℕ) (hd : 0 < d) (hdn : d ∣ n) : 0 < n / d ∧ n / d ∣ n ∧ n / (n / d) = d := by
          have heq : n / d * d = n := Nat.div_mul_cancel hdn
          have hq := Nat.div_pos (Nat.le_of_dvd hnpos hdn) hd
          exact ⟨hq, ⟨d, heq.symm⟩, Nat.div_eq_of_eq_mul_left hq (by rw [Nat.mul_comm, heq])⟩
        have hIK (d : ℕ) (hd : 0 < d) (hdn : d ∣ n) :
            integerImage (G := G) (d : ℤ) = integerKernel ((n / d : ℕ) : ℤ) := by
          apply AddSubgroup.eq_of_le_of_card_ge
          · intro x hx
            obtain ⟨y, rfl⟩ := (hmultiple _).mp hx
            apply (hzero _ _).mpr
            rw [smul_smul, ← Nat.cast_mul, Nat.div_mul_cancel hdn, hann]
          · rw [hcardI d hdn, hcardK _ (hdiv d hd hdn).2.1]
        have hclass (H : AddSubgroup G) :
            Nat.card H ∣ n ∧ H = integerKernel (G := G) (Nat.card H : ℤ) := by
          have hh : Nat.card H ∣ n := hn ▸ AddSubgroup.card_addSubgroup_dvd_card H
          refine ⟨hh, AddSubgroup.eq_of_le_of_card_ge ?_ ?_⟩
          · intro x hx
            apply (hzero _ _).mpr
            have hy : (Nat.card H : ℤ) • (⟨x, hx⟩ : H) = 0 := by
              rw [natCast_zsmul]
              exact card_nsmul_eq_zero'
            exact congrArg Subtype.val hy
          · exact (hcardK _ hh).le
        let imageOf : {d : ℕ // 0 < d ∧ d ∣ n} → AddSubgroup G := fun d => integerImage (d.val : ℤ)
        have hinj : Function.Injective imageOf := by
          intro d e h
          apply Subtype.ext
          have hde := congrArg (fun H : AddSubgroup G => Nat.card H) h
          change Nat.card (integerImage (G := G) (d.val : ℤ)) =
            Nat.card (integerImage (G := G) (e.val : ℤ)) at hde
          rw [hcardI _ d.property.2, hcardI _ e.property.2] at hde
          rw [← (hdiv _ d.property.1 d.property.2).2.2, ← (hdiv _ e.property.1 e.property.2).2.2, hde]
        have hsurj : Function.Surjective imageOf := by
          intro H
          obtain ⟨hH, hk⟩ := hclass H
          obtain ⟨hd, hdvd, hquot⟩ := hdiv (Nat.card H) Nat.card_pos hH
          refine ⟨⟨n / Nat.card H, hd, hdvd⟩, ?_⟩
          change integerImage (G := G) (↑(n / Nat.card H : ℕ)) = H
          rw [hIK _ hd hdvd, hquot, ← hk]
        refine ⟨?_, ⟨Equiv.ofBijective imageOf ⟨hinj, hsurj⟩, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
        · rw [← hn]
          exact ⟨(zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).symm⟩
        · intro d hd hdn
          exact ⟨inferInstance, hcardI d hdn, hIK d hd hdn⟩
        · intro d e hd he hdn hen
          constructor
          · intro hle
            have hx : (d : ℤ) • g ∈ integerImage (G := G) (e : ℤ) :=
              hle ((hmultiple _).mpr ⟨g, rfl⟩)
            obtain ⟨x, hx⟩ := (hmultiple _).mp hx
            have xg : x ∈ AddSubgroup.zmultiples g := hg.ge (AddSubgroup.mem_top x)
            obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp xg
            rw [smul_smul] at hx
            have hng : (n : ℤ) ∣ (d : ℤ) - (e : ℤ) * a := by
              rw [← hord, addOrderOf_dvd_iff_zsmul_eq_zero, sub_smul, hx, sub_self]
            apply Int.natCast_dvd_natCast.mp
            have he' : (e : ℤ) ∣ ((d : ℤ) - (e : ℤ) * a) := (Int.natCast_dvd_natCast.mpr hen).trans hng
            simpa using dvd_add he' (dvd_mul_right (e : ℤ) a)
          · intro h
            obtain ⟨q, rfl⟩ := h
            intro x hx
            obtain ⟨y, rfl⟩ := (hmultiple _).mp hx
            exact (hmultiple _).mpr ⟨(q : ℤ) • y, by rw [smul_smul, ← Nat.cast_mul]⟩
        · intro d hd hdn
          letI := Fintype.ofFinite G
          let S : Set G := {a | addOrderOf a = d}
          letI : Fintype S := Fintype.ofFinite S
          have hS : S.toFinset = Finset.univ.filter (fun a : G => addOrderOf a = d) := by
            ext x
            simp [S]
          change Nat.card S = d.totient
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card S, hS]
          apply IsAddCyclic.card_addOrderOf_eq_totient
          simpa only [← Nat.card_eq_fintype_card, hn] using hdn
        · intro m
          let d := Nat.gcd m.natAbs n
          have hleft : (d : ℤ) ∣ m := Int.gcd_dvd_left m (n : ℤ)
          have hbez : (d : ℤ) = m * Int.gcdA m (n : ℤ) + (n : ℤ) * Int.gcdB m (n : ℤ) :=
            by simpa only [d, Int.gcd, Int.natAbs_natCast] using Int.gcd_eq_gcd_ab m (n : ℤ)
          have hsmul (x : G) : (d : ℤ) • x = m • (Int.gcdA m (n : ℤ) • x) := by
            rw [hbez, add_smul, ← smul_smul, ← smul_smul, hann, add_zero]
          constructor
          · ext x
            constructor
            · intro hx
              obtain ⟨y, rfl⟩ := (hmultiple _).mp hx
              obtain ⟨q, hq⟩ := hleft
              exact (hmultiple _).mpr ⟨q • y, by rw [smul_smul, ← hq]⟩
            · intro hx
              obtain ⟨y, rfl⟩ := (hmultiple _).mp hx
              exact (hmultiple _).mpr ⟨_, (hsmul y).symm⟩
          · ext x
            constructor
            · intro hx
              have hz := (hzero _ _).mp hx
              apply (hzero _ _).mpr
              rw [hsmul, smul_comm m _ x, hz, smul_zero]
            · intro hx
              have hz := (hzero _ _).mp hx
              obtain ⟨q, hq⟩ := hleft
              apply (hzero _ _).mpr
              rw [hq, mul_comm, ← smul_smul, hz, smul_zero]

end ANT.Ch6

end
