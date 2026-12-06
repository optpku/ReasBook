/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.PrintedTheorem_20_8
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace ANTLocal.Ch20.OddCharacteristicRetry

/-- The odd-characteristic splitting polynomial (20.5), evaluated at one
coordinate. -/
noncomputable def oddSplitter {E : Type*} [Field E] [Fintype E] (a : E) : E :=
  a ^ ((Fintype.card E - 1) / 2) - 1

/-- Two coordinates fail to distinguish their factors precisely when their
splitter values are on the same side of zero. -/
def SameSplitSide {E : Type*} [Field E] [Fintype E] (a b : E) : Prop :=
  (oddSplitter a = 0 ∧ oddSplitter b = 0) ∨
    (oddSplitter a ≠ 0 ∧ oddSplitter b ≠ 0)

private theorem card_eq_twice_exponent_add_one {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    Fintype.card E = 2 * ((Fintype.card E - 1) / 2) + 1 := by
  have hodd := FiniteField.odd_card_of_char_ne_two hchar.ne'
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  omega

private theorem exponent_positive {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    0 < (Fintype.card E - 1) / 2 := by
  have hcard := card_eq_twice_exponent_add_one hchar
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  omega

private theorem card_at_least_three {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) : 3 ≤ Fintype.card E := by
  have hcard := card_eq_twice_exponent_add_one hchar
  have he := exponent_positive hchar
  omega

/-- At the zero coordinate the splitter value is `-1`. -/
theorem oddSplitter_at_zero {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) : oddSplitter (0 : E) = -1 := by
  have he : 0 < (Fintype.card E - 1) / 2 := exponent_positive hchar
  change (0 : E) ^ ((Fintype.card E - 1) / 2) - 1 = -1
  rw [zero_pow he.ne']
  ring

/-- Away from zero, the splitter value is either zero or `-2`. This is the
value classification needed for the zero/nonzero retry analysis. -/
theorem oddSplitter_eq_zero_or_neg_two_of_ne_zero {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) {a : E} (ha : a ≠ 0) :
    oddSplitter a = 0 ∨ oddSplitter a = -2 := by
  let e := (Fintype.card E - 1) / 2
  have hcard := card_eq_twice_exponent_add_one hchar
  have he2 : 2 * e = Fintype.card E - 1 := by
    dsimp [e]
    omega
  have hsq : (a ^ e) ^ 2 = 1 := by
    calc
      (a ^ e) ^ 2 = a ^ (e * 2) := (pow_mul a e 2).symm
      _ = a ^ (2 * e) := by congr 1; omega
      _ = a ^ (Fintype.card E - 1) := by rw [he2]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one a ha
  have hfactor : (a ^ e - 1) * (a ^ e + 1) = 0 := by
    calc
      (a ^ e - 1) * (a ^ e + 1) = (a ^ e) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  change a ^ e - 1 = 0 ∨ a ^ e - 1 = -2
  rcases mul_eq_zero.mp hfactor with hz | hnz
  · exact Or.inl hz
  · right
    have hval : a ^ e = -1 := by
      calc
        a ^ e = (a ^ e + 1) - 1 := by ring
        _ = -1 := by rw [hnz]; ring
    rw [hval]
    ring

/-- The zero fiber has exactly `(q - 1) / 2` elements. -/
theorem oddSplitter_zero_fiber_card {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    Nat.card {a : E // oddSplitter a = 0} = (Fintype.card E - 1) / 2 := by
  classical
  simpa only [Nat.card_eq_fintype_card, oddSplitter] using
    (ANTLocal.Ch20.PrintedTheorem_20_8.zero_splitter_fiber_card
      (E := E) hchar)

/-- Consequently, the nonzero fiber has `(q + 1) / 2 = (q - 1)/2 + 1`
elements. No count of uncharged computation is involved in this statement. -/
theorem oddSplitter_nonzero_fiber_card {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    Nat.card {a : E // oddSplitter a ≠ 0} = (Fintype.card E - 1) / 2 + 1 := by
  classical
  have hz : Fintype.card {a : E // oddSplitter a = 0} =
      (Fintype.card E - 1) / 2 := by
    simpa only [Nat.card_eq_fintype_card] using oddSplitter_zero_fiber_card hchar
  have hc := Fintype.card_subtype_compl (fun a : E => oddSplitter a = 0)
  have hcard := card_eq_twice_exponent_add_one hchar
  calc
    Nat.card {a : E // oddSplitter a ≠ 0} =
        Fintype.card {a : E // oddSplitter a ≠ 0} := Nat.card_eq_fintype_card
    _ = Fintype.card E - Fintype.card {a : E // oddSplitter a = 0} := hc
    _ = Fintype.card E - (Fintype.card E - 1) / 2 := by rw [hz]
    _ = (Fintype.card E - 1) / 2 + 1 := by omega

/-- The same-side event for two independent coordinates is the disjoint sum of
two zero coordinates and two nonzero coordinates. -/
noncomputable def sameSplitSideEquiv {E : Type*} [Field E] [Fintype E] :
    {ab : E × E // SameSplitSide ab.1 ab.2} ≃
      ({a : E // oddSplitter a = 0} × {b : E // oddSplitter b = 0}) ⊕
        ({a : E // oddSplitter a ≠ 0} × {b : E // oddSplitter b ≠ 0}) where
  toFun := fun ab => by
    classical
    rcases ab with ⟨⟨a, b⟩, hab⟩
    exact if ha : oddSplitter a = 0 then
      Sum.inl (⟨a,ha⟩,⟨b,(hab.resolve_right (fun h => h.1 ha)).2⟩)
    else
      Sum.inr (⟨a,ha⟩,⟨b,(hab.resolve_left (fun h => ha h.1)).2⟩)
  invFun := fun z => by
    rcases z with z | z
    · exact ⟨((z.1 : E), (z.2 : E)), Or.inl ⟨z.1.property, z.2.property⟩⟩
    · exact ⟨((z.1 : E), (z.2 : E)), Or.inr ⟨z.1.property, z.2.property⟩⟩
  left_inv := by
    classical
    rintro ⟨⟨a, b⟩, hab⟩
    by_cases ha : oddSplitter a = 0 <;> simp [ha]
  right_inv := by
    classical
    rintro (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩) <;> simp [ha]


/-- Exact cardinality of the two-coordinate failure event. -/
theorem sameSplitSide_card {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    Nat.card {ab : E × E // SameSplitSide ab.1 ab.2} =
      ((Fintype.card E - 1) / 2) * ((Fintype.card E - 1) / 2) +
        (((Fintype.card E - 1) / 2) + 1) *
          (((Fintype.card E - 1) / 2) + 1) := by
  classical
  rw [Nat.card_congr (sameSplitSideEquiv (E := E))]
  simp only [Nat.card_sum, Nat.card_prod, oddSplitter_zero_fiber_card hchar,
    oddSplitter_nonzero_fiber_card hchar]

/-- Normalized counting form of the probability of two independent uniform
coordinates lying on the same side. This is exactly the expression printed in
the proof preceding Theorem 20.8. -/
theorem sameSplitSide_uniform_count_ratio {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    (Nat.card {ab : E × E // SameSplitSide ab.1 ab.2} : ℚ) /
        (Fintype.card E : ℚ) ^ 2 =
      (((Fintype.card E : ℚ) - 1) / (2 * (Fintype.card E : ℚ))) ^ 2 +
        (((Fintype.card E : ℚ) + 1) / (2 * (Fintype.card E : ℚ))) ^ 2 := by
  have hcard := card_eq_twice_exponent_add_one hchar
  have hqcast : (Fintype.card E : ℚ) =
      2 * (((Fintype.card E - 1) / 2 : ℕ) : ℚ) + 1 := by
    exact_mod_cast hcard
  rw [sameSplitSide_card hchar]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hqcast]
  have he0 : (0 : ℚ) ≤ (((Fintype.card E - 1) / 2 : ℕ) : ℚ) :=
    Nat.cast_nonneg _
  have hdenpos : (0 : ℚ) <
      2 * (((Fintype.card E - 1) / 2 : ℕ) : ℚ) + 1 := by
    linarith
  have hden : 2 * (((Fintype.card E - 1) / 2 : ℕ) : ℚ) + 1 ≠ 0 :=
    ne_of_gt hdenpos
  field_simp [hden]
  <;> ring

/-- The uniform two-coordinate failure mass is at most `5/9`. -/
theorem sameSplitSide_uniform_count_ratio_le {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    (Nat.card {ab : E × E // SameSplitSide ab.1 ab.2} : ℚ) /
        (Fintype.card E : ℚ) ^ 2 ≤ 5 / 9 := by
  rw [sameSplitSide_uniform_count_ratio hchar]
  obtain ⟨hEq,hBound⟩ := ANTLocal.Ch20.PrintedTheorem_20_8.two_factor_same_side_bound
    (Fintype.card E) (card_at_least_three hchar)
  rw [hEq]
  exact hBound

open scoped ENNReal

/-- Companion bridge: the exact coordinate analysis supplies the `5/9`
constant, while the already-present geometric argument bounds any abstract
survival sequence satisfying the corresponding conditional recurrence.
The survival sequence still has to be constructed from an actual EDF tape. -/
theorem odd_characteristic_classification_and_retry {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) (survival : ℕ → ℝ≥0∞)
    (start : survival 0 ≤ 1)
    (step : ∀ n, survival (n + 1) ≤ (5 / 9) * survival n) :
    (Nat.card {ab : E × E // SameSplitSide ab.1 ab.2} : ℚ) /
        (Fintype.card E : ℚ) ^ 2 ≤ 5 / 9 ∧
      (∑' n, survival n) ≤ 9 / 4 := by
  exact ⟨sameSplitSide_uniform_count_ratio_le hchar,
    ANTLocal.Ch20.PrintedTheorem_20_8.pair_survival_sum_le survival start step⟩

end ANTLocal.Ch20.OddCharacteristicRetry

end
