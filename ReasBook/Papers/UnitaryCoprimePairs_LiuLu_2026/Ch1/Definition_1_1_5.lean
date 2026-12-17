/-
Authors: Yankun Wang
-/

module
public import UnitaryCoprimePairs_LiuLu_2026.Ch1.Definition_1_1_4
@[expose] public section
namespace Nat

def UnitaryCoprime (a b : ℕ) : Prop := gcdUnitary a b = 1
def SemiUnitaryCoprime (a b : ℕ) : Prop := gcdSemi a b = 1

theorem Coprime.unitaryCoprime {a b : ℕ} (h : Nat.Coprime a b) : UnitaryCoprime a b := by
  unfold UnitaryCoprime
  have hd : gcdUnitary a b ∣ Nat.gcd a b := Nat.dvd_gcd
    (gcdUnitary_dvd_left a b).2.1 (gcdUnitary_dvd_right a b).2.1
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem Coprime.semiUnitaryCoprime {a b : ℕ} (h : Nat.Coprime a b) :
    SemiUnitaryCoprime a b := by
  unfold SemiUnitaryCoprime
  have hd : gcdSemi a b ∣ Nat.gcd a b := Nat.dvd_gcd
    (gcdSemi_dvd a b) (isUnitaryDivisor_gcdSemi a b).2.1
  rw [h] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- The reverse implication fails even for positive inputs. -/
def UnitaryConverseFailure : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ UnitaryCoprime a b ∧
    SemiUnitaryCoprime a b ∧ ¬ Nat.Coprime a b
theorem gcdSemi_two_four : gcdSemi 2 4 = 1 := by
  have hdiv := gcdSemi_dvd 2 4
  have hunit := isUnitaryDivisor_gcdSemi 2 4
  have hbound := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  generalize hval : gcdSemi 2 4 = d at *
  interval_cases d <;> norm_num [IsUnitaryDivisor, Nat.Coprime] at *

theorem gcdUnitary_two_four : gcdUnitary 2 4 = 1 := by
  have hunit := gcdUnitary_dvd_right 2 4
  have hdiv := (gcdUnitary_dvd_left 2 4).2.1
  have hbound := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  generalize hval : gcdUnitary 2 4 = d at *
  interval_cases d <;> norm_num [IsUnitaryDivisor, Nat.Coprime] at *

theorem unitaryConverseFailure_proof : UnitaryConverseFailure := by
  exact ⟨2, 4, by decide, by decide, gcdUnitary_two_four, gcdSemi_two_four, by decide⟩

/-- Entire substantive claim attached to Definition 1.1.5. -/
def UnitaryCoprimalityStatement : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    UnitaryCoprime a b ∧ SemiUnitaryCoprime a b) ∧ UnitaryConverseFailure
theorem unitaryCoprimalityStatement_proof : UnitaryCoprimalityStatement :=
  ⟨fun _ _ _ _ h ↦ ⟨h.unitaryCoprime, h.semiUnitaryCoprime⟩,
    unitaryConverseFailure_proof⟩
end Nat
