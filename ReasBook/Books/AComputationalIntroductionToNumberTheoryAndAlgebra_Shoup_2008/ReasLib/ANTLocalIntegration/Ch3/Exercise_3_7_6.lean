/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_7

/-! # Source bullet4: negative top register triggers divisor add-back, at most
twice. The estimate bound is the preceding source bullet, not a hypothesis of
the desired correction conclusion. All digit carries are signed floor splits. -/

@[expose] public section

namespace ANT.Ch3

def digitBlockValue (B : ℤ) (r : ℕ → ℤ) (i count : ℕ) : ℤ :=
  ∑ j ∈ Finset.range count, r (i + j) * B ^ j

/-- Lines12–16 add the full divisor value, including signed high carry. -/
theorem addBackPass_value (B : ℕ) (hB : 1 < B) (ell i : ℕ)
    (r b : ℕ → ℤ) :
    digitBlockValue B (addBackPass B ell b i r) i (ell + 1) =
      digitBlockValue B r i (ell + 1) + digitBlockValue B b 0 ell := by sorry

/-- The corrected BLOCK need not become nonnegative after the first add-back;
the source allows two passes. This arithmetic trace gives the exact bound. -/
def addBackValue (b : ℤ) : ℕ → ℤ → ℤ → ℤ × ℤ × ℕ
  | 0, r, q => (r, q, 0)
  | fuel + 1, r, q =>
      if r < 0 then
        let out := addBackValue b fuel (r + b) (q - 1)
        (out.1, out.2.1, out.2.2 + 1)
      else (r, q, 0)

theorem correction_negative_trigger (R b q : ℕ) (hb : 0 < b) :
    (R : ℤ) - (q : ℤ) * b < 0 ↔ R / b < q := by sorry

theorem correction_at_most_two (R b q : ℕ) (hb : 0 < b)
    (hlower : R / b ≤ q) (hupper : q ≤ R / b + 2) :
    let out := addBackValue b 2 ((R : ℤ) - (q : ℤ) * b) q
    out.1 = (R % b : ℕ) ∧ out.2.1 = (R / b : ℕ) ∧ out.2.2 ≤ 2 := by sorry

theorem correction_digit_ranges (B r b carry : ℤ) (hB : 1 < B)
    (hr : 0 ≤ r ∧ r < B) (hb : 0 ≤ b ∧ b < B) (hc : carry = 0 ∨ carry = 1) :
    0 ≤ r + b + carry ∧ r + b + carry ≤ 2 * B - 1 ∧
      ((r + b + carry) / B = 0 ∨ (r + b + carry) / B = 1) := by sorry

/-- The arithmetic two-pass bound applies to the actual signed digit registers. -/
theorem correction_digit_registers (B ell i R q : ℕ) (hB : 1 < B) (hell : 0 < ell)
    (bs : List ℕ) (hlen : bs.length = ell) (hbs : ∀ b ∈ bs, b < B)
    (hb : 0 < Nat.ofDigits B bs) (r : ℕ → ℤ)
    (hrdigits : ∀ j : ℕ, j < ell → 0 ≤ r (i + j) ∧ r (i + j) < B)
    (hvalue : digitBlockValue B r i (ell + 1) = (R : ℤ) - (q : ℤ) * Nat.ofDigits B bs)
    (hq : R / Nat.ofDigits B bs ≤ q ∧ q ≤ R / Nat.ofDigits B bs + 2) :
    let out := correctDivisionDigit B ell (fun j ↦ (bs.getD j 0 : ℤ)) i 2 r q
    0 ≤ out.1 (i + ell) ∧ out.2.2 ≤ 2 ∧
      out.2.1 = (R / Nat.ofDigits B bs : ℕ) ∧
      digitBlockValue B out.1 i (ell + 1) = (R % Nat.ofDigits B bs : ℕ) := by sorry

end ANT.Ch3

end
