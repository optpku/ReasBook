/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_2_Strategy
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-! Signed digit operations built from the unsigned subroutines. Opposite signs use magnitude
subtraction, and signed division adjusts a nonexact quotient down to its floor. -/

@[expose] public section

namespace Ch3

def signedSignMul (a b : ℤ) : ℤ := a.sign * b.sign

theorem signedSignMul_def (a b : ℤ) : signedSignMul a b = a.sign * b.sign := rfl

def signedSignSub (a b : ℤ) : ℤ := if a < b then -1 else if a = b then 0 else 1

theorem signedSignSub_def (a b : ℤ) : signedSignSub a b = (a - b).sign := by sorry

def signedSignDiv (a b : ℤ) : ℤ :=
  if a = 0 ∨ b = 0 then 0
  else if a.sign ≠ b.sign then -1
  else if a.natAbs < b.natAbs then 0 else 1

theorem signedSignDiv_def (a b : ℤ) (hb : b ≠ 0) :
    signedSignDiv a b = (Int.fdiv a b).sign := by sorry

def signedDigits (B : ℕ) (n : ℤ) : List ℕ := Nat.digits B n.natAbs

theorem signedDigits_def (B : ℕ) (n : ℤ) : signedDigits B n = Nat.digits B n.natAbs := rfl

theorem signedDigits_eq_baseBDigits (B : ℕ) (n : ℤ) : signedDigits B n = Int.baseBDigits B n :=
  by sorry

theorem signedDigits_getLast_ne_zero (B : ℕ) (n : ℤ) (hn : n ≠ 0)
    (h : signedDigits B n ≠ []) : (signedDigits B n).getLast h ≠ 0 := by
  sorry

/-- Unsigned magnitude addition places the longer digit array first and keeps the final carry. -/
def signedMagnitude (B : ℕ) (a b : ℤ) : List ℕ × Bool :=
  let ordered := b.natAbs ≤ a.natAbs
  let digits := if ordered then addCarryOutput B (signedDigits B a) (signedDigits B b)
    else addCarryOutput B (signedDigits B b) (signedDigits B a)
  (Nat.digits B (Nat.ofDigits B digits), decide ordered)

theorem signedMagnitude_def (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    Nat.ofDigits B (signedMagnitude B a b).1 = a.natAbs + b.natAbs ∧
      ((signedMagnitude B a b).2 = true ↔ b.natAbs ≤ a.natAbs) := by
  sorry

def signedAdd (B : ℕ) (a b : ℤ) : ℤ :=
  if a.sign = b.sign then
    a.sign * (Nat.ofDigits B (signedMagnitude B a b).1 : ℤ)
  else if b.natAbs ≤ a.natAbs then
    a.sign * (Nat.ofDigits B (borrowSub B 0 (signedDigits B a) (signedDigits B b)).1 : ℤ)
  else
    b.sign * (Nat.ofDigits B (borrowSub B 0 (signedDigits B b) (signedDigits B a)).1 : ℤ)

theorem signedAdd_spec (B : ℕ) (hB : 1 < B) (a b : ℤ) : signedAdd B a b = a + b := by sorry

theorem signedAdd_sign (B : ℕ) (hB : 1 < B) (a b : ℤ) : (signedAdd B a b).sign = (a+b).sign := by
  rw [signedAdd_spec B hB]

def signedSub (B : ℕ) (a b : ℤ) : ℤ := signedAdd B a (-b)

theorem signedSub_def (B : ℕ) (a b : ℤ) : signedSub B a b = signedAdd B a (-b) := rfl

theorem signedSub_spec (B : ℕ) (hB : 1 < B) (a b : ℤ) : signedSub B a b = a - b := by
  rw [signedSub_def, signedAdd_spec B hB, sub_eq_add_neg]

theorem signedSub_sign (B : ℕ) (hB : 1 < B) (a b : ℤ) : (signedSub B a b).sign = (a-b).sign := by
  rw [signedSub_spec B hB]

def signedMul (B : ℕ) (a b : ℤ) : ℤ :=
  signedSignMul a b * (Nat.ofDigits B (schoolbookMultiply B (signedDigits B a) (signedDigits B b)) : ℤ)

theorem signedMul_spec (B : ℕ) (hB : 1 < B) (a b : ℤ) : signedMul B a b = a * b := by sorry

theorem signedMul_sign (B : ℕ) (hB : 1 < B) (a b : ℤ) :
    (signedMul B a b).sign = a.sign * b.sign := by
  sorry

/-- Use the unsigned descending-digit division, then correct the floor and signed remainder. -/
def signedDivRem (B : ℕ) (a b : ℤ) : ℤ × ℤ :=
  if b = 0 then (0, a)
  else
    let m := (signedDigits B a).length - (signedDigits B b).length + 1
    let qr := divRemStrategy B b.natAbs m a.natAbs
    let q : ℤ := qr.1
    let r : ℤ := qr.2
    if a.sign = b.sign then (q, b.sign * r)
    else if r = 0 then (-q, 0)
    else (-q - 1, b.sign * ((b.natAbs : ℤ) - r))

theorem signedDivRem_spec (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : b ≠ 0) :
    signedDivRem B a b = QuoRem a b := by sorry

theorem signedDivRem_fst (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : b ≠ 0) :
    (signedDivRem B a b).1 = Int.fdiv a b := by rw [signedDivRem_spec B hB a b hb, QuoRem_fst]

theorem signedDivRem_snd (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : b ≠ 0) :
    (signedDivRem B a b).2 = Int.fmod a b := by rw [signedDivRem_spec B hB a b hb, QuoRem_snd]

theorem signedDivRem_remainder_nonneg (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : 0 < b) :
    0 ≤ (signedDivRem B a b).2 := by sorry

theorem signedDivRem_remainder_lt (B : ℕ) (hB : 1 < B) (a b : ℤ) (hb : b ≠ 0) :
    (signedDivRem B a b).2.natAbs < b.natAbs := by sorry

end Ch3
