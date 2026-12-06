/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_1_ArithmeticProgression

/-!
# The residue-class view of an arithmetic progression

Shoup, §5.5.4: the arithmetic progression of Definition 5.8.1 "is" the residue class
`{n : n ≡ a (mod d)}` for `d > 0`, and the section's theorems are phrased as "there are
infinitely many primes `p ≡ a (mod d)`". This module bridges the set owner
`Int.arithmeticProgression` to mathlib's congruence `Int.ModEq`, and records the elementary
membership facts (the first term `m = 0` and the divisibility construction) that later
number-theory statements use.
-/

namespace Int

@[expose] public section

/-- The residue-class bridge of Definition 5.8.1: for a positive common difference `d`, an integer
`x` lies in the arithmetic progression `Int.arithmeticProgression a d` exactly when
`x ≡ a [ZMOD d]`. This is the source's identification of the progression with the residue class
`{n : n ≡ a (mod d)}`, the form used by Theorems 5.20 and 5.21 (where `p ≡ a (mod d)` and the
count `π(x; d, a)`). -/
theorem mem_arithmeticProgression_iff_modEq {a x : ℤ} {d : ℕ} (hd : 0 < d) :
    x ∈ arithmeticProgression a d ↔ a ≤ x ∧ a ≡ x [ZMOD d] :=
  sorry

/-- The first term of the progression: the source's term `a + d * 0` is `a`, so `a` always lies in
`Int.arithmeticProgression a d`. No positivity of `d` is needed for this base case. -/
theorem mem_arithmeticProgression_zero {a : ℤ} {d : ℕ} :
    a ∈ arithmeticProgression a d :=
  sorry

/-- The divisibility construction for members of an arithmetic progression: if the common
difference `d` divides `x - a`, then `x` is a term of `Int.arithmeticProgression a d`. This is the
construction entry behind the congruence membership above. -/
theorem mem_arithmeticProgression_of_dvd_sub {a x : ℤ} {d : ℕ} (hax : a ≤ x) (h : (d : ℤ) ∣ x - a) :
    x ∈ arithmeticProgression a d :=
  sorry

end

end Int
