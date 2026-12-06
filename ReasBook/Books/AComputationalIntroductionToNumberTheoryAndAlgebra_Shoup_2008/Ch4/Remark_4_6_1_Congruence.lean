/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Remark 4.6.1: the scale-invariance of the reconstruction congruence

If an integer pair `(r, t)` satisfies `r ≡ b * t (mod n)`, then every non-zero integer multiple
`(r * q, t * q)` satisfies the same congruence, since `r * q ≡ b * t * q = b * (t * q) (mod n)`.
Consequently the pair `(r, t)` can only be unique up to a common non-zero integer scale, and the
meaningful invariant of the pair is the ratio `r / t`; the corresponding uniqueness theorems are
owned by `ReasLib.NumberTheory.RationalReconstruction`.
-/

@[expose] public section

namespace RationalReconstruction

/-- Remark 4.6.1: if `r ≡ b * t (mod n)`, then for every non-zero integer `q` we have
`r * q ≡ b * (t * q) (mod n)`. The hypothesis `q ≠ 0` is the source's quantifier restriction on
the multiplier; the congruence itself holds for every integer `q`. -/
theorem modEq_mul_of_modEq (n b r t q : ℤ) (h : r ≡ b * t [ZMOD n]) (hq : q ≠ 0) :
    r * q ≡ b * (t * q) [ZMOD n] :=
  sorry

end RationalReconstruction

end
