/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Definition 2.7.3: the multiplicative order of an integer modulo `n`

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 51.



Translation dictionary: the residue class `α = [a]` is the cast `(a : ZMod n)`; the coprimality
condition `gcd(a, n) = 1` is `Nat.Coprime a.natAbs n`, equivalent to `IsUnit (a : ZMod n)` by
`zmod_intCast_isUnit_iff`. The multiplicative order of `a` modulo `n` is
`residueOrder n (a : ZMod n)` from Definition 2.7.2, and the congruence `a ^ k ≡ 1 (mod n)` is
`(a : ℤ) ^ k ≡ 1 [ZMOD (n : ℤ)]`, equivalently `(a : ZMod n) ^ k = 1`.
-/

public section

open Int

/-- An integer `a` is a unit modulo `n` exactly when it is coprime to `n`. This bridges the source's
hypothesis `gcd(a, n) = 1` for `a : ℤ` to the residue-class unit condition `IsUnit (a : ZMod n)`. -/
theorem zmod_intCast_isUnit_iff (a : ℤ) (n : ℕ) : IsUnit (a : ZMod n) ↔ Nat.Coprime a.natAbs n := by
  obtain ⟨m, h | h⟩ := Int.eq_nat_or_neg a
  · subst h
    simpa only [Int.cast_natCast, Int.natAbs_natCast] using ZMod.isUnit_iff_coprime m n
  · subst h
    simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
      IsUnit.neg_iff, Nat.coprime_comm]
    rw [Nat.coprime_comm]
    exact ZMod.isUnit_iff_coprime m n

/-- Definition 2.7.3 (1): if `a ∈ ℤ` is coprime to `n` and `k` is positive, then the
multiplicative order of `a` modulo `n` is `k` if and only if `(a : ZMod n) ^ k = 1`, i.e.
`a ^ k ≡ 1 (mod n)`, and no smaller positive exponent has that property. -/
theorem residueOrder_intCast_iff (a : ℤ) (n k : ℕ) (hcop : Nat.Coprime a.natAbs n)
    (hk : 0 < k) :
    residueOrder n (a : ZMod n) ((zmod_intCast_isUnit_iff a n).2 hcop) = k ↔
      (a : ZMod n) ^ k = 1 ∧ ∀ m, m < k → 0 < m → (a : ZMod n) ^ m ≠ 1 :=
  sorry

/-- Definition 2.7.3 (2): if `a ∈ ℤ` is coprime to `n` and `k` is positive, then the
multiplicative order of `a` modulo `n` is `k` if and only if `a ^ k ≡ 1 (mod n)` and no smaller
positive exponent `m < k` satisfies `a ^ m ≡ 1 (mod n)`; the source's smallest positive `k` with
`a ^ k ≡ 1 (mod n)`. -/
theorem residueOrder_intCast_modEq (a : ℤ) (n k : ℕ) (hcop : Nat.Coprime a.natAbs n)
    (hk : 0 < k) :
    residueOrder n (a : ZMod n) ((zmod_intCast_isUnit_iff a n).2 hcop) = k ↔
      (a : ℤ) ^ k ≡ 1 [ZMOD (n : ℤ)] ∧
        ∀ m, m < k → 0 < m → ¬ ((a : ℤ) ^ m ≡ 1 [ZMOD (n : ℤ)]) :=
  sorry

/-- The multiplicative order of `a` modulo `n` depends only on the residue class `[a]`: congruent
integers have the same order modulo `n`. -/
theorem residueOrder_intCast_congr (n : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD (n : ℤ)])
    (ha : IsUnit (a : ZMod n)) (hb : IsUnit (b : ZMod n)) :
    residueOrder n (a : ZMod n) ha = residueOrder n (b : ZMod n) hb :=
  sorry

-- Canonical reuse (not restated): the minimal-exponent characterization underlying both clauses
-- above is `residueOrder_eq_iff` (Definition 2.7.2), specialized from `orderOf_eq_iff`, together
-- with the source's repetition reading `isMultOrder_iff_eq_orderOf` (Definition 2.7.1).
#check @orderOf_eq_iff
#check @residueOrder_eq_iff
#check @isMultOrder_iff_eq_orderOf
#check @ZMod.intCast_eq_intCast_iff
