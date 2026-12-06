/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Integer witness for the two-modulus (non-coprime) Chinese-remainder system

Reusable primitive API for Exercise 2.4.5 (source EXERCISE 2.18): given positive natural moduli
`n₁`, `n₂`, arbitrary integer residues `a₁`, `a₂`, and the consistency hypothesis
`a₁ ≡ a₂ [ZMOD Int.gcd n₁ n₂]`, the constructor `intChineseRemainder` produces an explicit integer
witness `a` with `a ≡ a₁ [ZMOD n₁]` and `a ≡ a₂ [ZMOD n₂]`.

The witness is constructed from the canonical natural-valued producer `Nat.chineseRemainder'`
applied to the residues, and is returned as an integer value; no subtype or `Nonempty` package is
exposed. This module imports only mathlib prerequisites and must never import
`Ch2.Exercise_2_4_5`.

Statements only; every proof body is `:= sorry`.
-/

public section

open Int.ModEq
/-- The natural-modulus cast of the mathlib integer gcd is the canonical `Nat.gcd`:
`Nat.gcd n₁ n₂ = Int.gcd (n₁ : ℤ) (n₂ : ℤ)`. -/
theorem natGcd_eq_intGcd (n₁ n₂ : ℕ) :
    Nat.gcd n₁ n₂ = Int.gcd (n₁ : ℤ) (n₂ : ℤ) := by
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]

/-- The signed residues are reduced before casting to naturals, preserving
their congruence modulo the common gcd. -/
theorem natModEq_gcd_of_intModEq {n₁ n₂ : ℕ} {a₁ a₂ : ℤ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) :
    (a₁ % (n₁ : ℤ)).toNat ≡ (a₂ % (n₂ : ℤ)).toNat [MOD Nat.gcd n₁ n₂] :=
  sorry

/-- The integer `min a 0` is the correction turning `a` into its natural representative:
`(a.toNat : ℤ) = a - min a 0`. -/
theorem natCast_toNat_eq_sub_min {a : ℤ} : ((a.toNat : ℕ) : ℤ) = a - min a 0 :=
  sorry

/-- The nonnegative part `max a 0` has the same natural representative as `a`. -/
theorem toNat_max_zero {a : ℤ} : (max a 0).toNat = a.toNat :=
  sorry

/-- The explicit integer witness of the two-modulus Chinese-remainder system from
`Exercise 2.4.5`: for positive moduli `n₁`, `n₂` and residues with
`a₁ ≡ a₂ [ZMOD Int.gcd n₁ n₂]`, an integer `a` congruent to `a₁` modulo `n₁` and to `a₂` modulo
`n₂`. Its value is read off the canonical natural producer `Nat.chineseRemainder'` (fed the
natural representatives, whose induced hypothesis is supplied by `natModEq_gcd_of_intModEq`)
and cast to `ℤ`. -/
def intChineseRemainder {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) : ℤ :=
  (((Nat.chineseRemainder' (n := n₁) (m := n₂)
    (natModEq_gcd_of_intModEq hn₁ hn₂ h)).1) : ℤ)

/-- Specification of the integer witness `intChineseRemainder`: it is congruent to the first
residue modulo `n₁`. -/
theorem intChineseRemainder_modEq_left {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) :
    intChineseRemainder hn₁ hn₂ h ≡ a₁ [ZMOD (n₁ : ℤ)] :=
  sorry

/-- Specification of the integer witness `intChineseRemainder`: it is congruent to the second
residue modulo `n₂`. -/
theorem intChineseRemainder_modEq_right {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) :
    intChineseRemainder hn₁ hn₂ h ≡ a₂ [ZMOD (n₂ : ℤ)] :=
  sorry

/-- Apply/specification theorem for `intChineseRemainder`: the witness satisfies both
congruences of the system simultaneously. -/
theorem intChineseRemainder_spec {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) :
    intChineseRemainder hn₁ hn₂ h ≡ a₁ [ZMOD (n₁ : ℤ)] ∧
      intChineseRemainder hn₁ hn₂ h ≡ a₂ [ZMOD (n₂ : ℤ)] :=
  sorry
