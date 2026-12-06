/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_4_5_ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.GCD

/-!
# Exercise 2.4.5: the two-modulus (non-coprime) Chinese-remainder criterion

The source (EXERCISE 2.18) states: suppose `n₁` and `n₂` are positive integers, let
`d := gcd(n₁, n₂)`, and let `a₁` and `a₂` be arbitrary integers. Then there exists an integer `a`
such that `a ≡ a₁ (mod n₁)` and `a ≡ a₂ (mod n₂)` if and only if `a₁ ≡ a₂ (mod d)`.

This is the solvability criterion for a two-modulus congruence system *without* coprimality. The
constructive existence direction is owned by the explicit integer witness `intChineseRemainder`
of `Ch2.Exercise_2_4_5_ChineseRemainder`. The necessity direction reduces both congruences modulo
`d` with `Int.ModEq.of_dvd`, using that `d := Int.gcd n₁ n₂` divides `n₁` and `n₂`
(`Int.gcd_dvd_left`, `Int.gcd_dvd_right`), and compares the two residues by transitivity.

The source's positive moduli are encoded as `n₁ n₂ : ℕ` with hypotheses `0 < n₁`, `0 < n₂`; the
residues `a₁`, `a₂` and the unknown `a` are integers, and `d` is the canonical
`(Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)` so that the `ℤ`-congruence `a₁ ≡ a₂ [ZMOD d]` matches the source.
-/

public section

open Int.ModEq

/-- Exercise 2.4.5 (EXERCISE 2.18). Suppose `n₁` and `n₂` are positive integers, let
`d := gcd(n₁, n₂)`, and let `a₁` and `a₂` be arbitrary integers. Then there exists an integer `a`
with `a ≡ a₁ [ZMOD n₁]` and `a ≡ a₂ [ZMOD n₂]` if and only if `a₁ ≡ a₂ [ZMOD d]`.

This is the non-coprime Chinese-remainder solvability criterion; the source's `gcd(n₁, n₂)` is
spelled here as `(Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)` so that the `ℤ`-congruence modulus is literally
the source's `d`. The constructive direction is carried by `exists_forall_modEq_of_modEq_gcd` and
the reduction-of-residues direction by `modEq_gcd_of_exists_forall_modEq`. -/
theorem exists_forall_modEq_iff_modEq_gcd {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (a₁ a₂ : ℤ) :
    (∃ a : ℤ, a ≡ a₁ [ZMOD (n₁ : ℤ)] ∧ a ≡ a₂ [ZMOD (n₂ : ℤ)]) ↔
      a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)] :=
  sorry

/-- Existence direction of `Exercise 2.4.5`: if the residues are congruent modulo the gcd
`d := gcd(n₁, n₂)`, then the two-modulus system admits an integer solution. This is the
consumer-facing construction form, to be witnessed by the explicit integer datum
`intChineseRemainder` and its congruence specifications
`intChineseRemainder_modEq_left`/`intChineseRemainder_modEq_right`. -/
theorem exists_forall_modEq_of_modEq_gcd {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)]) :
    ∃ a : ℤ, a ≡ a₁ [ZMOD (n₁ : ℤ)] ∧ a ≡ a₂ [ZMOD (n₂ : ℤ)] :=
  ⟨intChineseRemainder hn₁ hn₂ h, intChineseRemainder_spec hn₁ hn₂ h⟩

/-- Necessity direction of `Exercise 2.4.5`: any common solution `a` forces the residues to be
congruent modulo `d := gcd(n₁, n₂)`. Reducing `a ≡ a₁ [ZMOD n₁]` and `a ≡ a₂ [ZMOD n₂]` modulo `d`
(using `Int.ModEq.of_dvd` with `Int.gcd_dvd_left` and `Int.gcd_dvd_right`) and applying
transitivity yields `a₁ ≡ a₂ [ZMOD d]`. -/
theorem modEq_gcd_of_exists_forall_modEq {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {a₁ a₂ : ℤ}
    (h : ∃ a : ℤ, a ≡ a₁ [ZMOD (n₁ : ℤ)] ∧ a ≡ a₂ [ZMOD (n₂ : ℤ)]) :
    a₁ ≡ a₂ [ZMOD (Int.gcd (n₁ : ℤ) (n₂ : ℤ) : ℤ)] :=
  sorry

/-!
## Canonical owners

The two-modulus criterion is assembled from mathlib's constructive Chinese remainder and the
standard congruence/gcd dictionary.
-/

#check intChineseRemainder
#check Int.modEq_iff_dvd
#check Int.ModEq.of_dvd
#check Int.gcd_dvd_left
#check Int.gcd_dvd_right
