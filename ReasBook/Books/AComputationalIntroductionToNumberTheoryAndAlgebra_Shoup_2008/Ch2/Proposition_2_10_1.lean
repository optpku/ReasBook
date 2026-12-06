/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.SumTwoSquaresBounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_3_Thue

/-!
# Proposition 2.10.1: the size-and-divisibility step of Fermat's two-squares theorem

Source (Shoup, Proposition 2.10.1, §2.8.4 "Square roots of `-1` modulo `p`"), final step of the
proof of Theorem 2.34 (Fermat's two squares, Thue's-lemma proof): with `p` prime, `b ^ 2 ≡ -1`
modulo `p`, and integers `r, t` supplied by Thue's lemma (Theorem 2.33) with `r ≡ b·t (mod p)` and
`|r|, |t| < p`,

`r ^ 2 ≡ b ^ 2 * t ^ 2 ≡ -t ^ 2 [ZMOD p]`.

Thus `r ^ 2 + t ^ 2` is a multiple of `p` and `0 < r ^ 2 + t ^ 2 < 2p`; the only possibility is
`r ^ 2 + t ^ 2 = p`.

Translation dictionary: `r ≡ b·t (mod p)` is `r ≡ b * t [ZMOD p]`; `b ^ 2 ≡ -1` modulo `p` is
`b ^ 2 ≡ -1 [ZMOD p]` with `b` the square root of `-1` modulo `p` supplied by
`ZMod.exists_sq_eq_neg_one_iff`; `p ∣ r ^ 2 + t ^ 2` is `(p : ℤ) ∣ r ^ 2 + t ^ 2`; and
`0 < r ^ 2 + t ^ 2 < 2p` is the two strict inequalities over `ℤ`. The Thue witnesses come from
`Int.exists_thue` (`Ch2.Theorem_2_10_3_Thue`) with `r* = t* = ⌊√p⌋ + 1`; those bounds enter here
only through their consequences, as hypotheses.

The reusable core lives in `ReasLib.NumberTheory.SumTwoSquaresBounds`, stated for an arbitrary
integer modulus `n` (no primality assumption): clause (1) is the arithmetic sandwich
`n ∣ r ^ 2 + t ^ 2` with `0 < r ^ 2 + t ^ 2 < 2 * n` forcing `r ^ 2 + t ^ 2 = n`, and clause (2)
records the source's congruence chain, the bridge from the source's prose to the divisibility
hypothesis of clause (1).
-/

/-
Proposition 2.10.1: with `b ^ 2 ≡ -1` and `r ≡ b·t` modulo the modulus, squaring gives
`r ^ 2 ≡ b ^ 2 * t ^ 2 ≡ -t ^ 2`; hence the modulus divides `r ^ 2 + t ^ 2`, and with
`0 < r ^ 2 + t ^ 2 < 2 * n` this forces `r ^ 2 + t ^ 2 = n`. The Thue witnesses come from
`Int.exists_thue` (`Ch2.Theorem_2_10_3_Thue`), and the computations use mathlib's `Int.ModEq` API.
-/
#check (Int.sq_add_sq_eq_of_dvd_of_lt_two_mul :
  ∀ (r t n : ℤ), n ∣ r ^ 2 + t ^ 2 → 0 < r ^ 2 + t ^ 2 → r ^ 2 + t ^ 2 < 2 * n →
    r ^ 2 + t ^ 2 = n)
#check (Int.sq_modEq_neg_sq_of_modEq_neg_one :
  ∀ {n : ℤ} (b r t : ℤ), b ^ 2 ≡ -1 [ZMOD n] → r ≡ b * t [ZMOD n] → r ^ 2 ≡ -t ^ 2 [ZMOD n])
#check (Int.ModEq : ℤ → ℤ → ℤ → Prop)
#check ((fun (a b n : ℤ) (m : ℕ) (h : a ≡ b [ZMOD n]) => Int.ModEq.pow m h) :
  ∀ (a b n : ℤ) (m : ℕ), a ≡ b [ZMOD n] → a ^ m ≡ b ^ m [ZMOD n])
#check (Int.ModEq.mul : ∀ {a b c d : ℤ} {n : ℤ}, a ≡ b [ZMOD n] → c ≡ d [ZMOD n] →
  a * c ≡ b * d [ZMOD n])
#check (Int.exists_thue : ∀ (n b rStar tStar : ℤ), 0 < rStar → rStar ≤ n → n < rStar * tStar →
  ∃ r t : ℤ, r ≡ b * t [ZMOD n] ∧ r.natAbs < rStar.natAbs ∧ 0 < t.natAbs ∧
    t.natAbs < tStar.natAbs)
