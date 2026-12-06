/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_4_1_Residue
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_4_1

/-!
# Remark 4.4.1 (source §4.4): balanced remainders from least nonnegative ones

Source (Shoup, §4.4, immediately after Algorithm 4.4.1): if the Chinese remainder algorithm in
step 2 is implemented to return an integer `a` with `0 ≤ a < n`, then a balanced remainder is
obtained by "just subtracting `n` from `a` if `a ≥ n/2`".

The correction is the explicit integer operation `leastNonnegativeBalancedResidue` of
`Ch4.Remark_4_4_1_Residue`, which uses the integer-safe threshold `2 * a < n`. The remark has four
independent conclusions, stated atomically below: the corrected value is congruent to `a`
modulo `n`, and it lies in the balanced interval `-n/2 ≤ · < n/2`; the correction condition
`a ≥ n/2` gives `a - n`, and the complementary condition `a < n/2` leaves `a` unchanged.
The bridge `balancedResidue_eq_leastNonnegative` identifies the algorithm's step 2 output with
this correction. Statements only; every proof body is `:= sorry`.
-/

public section

open Ch4

/-- Remark 4.4.1 (1): if the Chinese remainder algorithm returns `a` with `0 ≤ a < n` and the
balanced remainder is obtained by subtracting `n` when `2 * a ≥ n`, then the result is still
congruent to `a` modulo `n`, i.e. to the originally returned residue. -/
theorem leastNonnegativeBalancedResidue_modEq_of_leastNonnegative {n a : ℤ} (hn : 0 < n)
    (ha0 : 0 ≤ a) (hau : a < n) :
    leastNonnegativeBalancedResidue n a ≡ a [ZMOD n] :=
  sorry

/-- Remark 4.4.1 (2): the balanced remainder obtained from a returned `a` with `0 ≤ a < n` is at
least `-n/2`. -/
theorem leastNonnegativeBalancedResidue_le_neg_div_two_of_leastNonnegative {n a : ℤ} (hn : 0 < n)
    (ha0 : 0 ≤ a) (hau : a < n) : -n ≤ 2 * leastNonnegativeBalancedResidue n a :=
  sorry

/-- Remark 4.4.1 (3): the balanced remainder obtained from a returned `a` with `0 ≤ a < n` is
less than `n/2`. -/
theorem leastNonnegativeBalancedResidue_lt_div_two_of_leastNonnegative {n a : ℤ} (hn : 0 < n)
    (ha0 : 0 ≤ a) (hau : a < n) : 2 * leastNonnegativeBalancedResidue n a < n :=
  sorry

/-- Remark 4.4.1 (4): if the returned residue `a` satisfies `a ≥ n/2`, written in integer-safe
form `n ≤ 2 * a`, the balanced remainder is obtained by "just subtracting `n` from `a`". -/
theorem leastNonnegativeBalancedResidue_eq_sub_of_half_le {n a : ℤ} (hn : 0 < n)
    (ha0 : 0 ≤ a) (hau : a < n) (h : n ≤ 2 * a) :
    leastNonnegativeBalancedResidue n a = a - n :=
  sorry

/-- Remark 4.4.1 (5): if the returned residue `a` satisfies `a < n/2`, written `2 * a < n`, the
least nonnegative representative is already balanced and is left unchanged. -/
theorem leastNonnegativeBalancedResidue_eq_self_of_lt_half {n a : ℤ} (hn : 0 < n)
    (h : 2 * a < n) : leastNonnegativeBalancedResidue n a = a :=
  sorry

namespace Matrix.Algorithm

/-- Remark 4.4.1, algorithm bridge: the step 2 correction `balancedResidue hF A B r t` of
Algorithm 4.4.1 is exactly the balanced correction of the least nonnegative Chinese remainder
reconstruction `reconstructed hF A B r t` modulo the product `hF.modulus`. -/
theorem balancedResidue_eq_leastNonnegative {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    balancedResidue hF A B r t =
      leastNonnegativeBalancedResidue (hF.modulus : ℤ) (reconstructed hF A B r t) :=
  sorry

/-- Remark 4.4.1, algorithm bridge: the `(r, t)` entry of the Algorithm 4.4.1 output is the
balanced correction, described by Remark 4.4.1, of the least nonnegative Chinese remainder
reconstruction of that entry. -/
theorem algorithm_4_4_1_apply_eq_leastNonnegative {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    algorithm_4_4_1 hF A B r t =
      leastNonnegativeBalancedResidue (hF.modulus : ℤ) (reconstructed hF A B r t) :=
  sorry

end Matrix.Algorithm

/- Applying Remark 4.4.1 to a least nonnegative Chinese remainder reconstruction: -/
#check @leastNonnegativeBalancedResidue_eq_sub_of_half_le

end
