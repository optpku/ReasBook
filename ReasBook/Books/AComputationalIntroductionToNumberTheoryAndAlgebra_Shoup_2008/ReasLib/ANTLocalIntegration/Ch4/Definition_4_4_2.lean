/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_3
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Definition 4.4.2 (source equations (4.3)–(4.6)): the balanced-representative uniqueness argument

The pipeline label `Definition 4.4.2` here points at the paragraph of Shoup §4.4 that *derives*
equation (4.6) from equations (4.4) and (4.5); the source prints no numbered definition at this
spot, so this file records the derivation as a labeled source-faithful statement.

The argument is: equations (4.3) and (4.4) give `c_{rt} ≡ c'_{rt} (mod n)`, i.e. `n` divides
`c_{rt} - c'_{rt}`; the bound `|c_{rt}| ≤ M'` together with the balanced interval (4.5)
`-n/2 ≤ c'_{rt} < n/2` gives `|c_{rt} - c'_{rt}| < n`; an integer that is both a multiple of `n`
and strictly smaller than `n` in absolute value must be `0`; hence `c_{rt} = c'_{rt}` (4.6).

The doubled bounds encode the exact half-interval even when n is odd.
The source's multiple-with-small-magnitude argument applies to each integer entry.
-/

public section

namespace Matrix

/-- Definition 4.4.2 [source conclusion (4.6) from (4.3), (4.4) and (4.5)]: the two congruences
(4.3) `c_{rt} ≡ ∑_{s = 1}^{m} a_{rs} b_{st} (mod n)` and (4.4)
`c'_{rt} ≡ ∑_{s = 1}^{m} a_{rs} b_{st} (mod n)` combine into the single congruence
`c_{rt} ≡ c'_{rt} [ZMOD n]`, i.e. `n ∣ (c_{rt} - c'_{rt})`. With the entry bound `|c_{rt}| ≤ M'`,
the balanced interval (4.5) `-n/2 ≤ c'_{rt} < n/2` and the standing hypothesis `n > 2 * M'`, this
forces `c_{rt} = c'_{rt}` (4.6). -/
theorem eq_of_modEq_of_balanced_of_eq {n c c' M' : ℤ} (h : c ≡ c' [ZMOD n]) (hn : 2 * M' < n)
    (hM : |c| ≤ M') (hlower : -n ≤ 2 * c') (hupper : 2 * c' < n) :
    c = c' :=
  sorry

end Matrix

#check Matrix.eq_of_modEq_of_balanced
#check Matrix.eq_of_modEq_of_balanced_of_eq
#check Int.ModEq.dvd
#check Int.eq_zero_of_abs_lt_dvd

end
