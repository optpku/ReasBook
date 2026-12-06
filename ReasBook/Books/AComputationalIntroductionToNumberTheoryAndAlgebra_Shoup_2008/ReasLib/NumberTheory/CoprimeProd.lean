/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Greatest common divisors of products

For an integer `a` and a finite family of integers `s i`, the greatest common divisor of `a`
with the product `∏ i ∈ t, s i` equals `1` exactly when the greatest common divisor of `a` with
each factor `s i` equals `1`. This is the integer form of the statement that coprimality with a
finite product is equivalent to coprimality with each factor, transported along
`Int.isCoprime_iff_gcd_eq_one`.
-/

public section

namespace Int

universe u

/-- For an integer `a` and a finite family of integers `s i`, the greatest common divisor of `a`
with the product `∏ i ∈ t, s i` equals `1` if and only if the greatest common divisor of `a` with
each factor `s i` equals `1`. -/
theorem gcd_prod_eq_one_iff {ι : Type u} {a : ℤ} {t : Finset ι} {s : ι → ℤ} :
    gcd a (∏ i ∈ t, s i) = 1 ↔ ∀ i ∈ t, gcd a (s i) = 1 := sorry

end Int

end
