/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Algebra.Group.Int.Units

/-!
# Exercise 1.3.6

If `{aᵢ}ᵢ` (for `i = 1, …, k`) is a pairwise relatively prime family of integers, then

`lcm(a₁, …, a_k) = |a₁ ⋯ a_k|`,

where the `lcm` of a finite family is the unique non-negative common multiple. The book's
`lcm(a₁, …, a_k)` is the existing `Finset.lcm`, and the hypothesis `gcd(aᵢ, aⱼ) = 1` is rendered by
the canonical notion `IsRelPrime`, bridged back to the literal `Int.gcd` by
`Int.isRelPrime_iff_gcd_eq_one`.
-/

public section

universe u

namespace Finset

/-- For a finite family `f` of integers that is pairwise relatively prime, the normalized
(non-negative) least common multiple `s.lcm f` equals the absolute value of the product `s.prod f`.
This is the `ℤ` analogue of `Finset.lcm_eq_prod` and a specialization of
`Finset.associated_lcm_prod` using `|z| = normalize z`. -/
theorem lcm_eq_abs_prod {ι : Type u} {s : Finset ι} {f : ι → ℤ}
    (h : Set.Pairwise s (IsRelPrime.onFun f)) :
    s.lcm f = |s.prod f| := sorry

end Finset

namespace Int

/-- For integers `a`, `b`, being relatively prime (`IsRelPrime a b`) is equivalent to the
`ℕ`-valued greatest common divisor satisfying `a.gcd b = 1`. This bridges the source's literal
condition `gcd(a, b) = 1` to the canonical `IsRelPrime` used in the family statement. -/
theorem isRelPrime_iff_gcd_eq_one {a b : ℤ} : IsRelPrime a b ↔ a.gcd b = 1 := sorry

end Int

namespace Finset

/-- Exercise 1.3.6: if `{aᵢ}ᵢ` (for `i = 1, …, k`) is a pairwise relatively prime family of
integers, then `lcm(a₁, …, a_k) = |a₁ ⋯ a_k|`. The family is the function `a : Fin k → ℤ`, the
left-hand side `lcm(a₁, …, a_k)` is `Finset.univ.lcm a`, and the right-hand side `|a₁ ⋯ a_k|` is
`|∏ i, a i|`. -/
theorem lcm_univ_eq_abs_prod {k : ℕ} (a : Fin k → ℤ)
    (h : ∀ i j, i ≠ j → IsRelPrime (a i) (a j)) :
    (Finset.univ : Finset (Fin k)).lcm a = |∏ i, a i| := sorry

end Finset

end

-- Canonical mathlib facts underlying the statement: the general `Associated` form, the `ℕ`
-- parallel, the divisibility direction, and the `ℤ` normalization interface.
#check Finset.associated_lcm_prod
#check Finset.lcm_eq_prod
#check Finset.lcm_dvd_prod
#check Int.lcm_def
#check Int.abs_eq_normalize
