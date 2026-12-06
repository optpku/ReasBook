/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev's theta function (Definition 5.1.4)

This file records Shoup's Definition 5.1.4, the auxiliary function
`ϑ x = ∑_{p ≤ x} log p` summed over all primes `p` up to `x`. The canonical
owner of this object is mathlib's `Chebyshev.theta`, with `Nat.primesLE` as the
finset of primes `≤ x` and mathlib's scoped notation `θ` (available through
`open scoped Chebyshev`).
-/

/-
Definition 5.1.4: Chebyshev's theta function
`ϑ x = ∑_{p ≤ x} log p`, the sum over all primes `p` up to `x`.

Canonical reuse (mathlib):
-/
-- Definition 5.1.4 (definition): `θ x = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p`
#check Chebyshev.theta
-- Definition 5.1.4 (wording bridge): `θ x = ∑ p ∈ primesLE ⌊x⌋₊, log p`
#check Chebyshev.theta_eq_sum_primesLE
-- Definition 5.1.4 (integer reading): `θ n = ∑ p ∈ primesLE n, log p` for `n : ℕ`
#check Chebyshev.theta_eq_sum_primesLE_log

@[expose] public section

open scoped Chebyshev

namespace Chebyshev

/-- The small-value reading of Chebyshev's theta function: `θ 2 = log 2`, since `2` is the only
prime `p ≤ 2`, so the source sum over primes up to `2` reduces to `log 2`. -/
theorem theta_two : θ 2 = Real.log 2 := sorry

end Chebyshev

end

-- Canonical mathlib owners reused by Definition 5.1.4 together with the item's own small-value
-- companion: the theta function `ϑ x = ∑_{p ≤ x} log p` and its `Nat.primesLE` readings.
#check @Chebyshev.theta
#check @Chebyshev.theta_eq_sum_primesLE
#check @Chebyshev.theta_eq_sum_primesLE_log
#check @Chebyshev.theta_two
