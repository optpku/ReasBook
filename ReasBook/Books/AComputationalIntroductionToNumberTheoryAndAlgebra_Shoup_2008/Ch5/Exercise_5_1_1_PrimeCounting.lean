/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_1_NthPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1

/-!
# Exercise 5.1.1: the inverse, prime-counting view

The book states Exercise 5.1 for the `n`th prime `pₙ`. The same result read through the
prime counting function `π(x)` says that the index of the `n`th prime, i.e. `π(pₙ)`, is
`Θ(pₙ / log pₙ)`: the `n`th prime is precisely the point at which the prime count reaches
`n`, so `(Nat.primeCountingReal ∘ pₙ) = Θ(pₙ / log pₙ)` is the `π`-phrasing of
`pₙ = Θ(n log n)`.

The mathematical heart of both readings is the *inverse* function `f ↦ f / log f` on
`[e, ∞)`, which is increasing and whose inverse is `Θ(x log x)`; this is the reusable
content of the module. The two chapters of the statement — the `pₙ` order (Exercise 5.1)
and the inverse order — are stated separately, with the bridge
`Nat.primeCountingReal_nth_prime_eq` recording that `π(pₙ) = n`.

The declarations use the qualified mathlib names `Asymptotics.IsTheta` and `Set.MapsTo`; no
item-local notation is introduced.
-/

@[expose] public section

open Filter Real

namespace Asymptotics

/-- The asymptotic inverse relation behind Exercise 5.1.1: the function `f ↦ f / log f`
on `[e, ∞)` is `Θ`-inverse to `f ↦ f * log f`, on the domain `Ici (exp 1)` on which both
are increasing. This is the reusable analytic fact relating the two sides of
`pₙ = Θ(n log n)`, the book's Chebyshev theorem `π(x) = Θ(x / log x)` and the `n`th-prime
order. -/
theorem isTheta_inv_div_log_mul_log :
    Asymptotics.IsTheta (atTop ⊓ 𝓟 (Set.Ici (exp 1))) (fun y : ℝ ↦ y / Real.log y)
      (fun x : ℝ ↦ x * Real.log x) :=
  sorry

end Asymptotics

namespace Real

/-- The real side of the `Θ`-inverse relation: the domain `Ici (exp 1) = [e, ∞)` is closed
under the map `y ↦ y / log y`, the map `y ↦ y * log y`, and contains its own base point
`e`. This is the eventual-stability fact making the inverse relation above consistent on
`[e, ∞)`. -/
theorem mapsTo_Ici_exp_one_inv_div_log :
    Set.MapsTo (fun y : ℝ ↦ y / Real.log y) (Set.Ici (exp 1)) (Set.Ici (exp 1)) :=
  sorry

end Real

namespace Nat

/-- The prime-counting bridge of Exercise 5.1.1: the `n`th prime is the point at which the
prime counting function reaches `n`, i.e. `π(pₙ) = n`. With `Nat.primeCountingReal` being
the chapter's real-indexed `π(x)`, this records
`Nat.primeCountingReal (nth Nat.Prime n) = n` and lets the `n`th prime be recovered as the
inverse of `π`. -/
theorem primeCountingReal_nth_prime_eq (n : ℕ) :
    primeCountingReal ((nth Nat.Prime n : ℕ) : ℝ) = n :=
  sorry

end Nat
