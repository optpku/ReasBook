/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral

/-!
# Theorem 5.6.1: the error term in the prime number theorem

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.2 ("The error term in the
prime number theorem"), source heading Theorem 5.15. With

  `κ(x) = (log x)^{3/5} (log log x)^{-1/5}`,

there is some constant `c > 0` for which

  `π(x) = li(x) + O(x e^{-c κ(x)})`  as `x → ∞`,

where `π(x)` is the real-indexed prime count `Nat.primeCountingReal` and `li(x)` is the logarithmic
integral `Nat.logarithmicIntegral`. The item label "Theorem 5.6.1" is preserved verbatim even though
the source heading reads "Theorem 5.15".

The concrete data `li` and `κ` are owned by `Ch5.Theorem_5_6_1_LogarithmicIntegral`; the error term
`x e^{-c κ(x)}` is `fun x ↦ x * Real.exp (-(c * pntErrorExponent x))`. Writing
`π(x) = li(x) + g(x)` with `g = O(x e^{-c κ(x)})` is exactly the statement that the
difference `π - li` is big-O of the error term, which is the mathlib-idiomatic surface
`Asymptotics.IsBigO`. The scoped notation `=O[l]` is mathlib's `Asymptotics.IsBigO` and
`Asymptotics.IsBigOWith` is its explicit-constant form.
-/

-- Theorem 5.6.1: the reused canonical owner of big-O with its explicit-constant form, and the
-- concrete chapter data `π`, `li`, `κ`.
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Nat.primeCountingReal
#check Nat.logarithmicIntegral
#check Nat.pntErrorExponent

namespace Nat

@[expose] public section

open Filter
open scoped Asymptotics

/-- Theorem 5.6.1 (Shoup, Theorem 5.15, §5.5.2): the error term in the prime number theorem. With
`κ(x) = (log x)^{3/5} (log log x)^{-1/5}` (`Nat.pntErrorExponent`), there is some constant `c > 0`
for which the difference between the real-indexed prime count `Nat.primeCountingReal` and the
logarithmic integral `Nat.logarithmicIntegral` is `O(x e^{-c κ(x)})` along `atTop`. -/
theorem primeCountingReal_eq_logarithmicIntegral_add_isBigO :
    ∃ c : ℝ, 0 < c ∧
      (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-(c * pntErrorExponent x))) :=
  sorry

end

end Nat
