/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
/-! λ(n) is the actual unit-group exponent, with the CRT lcm formula,
the two exceptional 2-power branches, and monotonicity under divisibility.
The formula for p^e is used only for positive e, as in a prime factorization. -/
@[expose] public section
namespace ANTLocal.Ch10.Carmichael
open ANTLocal.ExponentFactoring
abbrev lambdaVal := reducedTotient
theorem exponent_definition (n : ℕ) (hn : 0<n) :
    lambdaVal n=Monoid.exponent (ZMod n)ˣ := ArithmeticFunction.carmichael_eq_exponent (by omega)
theorem crt_lcm (n : ℕ) [NeZero n] :
    lambdaVal n=n.primeFactors.lcm (fun p => lambdaVal (p^n.factorization p)) := by sorry
theorem prime_power_formula (p e : ℕ) (hp : p.Prime) (he : 0<e) :
    lambdaVal (p^e)=if p≠2 ∨ e≤2 then p^(e-1)*(p-1) else 2^(e-2) := by sorry
theorem divisibility (d n : ℕ) (hdn : d∣n) : lambdaVal d∣lambdaVal n :=
  ArithmeticFunction.carmichael_dvd hdn
end ANTLocal.Ch10.Carmichael
