/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_1_Ipt

/-!
# Remark 20.1.1: the gcd test depends only on the congruence class of `h`

The observation preceding Algorithm IPT: if `h ≡ X^(q^k) [PMOD f]` and `f` is monic, then
`gcd(h - X, f) = gcd(X^(q^k) - X, f)`. Consequently the nontrivial-gcd test performed on the
loop's reduced running value has the same verdict as the literal test against `X^(q^k) - X`.
Algorithm IPT itself is defined in `Ch20.Algorithm_20_1_1_Ipt`.
-/

open Polynomial

public section

universe u

namespace Ipt

variable {F : Type u} [Field F]

/-- Congruence invariance of the gcd test: for an arbitrary field `F`, monic modulus `f`, and
exponents `q k`, the hypothesis `h ≡ X^q^k [PMOD f]` implies
`gcd(h - X, f) = gcd(X^q^k - X, f)`. Instantiating `q = Fintype.card F` yields the source's
`X^(q^k)` observation. The result depends only on the congruence class of `h`; it does not
assert that `h` is reduced modulo `f`. -/
theorem gcd_modEq {f h : F[X]} (hf : f.Monic) (q : ℕ) (k : ℕ)
    (hh : h ≡ X ^ q ^ k [PMOD f]) :
    EuclideanDomain.gcd (h - X) f = EuclideanDomain.gcd (X ^ q ^ k - X) f := sorry

variable [Fintype F]

/-- Instantiation of the congruence invariance of the gcd test at the running value of
Algorithm IPT: at position `n`, the loop's `h`, congruent to the initial `X %ₘ f` modulo the
monic `f` by `Ipt.h_modByMonic`, gives the same nontrivial-gcd test as the literal
Frobenius polynomial `X^(q^n) - X` with `q = Fintype.card F`. -/
theorem gcd_state_h {f : F[X]} (hf : f.Monic) (n : ℕ) :
    EuclideanDomain.gcd ((state (cardOf F) f n).h - X) f =
      EuclideanDomain.gcd (X ^ (Fintype.card F ^ (state (cardOf F) f n).history) - X) f := sorry

/-- Remark 20.1.1: the observation that `h ≡ X^(q^k) [PMOD f]` makes the gcd test on `h - X`
equivalent to the literal test `gcd(X^(q^k) - X, f) ≠ 1` suggests the following algorithm.
The polynomial `h` here is merely assumed congruent to `X^(q^k)` modulo the monic `f`; it need
not be the reduced value of Algorithm IPT. This records the stated observation as a decision
equivalence for the subsequent Algorithm IPT; it does not define a new algorithm. -/
theorem remark_20_1_1_of_modEq {f h : F[X]} (hf : f.Monic) (k : ℕ)
    (hh : h ≡ X ^ Fintype.card F ^ k [PMOD f]) :
    ¬ IsUnit (EuclideanDomain.gcd (h - X) f) ↔
      ¬ IsUnit (EuclideanDomain.gcd (X ^ (Fintype.card F ^ k) - X) f) := sorry

end Ipt

end
