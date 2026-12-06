/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Multiplicity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_3

/-!
# Remark 16.7.2: the `p`-adic valuation of a gcd

Source (Shoup, §16.3, equation (16.3)). For a field `F`, polynomials `g h ∈ F[X]` and an
irreducible `p ∈ F[X]`, the multiplicity `ν_p` satisfies

`ν_p (gcd(g, h)) = min (ν_p g) (ν_p h)`.

Here `ν_p = Polynomial.nu` is the `WithTop ℕ`-valued multiplicity from Proposition 16.7.1,
with the source convention `ν_p(0) = ∞`; the equation lives in `WithTop ℕ`. The gcd is the
canonical monic gcd `Polynomial.normalizedGCD` of Theorem 16.7.3. Since `Polynomial.nu` counts
associate classes, no monicity hypothesis on `p` is needed.
-/

public section

namespace Polynomial

/-- Remark 16.7.2 (equation (16.3)): for polynomials `g h ∈ F[X]` and an irreducible `p ∈ F[X]`,
`ν_p (gcd(g, h)) = min (ν_p g) (ν_p h)`, where `ν_p = Polynomial.nu` takes the value `∞` on `0`
and the gcd is `Polynomial.normalizedGCD`. -/
theorem nu_normalizedGCD {F : Type u} [Field F] [DecidableEq F] [DecidableEq (Polynomial F)]
    (g h p : Polynomial F) (hp : Irreducible p) :
    nu p (Polynomial.normalizedGCD g h) = min (nu p g) (nu p h) := sorry

/-- Nat-valued form of the gcd valuation equation: for an irreducible `p` at which `g`, `h` and
`normalizedGCD g h` all have finite multiplicity, so that Lean's ordinary `multiplicity`
(which sends `⊤` to `1`) agrees with `ν_p` on all three arguments,
`multiplicity p (gcd(g, h)) = min (multiplicity p g) (multiplicity p h)`. -/
theorem multiplicity_normalizedGCD {F : Type u} [Field F] [DecidableEq F]
    [DecidableEq (Polynomial F)] (g h p : Polynomial F) (hp : Irreducible p)
    (hg : emultiplicity p g ≠ ⊤) (hh : emultiplicity p h ≠ ⊤)
    (hfin_gcd : emultiplicity p (Polynomial.normalizedGCD g h) ≠ ⊤) :
    multiplicity p (Polynomial.normalizedGCD g h) = min (multiplicity p g) (multiplicity p h) :=
  sorry

end Polynomial

end
