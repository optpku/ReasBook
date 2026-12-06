/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_2_1_Steps
public import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Definition 17.2.1 (Shoup §17.3): the Euclidean algorithm in `F[X]`

Source passage (Shoup §17.3): the Euclidean algorithm for integers adapts to compute
`gcd(g, h)` for polynomials `g, h ∈ F[X]`. One assumes `deg(g) ≥ deg(h)` and, to simplify the
presentation, also `g ≠ 0`; the case `gcd(0, 0) = 0` is not a real restriction. The gcd of two
polynomials was defined to be either zero or monic, and `g ≠ 0` makes `gcd(g, h)` nonzero, hence
monic.

The gcd operation is owned by the Euclidean domain structure on `Polynomial F`, and the remainder
table announced for Theorem 17.2 is the existing datum `PolynomialEuclid.Trace`. This file records
the source-facing setup and normalization facts; all proof bodies are `:= sorry`.
-/

public section

open Polynomial

namespace PolynomialEuclid

universe u

variable {F : Type u} [Field F]

/-- Definition 17.2.1 (2): under the source's assumption `g ≠ 0` the gcd is nonzero. Here the
source's first input `g` is Lean's first input `f`, so `g ≠ 0` is the hypothesis
`hf : f ≠ 0`, and the second source input `h` is Lean's `g`. The degree hypothesis
`deg(h) ≤ deg(g)` of the Euclidean setup is not needed for this factor, so it is recorded only in
the setup clause. -/
theorem definition_17_2_1_gcd_ne_zero (f g : Polynomial F) (hf : f ≠ 0) : gcd f g ≠ 0 :=
  sorry

/-- Definition 17.2.1 (1): the source defines `gcd(g, h)` to be zero or monic and observes that
`g ≠ 0` makes `gcd(g, h)` nonzero, hence monic. The source variable `g` is Lean's `f` (and the
source's `h` is Lean's `g`), so the hypothesis `g ≠ 0` is `hf : f ≠ 0`; the degree hypothesis of
the Euclidean setup is not needed for monicity. -/
theorem definition_17_2_1_gcd_monic (f g : Polynomial F) (hf : f ≠ 0) : (gcd f g).Monic :=
  sorry

/-- Definition 17.2.1 (3): the boundary case `gcd(0, 0) = 0` that the source uses to justify the
restriction `g ≠ 0`. In the gcd-monoid convention `gcd 0 0` is the normal form `normalize 0`, and
in `F[X]` over a field normalization fixes `0` (`normalize 0 = 0`), giving the source's identity. -/
theorem definition_17_2_1_gcd_zero_zero : gcd (0 : Polynomial F) 0 = 0 :=
  sorry

/-- Definition 17.2.1 (4): the setup of the Euclidean algorithm in `F[X]` stated by the source and
detailed in Theorem 17.2. For `f, g ∈ F[X]` with `deg(g) ≤ deg(f)` and `f ≠ 0` (the source's
first input `g` is Lean's `f`), there is an extended-Euclid table `G : Trace F` whose inputs are
`f` and `g` (the table is noncanonical data, supplied existentially). The side condition
`DecidableEq F` records the coefficient equality used by the concrete remainder table:
`Polynomial.modByMonic` itself only falls back to `Classical.decEq`, so the condition is an
explicit algorithmic side condition, not a mathematical restriction. -/
theorem definition_17_2_1_setup [DecidableEq F] (f g : Polynomial F) (hdeg : g.degree ≤ f.degree)
    (hf : f ≠ 0) : ∃ G : Trace F, G.f = f ∧ G.g = g :=
  sorry

end PolynomialEuclid

end
