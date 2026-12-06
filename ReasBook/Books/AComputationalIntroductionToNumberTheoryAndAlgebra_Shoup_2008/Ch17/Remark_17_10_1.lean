/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Div

open Polynomial

/-!
# Remark 17.10.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 503.





This is a bibliographic footnote: it names two papers and no algorithm, cost bound, hypothesis,
or theorem. The `†` marks a pointer to the literature, not a mathematical assertion, so this
remark introduces no declaration and no owner of its own. In particular no "faster than the
schoolbook `O(len(g)² len(h)²)` composition" bound (Exercise 17.4, owned by
`Ch17/Exercise_17_1_5_ComposeCost.lean`) is stated or formalized here; the remark only reports
that such improvements exist.

Accordingly this file is a labelled check-only bridge recording the canonical vocabulary of the
topic it cites: polynomial composition `Polynomial.comp` with its evaluation law
`Polynomial.eval_comp`, the remainder `Polynomial.modByMonic` that defines modular composition, and
Shoup's size parameter `PolyQuotient.polyLen`. No cost, complexity or bibliographic statement is
formalized at this label.
-/

/- Remark 17.10.1: polynomial composition, the operation whose "modular" variant the cited papers
speed up. -/
#check Polynomial.comp
#check Polynomial.eval_comp

/- Remark 17.10.1: modular composition is composition followed by reduction modulo a polynomial, so
its canonical owner is the remainder `Polynomial.modByMonic`; Shoup's size parameter is
`PolyQuotient.polyLen`. -/
#check Polynomial.modByMonic
#check PolyQuotient.polyLen
