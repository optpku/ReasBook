/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Remark 17.6.1 (source §17.5): "F denotes a field" and the naming/announcement of rational
function reconstruction

Source passage (Shoup, §17.5, "Rational function reconstruction and applications", the opener
immediately after the §17.5 heading):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 492.







This remark introduces no definition, theorem, inequality, cost bound, or named object of its own.
It fixes the ambient field convention for §17.5 and names/announces the following result:

* the ambient convention "`F` denotes a field" is the standing `[Field F]` hypothesis carried by
  every §17.5 item; it is recorded here in prose rather than as a new declaration, exactly as the
  §17.1 convention item `Ch17.Assumption_17_1_1` records `R` a non-trivial ring;
* the announced theorem — source Theorem 17.8, the polynomial analog of the integer Theorem 4.9 —
  is owned elsewhere and is deliberately *not* restated here: the polynomial side is
  `PolynomialReconstruction.PolynomialEEA` (the table `EEA(f, h)`, `Ch17.Theorem_17_6_1_Eea`) with
  theorem `PolynomialReconstruction.reconstruction` (`Ch17.Theorem_17_6_1`), and the integer side
  the remark contrasts against is `RationalReconstruction.reconstruction` (`Ch4.Theorem_4_6_2`);
* the procedure name "rational function reconstruction" is the `RatFunc F`-valued reconstruction
  object of the announced theorem: "reconstituting a rational function" is `RatFunc F` (scoped
  `F⟮X⟯`), the field `F(X)` of the source.

The qualitative comparisons "a bit sharper" and "much simpler to prove" assert no proposition;
formalizing them would be invented content, so they are deliberately not encoded.

This item therefore has no formal owner and no new declaration: the single labeled entry below is
a labelled canonical `#check` block recording the vocabulary the remark indexes.
-/

/- Remark 17.6.1 — the standing hypothesis `F` is a field, and the reconstruction vocabulary this
section indexes. The remark asserts nothing, so there is no proposition to state and no owner to
introduce; the names below are the existing canonical owners of the objects the remark names or
announces. -/

-- The source's field convention "throughout this section, `F` denotes a field".
#check @Field
-- The source's `F[X]`: polynomials over the field, whose "relative simplicity" the remark notes.
#check @Polynomial
-- The source's degree vocabulary of the polynomial theorem's `deg` comparisons.
#check @Polynomial.degree
#check @Polynomial.natDegree
-- The source's field `F(X)` of rational functions that is "reconstituted" by the procedure.
#check @RatFunc
#check @RatFunc.mk
-- The polynomial side's table `EEA(f, h) = (r i, s i, t i)` for the announced Theorem 17.8.
#check @PolynomialReconstruction.PolynomialEEA
-- The announced polynomial theorem (source Theorem 17.8), the "polynomial analog of Theorem 4.9".
#check @PolynomialReconstruction.reconstruction
-- The integer counterpart (source Theorem 4.9) the remark contrasts the polynomial theorem with.
#check @RationalReconstruction.reconstruction
