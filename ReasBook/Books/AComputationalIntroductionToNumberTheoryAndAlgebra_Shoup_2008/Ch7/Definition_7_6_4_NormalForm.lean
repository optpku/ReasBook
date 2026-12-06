/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_ComplexQuotient

/-!
# The normal form `a + b * i` in `ℝ[X] / (X ^ 2 + 1)`

Coordinate layer for Shoup's Definition 7.6.4. The source's statement that every element of
`ℝ[X] / (X ^ 2 + 1)` is uniquely expressible as `a + b * i` is realized by the concrete coordinate
function `normalForm z := (a, b)` and the explicit constructor `ofPair (a, b) := a + b * i`, which
are inverse to each other. The source's two arithmetic rules are the atomic statements `add` and
`mul` of this module, both expressed through `ofPair`.
-/

@[expose] public section

open Polynomial

namespace Ch7

namespace Definition_7_6_4

/-- The real `(a, b)`-coordinates of a class `a + b * i` in `ℝ[X] / (X ^ 2 + 1)`, read through the
power basis `1, i`: the real constant and linear coefficients of the representative of `z` modulo
`X ^ 2 + 1`. -/
noncomputable def normalFormData (z : ComplexQuotient) :
    ℝ × ℝ :=
  ((AdjoinRoot.modByMonicHom complexPolynomial_monic z).coeff 0,
    (AdjoinRoot.modByMonicHom complexPolynomial_monic z).coeff 1)

/-- The real `(a, b)`-coordinates of a class `a + b * i` in `ℝ[X] / (X ^ 2 + 1)`, read through the
power basis `1, i`. -/
noncomputable def normalForm (z : ComplexQuotient) : ℝ × ℝ := normalFormData z

/-- The class `a + b * i` determined by real coordinates `(a, b)`. -/
noncomputable def ofPair (p : ℝ × ℝ) : ComplexQuotient :=
  realCoef p.1 + realCoef p.2 * i

/-- The defining coordinate formula for `normalForm`. -/
theorem normalForm_apply (z : ComplexQuotient) :
    normalForm z =
      ((AdjoinRoot.modByMonicHom complexPolynomial_monic z).coeff 0,
        (AdjoinRoot.modByMonicHom complexPolynomial_monic z).coeff 1) :=
  rfl

/-- The defining formula for `ofPair`. -/
theorem ofPair_apply (p : ℝ × ℝ) : ofPair p = realCoef p.1 + realCoef p.2 * i := sorry

/-- Additivity of `ofPair` in the real coordinates, i.e. the source's addition rule for
`a + b * i`. -/
theorem ofPair_add (p q : ℝ × ℝ) :
    ofPair (p + q) = ofPair p + ofPair q := sorry

/-- The coordinates of `a + b * i` are `(a, b)`. -/
theorem normalForm_ofPair (p : ℝ × ℝ) : normalForm (ofPair p) = p := sorry

/-- Every class is `a + b * i` for its coordinates. -/
theorem ofPair_normalForm (z : ComplexQuotient) : ofPair (normalForm z) = z := sorry

/-- Every class in `ℝ[X] / (X ^ 2 + 1)` is uniquely of the form `a + b * i` with real `a, b`. -/
theorem existsUnique_ofPair (z : ComplexQuotient) : ∃! p : ℝ × ℝ, z = ofPair p := sorry

/-- The source's addition rule:
`(a + bi) + (a' + b'i) = (a + a') + (b + b')i`. -/
theorem add (p q : ℝ × ℝ) :
    ofPair p + ofPair q = ofPair (p.1 + q.1, p.2 + q.2) := sorry

/-- The source's multiplication rule:
`(a + bi) * (a' + b'i) = (a a' - b b') + (a b' + a' b)i`. -/
theorem mul (p q : ℝ × ℝ) :
    ofPair p * ofPair q = ofPair (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + q.1 * p.2) := sorry

/-- The unit `1` is the class `1 + 0 * i`. -/
theorem ofPair_one : ofPair (1, 0) = 1 := sorry

/-- The imaginary unit is the class `0 + 1 * i`. -/
theorem ofPair_i : ofPair (0, 1) = i := sorry

/-- The source's `i ^ 2 = -1`, read in coordinates: multiplying `0 + 1 * i` by itself gives
`-1 + 0 * i`. -/
theorem ofPair_i_mul_i : ofPair (0, 1) * ofPair (0, 1) = ofPair (-1, 0) := sorry

end Definition_7_6_4

end Ch7

end
