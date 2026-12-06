/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Normed.Module.Ray
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_1_2_Proportional
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_1_2_UnitCircle

/-!
Exercise 2.1.2 (printed Exercise 2.2) asks for equivalence of positive
proportionality on the punctured plane and a unique unit-circle representative.
The Euclidean normalization below uses sqrt(x²+y²). Shared relation and
unit-circle objects retain their existing owners.
-/

public section

namespace Ch2

/-- Euclidean normalization, using the square root of the sum of coordinate squares. -/
noncomputable def euclideanUnitRepresentative (p : PuncturedPlane) : ℝ × ℝ :=
  unitRepresentative p

/-- The Euclidean normalization lies on the unit circle in the same positive ray. -/
theorem euclideanUnitRepresentative_spec (p : PuncturedPlane) :
    euclideanUnitRepresentative p ∈ unitCircle ∧
      Proportional p.val (euclideanUnitRepresentative p) := by
  sorry

/-- Exercise 2.1.2 (1): the source relation `∼` on the punctured plane
`S = (ℝ × ℝ) \ {(0, 0)}`, given for `(x, y), (x', y') ∈ S` by the existence of a real number
`λ > 0` with `(x, y) = (λ x', λ y')`, is an equivalence relation. This is `Equivalence` of the
relation `Ch2.Proportional` on the subtype `Ch2.PuncturedPlane`. -/
theorem proportional_isEquivalence :
    Equivalence fun p q : PuncturedPlane ↦ Proportional p.1 q.1 :=
  sorry

/-- Exercise 2.1.2 (2): each equivalence class of the source relation on
`S = (ℝ × ℝ) \ {(0, 0)}` contains a unique representative on the unit circle, the set of points
`(x, y)` with `x ^ 2 + y ^ 2 = 1`. Concretely, a unit-circle point `u` is proportional to `p`
exactly when `u` is the normalization `Ch2.euclideanUnitRepresentative p` of `p`. -/
theorem unitCircle_existsUnique (p : PuncturedPlane) :
    ∃! u : ℝ × ℝ, u ∈ unitCircle ∧ Proportional p.1 u :=
  sorry

/-- The punctured-plane class `Ch2.rayOfPunctured p` of a point `p ∈ S` and the class of a
unit-circle point `u` coincide exactly when `p` is proportional to `u`; the nonzero witness for
`u` is supplied by `Ch2.unitCircle.ne_zero`. -/
theorem rayOfPunctured_eq_rayOfUnitCircle_iff (p : PuncturedPlane) {u : ℝ × ℝ}
    (hu : u ∈ unitCircle) :
    rayOfPunctured p = rayOfPunctured ⟨u, mem_puncturedPlane.mpr (unitCircle.ne_zero hu)⟩ ↔
      Proportional p.1 u :=
  sorry

/-- Uniqueness of the unit-circle representative in class form: a unit-circle point `u` lies in
the positive-scalar class of `p` if and only if it is the canonical representative
`Ch2.euclideanUnitRepresentative p`. -/
theorem rayOfPunctured_eq_iff_eq_euclideanUnitRepresentative (p : PuncturedPlane) {u : ℝ × ℝ}
    (hu : u ∈ unitCircle) :
    rayOfPunctured p = rayOfPunctured ⟨u, mem_puncturedPlane.mpr (unitCircle.ne_zero hu)⟩ ↔
      u = euclideanUnitRepresentative p :=
  sorry

end Ch2
