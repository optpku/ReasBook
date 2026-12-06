/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Setoid.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_1_2_Proportional
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The unit circle as a transversal of the positive-scalar relation

Reusable primitive owner behind Exercise 2.1.2 (2). The source observes that each `∼`-class on the
punctured plane `S = (ℝ × ℝ) \ {(0, 0)}` contains a unique representative lying on the unit circle,
the set of points `(x, y)` with `x ^ 2 + y ^ 2 = 1`.

`Ch2.unitCircle` is that set, spelled with the source's explicit coordinate equation rather than an
ambient metric sphere, because the source works in `ℝ × ℝ`. `Ch2.unitRepresentative` is the
observable chosen representative: it normalizes a point of the punctured plane by the inverse of
its Euclidean norm, `‖p‖⁻¹ • p`. It is a genuine point of `ℝ × ℝ`; the facts that it lies on the
unit circle and that it is proportional to the original point are separate specification theorems.
-/

public section

namespace Ch2

/-- The unit circle, the set of points `(x, y) ∈ ℝ × ℝ` satisfying the source's equation
`x ^ 2 + y ^ 2 = 1`. -/
@[expose] def unitCircle : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- Membership normal form for `Ch2.unitCircle`: a point lies on the unit circle exactly when its
coordinate squares sum to `1`. -/
theorem mem_unitCircle (p : ℝ × ℝ) : p ∈ unitCircle ↔ p.1 ^ 2 + p.2 ^ 2 = 1 :=
  Iff.rfl

/-- The origin is not on the unit circle, so the unit circle is a subset of the punctured plane
where the source's relation lives. -/
theorem origin_notMem_unitCircle : (0, 0) ∉ unitCircle := by
  intro h
  have h' : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := h
  norm_num at h'

/-- Every point of the unit circle is nonzero, so the unit circle is a subset of the punctured
plane `S = (ℝ × ℝ) \ {(0, 0)}`. -/
theorem unitCircle.ne_zero {u : ℝ × ℝ} (hu : u ∈ unitCircle) : u ≠ 0 := by
  rintro rfl
  exact origin_notMem_unitCircle hu

/-- The chosen representative is the inverse Euclidean-length rescaling.
The ambient product norm on ℝ × ℝ is the maximum norm. -/
@[expose] noncomputable def unitRepresentative (p : PuncturedPlane) : ℝ × ℝ :=
  let length := Real.sqrt (p.val.1 ^ 2 + p.val.2 ^ 2)
  (length⁻¹ * p.val.1, length⁻¹ * p.val.2)

/-- The exact normalization used to reach the circle x²+y²=1. -/
theorem unitRepresentative_apply (p : PuncturedPlane) :
    unitRepresentative p =
      (Real.sqrt (p.val.1 ^ 2 + p.val.2 ^ 2))⁻¹ • (p : ℝ × ℝ) :=
  rfl

/-- Specification of `Ch2.unitRepresentative`: the chosen representative lies on the unit circle. -/
theorem unitRepresentative_mem (p : PuncturedPlane) : unitRepresentative p ∈ unitCircle :=
  sorry

/-- Specification of `Ch2.unitRepresentative`: the chosen representative is positively proportional
to `p`, hence lies in the same equivalence class of the source relation. -/
theorem unitRepresentative_proportional (p : PuncturedPlane) :
    Proportional (unitRepresentative p) p.1 :=
  sorry

end Ch2
