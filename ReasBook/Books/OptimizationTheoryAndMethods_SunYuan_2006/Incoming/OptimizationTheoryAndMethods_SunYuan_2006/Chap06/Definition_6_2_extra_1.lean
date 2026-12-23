/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_12
import ReasLib.Optimization.ConicModel

variable {n : ℕ}

-- Domain sampling for this item:
-- - primary domain: quadratic-over-affine conic models on Euclidean space;
-- - sampled project owner declarations: `quadraticFunction`,
--   `ConicTrustRegionSubproblem.admissibleSet`, `ConicTrustRegionSubproblem.objective`;
-- - sampled mathlib declarations: `AffineMap`, `Set.EqOn`, `ContDiffOn.div`;
-- - best owner abstraction: the conic ratio together with its admissible nonvanishing-denominator
--   domain, with domain-restricted recognition predicates derived from that owner;
-- - primitive data: the quadratic numerator coefficients `A`, `b`, `c` and the affine
--   denominator `a`;
-- - derived API: the admissible domain, the ambient conic ratio, and the domain-local predicate
--   `IsConicOn`.

-- Semantic recall: `lean_leansearch` surfaced only the homogeneous `QuadraticMap` API and
-- matrix conversions, while nearby repository precedent uses the explicit matrix/vector/scalar
-- formula for general quadratic functions. The source-facing notion therefore stays on that
-- concrete `ℝ^n` layer.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Definition_6_2_extra_1.lean
Chapter06 Definition 6.2-extra-1: a function is conic on a domain `s` when, on that domain,
it agrees with a quadratic function divided by the square of an affine function whose denominator
does not vanish on `s`.
-/
#check (_root_.IsConicOn (ι := Fin n) : Set (Point n) → (Point n → ℝ) → Prop)

#check (_root_.quadratic_affine_function_unscaled : MatrixN n → Point n → ℝ → Point n → ℝ)

#check (_root_.quadratic_affine_function_unscaled_apply :
  ∀ (A : MatrixN n) (b : Point n) (c : ℝ) (x : Point n),
    quadratic_affine_function_unscaled A b c x =
      dotProduct x (A.mulVec x) + dotProduct b x + c)

#check (_root_.quadratic_affine_function_unscaled_contDiff :
  ∀ (A : MatrixN n) (b : Point n) (c : ℝ),
    ContDiff ℝ ⊤ (quadratic_affine_function_unscaled A b c))

#check (_root_.AffineMap.contDiff_of_finiteDimensional :
  ∀ a : Point n →ᵃ[ℝ] ℝ, ContDiff ℝ ⊤ a)

#check (_root_.ConicModel.domain : (Point n →ᵃ[ℝ] ℝ) → Set (Point n))

#check (_root_.ConicModel.mem_domain_iff :
  ∀ (a : Point n →ᵃ[ℝ] ℝ) (x : Point n), x ∈ ConicModel.domain a ↔ a x ≠ 0)

#check (_root_.ConicModel.ratio :
  MatrixN n → Point n → ℝ → (Point n →ᵃ[ℝ] ℝ) → Point n → ℝ)

#check (_root_.ConicModel.ratio_apply :
  ∀ (A : MatrixN n) (b : Point n) (c : ℝ) (a : Point n →ᵃ[ℝ] ℝ) (x : Point n),
    ConicModel.ratio A b c a x = quadratic_affine_function_unscaled A b c x / (a x) ^ (2 : ℕ))

#check (_root_.ConicModel.contDiffOn_ratio :
  ∀ (A : MatrixN n) (b : Point n) (c : ℝ) (a : Point n →ᵃ[ℝ] ℝ),
    ContDiffOn ℝ ⊤ (ConicModel.ratio A b c a) (ConicModel.domain a))

#check (_root_.ConicModel.isConicOn_domain :
  ∀ (A : MatrixN n) (b : Point n) (c : ℝ) (a : Point n →ᵃ[ℝ] ℝ),
    IsConicOn (ConicModel.domain a) (ConicModel.ratio A b c a))

#check (_root_.isConicOn_iff :
  ∀ (s : Set (Point n)) (f : Point n → ℝ),
    IsConicOn s f ↔
      ∃ (A : MatrixN n) (b : Point n) (c : ℝ) (a : Point n →ᵃ[ℝ] ℝ),
        s ⊆ ConicModel.domain a ∧ Set.EqOn f (ConicModel.ratio A b c a) s)

section

variable {s : Set (Point n)} {f : Point n → ℝ}

#check (_root_.IsConicOn.exists_ratio (s := s) (f := f) :
  IsConicOn s f →
    ∃ (A : MatrixN n) (b : Point n) (c : ℝ) (a : Point n →ᵃ[ℝ] ℝ),
      s ⊆ ConicModel.domain a ∧ Set.EqOn f (ConicModel.ratio A b c a) s)

#check (_root_.IsConicOn.contDiffOn (s := s) (f := f) :
  IsConicOn s f → ContDiffOn ℝ ⊤ f s)

-- The predicate `IsConicOn` is proof-irrelevant.

end
