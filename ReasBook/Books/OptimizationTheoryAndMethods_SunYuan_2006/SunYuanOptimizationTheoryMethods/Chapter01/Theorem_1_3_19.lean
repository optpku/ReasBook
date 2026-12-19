/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.Closedness
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.Bridges
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds

/-! Repair context for Chapter01 Theorem 1.3.19. This repository snapshot has no local
`source/` erratum for the printed lower-level Hessian hypothesis `(1.3.36)`, and the
one-dimensional quartic counterexample below shows that hypothesis is insufficient to force
convexity of the anchored lower level set. The repaired domain-wide-Hessian bridges in this file
remain auxiliary support for the explicit false-source diagnostic and the transparently named
repaired replacement theorem. -/

section

section Theorem1319

variable {n : ℕ}

/-- Helper for the quartic refutation example: the scalar second derivative of a line
restriction agrees with the Hessian diagonal in the line direction. -/
lemma deriv2LineMap_eq_iteratedFDerivDiag
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ}
    (hS_open : IsOpen S) (hC2 : ContDiffOn ℝ 2 f S)
    {x y : E} {I : Set ℝ}
    (hmem : ∀ t ∈ I, AffineMap.lineMap x y t ∈ S)
    {t : ℝ} (ht : t ∈ I) :
    (deriv^[2]) (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t =
      (iteratedFDeriv ℝ 2 f (AffineMap.lineMap x y t)) ![y - x, y - x] := by
  let φ : ℝ → E := AffineMap.lineMap x y
  have hy : φ t ∈ S := hmem t ht
  have hfAt : ContDiffAt ℝ 2 f (φ t) :=
    hC2.contDiffAt (hS_open.mem_nhds hy)
  have hφAt : ContDiffAt ℝ 2 φ t := by
    simpa [φ] using
      (AffineMap.contDiff_lineMap x y : ContDiff ℝ 2 (AffineMap.lineMap x y : ℝ → E)).contDiffAt
  -- Compose the line map with `f`, then evaluate the scalar second derivative.
  rw [← iteratedDeriv_eq_iterate]
  calc
    iteratedDeriv 2 (fun s ↦ f (AffineMap.lineMap x y s)) t
        = iteratedDeriv 2 (f ∘ φ) t := by
            rfl
    _ = (iteratedFDeriv ℝ 2 f (φ t)) (fun _ ↦ deriv φ t) +
          fderiv ℝ f (φ t) (iteratedDeriv 2 φ t) := by
            simpa [φ, Function.comp] using iteratedDeriv_vcomp_two hfAt hφAt
    _ = (iteratedFDeriv ℝ 2 f (φ t)) ![y - x, y - x] +
          fderiv ℝ f (φ t) (iteratedDeriv 2 φ t) := by
            have hφDeriv : deriv φ t = y - x := by
              have hLineDeriv : HasDerivAt (AffineMap.lineMap x y) (y - x) t :=
                AffineMap.hasDerivAt_lineMap
              change deriv (AffineMap.lineMap x y) t = y - x
              exact hLineDeriv.deriv
            have hvec : (fun _ : Fin 2 ↦ y - x) = ![y - x, y - x] := by
              funext i
              fin_cases i <;> rfl
            simp [hφDeriv, hvec]
    _ = (iteratedFDeriv ℝ 2 f (φ t)) ![y - x, y - x] := by
            have hφDerivFun : deriv φ = fun _ ↦ y - x := by
              funext s
              have hLineDeriv : HasDerivAt (AffineMap.lineMap x y) (y - x) s :=
                AffineMap.hasDerivAt_lineMap
              change deriv (AffineMap.lineMap x y) s = y - x
              exact hLineDeriv.deriv
            have hφTwo : iteratedDeriv 2 φ t = 0 := by
              rw [iteratedDeriv_succ, iteratedDeriv_one, hφDerivFun]
              simp
            rw [hφTwo, map_zero, add_zero]

/-- Helper for the quartic refutation example: the quartic lower level set on `ℝ`
consists exactly of the two endpoints `-1` and `1`. -/
lemma quarticExample_mem_lowerLevelSet_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(1 : ℝ)]) ↔
      x 0 = 1 ∨ x 0 = -1 := by
  constructor
  · intro hx
    -- Unpack the lower-level condition and reduce it to a scalar quartic inequality.
    have hxLe : ((((x 0) ^ (2 : ℕ) - 1) : ℝ) ^ (2 : ℕ)) ≤ 0 := by
      simpa [lowerLevelSetOn, pow_two] using hx
    have hnonneg : 0 ≤ ((((x 0) ^ (2 : ℕ) - 1) : ℝ) ^ (2 : ℕ)) := sq_nonneg _
    have hsq : ((((x 0) ^ (2 : ℕ) - 1) : ℝ) ^ (2 : ℕ)) = 0 := by
      nlinarith [hxLe]
    have hzero : (x 0) ^ (2 : ℕ) - 1 = 0 := sq_eq_zero_iff.mp hsq
    have hxSq : (x 0) ^ (2 : ℕ) = 1 := by
      nlinarith
    by_cases hx1 : x 0 = 1
    · exact Or.inl hx1
    · have hxNeg : x 0 = -1 := by
        have hfac : (x 0 - 1) * (x 0 + 1) = 0 := by
          nlinarith [hxSq]
        rcases mul_eq_zero.mp hfac with hleft | hright
        · exfalso
          apply hx1
          nlinarith
        · nlinarith
      exact Or.inr hxNeg
  · intro hx
    rcases hx with hx | hx
    · -- Substitute the endpoint `1` into the quartic.
      simp [lowerLevelSetOn, pow_two, hx]
    · -- Substitute the endpoint `-1` into the quartic.
      simp [lowerLevelSetOn, pow_two, hx]

/-- Helper for the quartic refutation example: along a line through `1`, the quartic restriction has
second derivative `8 * a^2` at the base point. -/
lemma quarticExample_lineSecondDerivative (a : ℝ) :
    iteratedDeriv 2
      (fun t : ℝ ↦ (2 * a * t + a ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ)) 0 =
      8 * a ^ (2 : ℕ) := by
  have hpoly :
      (fun t : ℝ ↦ (2 * a * t + a ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ)) =
        fun t : ℝ ↦
          a ^ (2 : ℕ) * t ^ (2 : ℕ) * 4
            + a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4
            + a ^ (4 : ℕ) * t ^ (4 : ℕ) := by
    -- Expand the quartic line restriction into an explicit polynomial in `t`.
    funext t
    ring_nf
  rw [hpoly]
  have hsum1 :
      (fun t : ℝ ↦
        a ^ (2 : ℕ) * t ^ (2 : ℕ) * 4
          + a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4
          + a ^ (4 : ℕ) * t ^ (4 : ℕ)) =
        (fun t : ℝ ↦ a ^ (2 : ℕ) * t ^ (2 : ℕ) * 4) +
          fun t : ℝ ↦ a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4 + a ^ (4 : ℕ) * t ^ (4 : ℕ) := by
    funext t
    simp [add_assoc]
  rw [hsum1]
  have hquad : ContDiffAt ℝ 2 (fun t : ℝ ↦ a ^ (2 : ℕ) * t ^ (2 : ℕ) * 4) 0 := by
    fun_prop
  have hcubicQuartic :
      ContDiffAt ℝ 2 (fun t : ℝ ↦ a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4 + a ^ (4 : ℕ) * t ^ (4 : ℕ))
        0 := by
    fun_prop
  rw [iteratedDeriv_add hquad hcubicQuartic]
  have hsum2 :
      (fun t : ℝ ↦ a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4 + a ^ (4 : ℕ) * t ^ (4 : ℕ)) =
        (fun t : ℝ ↦ a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4) +
          (fun t : ℝ ↦ a ^ (4 : ℕ) * t ^ (4 : ℕ)) := by
    funext t
    simp
  rw [hsum2]
  have hcubic : ContDiffAt ℝ 2 (fun t : ℝ ↦ a ^ (3 : ℕ) * t ^ (3 : ℕ) * 4) 0 := by
    fun_prop
  have hquartic : ContDiffAt ℝ 2 (fun t : ℝ ↦ a ^ (4 : ℕ) * t ^ (4 : ℕ)) 0 := by
    fun_prop
  rw [iteratedDeriv_add hcubic hquartic]
  norm_num [iteratedDeriv_pow]
  ring

/-- Helper for the quartic refutation example: the quartic example is globally `C²` on `ℝ`. -/
lemma quarticExample_contDiff :
    ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ)) := by
  let g : (Fin 1 → ℝ) → ℝ := fun z ↦ ((z 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ)
  have hg : ContDiff ℝ 2 g := by
    fun_prop
  -- Express the Euclidean-space quartic through `WithLp.toLp`, where the coordinate map is direct.
  change ContDiff ℝ 2 (g ∘ WithLp.ofLp)
  simpa [Function.comp] using
    hg.comp
      (PiLp.contDiff_ofLp : ContDiff ℝ 2 (WithLp.ofLp : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ)))

/-- Helper for the quartic refutation example: at the endpoint `1`, the quartic
Hessian quadratic form is `8 * (u 0)^2`. -/
lemma quarticExample_hessianDiag_atOne (u : EuclideanSpace ℝ (Fin 1)) :
    (iteratedFDeriv ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(1 : ℝ)])) ![u, u] =
      8 * (u 0) ^ (2 : ℕ) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  let g : ℝ → ℝ := fun t ↦ ((AffineMap.lineMap x (x + u) t 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ)
  have hderiv2 :
      (deriv^[2]) g 0 =
        (iteratedFDeriv ℝ 2
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
          x) ![u, u] := by
    have hmem :
        ∀ t ∈ (Set.univ : Set ℝ),
          AffineMap.lineMap x (x + u) t ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro t ht
      simp
    -- Translate the Hessian diagonal to the scalar second derivative of the line restriction.
    simpa [g, x, AffineMap.lineMap_apply_module'] using
      deriv2LineMap_eq_iteratedFDerivDiag
        isOpen_univ
        quarticExample_contDiff.contDiffOn
        hmem
        (Set.mem_univ 0)
  have hg :
      g =
        fun t : ℝ ↦
          (2 * (u 0) * t + (u 0) ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ) := by
    -- At the endpoint `1`, the line restriction simplifies to a one-variable quartic.
    funext t
    simp [g, x, AffineMap.lineMap_apply_module', pow_two]
    ring
  calc
    (iteratedFDeriv ℝ 2
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)])) ![u, u]
        = (deriv^[2]) g 0 := by
            simpa [x] using hderiv2.symm
    _ = iteratedDeriv 2 g 0 := by
          rw [← iteratedDeriv_eq_iterate]
    _ = iteratedDeriv 2
          (fun t : ℝ ↦
            (2 * (u 0) * t + (u 0) ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ)) 0 := by
          rw [hg]
    _ = 8 * (u 0) ^ (2 : ℕ) := quarticExample_lineSecondDerivative (u 0)

/-- Helper for the quartic refutation example: at the endpoint `-1`, the quartic
Hessian quadratic form is still `8 * (u 0)^2`. -/
lemma quarticExample_hessianDiag_atNegOne (u : EuclideanSpace ℝ (Fin 1)) :
    (iteratedFDeriv ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(-1 : ℝ)])) ![u, u] =
      8 * (u 0) ^ (2 : ℕ) := by
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
  let g : ℝ → ℝ := fun t ↦ ((AffineMap.lineMap x (x + u) t 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ)
  have hderiv2 :
      (deriv^[2]) g 0 =
        (iteratedFDeriv ℝ 2
          (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
          x) ![u, u] := by
    have hmem :
        ∀ t ∈ (Set.univ : Set ℝ),
          AffineMap.lineMap x (x + u) t ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro t ht
      simp
    -- Use the same line-restriction bridge at the endpoint `-1`.
    simpa [g, x, AffineMap.lineMap_apply_module'] using
      deriv2LineMap_eq_iteratedFDerivDiag
        isOpen_univ
        quarticExample_contDiff.contDiffOn
        hmem
        (Set.mem_univ 0)
  have hg :
      g =
        fun t : ℝ ↦
          (2 * (-(u 0)) * t + (-(u 0)) ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ) := by
    -- Repackage the `-1` endpoint as the same scalar quartic with parameter `-(u 0)`.
    funext t
    simp [g, x, AffineMap.lineMap_apply_module', pow_two]
    ring
  calc
    (iteratedFDeriv ℝ 2
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(-1 : ℝ)])) ![u, u]
        = (deriv^[2]) g 0 := by
            simpa [x] using hderiv2.symm
    _ = iteratedDeriv 2 g 0 := by
          rw [← iteratedDeriv_eq_iterate]
    _ = iteratedDeriv 2
          (fun t : ℝ ↦
            (2 * (-(u 0)) * t + (-(u 0)) ^ (2 : ℕ) * t ^ (2 : ℕ)) ^ (2 : ℕ)) 0 := by
          rw [hg]
    _ = 8 * (-(u 0)) ^ (2 : ℕ) := quarticExample_lineSecondDerivative (-(u 0))
    _ = 8 * (u 0) ^ (2 : ℕ) := by
          ring

/-- Helper for the quartic refutation example: every point of the quartic anchored
lower level set is one of the two endpoints `1` or `-1`. -/
lemma quarticExample_eq_endpoint_of_mem_lowerLevelSet
    (x : EuclideanSpace ℝ (Fin 1))
    (hx : x ∈ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(1 : ℝ)])) :
    x = WithLp.toLp 2 ![(1 : ℝ)] ∨ x = WithLp.toLp 2 ![(-1 : ℝ)] := by
  -- First reduce membership to the scalar endpoint equation from the explicit quartic set.
  rcases (quarticExample_mem_lowerLevelSet_iff x).mp hx with hx1 | hxneg1
  · -- In dimension one, coordinate equality determines the whole point.
    left
    ext i
    fin_cases i
    simpa using hx1
  · -- The same extensionality step identifies the `-1` endpoint.
    right
    ext i
    fin_cases i
    simpa using hxneg1

/-- Helper for the quartic refutation example: in `EuclideanSpace ℝ (Fin 1)`, the
squared norm is the square of the unique coordinate. -/
lemma quarticExample_normSq_eq_coordSq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ (2 : ℕ) = (u 0) ^ (2 : ℕ) := by
  -- Collapse the Euclidean-space norm square to the one-coordinate `Fin 1` sum.
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- Helper for the quartic refutation example: the quartic Hessian lower bound holds
pointwise on the anchored lower level set. -/
lemma quarticExample_hessianLowerBound_pointwise
    (x : EuclideanSpace ℝ (Fin 1))
    (hx : x ∈ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(1 : ℝ)]))
    (u : EuclideanSpace ℝ (Fin 1)) :
    8 * ‖u‖ ^ (2 : ℕ) ≤
      (iteratedFDeriv ℝ 2
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        x) ![u, u] := by
  -- Route correction: package the owner predicate directly after normalizing the base point.
  rcases quarticExample_eq_endpoint_of_mem_lowerLevelSet x hx with h1 | hneg1
  · -- Rewrite to the endpoint `1`, then use the explicit Hessian diagonal formula there.
    rw [quarticExample_normSq_eq_coordSq]
    simpa [h1] using le_of_eq (quarticExample_hessianDiag_atOne u).symm
  · -- Rewrite to the endpoint `-1`, where the same lower bound formula holds.
    rw [quarticExample_normSq_eq_coordSq]
    simpa [hneg1] using le_of_eq (quarticExample_hessianDiag_atNegOne u).symm

/-- Helper for the quartic refutation example: the pointwise quartic Hessian estimate
packages into the owner predicate `HasHessianLowerBoundOn` on the anchored lower
level set. -/
lemma quarticExample_hasHessianLowerBoundOn :
    HasHessianLowerBoundOn
      (lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)]))
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      8 := by
  -- Route correction: use the owner-level constructor instead of unfolding the imported predicate.
  refine HasHessianLowerBoundOn.intro ?_
  -- The remaining pointwise body is exactly the already proved quartic Hessian estimate.
  intro x hx u
  exact quarticExample_hessianLowerBound_pointwise x hx u

/-- Helper for the quartic refutation example: the quartic example satisfies the source-facing
lower-level Hessian lower bound with modulus `8`. -/
lemma quarticExample_hasLowerLevelHessianLowerBound :
    HasLowerLevelHessianLowerBound (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
      (WithLp.toLp 2 ![(1 : ℝ)]) 8 := by
  -- Reduce the source-facing abbreviation to the owner-level predicate packaged above.
  simpa [HasLowerLevelHessianLowerBound] using quarticExample_hasHessianLowerBoundOn

/-- Helper for the quartic refutation example: the quartic lower level set contains
`1` and `-1`, but not their midpoint `0`. -/
lemma quarticExample_midpoint_not_mem_lowerLevelSet :
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(0 : ℝ)]
    a ∈ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)]) ∧
      b ∈ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)]) ∧
      c ∉ lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)]) ∧
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = c := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The endpoint `1` lies in the lower level set.
    simp [pow_two]
  · -- The endpoint `-1` lies in the same lower level set.
    simp [pow_two]
  · -- The midpoint `0` is excluded, which will witness nonconvexity.
    simp [pow_two]
  · -- The midpoint of the two endpoints is the origin.
    ext i
    fin_cases i
    norm_num

/- Chapter01 Theorem 1.3.19 has no local `source/` erratum in this repair pass. The printed
implication is refuted by the explicit quartic example below, so the false-source diagnostic stays
auxiliary while the labeled source-facing entry stated later in this file records the printed claim
verbatim. The stronger domain-wide-Hessian statement remains available only under transparently
repaired auxiliary names. -/

/-- The one-dimensional printed Theorem 1.3.19, bundled exactly as the stated bounded-closed-
convex conclusion under the printed lower-level Hessian hypothesis. The quartic counterexample
below falsifies this full implication by violating the convexity clause. -/
def PrintedTheorem1319Claim : Prop :=
  ∀ (S : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 1)),
    x0 ∈ S →
      Convex ℝ S →
        ContDiffOn ℝ 2 f S →
          (∃ m > 0, HasLowerLevelHessianLowerBound S f x0 m) →
            Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
              IsClosed (lowerLevelSetOn S f x0) ∧
              Convex ℝ (lowerLevelSetOn S f x0)

/-- A packaged one-dimensional quartic counterexample to the printed Theorem 1.3.19. -/
structure PrintedTheorem1319Counterexample
    (S : Set (EuclideanSpace ℝ (Fin 1)))
    (f : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin 1))
    (m : ℝ) : Prop where
  mem : x0 ∈ S
  convex : Convex ℝ S
  contDiffOn : ContDiffOn ℝ 2 f S
  pos : 0 < m
  lower : HasLowerLevelHessianLowerBound S f x0 m
  not_convex : ¬ Convex ℝ (lowerLevelSetOn S f x0)

/-- Auxiliary quartic diagnostic for the blocked printed Theorem 1.3.19. In dimension `1`, the
quartic example on `S = univ` satisfies the printed `C²`, convex-domain, and lower-level Hessian
hypotheses, but its anchored lower level set is not convex. -/
theorem quarticExample_refutesPrintedTheorem1319 :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ)
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
    let m : ℝ := 8
    PrintedTheorem1319Counterexample S f x0 m := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The chosen base point lies in the ambient domain `S = univ`.
    simp
  · -- The ambient domain `S = univ` is convex.
    simpa using (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
  · -- The quartic example is globally `C²`, hence `C²` on `S = univ`.
    simpa using quarticExample_contDiff.contDiffOn
  · -- The counterexample uses the explicit positive modulus `m = 8`.
    norm_num
  · -- The packaged quartic Hessian estimate gives the lower-level Hessian hypothesis.
    simpa using quarticExample_hasLowerLevelHessianLowerBound
  · -- Convexity would force the midpoint of the two endpoint witnesses back into the level set.
    intro hConvex
    rcases quarticExample_midpoint_not_mem_lowerLevelSet with ⟨ha, hb, hc, hmid⟩
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      norm_num
    have hline_mem :
        AffineMap.lineMap
            (WithLp.toLp 2 ![(1 : ℝ)])
            (WithLp.toLp 2 ![(-1 : ℝ)])
            (1 / 2 : ℝ) ∈
          lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
            (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
            (WithLp.toLp 2 ![(1 : ℝ)]) := by
      -- Apply convexity to the two endpoint members at the midpoint parameter `1/2`.
      exact hConvex.lineMap_mem ha hb hhalf
    have hline_eq :
        AffineMap.lineMap
            (WithLp.toLp 2 ![(1 : ℝ)])
            (WithLp.toLp 2 ![(-1 : ℝ)])
            (1 / 2 : ℝ) =
          WithLp.toLp 2 ![(0 : ℝ)] := by
      -- Evaluate the affine midpoint explicitly in the one-dimensional model.
      ext i
      fin_cases i
      norm_num [AffineMap.lineMap_apply_module]
    have hmid_mem :
        WithLp.toLp 2 ![(0 : ℝ)] ∈
          lowerLevelSetOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
            (fun y ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
            (WithLp.toLp 2 ![(1 : ℝ)]) := by
      rw [← hline_eq]
      exact hline_mem
    exact hc hmid_mem

/-- Auxiliary diagnostic: the printed lower-level Hessian hypothesis `(1.3.36)` does not imply
the full bounded-closed-convex conclusion of the printed Theorem 1.3.19. The one-dimensional
quartic counterexample below already violates convexity of the anchored lower level set. -/
theorem printedTheorem1319_falseAsStated :
    ¬ PrintedTheorem1319Claim := by
  intro h
  have hcounter :
      PrintedTheorem1319Counterexample
        (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ ((y 0) ^ (2 : ℕ) - 1) ^ (2 : ℕ))
        (WithLp.toLp 2 ![(1 : ℝ)])
        8 := by
    simpa using quarticExample_refutesPrintedTheorem1319
  rcases hcounter with ⟨hx0, hS_convex, hC2, hm, hLower, hNotConvex⟩
  exact (hNotConvex (h _ _ _ hx0 hS_convex hC2 ⟨8, hm, hLower⟩).2.2)

/-- sun_yuan_otm_ch01_theorem_1_3_19_0053: Chapter01 Theorem 1.3.19. Let `f(x)` be twice
continuously differentiable on `S ⊆ ℝ^n`, where `S` is a nonempty convex set. Suppose there
exists `m > 0` such that `uᵀ (∇² f(x)) u ≥ m * ‖u‖^2` for all `x ∈ L(x0)` and
`u ∈ ℝ^n`. Then the level set `L(x0) = {x ∈ S | f x ≤ f x0}` is a bounded closed convex set.

This source-facing blocked proposition records the printed claim verbatim; the quartic
counterexample above shows that the claim is not available as a downstream theorem in the current
file. Repaired downstream use should go through `chapter01_theorem_1_3_19_repaired` and the
auxiliary bridge names below. -/
structure chapter01_theorem_1_3_19
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_convex : Convex ℝ S)
    (hC2 : ContDiffOn ℝ 2 f S) (hLower : ∃ m > 0, HasLowerLevelHessianLowerBound S f x0 m) :
    Prop where
  bounded : Bornology.IsBounded (lowerLevelSetOn S f x0)
  closed : IsClosed (lowerLevelSetOn S f x0)
  convex : Convex ℝ (lowerLevelSetOn S f x0)

/-- Companion constructor for the blocked source-facing owner
`chapter01_theorem_1_3_19`. -/
def chapter01_theorem_1_3_19.ofComponents
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    {hx0 : x0 ∈ S} {hS_convex : Convex ℝ S}
    {hC2 : ContDiffOn ℝ 2 f S}
    {hLower : ∃ m > 0, HasLowerLevelHessianLowerBound S f x0 m}
    (hBounded : Bornology.IsBounded (lowerLevelSetOn S f x0))
    (hClosed : IsClosed (lowerLevelSetOn S f x0))
    (hConvex : Convex ℝ (lowerLevelSetOn S f x0)) :
    chapter01_theorem_1_3_19 hx0 hS_convex hC2 hLower :=
  ⟨hBounded, hClosed, hConvex⟩

/-- Auxiliary repaired domain-wide-Hessian variant of the printed theorem. Under the stronger
same-file repair that the Hessian quadratic form is bounded below by `m * ‖u‖^2` on all of the
open convex domain `S`, the anchored lower level set `L(x0) = {x ∈ S | f x ≤ f x0}` is bounded,
closed in the subtype topology on `S`, and convex. -/
theorem chapter01_theorem_1_3_19_repaired
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S)
    (hC2 : ContDiffOn ℝ 2 f S) (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed ({y : S | f y ≤ f x0} : Set S) ∧
      Convex ℝ (lowerLevelSetOn S f x0) := by
  exact
    lowerLevelSetOn.bounded_isClosedSubtype_convex_of_hasHessianLowerBoundOn
      hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary repaired boundedness bridge: if `S ⊆ ℝ^n` is open and convex, `x0 ∈ S`, `f` is
twice continuously differentiable on `S`, and there exists `m > 0` such that the Hessian
quadratic form of `f` is bounded below by `m * ‖u‖^2` on all of `S`, then the anchored lower
level set `L(x0) = lowerLevelSetOn S f x0` is bounded. The stronger domain-wide Hessian
hypothesis is the local repair suggested by the quartic counterexample, not the printed source
statement itself. -/
theorem lowerLevelSetOn_bounded_of_hasHessianLowerBoundOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) := by
  -- Route correction: forward to the repaired domain-wide boundedness bridge.
  exact lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
    hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary repaired closedness bridge: if `S ⊆ ℝ^n` is convex, `x0 ∈ S`, `f` is twice
continuously differentiable on `S`, and there exists `m > 0` such that the Hessian quadratic form
of `f` is bounded below by `m * ‖u‖^2` on the anchored lower level set
`L(x0) = lowerLevelSetOn S f x0`, then `L(x0)` is closed in the relative topology on `S`. -/
theorem lowerLevelSetOn_isClosedSubtype_of_hasLowerLevelHessianLowerBound
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasLowerLevelHessianLowerBound S f x0 m) :
    IsClosed ({y : S | f y ≤ f x0} : Set S) := by
  let _ := hx0
  let _ := hS_convex
  let _ := hLower
  -- Relative closedness is purely a continuity statement; the Hessian data is unused here.
  exact isClosed_lowerLevelSetOn S f x0 hC2.continuousOn

/-- Ambient-closedness bridge in the repaired Theorem 1.3.19 API: under the same printed
lower-level Hessian hypotheses, the anchored lower level set is closed in ambient `ℝ^n` once the
domain `S` itself is closed. -/
theorem lowerLevelSetOn_isClosed_of_hasLowerLevelHessianLowerBound
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_closed : IsClosed S) (hS_convex : Convex ℝ S)
    (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasLowerLevelHessianLowerBound S f x0 m) :
    IsClosed (lowerLevelSetOn S f x0) := by
  let _ := hx0
  let _ := hS_convex
  let _ := hLower
  -- Promote the relative lower-level-set closedness to ambient closedness using `IsClosed S`.
  exact isClosed_lowerLevelSetOn_of_isClosed S f x0 hS_closed hC2.continuousOn

/-- Auxiliary repaired convexity bridge: if `S ⊆ ℝ^n` is open and convex, `x0 ∈ S`, `f` is twice
continuously differentiable on `S`, and there exists `m > 0` such that the Hessian quadratic form
of `f` is bounded below by `m * ‖u‖^2` for every `x ∈ S` and `u`, then the anchored lower level
set `L(x0) = lowerLevelSetOn S f x0` is convex. The domain-wide lower bound is the local repair
supported by the quartic counterexample and the item-owned bridge API. -/
theorem lowerLevelSetOn_convex_of_hasHessianLowerBoundOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Convex ℝ (lowerLevelSetOn S f x0) := by
  -- Forward to the repaired convexity bridge on the open convex domain `S`.
  exact
    lowerLevelSetOn.convex_lowerLevelSetOn_of_hasHessianLowerBoundOn
      S f x0 hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary corrected consequence: if `S ⊆ ℝ^n` is open and convex, `x0 ∈ S`, `f` is twice
continuously differentiable on `S`, and there exists `m > 0` such that the Hessian quadratic form
of `f` is bounded below by `m * ‖u‖^2` on all of `S`, then `L(x0)` is bounded and closed in the
subtype topology on `S`. The domain-wide Hessian hypothesis is the smallest same-file repair
supported by the local bridges after the lower-level-only version was refuted. -/
theorem bounded_isClosedSubtype_of_hasHessianLowerBoundOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed ({y : S | f y ≤ f x0} : Set S) := by
  -- Assemble the repaired boundedness bridge with the direct continuity-based closedness proof.
  refine ⟨?_, ?_⟩
  · exact lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
      hx0 hS_open hS_convex hC2 hLower
  · exact isClosed_lowerLevelSetOn S f x0 hC2.continuousOn

/-- Auxiliary repaired stronger theorem after the printed source statement was refuted. The
quartic counterexample above shows that the printed lower-level Hessian
hypothesis is insufficient for convexity, so this conservative same-file repair strengthens the
Hessian lower bound to all of the open convex domain `S`. Under that repaired hypothesis, the
anchored lower level set `L(x0) = {x ∈ S | f x ≤ f x0}` is bounded and convex, and it is closed
in the subtype topology on `S`. Ambient closedness in `ℝ^n` remains the auxiliary bridge
`bounded_closed_convex_of_hasHessianLowerBoundOn`, which additionally requires `IsClosed S`. -/
theorem bounded_isClosedSubtype_convex_of_hasHessianLowerBoundOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed ({y : S | f y ≤ f x0} : Set S) ∧
      Convex ℝ (lowerLevelSetOn S f x0) := by
  -- The local wrapper intentionally forwards to the repaired owner theorem.
  exact
    lowerLevelSetOn.bounded_isClosedSubtype_convex_of_hasHessianLowerBoundOn
      hx0 hS_open hS_convex hC2 hLower

/-- Auxiliary corrected ambient-closedness bridge: if the same domain-wide lower-Hessian
hypotheses hold and `S` is also closed in `ℝ^n`, then the anchored lower level set is a bounded
closed convex subset of the ambient space. -/
theorem bounded_closed_convex_of_hasHessianLowerBoundOn
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)}
    (hx0 : x0 ∈ S) (hS_open : IsOpen S) (hS_closed : IsClosed S)
    (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (hLower : ∃ m > 0, HasHessianLowerBoundOn S f m) :
    Bornology.IsBounded (lowerLevelSetOn S f x0) ∧
      IsClosed (lowerLevelSetOn S f x0) ∧
      Convex ℝ (lowerLevelSetOn S f x0) := by
  -- This wrapper likewise delegates to the repaired ambient-closedness bridge.
  exact
    lowerLevelSetOn.bounded_closed_convex_of_hasHessianLowerBoundOn
      hx0 hS_open hS_closed hS_convex hC2 hLower

end Theorem1319

end
