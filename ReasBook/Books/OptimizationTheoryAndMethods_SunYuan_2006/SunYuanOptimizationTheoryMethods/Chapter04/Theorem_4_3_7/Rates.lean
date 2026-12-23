/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_4
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_1_2
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_2
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_4
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_1_3
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_3

noncomputable section

open Filter

section

variable {n : ℕ}

local notation "Point" => ConjugateGradientPoint n

/-- The Chapter 4.3.7 `n`-step quadratic rate statement for a restart block of an iterate
sequence. -/
abbrev RestartNStepQuadraticRate
    (x : ℕ → ConjugateGradientPoint n) (r steps : ℕ) (xStar : ConjugateGradientPoint n) : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun k : ℕ ↦ x (k * r + steps) - xStar)
    (fun k : ℕ ↦ dist (x (k * r)) xStar ^ (2 : ℕ))

/-- The Chapter 4.3.7 `n`-step superquadratic rate statement for a restart iterate sequence. -/
abbrev RestartNStepSuperquadraticRate
    (x : ℕ → ConjugateGradientPoint n) (steps : ℕ) (xStar : ConjugateGradientPoint n) : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun k : ℕ ↦ x (k + steps) - xStar)
    (fun k : ℕ ↦ dist (x k) xStar ^ (2 : ℕ))

/-- Helper for Chapter04 Theorem 4.3.7: at the `Rates.lean` boundary, the only remaining shared
blocker is the frozen-quadratic bridge from the common local-window data to the no-split
residue estimate and the split suffix scalar pairing consumers. -/
private structure RestartLocalBaseBranchBridge
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    (xStar : Point)
    (s : Fin r) where
  /-- The no-split consumer stays on the direct residue little-`o` surface. -/
  noSplit :
    (hStationary : IsStationaryPoint f xStar) →
    (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
    ∀ {m : ℝ},
      0 < m →
      HasHessianLowerBoundOn Set.univ f m →
      1 ≤ n →
      n ≤ r - s →
        (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
          (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ))
  /-- The split consumer stays on the honest shifted suffix window `start = r - s`. -/
  split :
    (hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
    (hWindowNextOrth :
      ∀ k i : ℕ, i < n →
        inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
    (hSplitEndpointMem :
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              method.x (k + n) ∈
                conjugateDirectionSearchSpace
                  (method.x (k + (r - s)))
                  (fun i ↦ method.d (k + (r - s + i)))
                  (n - (r - s) - 1)) →
    ∀ k : ℕ,
      k % r = s →
        0 < r - s →
          r - s < n →
            inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0

/-- Helper for Chapter04 Theorem 4.3.7: the frozen quadratic model centered at `xStar` with
Hessian `G` and linear term chosen to cancel the gradient at `xStar`. -/
private abbrev frozenQuadraticObjective
    (G : Matrix (Fin n) (Fin n) ℝ) (xStar : Point) : Point → ℝ :=
  quadraticObjective G (-(Matrix.toEuclideanLin G xStar)) 0

/-- Helper for Chapter04 Theorem 4.3.7: choosing the linear term so the quadratic gradient
vanishes at `xStar` makes `xStar` the global minimizer of the frozen model. -/
private lemma quadraticObjectiveCancelledLinearTermIsMinOn
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (hGpos : G.PosDef) :
    IsMinOn (frozenQuadraticObjective G xStar) Set.univ xStar := by
  let b : Point := -(Matrix.toEuclideanLin G xStar)
  have hGsymm : G.IsSymm := posDef_isSymm hGpos
  rw [isMinOn_univ_iff]
  intro y
  change quadraticObjective G b 0 xStar ≤ quadraticObjective G b 0 y
  have hTranslate : xStar + (y - xStar) = y := by
    abel
  have hExpand :
      quadraticObjective G b 0 y =
        quadraticObjective G b 0 xStar +
          dotProduct ((gradient (quadraticObjective G b 0) xStar : Point)) (y - xStar) +
            (1 / 2 : ℝ) * dotProduct (y - xStar) (G.mulVec (y - xStar)) := by
    -- Expand the frozen quadratic objective once around `xStar`.
    calc
      quadraticObjective G b 0 y = quadraticObjective G b 0 (xStar + (y - xStar)) := by
        rw [hTranslate]
      _ = quadraticObjective G b 0 xStar +
            dotProduct ((gradient (quadraticObjective G b 0) xStar : Point)) (y - xStar) +
              (1 / 2 : ℝ) * dotProduct (y - xStar) (G.mulVec (y - xStar)) := by
            exact
              quadraticObjective_eq_at_reference_add_gradient_displacement
                G b 0 hGsymm xStar (y - xStar)
  have hGradZero : gradient (quadraticObjective G b 0) xStar = 0 := by
    -- The chosen linear term cancels the frozen quadratic gradient at the reference point.
    calc
      gradient (quadraticObjective G b 0) xStar = Matrix.toEuclideanLin G xStar + b := by
        rw [gradient_quadraticObjective G b 0 hGsymm xStar]
      _ = 0 := by
        simp [b]
  have hQuadraticNonneg :
      0 ≤ dotProduct (y - xStar) (G.mulVec (y - xStar)) := by
    -- Positive definiteness makes the remaining quadratic term nonnegative.
    simpa [dotProduct] using hGpos.posSemidef.dotProduct_mulVec_nonneg (y - xStar)
  have hExpand' :
      quadraticObjective G b 0 y =
        quadraticObjective G b 0 xStar +
          (1 / 2 : ℝ) * dotProduct (y - xStar) (G.mulVec (y - xStar)) := by
    -- After the gradient cancellation, only the quadratic remainder survives.
    simpa [hGradZero] using hExpand
  nlinarith [hQuadraticNonneg, hExpand']

/-- Helper for Chapter04 Theorem 4.3.7: a positive-definite quadratic objective has a unique
global minimizer. -/
private lemma quadraticObjective_minimizer_unique_of_posDef
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {b : Point} {c : ℝ} {xStar y : Point}
    (hxStarMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hyMin : IsMinOn (quadraticObjective G b c) Set.univ y) :
    y = xStar := by
  let q : Point → ℝ := fun x ↦ quadraticObjective G b c x
  have hGsymm : G.IsSymm := posDef_isSymm hG
  have hDiffStar : DifferentiableAt ℝ q xStar := by
    simpa [q] using (hasGradientAt_quadraticObjective G b c hGsymm xStar).differentiableAt
  have hStationary : IsStationaryPoint q xStar :=
    isStationaryPoint_of_isLocalMinOn
      Set.univ
      q
      xStar
      isOpen_univ
      (by simp)
      hDiffStar
      hxStarMin.localize
  have hGradZeroVec : Matrix.toEuclideanLin G xStar + b = 0 := by
    -- The quadratic gradient witness matches the zero witness forced by local minimality.
    exact (hasGradientAt_quadraticObjective G b c hGsymm xStar).unique hStationary.hasGradientAt
  let s : Point := y - xStar
  have hEqValue :
      quadraticObjective G b c y = quadraticObjective G b c xStar := by
    apply le_antisymm
    · exact hyMin (by simp)
    · exact hxStarMin (by simp)
  have hExpand :
      quadraticObjective G b c y =
        quadraticObjective G b c xStar +
          dotProduct (Matrix.toEuclideanLin G xStar + b) s +
          (1 / 2 : ℝ) * dotProduct s (G.mulVec s) := by
    -- Expand the quadratic objective at `xStar` in the displacement `s = y - xStar`.
    simpa [s, sub_eq_add_neg, gradient_quadraticObjective G b c hGsymm xStar] using
      quadraticObjective_eq_at_reference_add_gradient_displacement G b c hGsymm xStar (y - xStar)
  have hQuadraticZero : dotProduct s (G.mulVec s) = 0 := by
    -- Equality of the two minimizer values forces the positive-definite quadratic remainder to
    -- vanish.
    have hExpandEq := hExpand
    rw [hEqValue, hGradZeroVec] at hExpandEq
    have hRemainderEq : (1 / 2 : ℝ) * dotProduct s (G.mulVec s) = 0 := by
      linarith [show
        quadraticObjective G b c xStar =
          quadraticObjective G b c xStar + (1 / 2 : ℝ) * dotProduct s (G.mulVec s) from by
            simpa using hExpandEq]
    nlinarith
  by_contra hs
  have hsNe : s ≠ 0 := by
    intro hsZero
    apply hs
    exact sub_eq_zero.mp (by simpa [s] using hsZero)
  have hsNeVec : s.ofLp ≠ 0 := by
    simpa using hsNe
  have hQuadraticPos : 0 < dotProduct s (G.mulVec s) :=
    Matrix.PosDef.dotProduct_mulVec_pos hG hsNeVec
  exact hQuadraticPos.ne' hQuadraticZero

/-- Helper for Chapter04 Theorem 4.3.7: once a positive-definite quadratic conjugate-direction
window is available, its stage-`n` endpoint is already the prescribed minimizer `xStar`. -/
private lemma quadraticConjugateDirection_endpoint_eq_minimizer
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {b : Point} {c : ℝ}
    (A : GeneralConjugateDirectionMethod n (quadraticObjective G b c))
    (hMethod : IsQuadraticConjugateDirectionMethod G b c A)
    {xStar : Point}
    (hxStarMin : IsMinOn (quadraticObjective G b c) Set.univ xStar) :
    A n = xStar := by
  have hEndpointMin :
      IsMinOn (quadraticObjective G b c) Set.univ (A n) :=
    (conjugateDirectionMethod_terminates G b c A hMethod).2
  -- The quadratic stage-`n` endpoint is another global minimizer, so uniqueness identifies it
  -- with the reference point `xStar`.
  exact quadraticObjective_minimizer_unique_of_posDef hG hxStarMin hEndpointMin

/-- Helper for Chapter04 Theorem 4.3.7: the endpoint of a positive-definite quadratic
conjugate-direction window is the unique frozen reference point `xStar`. -/
private lemma quadraticConjugateDirectionEndpointEqReference
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point} (hG : G.PosDef)
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A) :
    A n = xStar := by
  -- The stage-`n` endpoint and `xStar` are both global minimizers of the frozen quadratic model.
  exact
    quadraticConjugateDirection_endpoint_eq_minimizer
      hG
      A
      hMethod
      (quadraticObjectiveCancelledLinearTermIsMinOn hG)

/-- Helper for Chapter04 Theorem 4.3.7: after shifting the index origin to `start`, the
quadratic conjugate-direction iterate at stage `start + (window + 1)` still lies in the shifted
search space generated from `A start`. -/
private lemma shiftedIterateMemConjugateDirectionSearchSpace
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A)
    {start window : ℕ}
    (hEndLe : start + (window + 1) ≤ n) :
    A (start + (window + 1)) ∈
      conjugateDirectionSearchSpace (A start) (fun i ↦ A.d (start + i)) window := by
  let dShift : ℕ → Point := fun i ↦ A.d (start + i)
  change A (start + (window + 1)) ∈ conjugateDirectionSearchSpace (A start) dShift window
  induction window with
  | zero =>
      have hStartLt : start < n := by
        omega
      rcases hMethod.step hStartLt with ⟨_, _, hUpdate⟩
      -- The shifted one-step endpoint is the first affine update from the shifted base.
      rw [mem_conjugateDirectionSearchSpace_iff]
      refine ⟨fun _ : Fin 1 ↦ A.α start, ?_⟩
      simpa [dShift, Nat.add_assoc] using hUpdate
  | succ window ih =>
      have hPrevLe : start + (window + 1) ≤ n := by
        omega
      have hPrev :
          A (start + (window + 1)) ∈
            conjugateDirectionSearchSpace (A start) dShift window :=
        ih hPrevLe
      have hStepLt : start + (window + 1) < n := by
        omega
      rcases hMethod.step hStepLt with ⟨_, _, hUpdate⟩
      -- Append the last accepted step coefficient to the shifted affine coordinates.
      rw [mem_conjugateDirectionSearchSpace_iff] at hPrev ⊢
      rcases hPrev with ⟨β, hβ⟩
      refine ⟨Fin.snoc β (A.α (start + (window + 1))), ?_⟩
      have hUpdate' :
          A.x (start + (window + 2)) =
            A.x (start + (window + 1)) +
              A.α (start + (window + 1)) • A.d (start + (window + 1)) := by
        simpa [Nat.add_assoc] using hUpdate
      rw [Fin.sum_univ_castSucc]
      simp [dShift, Nat.add_assoc]
      rw [hUpdate', hβ]
      simpa [dShift, Nat.add_assoc, add_assoc]

/-- Helper for Chapter04 Theorem 4.3.7: any iterate sequence built by successive affine updates
along `d 0, ..., d m` ends at stage `m + 1` inside the corresponding affine search space. -/
private lemma iterateSuccMemConjugateDirectionSearchSpaceOfUpdates
    {x0 : Point} {x d : ℕ → Point} {α : ℕ → ℝ} {m : ℕ}
    (hx0 : x 0 = x0)
    (hUpdate :
      ∀ i : ℕ, i < m + 1 → x (i + 1) = x i + α i • d i) :
    x (m + 1) ∈ conjugateDirectionSearchSpace x0 d m := by
  induction m with
  | zero =>
      -- The first affine update gives the one-direction search-space representation directly.
      rw [mem_conjugateDirectionSearchSpace_iff]
      refine ⟨fun _ : Fin 1 ↦ α 0, ?_⟩
      simpa [hx0] using hUpdate 0 (by simp)
  | succ m ih =>
      have hPrev :
          x (m + 1) ∈ conjugateDirectionSearchSpace x0 d m := by
        -- First package the prefix iterate into the affine span of the prefix directions.
        refine ih ?_
        intro i hi
        exact hUpdate i (Nat.lt_trans hi (Nat.lt_succ_self (m + 1)))
      have hStep :
          x (m + 2) = x (m + 1) + α (m + 1) • d (m + 1) := by
        -- Then append the last accepted affine update as the new coordinate.
        simpa using hUpdate (m + 1) (by simp)
      rw [mem_conjugateDirectionSearchSpace_iff] at hPrev ⊢
      rcases hPrev with ⟨β, hβ⟩
      refine ⟨Fin.snoc β (α (m + 1)), ?_⟩
      simpa [hStep, hβ, Fin.sum_univ_castSucc, add_assoc] using
        (rfl :
          x0 + ∑ j : Fin (m + 2), (Fin.snoc β (α (m + 1)) j) • d j =
            x0 + ∑ j : Fin (m + 2), (Fin.snoc β (α (m + 1)) j) • d j)

/-- Helper for Chapter04 Theorem 4.3.7: after shifting the index origin to `start`, the same
affine-update argument places stage `start + (m + 1)` in the search space generated from
`x start` by the shifted directions `d (start + i)`. -/
private lemma shiftedIterateMemConjugateDirectionSearchSpaceOfUpdates
    {x d : ℕ → Point} {α : ℕ → ℝ} {start m : ℕ}
    (hUpdate :
      ∀ i : ℕ, i < m + 1 →
        x (start + (i + 1)) = x (start + i) + α (start + i) • d (start + i)) :
    x (start + (m + 1)) ∈
      conjugateDirectionSearchSpace (x start) (fun i ↦ d (start + i)) m := by
  let xShift : ℕ → Point := fun i ↦ x (start + i)
  let dShift : ℕ → Point := fun i ↦ d (start + i)
  let αShift : ℕ → ℝ := fun i ↦ α (start + i)
  have hx0 : xShift 0 = x start := by
    simp [xShift]
  have hUpdateShift :
      ∀ i : ℕ, i < m + 1 → xShift (i + 1) = xShift i + αShift i • dShift i := by
    intro i hi
    -- Reindex the affine updates once so the generic search-space helper applies verbatim.
    simpa [xShift, dShift, αShift, Nat.add_assoc] using hUpdate i hi
  simpa [xShift, dShift] using
    iterateSuccMemConjugateDirectionSearchSpaceOfUpdates
      hx0
      hUpdateShift

/-- Helper for Chapter04 Theorem 4.3.7: if a frozen quadratic window ends at `xStar`, then every
shifted suffix search space of that window already contains `xStar`. -/
private lemma referencePointMemShiftedSearchSpaceOfFullEndpointEqAtStart
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A)
    {start window : ℕ}
    (hEndpoint : A n = xStar)
    (hEndEq : start + (window + 1) = n) :
    xStar ∈
      conjugateDirectionSearchSpace
        (A start)
        (fun i ↦ A.d (start + i))
        window := by
  have hShiftedMem :
      A (start + (window + 1)) ∈
        conjugateDirectionSearchSpace
          (A start)
          (fun i ↦ A.d (start + i))
          window := by
    have hEndLe : start + (window + 1) ≤ n := by
      rw [hEndEq]
    exact shiftedIterateMemConjugateDirectionSearchSpace A hMethod hEndLe
  have hFullMem :
      A n ∈
        conjugateDirectionSearchSpace
          (A start)
          (fun i ↦ A.d (start + i))
          window := by
    simpa [hEndEq] using hShiftedMem
  simpa [hEndpoint] using hFullMem

/-- Helper for Chapter04 Theorem 4.3.7: equal affine bases together with equal direction spans
identify the two conjugate-direction search spaces. -/
private lemma conjugateDirectionSearchSpaceEqOfBaseEqAndSpanEq
    {x0 y0 : Point} {d e : ℕ → Point} {windowLen : ℕ}
    (hBase : x0 = y0)
    (hSpan :
      Submodule.span ℝ (Set.range (fun i : Fin (windowLen + 1) ↦ d i)) =
        Submodule.span ℝ (Set.range (fun i : Fin (windowLen + 1) ↦ e i))) :
    conjugateDirectionSearchSpace x0 d windowLen =
      conjugateDirectionSearchSpace y0 e windowLen := by
  -- Rewrite both affine owners through the shared base point and shared direction span.
  subst hBase
  simp [conjugateDirectionSearchSpace, hSpan]

/-- Helper for Chapter04 Theorem 4.3.7: span agreement at a shifted start transports the frozen
reference point `xStar` into the actual shifted search space. -/
private lemma referencePointMemShiftedSearchSpaceOfSpanAgreement
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (hG : G.PosDef)
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A)
    {x d : ℕ → Point} {k start window : ℕ}
    (hStart : A start = x (k + start))
    (hSpan :
      Submodule.span ℝ (Set.range (fun i : Fin (window + 1) ↦ A.d (start + i))) =
        Submodule.span ℝ (Set.range (fun i : Fin (window + 1) ↦ d (k + (start + i)))))
    (hEndEq : start + (window + 1) = n) :
    xStar ∈
      conjugateDirectionSearchSpace
        (x (k + start))
        (fun i ↦ d (k + (start + i)))
        window := by
  have hEndpoint : A n = xStar :=
    quadraticConjugateDirectionEndpointEqReference hG A hMethod
  have hSyntheticMem :
      xStar ∈
        conjugateDirectionSearchSpace
          (A start)
          (fun i ↦ A.d (start + i))
          window :=
    referencePointMemShiftedSearchSpaceOfFullEndpointEqAtStart
      A
      hMethod
      hEndpoint
      hEndEq
  have hSearchSpaceEq :
      conjugateDirectionSearchSpace
          (A start)
          (fun i ↦ A.d (start + i))
          window =
        conjugateDirectionSearchSpace
          (x (k + start))
          (fun i ↦ d (k + (start + i)))
          window := by
    -- The shifted-start transport only needs equality of the affine search spaces.
    exact
      conjugateDirectionSearchSpaceEqOfBaseEqAndSpanEq
        hStart
        hSpan
  simpa [hSearchSpaceEq] using hSyntheticMem

/-- Helper for Chapter04 Theorem 4.3.7: once `xStar` is known to lie in an affine search space,
the frozen quadratic objective is minimized there by the same reference point. -/
private lemma frozenQuadraticObjectiveIsMinOnSearchSpaceOfMem
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar x0 : Point} {d : ℕ → Point} {windowLen : ℕ}
    (hGpos : G.PosDef)
    (hxStar :
      xStar ∈ conjugateDirectionSearchSpace x0 d (windowLen - 1)) :
    IsMinOn
      (frozenQuadraticObjective G xStar)
      (conjugateDirectionSearchSpace x0 d (windowLen - 1))
      xStar := by
  -- Localize the global frozen-quadratic minimizer to the affine search space that already
  -- contains `xStar`.
  refine (quadraticObjectiveCancelledLinearTermIsMinOn hGpos).on_subset ?_
  intro y _hy
  simp

/-- Helper for Chapter04 Theorem 4.3.7: span agreement at a shifted start also transports the
frozen quadratic minimizer property to the actual shifted search space. -/
private lemma referencePointIsMinOnResidualSearchSpaceOfSpanAgreement
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (hG : G.PosDef)
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A)
    {x d : ℕ → Point} {k start windowLen : ℕ}
    (hStart : A start = x (k + start))
    (hSpan :
      Submodule.span ℝ (Set.range (fun i : Fin ((windowLen - 1) + 1) ↦ A.d (start + i))) =
        Submodule.span ℝ (Set.range (fun i : Fin ((windowLen - 1) + 1) ↦ d (k + (start + i)))))
    (hEndEq : start + windowLen = n)
    (hStepsPos : 1 ≤ windowLen) :
    IsMinOn
      (frozenQuadraticObjective G xStar)
      (conjugateDirectionSearchSpace
        (x (k + start))
        (fun i ↦ d (k + (start + i)))
        (windowLen - 1))
      xStar := by
  have hxStar :
      xStar ∈
        conjugateDirectionSearchSpace
          (x (k + start))
          (fun i ↦ d (k + (start + i)))
          (windowLen - 1) := by
    -- First move `xStar` into the actual shifted search space.
    exact
      referencePointMemShiftedSearchSpaceOfSpanAgreement
        hG
        A
        hMethod
        hStart
        (by simpa [Nat.sub_add_cancel hStepsPos] using hSpan)
        (by
          simpa [Nat.sub_add_cancel hStepsPos, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using hEndEq)
  -- Then localize the frozen quadratic global minimum to that affine space.
  exact frozenQuadraticObjectiveIsMinOnSearchSpaceOfMem hG hxStar

/-- Helper for Chapter04 Theorem 4.3.7: two points in the same conjugate-direction search space
differ by a vector in the span of the generating directions. -/
private lemma subMemDirectionSpanOfMemConjugateDirectionSearchSpace
    {x0 : Point} {d : ℕ → Point} {windowLen : ℕ} {y z : Point}
    (hy : y ∈ conjugateDirectionSearchSpace x0 d windowLen)
    (hz : z ∈ conjugateDirectionSearchSpace x0 d windowLen) :
    y - z ∈ Submodule.span ℝ (Set.range (fun i : Fin (windowLen + 1) ↦ d i)) := by
  let S := conjugateDirectionSearchSpace x0 d windowLen
  have hDiff : y - z ∈ S.direction := by
    -- Both points lie in the same affine owner, so their displacement lies in its direction.
    simpa [S] using AffineSubspace.vsub_mem_direction hy hz
  simpa [S, conjugateDirectionSearchSpace, AffineSubspace.direction_mk'] using hDiff

/-- Helper for Chapter04 Theorem 4.3.7: if the endpoint and `xStar` lie in the same search space
and the endpoint gradient is orthogonal to every generator, then the scalar pairing vanishes. -/
private lemma endpointPairingZeroOfMemConjugateDirectionSearchSpace
    {x0 xEnd xStar gEnd : Point} {d : ℕ → Point} {windowLen : ℕ}
    (hxEnd :
      xEnd ∈ conjugateDirectionSearchSpace x0 d (windowLen - 1))
    (hxStar :
      xStar ∈ conjugateDirectionSearchSpace x0 d (windowLen - 1))
    (hOrth :
      ∀ i : Fin ((windowLen - 1) + 1), inner ℝ gEnd (d i) = 0) :
    inner ℝ gEnd (xEnd - xStar) = 0 := by
  have hSpan :
      xEnd - xStar ∈
        Submodule.span ℝ (Set.range (fun i : Fin ((windowLen - 1) + 1) ↦ d i)) :=
    subMemDirectionSpanOfMemConjugateDirectionSearchSpace hxEnd hxStar
  -- Once the displacement lies in the direction span, generatorwise orthogonality kills it.
  exact
    Submodule.span_induction
      (fun y hy ↦ by
        rcases hy with ⟨i, rfl⟩
        exact hOrth i)
      (by simp)
      (fun y z _hy _hz hy hz ↦ by simp [inner_add_right, hy, hz])
      (fun a y _hy hy ↦ by simp [inner_smul_right, hy])
      hSpan

/-- Helper for Chapter04 Theorem 4.3.7: shifted-start span agreement, endpoint membership, and
generatorwise orthogonality close the split scalar pairing on the actual suffix window. -/
private lemma endpointPairingZeroOfShiftedShadowSpanAgreement
    {G : Matrix (Fin n) (Fin n) ℝ} {xStar : Point}
    (hG : G.PosDef)
    (A : GeneralConjugateDirectionMethod n (frozenQuadraticObjective G xStar))
    (hMethod :
      IsQuadraticConjugateDirectionMethod G (-(Matrix.toEuclideanLin G xStar)) 0 A)
    {x g d : ℕ → Point} {k start windowLen : ℕ}
    (hStart : A start = x (k + start))
    (hSpan :
      Submodule.span ℝ (Set.range (fun i : Fin ((windowLen - 1) + 1) ↦ A.d (start + i))) =
        Submodule.span ℝ (Set.range (fun i : Fin ((windowLen - 1) + 1) ↦ d (k + (start + i)))))
    (hEndpointMem :
      x (k + (start + windowLen)) ∈
        conjugateDirectionSearchSpace
          (x (k + start))
          (fun i ↦ d (k + (start + i)))
          (windowLen - 1))
    (hOrth :
      ∀ i : Fin ((windowLen - 1) + 1),
        inner ℝ
          (g (k + (start + windowLen)))
          (d (k + (start + i))) = 0)
    (hEndEq : start + windowLen = n)
    (hStepsPos : 1 ≤ windowLen) :
    inner ℝ
      (g (k + (start + windowLen)))
      (x (k + (start + windowLen)) - xStar) = 0 := by
  have hxStarMem :
      xStar ∈
        conjugateDirectionSearchSpace
          (x (k + start))
          (fun i ↦ d (k + (start + i)))
          (windowLen - 1) := by
    -- Move `xStar` into the actual shifted suffix search space before reading the endpoint pair.
    exact
      referencePointMemShiftedSearchSpaceOfSpanAgreement
        hG
        A
        hMethod
        hStart
        (by simpa [Nat.sub_add_cancel hStepsPos] using hSpan)
        (by
          simpa [Nat.sub_add_cancel hStepsPos, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
            using hEndEq)
  exact
    endpointPairingZeroOfMemConjugateDirectionSearchSpace
      hEndpointMem
      hxStarMem
      hOrth

/-- Helper for Chapter04 Theorem 4.3.7: the restart-window index map `k ↦ k * r + i` tends to
`atTop` whenever the restart period is positive. -/
private lemma tendstoMulAddAtTopNat (r i : ℕ) (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ k * r + i) atTop atTop := by
  -- The residue-subsequence indices are monotone and cofinal in `ℕ`.
  refine tendsto_atTop_atTop_of_monotone ?_ ?_
  · intro a b hab
    exact Nat.add_le_add_right (Nat.mul_le_mul_right r hab) i
  · intro b
    refine ⟨b, ?_⟩
    have hOneLe : 1 ≤ r := Nat.succ_le_of_lt hr
    calc
      b ≤ b * r := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left b hOneLe
      _ ≤ b * r + i := Nat.le_add_right _ _

/-- Helper for Chapter04 Theorem 4.3.7: every fixed additive shift preserves convergence to the
same limit along an iterate sequence. -/
private lemma tendstoAddConstAtTopNhds
    {u : ℕ → Point} {xStar : Point}
    (hu : Tendsto u atTop (nhds xStar))
    (i : ℕ) :
    Tendsto (fun k : ℕ ↦ u (k + i)) atTop (nhds xStar) := by
  -- Reindex the convergent sequence by the cofinal shift `k ↦ k + i`.
  have hComp := hu.comp (tendstoMulAddAtTopNat 1 i (by norm_num))
  convert hComp using 1 <;> ext k <;>
    simp [Function.comp, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Helper for Chapter04 Theorem 4.3.7: the gradient field is first-order approximated by the
frozen Hessian matrix at `xStar`, so the residual is little-`o` of the displacement. -/
private lemma gradientLinearizationIsLittleOAtRatePoint
    {f : Point → ℝ} {xStar : Point}
    (hC2 : ContDiff ℝ 2 f) :
    (fun y ↦
      gradient f y - gradient f xStar -
        Matrix.toEuclideanLin (hessianMatrixAt f xStar) (y - xStar)) =o[nhds xStar]
      (fun y ↦ y - xStar) := by
  have hGradientDiffAt : DifferentiableAt ℝ (gradient f) xStar :=
    differentiableAt_gradient_of_contDiffAt hC2.contDiffAt
  have hGradientDeriv :
      HasFDerivAt (gradient f) (hessianAt f xStar) xStar := by
    -- The Fréchet derivative of the gradient is exactly the Hessian operator.
    simpa [hessianAt] using hGradientDiffAt.hasFDerivAt
  have hRemainder :
      (fun y : Point ↦
        gradient f y - gradient f xStar - hessianAt f xStar (y - xStar)) =o[nhds xStar]
        (fun y ↦ y - xStar) := by
    -- Apply the standard derivative remainder estimate once at `xStar`.
    simpa [sub_eq_add_neg, hessianAt] using hGradientDeriv.isLittleO
  have hToLin :
      Matrix.toEuclideanLin (hessianMatrixAt f xStar) =
        (hessianAt f xStar).toLinearMap := by
    -- Normalize the intrinsic Hessian operator to the Euclidean matrix model once.
    calc
      Matrix.toEuclideanLin (hessianMatrixAt f xStar) =
          ((Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (hessianMatrixAt f xStar) : Point →ₗ[ℝ] Point) := by
              symm
              exact Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (hessianMatrixAt f xStar)
      _ = (hessianAt f xStar).toLinearMap := by
            simpa using
              congrArg ContinuousLinearMap.toLinearMap
                (toEuclideanCLM_hessianMatrixAt f xStar)
  simpa [hToLin, sub_eq_add_neg] using hRemainder

/-- Helper for Chapter04 Theorem 4.3.7: composing the local Hessian linearization remainder with
any iterate subsequence converging to `xStar` yields the corresponding sequence-level little-`o`
estimate. -/
private lemma gradientLinearizationAlongIteratesIsLittleO
    {f : Point → ℝ} {x : ℕ → Point} {xStar : Point} {s : ℕ → ℕ}
    (hC2 : ContDiff ℝ 2 f)
    (hs : Tendsto (fun k : ℕ ↦ x (s k)) atTop (nhds xStar)) :
    (fun k : ℕ ↦
      gradient f (x (s k)) - gradient f xStar -
        Matrix.toEuclideanLin (hessianMatrixAt f xStar) (x (s k) - xStar)) =o[atTop]
      (fun k : ℕ ↦ x (s k) - xStar) := by
  -- Reindex the neighborhood Taylor remainder along the convergent iterate subsequence once.
  exact
    (gradientLinearizationIsLittleOAtRatePoint hC2).comp_tendsto hs

/-- Helper for Chapter04 Theorem 4.3.7: exact line search on the nonnegative ray cannot stop at
`0` along a genuine descent direction. -/
private lemma exactLineSearch_pos_of_descent
    {f : Point → ℝ} {x d : Point} {α : ℝ}
    (hDescent : IsDescentDirectionAt f x d)
    (hExact : IsExactLineSearchStepOnNonnegativeRay f x d α) :
    0 < α := by
  by_contra hAlphaNonpos
  have hAlphaZero : α = 0 := by
    linarith [hExact.nonneg]
  -- A genuine descent ray strictly lowers the line-search objective for small positive
  -- parameters, so exact optimality on the ray cannot be attained at `0`.
  rcases hDescent.exists_localDecrease_lineSearchObjective with ⟨δ, hδPos, hDecrease⟩
  have hHalfNonneg : 0 ≤ δ / 2 := by
    positivity
  have hOptimal :
      LineSearch.profile f x d α ≤ LineSearch.profile f x d (δ / 2) :=
    hExact.optimal hHalfNonneg
  have hStrict :
      LineSearch.profile f x d (δ / 2) < LineSearch.profile f x d 0 := by
    refine hDecrease (δ / 2) ?_ ?_
    · positivity
    · linarith
  rw [hAlphaZero] at hOptimal
  linarith

/-- Helper for Chapter04 Theorem 4.3.7: for any recorded iterate/gradient sequence, an exact
line-search step along a descent direction makes the next recorded gradient orthogonal to the
current search direction. -/
private lemma nextGradientOrthogonal_currentDirection_of_exactLineSearch
    {f : Point → ℝ} {x g d : ℕ → Point} {α : ℕ → ℝ} {k : ℕ}
    (hHasGradientAt : ∀ t : ℕ, HasGradientAt f (g t) (x t))
    (hExact : IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (hUpdate : x (k + 1) = x k + α k • d k)
    (hDescent : IsDescentDirectionAt f (x k) (d k)) :
    inner ℝ (g (k + 1)) (d k) = 0 := by
  have hAlphaPos : 0 < α k := by
    -- A genuine descent step cannot attain its ray minimum at the zero steplength.
    exact exactLineSearch_pos_of_descent hDescent hExact
  have hDerivZero :
      deriv (LineSearch.profile f (x k) (d k)) (α k) = 0 := by
    -- The accepted step lies in the interior of the nonnegative ray, so the ray minimizer is
    -- also a local minimizer on the ambient line.
    exact (hExact.isMinOn.isLocalMin (Ici_mem_nhds hAlphaPos)).deriv_eq_zero
  have hDerivAccepted :
      deriv (LineSearch.profile f (x k) (d k)) (α k) =
        inner ℝ (g (k + 1)) (d k) := by
    -- Rewrite the next recorded gradient onto the accepted point before differentiating the
    -- one-dimensional line-search profile.
    have hGradAccepted :
        HasGradientAt f (g (k + 1)) (x k + α k • d k) := by
      simpa [hUpdate] using hHasGradientAt (k + 1)
    simpa using hGradAccepted.deriv_lineSearchObjective_apply
  rw [hDerivAccepted] at hDerivZero
  exact hDerivZero

/-- Helper for Chapter04 Theorem 4.3.7: on any normalized local window whose descent identity is
recorded explicitly, exact line search makes the next gradient orthogonal to the current
direction. This keeps the one-step actual-data orthogonality separate from the later frozen-
quadratic transport blocker. -/
private theorem localWindowNextGradientOrthogonalOfDescentIdentity
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (hNoZero : ∀ t : ℕ, method.g t ≠ 0)
    (hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (hWindowExactLineSearch :
      ∀ k i : ℕ, i < n →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (hWindowUpdate :
      ∀ k i : ℕ, i < n →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    {k i : ℕ}
    (hi : i < n) :
    inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0 := by
  have hDescent : IsDescentDirectionAt f (method.x (k + i)) (method.d (k + i)) := by
    -- The stored scalar identity rewrites the current direction into a genuine descent step.
    rw [IsDescentDirectionAt, method.gradient_eq (k + i), hBaseDirectionEqNegSq (k + i)]
    have hNormPos : 0 < ‖method.g (k + i)‖ := norm_pos_iff.mpr (hNoZero (k + i))
    have hNormSqPos : 0 < ‖method.g (k + i)‖ ^ (2 : ℕ) := by
      positivity
    linarith
  -- Apply the generic exact-line-search orthogonality lemma at the concrete shifted stage.
  exact
    nextGradientOrthogonal_currentDirection_of_exactLineSearch
      method.hasGradientAt
      (hWindowExactLineSearch k i hi)
      (hWindowUpdate k i hi)
      hDescent

/-- Helper for Chapter04 Theorem 4.3.7: in the split local-base branch, the actual endpoint
already lies in the shifted suffix search space starting at `k + (r - s)`. This isolates the
actual endpoint membership from the still-missing frozen-quadratic reference transport. -/
private theorem localBaseSplitEndpointMemOfWindowUpdate
    (x d : ℕ → Point)
    (α : ℕ → ℝ)
    (r : ℕ)
    (s : Fin r)
    {k : ℕ}
    (hWindowUpdate :
      ∀ i : ℕ, i < n →
        x (k + (i + 1)) =
          x (k + i) +
            α (k + i) • d (k + i))
    (hGapLt : r - s < n) :
    x (k + n) ∈
      conjugateDirectionSearchSpace
        (x (k + (r - s)))
        (fun i ↦ d (k + (r - s + i)))
        (n - (r - s) - 1) := by
  let gap : ℕ := r - s
  have hWindowLenPos : 1 ≤ n - gap := Nat.succ_le_of_lt (by simpa [gap] using hGapLt)
  have hGapFill : gap + (n - gap) = n := by
    omega
  have hUpdateShift :
      ∀ i : ℕ, i < (n - gap - 1) + 1 →
        x ((k + gap) + (i + 1)) =
          x ((k + gap) + i) + α ((k + gap) + i) • d ((k + gap) + i) := by
    intro i hi
    have hi' : i < n - gap := by
      simpa [Nat.sub_add_cancel hWindowLenPos] using hi
    have hIndexLt : gap + i < n := by
      omega
    -- Reindex the local updates once to the shifted suffix base `k + (r - s)`.
    simpa [gap, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hWindowUpdate (gap + i) hIndexLt
  -- The shifted suffix endpoint is generated by the same affine updates from the shifted base.
  simpa [gap, hGapFill, Nat.sub_add_cancel hWindowLenPos, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm]
    using
      shiftedIterateMemConjugateDirectionSearchSpaceOfUpdates
        (x := x)
        (d := d)
        (α := α)
        (start := k + gap)
        (m := n - gap - 1)
        hUpdateShift

/-- Helper for Chapter04 Theorem 4.3.7: after localizing the shifted search-space transport API
inside `Rates.lean`, the only remaining hole is the theorem-local shadow-span constructor that
feeds the asymmetric no-split and split consumers. -/
private theorem restartLocalBaseBranchConsumers
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    {xStar : Point}
    (hC2 : ContDiff ℝ 2 f)
    (hGpos : (hessianMatrixAt f xStar).PosDef)
    (hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (hWindowExactLineSearch :
      ∀ k i : ℕ, i < n →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (hWindowUpdate :
      ∀ k i : ℕ, i < n →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    (hWindowCandidateInnerEqNegSq :
      ∀ k i : ℕ, i + 1 < n →
        dotProduct
            (restartFRCandidateDirection
              (method.g (k + i))
              (method.g (k + (i + 1)))
              (method.d (k + i)))
            (method.g (k + (i + 1))) =
          -‖method.g (k + (i + 1))‖ ^ (2 : ℕ))
    (hResidualWindowMem :
      ∀ k : ℕ,
        method.x (k + n) ∈
          conjugateDirectionSearchSpace
            (method.x k)
            (fun i ↦ method.d (k + i))
            (n - 1))
    (s : Fin r)
    (hNoSplitConsumer :
      (hStationary : IsStationaryPoint f xStar) →
      (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
      ∀ {m : ℝ},
        0 < m →
        HasHessianLowerBoundOn Set.univ f m →
        1 ≤ n →
        n ≤ r - s →
          (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
            (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ)))
    (hSplitConsumer :
      (hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
      (hWindowNextOrth :
        ∀ k i : ℕ, i < n →
          inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
      (hSplitEndpointMem :
        ∀ k : ℕ,
          k % r = s →
            0 < r - s →
              r - s < n →
              method.x (k + n) ∈
                  conjugateDirectionSearchSpace
                    (method.x (k + (r - s)))
                    (fun i ↦ method.d (k + (r - s + i)))
                    (n - (r - s) - 1)) →
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0) :
    ((hStationary : IsStationaryPoint f xStar) →
      (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
      ∀ {m : ℝ},
        0 < m →
        HasHessianLowerBoundOn Set.univ f m →
        1 ≤ n →
        n ≤ r - s →
          (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
            (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ))) ∧
    ((hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
      (hWindowNextOrth :
        ∀ k i : ℕ, i < n →
          inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
      (hSplitEndpointMem :
        ∀ k : ℕ,
          k % r = s →
            0 < r - s →
              r - s < n →
              method.x (k + n) ∈
                  conjugateDirectionSearchSpace
                    (method.x (k + (r - s)))
                    (fun i ↦ method.d (k + (r - s + i)))
                    (n - (r - s) - 1)) →
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0) := by
  -- Route correction: the support file should only package the two branch consumers supplied by
  -- the stronger owner site. It no longer owns the frozen-quadratic transport construction.
  let _ := hC2
  let _ := hGpos
  let _ := hBaseDirectionEqNegSq
  let _ := hWindowExactLineSearch
  let _ := hWindowUpdate
  let _ := hWindowCandidateInnerEqNegSq
  let _ := hResidualWindowMem
  exact ⟨hNoSplitConsumer, hSplitConsumer⟩

/-- Helper for Chapter04 Theorem 4.3.7: once the owner site exposes the branch bridge as a
support-local theorem, the rest of `Rates.lean` only repackages its two consumer fields. -/
private theorem restartLocalBaseBranchBridge
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    {xStar : Point}
    (hC2 : ContDiff ℝ 2 f)
    (hGpos : (hessianMatrixAt f xStar).PosDef)
    (hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (hWindowExactLineSearch :
      ∀ k i : ℕ, i < n →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (hWindowUpdate :
      ∀ k i : ℕ, i < n →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    (hWindowCandidateInnerEqNegSq :
      ∀ k i : ℕ, i + 1 < n →
        dotProduct
            (restartFRCandidateDirection
              (method.g (k + i))
              (method.g (k + (i + 1)))
              (method.d (k + i)))
            (method.g (k + (i + 1))) =
          -‖method.g (k + (i + 1))‖ ^ (2 : ℕ))
    (hResidualWindowMem :
      ∀ k : ℕ,
        method.x (k + n) ∈
          conjugateDirectionSearchSpace
            (method.x k)
            (fun i ↦ method.d (k + i))
            (n - 1))
    (s : Fin r)
    (hNoSplitConsumer :
      (hStationary : IsStationaryPoint f xStar) →
      (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
      ∀ {m : ℝ},
        0 < m →
        HasHessianLowerBoundOn Set.univ f m →
        1 ≤ n →
        n ≤ r - s →
          (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
            (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ)))
    (hSplitConsumer :
      (hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
      (hWindowNextOrth :
        ∀ k i : ℕ, i < n →
          inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
      (hSplitEndpointMem :
        ∀ k : ℕ,
          k % r = s →
            0 < r - s →
              r - s < n →
                method.x (k + n) ∈
                  conjugateDirectionSearchSpace
                    (method.x (k + (r - s)))
                    (fun i ↦ method.d (k + (r - s + i)))
                    (n - (r - s) - 1)) →
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0) :
    RestartLocalBaseBranchBridge f method r xStar s := by
  -- Route correction: package the two branch consumers only after the support-local transport API
  -- is in place; the sole remaining hole is the smaller shadow/span constructor below.
  have hConsumers :=
    restartLocalBaseBranchConsumers
      f
      method
      r
      hC2
      hGpos
      hBaseDirectionEqNegSq
      hWindowExactLineSearch
      hWindowUpdate
      hWindowCandidateInnerEqNegSq
      hResidualWindowMem
      s
      hNoSplitConsumer
      hSplitConsumer
  refine ⟨?_, ?_⟩
  · intro hStationary hTendsto m hm hLower hStepsPos hNoSplit
    exact hConsumers.1 hStationary hTendsto hm hLower hStepsPos hNoSplit
  · intro hNoZero hWindowNextOrth hSplitEndpointMem k hk hGapPos hGapLt
    exact hConsumers.2 hNoZero hWindowNextOrth hSplitEndpointMem k hk hGapPos hGapLt

/-- Helper for Chapter04 Theorem 4.3.7: isolate the remaining no-split blocker as the direct
residue-subsequence little-`o` consumer, rather than hiding it inside the restart wrapper's local
package theorem. -/
theorem restartLocalBaseNoSplitResidueEstimate
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    {xStar : Point}
    (hC2 : ContDiff ℝ 2 f)
    (hStationary : IsStationaryPoint f xStar)
    (hTendsto : Tendsto method.x Filter.atTop (nhds xStar))
    (hGpos : (hessianMatrixAt f xStar).PosDef)
    {m : ℝ}
    (hm : 0 < m)
    (hLower : HasHessianLowerBoundOn Set.univ f m)
    (hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (hWindowExactLineSearch :
      ∀ k i : ℕ, i < n →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (hWindowUpdate :
      ∀ k i : ℕ, i < n →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    (hWindowCandidateInnerEqNegSq :
      ∀ k i : ℕ, i + 1 < n →
        dotProduct
            (restartFRCandidateDirection
              (method.g (k + i))
              (method.g (k + (i + 1)))
              (method.d (k + i)))
            (method.g (k + (i + 1))) =
          -‖method.g (k + (i + 1))‖ ^ (2 : ℕ))
    (hResidualWindowMem :
      ∀ k : ℕ,
        method.x (k + n) ∈
          conjugateDirectionSearchSpace
            (method.x k)
            (fun i ↦ method.d (k + i))
            (n - 1))
    (hStepsPos : 1 ≤ n)
    (s : Fin r)
    (hNoSplitConsumer :
      (hStationary : IsStationaryPoint f xStar) →
      (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
      ∀ {m : ℝ},
        0 < m →
        HasHessianLowerBoundOn Set.univ f m →
        1 ≤ n →
        n ≤ r - s →
          (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
            (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ)))
    (hSplitConsumer :
      (hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
      (hWindowNextOrth :
        ∀ k i : ℕ, i < n →
          inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
      (hSplitEndpointMem :
        ∀ k : ℕ,
          k % r = s →
            0 < r - s →
              r - s < n →
                method.x (k + n) ∈
                  conjugateDirectionSearchSpace
                    (method.x (k + (r - s)))
                    (fun i ↦ method.d (k + (r - s + i)))
                    (n - (r - s) - 1)) →
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0) :
    n ≤ r - s →
      (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
        (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ)) := by
  -- Route correction: the support boundary now exposes the shared frozen-quadratic bridge once.
  -- This theorem only consumes its no-split residue little-`o` field.
  exact
    (restartLocalBaseBranchBridge
      f
      method
      r
      hC2
      hGpos
      hBaseDirectionEqNegSq
      hWindowExactLineSearch
      hWindowUpdate
      hWindowCandidateInnerEqNegSq
      hResidualWindowMem
      s
      hNoSplitConsumer
      hSplitConsumer
      ).noSplit
      hStationary
      hTendsto
      hm
      hLower
      hStepsPos

/-- Helper for Chapter04 Theorem 4.3.7: isolate the remaining split blocker as the shifted-suffix
scalar endpoint pairing consumer, using the already solved actual-data frontier as explicit
inputs. -/
theorem restartLocalBaseSplitEndpointPairing
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    {xStar : Point}
    (hC2 : ContDiff ℝ 2 f)
    (hGpos : (hessianMatrixAt f xStar).PosDef)
    (hNoZero : ∀ t : ℕ, method.g t ≠ 0)
    (hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (hWindowExactLineSearch :
      ∀ k i : ℕ, i < n →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (hWindowUpdate :
      ∀ k i : ℕ, i < n →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    (hWindowCandidateInnerEqNegSq :
      ∀ k i : ℕ, i + 1 < n →
        dotProduct
            (restartFRCandidateDirection
              (method.g (k + i))
              (method.g (k + (i + 1)))
              (method.d (k + i)))
            (method.g (k + (i + 1))) =
          -‖method.g (k + (i + 1))‖ ^ (2 : ℕ))
    (hResidualWindowMem :
      ∀ k : ℕ,
        method.x (k + n) ∈
          conjugateDirectionSearchSpace
            (method.x k)
            (fun i ↦ method.d (k + i))
            (n - 1))
    (hWindowNextOrth :
      ∀ k i : ℕ, i < n →
        inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0)
    (s : Fin r)
    (hSplitEndpointMem :
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              method.x (k + n) ∈
                conjugateDirectionSearchSpace
                  (method.x (k + (r - s)))
                  (fun i ↦ method.d (k + (r - s + i)))
                  (n - (r - s) - 1))
    (hNoSplitConsumer :
      (hStationary : IsStationaryPoint f xStar) →
      (hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
      ∀ {m : ℝ},
        0 < m →
        HasHessianLowerBoundOn Set.univ f m →
        1 ≤ n →
        n ≤ r - s →
          (fun j : ℕ ↦ method.x (j * r + (s + n)) - xStar) =o[Filter.atTop]
            (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ)))
    (hSplitConsumer :
      (hNoZero : ∀ t : ℕ, method.g t ≠ 0) →
      (hWindowNextOrth :
        ∀ k i : ℕ, i < n →
          inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0) →
      (hSplitEndpointMem :
        ∀ k : ℕ,
          k % r = s →
            0 < r - s →
              r - s < n →
                method.x (k + n) ∈
                  conjugateDirectionSearchSpace
                    (method.x (k + (r - s)))
                    (fun i ↦ method.d (k + (r - s + i)))
                    (n - (r - s) - 1)) →
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < n →
              inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0) :
    ∀ k : ℕ,
      k % r = s →
        0 < r - s →
          r - s < n →
            inner ℝ (method.g (k + n)) (method.x (k + n) - xStar) = 0 := by
  -- Route correction: the support boundary now exposes the shared frozen-quadratic bridge once.
  -- This theorem only consumes its split suffix scalar-pairing field.
  exact
    (restartLocalBaseBranchBridge
      f
      method
      r
      hC2
      hGpos
      hBaseDirectionEqNegSq
      hWindowExactLineSearch
      hWindowUpdate
      hWindowCandidateInnerEqNegSq
      hResidualWindowMem
      s
      hNoSplitConsumer
      hSplitConsumer
      ).split
      hNoZero
      hWindowNextOrth
      hSplitEndpointMem

end
