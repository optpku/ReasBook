/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_33
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Definition_5_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Theorem_5_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Proposition_5_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Theorem_5_15

open Filter Function
open scoped BigOperators InnerProductSpace Topology

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {α : ℝ} {T : H → H}
variable (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x))
variable (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (1 / α))

private noncomputable def averagedCompanion (α : ℝ) (T : H → H) : H → H :=
  fun x ↦ (1 - 1 / α) • x + (1 / α) • T x

private noncomputable def averagedCompanionSelfMap
    (α : ℝ) (T : H → H) : {x : H // x ∈ (Set.univ : Set H)} → {x : H // x ∈ (Set.univ : Set H)} :=
  fun x ↦ ⟨averagedCompanion α T x, by simp⟩

private def scaledRelaxation (α : ℝ) (lam : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ α * lam n

/-- Helper for Proposition 5.16: the averaged companion recovers the nonexpansive witness from the
averaged decomposition. -/
private theorem averagedCompanionSelfMap_lipschitz
    (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x)) :
    LipschitzWith 1 (averagedCompanionSelfMap α T) := by
  let univPoint : H → {x : H // x ∈ (Set.univ : Set H)} := fun x ↦ ⟨x, Set.mem_univ x⟩
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := AveragedWith.mem_Ioo hT
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  rcases hT with ⟨_, R, hR, hTR⟩
  have hcomp :
      (fun x : {x : H // x ∈ (Set.univ : Set H)} ↦ averagedCompanion α T x) = R := by
    ext x
    have hx := congrFun hTR x
    -- Rewriting the affine decomposition shows that the companion is exactly the witness `R`.
    calc
      averagedCompanion α T x
          = (1 - 1 / α) • (x : H) + (1 / α) • ((1 - α) • (x : H) + α • R x) := by
              dsimp [averagedCompanion]
              rw [hx]
      _ = (1 - 1 / α) • (x : H) +
            (((1 / α) * (1 - α)) • (x : H) + ((1 / α) * α) • R x) := by
              rw [smul_add, smul_smul, smul_smul]
      _ = ((1 - 1 / α) + (1 / α) * (1 - α)) • (x : H) + ((1 / α) * α) • R x := by
              rw [← add_assoc, ← add_smul]
      _ = R x := by
              have hleft : (1 - 1 / α) + (1 / α) * (1 - α) = 0 := by
                field_simp [hα0]
                ring
              have hright : (1 / α) * α = 1 := by
                field_simp [hα0]
              rw [hleft, hright]
              simp
  have hself :
      averagedCompanionSelfMap α T =
        fun x : {x : H // x ∈ (Set.univ : Set H)} ↦
          univPoint (R x) := by
    funext x
    exact Subtype.ext (congrArg (fun f ↦ f x) hcomp)
  -- The codomain subtype over `Set.univ` has the ambient metric, so the witness stays
  -- nonexpansive after repackaging it as a self-map.
  rw [hself]
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [univPoint, Subtype.dist_eq] using hR.dist_le_mul x y

/-- Helper for Proposition 5.16: the averaged companion displacement rescales to the original
residual. -/
private theorem smul_sub_averagedCompanion_eq_residual
    (hα0 : α ≠ 0) (x : H) :
    α • (averagedCompanion α T x - x) = T x - x := by
  -- Expanding the companion shows that the only remaining scalar on `x` is `-1`.
  dsimp [averagedCompanion]
  rw [smul_sub, smul_add, smul_smul, smul_smul]
  have hleft : α * (1 - 1 / α) = α - 1 := by
    field_simp [hα0]
  have hright : α * (1 / α) = 1 := by
    field_simp [hα0]
  rw [hleft, hright, one_smul]
  have hx : (α - 1) • x + -(α • x) = -x := by
    have hcoef : (α - 1) • x + -(α • x) = ((α - 1) + -α) • x := by
      simpa [neg_smul] using (add_smul (α - 1) (-α) x).symm
    rw [hcoef]
    ring_nf
    simp
  rw [sub_eq_add_neg, add_assoc, add_left_comm ((α - 1) • x)]
  rw [hx]
  simp [sub_eq_add_neg]

/-- Helper for Proposition 5.16: a point is fixed by the averaged companion exactly when it is
fixed by the original map. -/
private theorem averagedCompanion_eq_self_iff
    (hα0 : α ≠ 0) (x : H) :
    averagedCompanion α T x = x ↔ T x = x := by
  constructor
  · intro hx
    -- The residual identity turns a fixed point of the companion into a zero residual for `T`.
    have hres : T x - x = α • (averagedCompanion α T x - x) := by
      symm
      exact smul_sub_averagedCompanion_eq_residual (α := α) (T := T) hα0 x
    rw [hx, sub_self, smul_zero] at hres
    simpa [sub_eq_zero] using hres
  · intro hx
    -- Substituting `T x = x` collapses the affine combination back to `x`.
    calc
      averagedCompanion α T x = (1 - 1 / α) • x + (1 / α) • x := by
        dsimp [averagedCompanion]
        rw [hx]
      _ = ((1 - 1 / α) + 1 / α) • x := by rw [← add_smul]
      _ = x := by ring_nf; simp

private theorem scaledRelaxation_mem_Icc
    (α : ℝ) (lam : ℕ → ℝ)
    (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x))
    (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (1 / α)) :
    ∀ n, scaledRelaxation α lam n ∈ Set.Icc (0 : ℝ) 1 := by
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 := AveragedWith.mem_Ioo hT
  intro n
  rcases hlam n with ⟨hlnonneg, hlupper⟩
  constructor
  · -- Positivity of `α` keeps the rescaled parameter nonnegative.
    simpa [scaledRelaxation] using mul_nonneg hα.1.le hlnonneg
  · -- The upper bound `λₙ ≤ 1 / α` becomes `α λₙ ≤ 1`.
    have hbound : α * lam n ≤ α * (1 / α) := by
      exact mul_le_mul_of_nonneg_left hlupper hα.1.le
    have hinv : α * (1 / α) = 1 := by
      field_simp [ne_of_gt hα.1]
    calc
      scaledRelaxation α lam n = α * lam n := rfl
      _ ≤ α * (1 / α) := hbound
      _ = 1 := hinv

private theorem image_fixedPoints_averagedCompanionSelfMap_eq
    (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x)) :
    Subtype.val '' fixedPoints (averagedCompanionSelfMap α T) = fixedPoints T := by
  have hα0 : α ≠ 0 := ne_of_gt (AveragedWith.mem_Ioo hT).1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Function.mem_fixedPoints_iff] at hx
    rw [Function.mem_fixedPoints_iff]
    -- Taking subtype values identifies the fixed-point equation with the ambient companion one.
    exact (averagedCompanion_eq_self_iff (α := α) (T := T) hα0 x).mp (congrArg Subtype.val hx)
  · intro hy
    rw [Function.mem_fixedPoints_iff] at hy
    refine ⟨⟨y, Set.mem_univ y⟩, ?_, rfl⟩
    rw [Function.mem_fixedPoints_iff]
    -- The converse direction repackages an ambient fixed point as a subtype fixed point.
    apply Subtype.ext
    exact (averagedCompanion_eq_self_iff (α := α) (T := T) hα0 y).mpr hy

/-- Helper for Proposition 5.16: rescaling `λₙ` to `μₙ = α λₙ` preserves the divergence
hypothesis from the source proof. -/
private theorem scaledRelaxation_divergence
    (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x))
    (hdiv :
      Tendsto
        (fun N ↦ Finset.sum (Finset.range N) (fun n ↦ lam n * (1 - α * lam n)))
        atTop atTop) :
    Tendsto
      (fun N ↦
        Finset.sum (Finset.range N)
          (fun n ↦ scaledRelaxation α lam n * (1 - scaledRelaxation α lam n)))
      atTop atTop := by
  have hα : 0 < α := (AveragedWith.mem_Ioo hT).1
  -- Each rescaled partial sum is just `α` times the original one.
  convert Tendsto.const_mul_atTop hα hdiv using 1
  ext N
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  simp [scaledRelaxation]
  ring

private theorem relaxedOperatorIteration_eq_krasnoselskiiMannIteration
    (x₀ : H) :
    relaxedOperatorIteration (fun _ ↦ T) lam x₀ =
      fun n ↦
        (krasnoselskiiMannIteration convex_univ
          (averagedCompanionSelfMap α T) (scaledRelaxation α lam)
          (scaledRelaxation_mem_Icc α lam hT hlam) ⟨x₀, by simp⟩ n : H) := by
  have hα0 : α ≠ 0 := ne_of_gt (AveragedWith.mem_Ioo hT).1
  let x₀u : {x : H // x ∈ (Set.univ : Set H)} := ⟨x₀, Set.mem_univ x₀⟩
  funext n
  induction n with
  | zero =>
      -- Both recursions start from the same initial point.
      simp
  | succ n ihn =>
      -- Rewrite the Krasnosel'skii-Mann successor in ambient form, then use
      -- the residual identity `α (R x - x) = T x - x`.
      rw [relaxedOperatorIteration_succ, krasnoselskiiMannIteration_succ]
      simp [ihn]
      let xₙ : H :=
        (krasnoselskiiMannIteration convex_univ
          (averagedCompanionSelfMap α T) (scaledRelaxation α lam)
          (scaledRelaxation_mem_Icc α lam hT hlam) x₀u n : H)
      change
        lam n • (T xₙ - xₙ) =
          scaledRelaxation α lam n • (averagedCompanion α T xₙ - xₙ)
      calc
        lam n • (T xₙ - xₙ) = lam n • (α • (averagedCompanion α T xₙ - xₙ)) := by
          rw [smul_sub_averagedCompanion_eq_residual (α := α) (T := T) hα0 xₙ]
        _ = scaledRelaxation α lam n • (averagedCompanion α T xₙ - xₙ) := by
          simp [scaledRelaxation, smul_smul, mul_comm]

-- Proof sketch: bridge the relaxed iteration to the Krasnosel'skii-Mann iteration of the
-- averaged companion `R = (1 - 1 / α) Id + (1 / α) T`, whose fixed points agree with those of
-- `T`. Proposition 4.35 makes `R` nonexpansive, the rescaled parameters `μₙ = α λₙ` lie in
-- `[0, 1]`, and Theorem 5.15(1) then yields the Fejér monotonicity.
include hT hlam

/-- Proposition 5.16 (1): (i) for an `α`-averaged operator on a real Hilbert space, the relaxed
iteration `xₙ₊₁ = xₙ + λₙ • (T xₙ - xₙ)` is Fejér monotone with respect to `Fix T`. -/
theorem fejerMonotone_fixedPoints_of_relaxedOperatorIteration_of_averagedWith
    (x₀ : H) :
    FejerMonotone (fixedPoints T)
      (relaxedOperatorIteration (fun _ ↦ T) lam x₀) := by
  let x₀u : {x : H // x ∈ (Set.univ : Set H)} := ⟨x₀, Set.mem_univ x₀⟩
  let KM : ℕ → {x : H // x ∈ (Set.univ : Set H)} :=
    krasnoselskiiMannIteration convex_univ
      (averagedCompanionSelfMap α T) (scaledRelaxation α lam)
      (scaledRelaxation_mem_Icc α lam hT hlam) x₀u
  have hKM :=
    krasnoselskiiMannIteration_fejerMonotone convex_univ
      (averagedCompanionSelfMap α T) (averagedCompanionSelfMap_lipschitz (α := α) (T := T) hT)
      (scaledRelaxation α lam) (scaledRelaxation_mem_Icc α lam hT hlam) x₀u
  have hFejKM :
      FejerMonotone (fixedPoints T) (fun n ↦ (KM n : H)) := by
    -- First transport Theorem 5.15(1) along the fixed-point identification.
    simpa [KM, image_fixedPoints_averagedCompanionSelfMap_eq (α := α) (T := T) hT] using hKM
  -- Then rewrite the `KM` orbit back to the original relaxed iteration.
  simpa [KM, relaxedOperatorIteration_eq_krasnoselskiiMannIteration
      (hT := hT) (lam := lam) (hlam := hlam) x₀] using hFejKM

-- Proof sketch: after the same bridge to the Krasnosel'skii-Mann iteration of `R`, the
-- divergence hypothesis becomes `∑ μₙ (1 - μₙ) = +∞` for `μₙ = α λₙ`. Theorem 5.15(2) gives
-- `R xₙ - xₙ → 0`, and `α • (R xₙ - xₙ) = T xₙ - xₙ` identifies this with asymptotic regularity
-- of the relaxed iteration for `T`.
/-- Proposition 5.16 (2): (ii) if `Fix T` is nonempty and
`∑ λₙ (1 - α λₙ) = +∞`, then the residuals `T xₙ - xₙ` of the relaxed iteration converge
strongly to `0`. -/
theorem residual_tendsto_zero_of_relaxedOperatorIteration_of_averagedWith
    (hFix : (fixedPoints T).Nonempty)
    (hdiv :
      Tendsto
        (fun N ↦ Finset.sum (Finset.range N) (fun n ↦ lam n * (1 - α * lam n)))
        atTop atTop)
    (x₀ : H) :
    Tendsto
      (fun n ↦
        T (relaxedOperatorIteration (fun _ ↦ T) lam x₀ n) -
          relaxedOperatorIteration (fun _ ↦ T) lam x₀ n)
      atTop (𝓝 (0 : H)) := by
  let x₀u : {x : H // x ∈ (Set.univ : Set H)} := ⟨x₀, Set.mem_univ x₀⟩
  have hα0 : α ≠ 0 := ne_of_gt (AveragedWith.mem_Ioo hT).1
  rcases hFix with ⟨z, hz⟩
  have hzComp : ⟨z, Set.mem_univ z⟩ ∈ fixedPoints (averagedCompanionSelfMap α T) := by
    rw [Function.mem_fixedPoints_iff]
    apply Subtype.ext
    rw [Function.mem_fixedPoints_iff] at hz
    exact (averagedCompanion_eq_self_iff (α := α) (T := T) hα0 z).mpr hz
  have hKM :=
    krasnoselskiiMannIteration_residual_tendsto_zero convex_univ
      (averagedCompanionSelfMap α T) (averagedCompanionSelfMap_lipschitz (α := α) (T := T) hT)
      ⟨⟨z, Set.mem_univ z⟩, hzComp⟩
      (scaledRelaxation α lam) (scaledRelaxation_mem_Icc α lam hT hlam)
      (scaledRelaxation_divergence (α := α) (lam := lam) hT hdiv) x₀u
  let KM : ℕ → {x : H // x ∈ (Set.univ : Set H)} :=
    krasnoselskiiMannIteration convex_univ
      (averagedCompanionSelfMap α T) (scaledRelaxation α lam)
      (scaledRelaxation_mem_Icc α lam hT hlam) x₀u
  have hScaled :
      Tendsto
        (fun n ↦
          α • (((averagedCompanionSelfMap α T) (KM n) : H) - (KM n : H)))
        atTop (𝓝 (0 : H)) := by
    simpa [KM] using hKM.const_smul α
  have hResidualKM :
      Tendsto (fun n ↦ T (KM n : H) - (KM n : H)) atTop (𝓝 (0 : H)) := by
    -- The residual identity converts the companion residual into the original residual.
    simpa [KM, averagedCompanionSelfMap,
      smul_sub_averagedCompanion_eq_residual (α := α) (T := T) hα0] using hScaled
  -- The residual identity converts the Krasnosel'skii-Mann residual back to `T xₙ - xₙ`.
  simpa [KM, relaxedOperatorIteration_eq_krasnoselskiiMannIteration
      (hT := hT) (lam := lam) (hlam := hlam) x₀] using hResidualKM

omit hT hlam

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {α : ℝ} {T : H → H}
variable (hT : AveragedWith α (fun x : (Set.univ : Set H) ↦ T x))
variable (lam : ℕ → ℝ) (hlam : ∀ n, lam n ∈ Set.Icc (0 : ℝ) (1 / α))

-- Proof sketch: part (1) gives Fejér monotonicity of the relaxed orbit with respect to
-- `fixedPoints T`, and part (2) gives asymptotic regularity. The same companion-map bridge
-- identifies weak sequential cluster points with those of the Krasnosel'skii-Mann iteration of
-- `R`, so Corollary 4.28 and Theorem 5.15(3) yield weak convergence to a point of `Fix T`.
include hT hlam

/-- Proposition 5.16 (3): (iii) if `Fix T` is nonempty and
`∑ λₙ (1 - α λₙ) = +∞`, then the relaxed iteration converges weakly to a point of `Fix T`. -/
theorem exists_tendsto_weakly_to_fixedPoint_of_relaxedOperatorIteration_of_averagedWith
    (hFix : (fixedPoints T).Nonempty)
    (hdiv :
      Tendsto
        (fun N ↦ Finset.sum (Finset.range N) (fun n ↦ lam n * (1 - α * lam n)))
        atTop atTop)
    (x₀ : H) :
    ∃ z ∈ fixedPoints T,
      Tendsto
        (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration (fun _ ↦ T) lam x₀ n))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
  let x₀u : {x : H // x ∈ (Set.univ : Set H)} := ⟨x₀, Set.mem_univ x₀⟩
  have hα0 : α ≠ 0 := ne_of_gt (AveragedWith.mem_Ioo hT).1
  rcases hFix with ⟨z, hz⟩
  let KM : ℕ → {x : H // x ∈ (Set.univ : Set H)} :=
    krasnoselskiiMannIteration convex_univ
      (averagedCompanionSelfMap α T) (scaledRelaxation α lam)
      (scaledRelaxation_mem_Icc α lam hT hlam) x₀u
  have hzComp : ⟨z, Set.mem_univ z⟩ ∈ fixedPoints (averagedCompanionSelfMap α T) := by
    rw [Function.mem_fixedPoints_iff]
    apply Subtype.ext
    rw [Function.mem_fixedPoints_iff] at hz
    exact (averagedCompanion_eq_self_iff (α := α) (T := T) hα0 z).mpr hz
  rcases
      krasnoselskiiMannIteration_tendsto_weakly_to_fixedPoint isClosed_univ convex_univ
        (averagedCompanionSelfMap α T) (averagedCompanionSelfMap_lipschitz (α := α) (T := T) hT)
        ⟨⟨z, Set.mem_univ z⟩, hzComp⟩
        (scaledRelaxation α lam) (scaledRelaxation_mem_Icc α lam hT hlam)
        (scaledRelaxation_divergence (α := α) (lam := lam) hT hdiv) x₀u
    with ⟨w, hw, hlim⟩
  have hwT : (w : H) ∈ fixedPoints T := by
    rw [Function.mem_fixedPoints_iff]
    rw [Function.mem_fixedPoints_iff] at hw
    exact (averagedCompanion_eq_self_iff (α := α) (T := T) hα0 (w : H)).mp
      (congrArg Subtype.val hw)
  refine ⟨w, hwT, ?_⟩
  -- The same orbit bridge transports weak convergence from the companion iteration back to the
  -- original relaxed iteration.
  simpa [KM, relaxedOperatorIteration_eq_krasnoselskiiMannIteration
      (hT := hT) (lam := lam) (hlam := hlam) x₀] using hlim

omit hT hlam

end
