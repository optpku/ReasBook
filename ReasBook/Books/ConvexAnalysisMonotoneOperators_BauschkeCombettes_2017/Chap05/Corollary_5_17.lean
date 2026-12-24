/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Corollary_4_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Theorem_5_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Proposition_5_16

open Filter Function
open scoped BigOperators InnerProductSpace Topology

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Helper for Corollary 5.17: whole-space firm nonexpansiveness is `AmbientFirmlyNonexpansiveOn`
specialized to `Set.univ`. -/
abbrev AmbientFirmlyNonexpansive (T : H → H) : Prop :=
  AmbientFirmlyNonexpansiveOn (Set.univ : Set H) T

/-- Helper for Corollary 5.17: the reflector `2T - Id`, packaged as a self-map of `Set.univ`. -/
private def reflectedSelfMap (T : H → H) :
    {x : H // x ∈ (Set.univ : Set H)} → {x : H // x ∈ (Set.univ : Set H)} :=
  fun x ↦ ⟨(2 : ℝ) • T x - x, Set.mem_univ _⟩

/-- Helper for Corollary 5.17: the scaled Krasnosel'skii-Mann parameters `λₙ / 2`. -/
private noncomputable def halfRelax (relax : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ relax n / 2

/-- Helper for Corollary 5.17: if `λₙ ∈ [0, 2]`, then `λₙ / 2 ∈ [0, 1]`. -/
private theorem halfRelax_mem_Icc {relax : ℕ → ℝ}
    (hrelax : ∀ n, relax n ∈ Set.Icc (0 : ℝ) 2) :
    ∀ n, halfRelax relax n ∈ Set.Icc (0 : ℝ) 1 := by
  intro n
  rcases hrelax n with ⟨h0, h2⟩
  change relax n / 2 ∈ Set.Icc (0 : ℝ) 1
  constructor
  · linarith
  · linarith

/-- Helper for Corollary 5.17: the divergence hypothesis rescales from
`∑ λₙ (2 - λₙ)` to `∑ (λₙ / 2) (1 - λₙ / 2)`. -/
private theorem tendsto_partialSum_halfRelax_mul_one_sub_halfRelax_atTop {relax : ℕ → ℝ}
    (hdiv :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, relax n * (2 - relax n)) atTop atTop) :
    Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, halfRelax relax n * (1 - halfRelax relax n))
      atTop atTop := by
  -- Rewrite each summand as `(1 / 4) * (λₙ * (2 - λₙ))`, then preserve divergence under the
  -- positive scalar `1 / 4`.
  convert Tendsto.const_mul_atTop (by norm_num : 0 < (1 / 4 : ℝ)) hdiv using 1
  ext N
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  show halfRelax relax n * (1 - halfRelax relax n) =
      (1 / 4 : ℝ) * (relax n * (2 - relax n))
  simp [halfRelax]
  ring

/-- Helper for Corollary 5.17: on the whole space, firm nonexpansiveness makes the reflector
`x ↦ 2 • T x - x` nonexpansive. -/
private theorem reflectedSelfMap_lipschitz_of_firmlyNonexpansive {T : H → H}
    (hT : AmbientFirmlyNonexpansive T) :
    LipschitzWith 1 (reflectedSelfMap T) := by
  rw [AmbientFirmlyNonexpansive, ambientFirmlyNonexpansiveOn_iff] at hT
  let R : H → H := fun x ↦ (2 : ℝ) • T x - x
  have hReflect : ∀ x y : H, ‖R x - R y‖ ≤ ‖x - y‖ := by
    intro x y
    have hxy :
        ‖T x - T y‖ ^ (2 : ℕ) + ‖(x - T x) - (y - T y)‖ ^ (2 : ℕ) ≤ ‖x - y‖ ^ (2 : ℕ) := by
      simpa using hT x (by simp) y (by simp)
    have hfirm : ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪x - y, T x - T y⟫_ℝ := by
      have hres : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by
        abel
      have hnorm :
          ‖(x - T x) - (y - T y)‖ ^ (2 : ℕ) =
            ‖x - y‖ ^ (2 : ℕ) - 2 * ⟪x - y, T x - T y⟫_ℝ + ‖T x - T y‖ ^ (2 : ℕ) := by
        rw [hres]
        simpa [real_inner_comm] using norm_sub_sq_real (x - y) (T x - T y)
      nlinarith [hxy, hnorm]
    have hsq : ‖R x - R y‖ ^ (2 : ℕ) ≤ ‖x - y‖ ^ (2 : ℕ) := by
      have hnorm :
          ‖R x - R y‖ ^ (2 : ℕ) =
            4 * ‖T x - T y‖ ^ (2 : ℕ) - 4 * ⟪T x - T y, x - y⟫_ℝ + ‖x - y‖ ^ (2 : ℕ) := by
        change ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ^ (2 : ℕ) =
            4 * ‖T x - T y‖ ^ (2 : ℕ) - 4 * ⟪T x - T y, x - y⟫_ℝ + ‖x - y‖ ^ (2 : ℕ)
        have hrewrite :
            ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) =
              (2 : ℝ) • (T x - T y) - (x - y) := by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        rw [hrewrite, norm_sub_sq_real]
        rw [show ‖(2 : ℝ) • (T x - T y)‖ ^ (2 : ℕ) = 4 * ‖T x - T y‖ ^ (2 : ℕ) by
          rw [norm_smul]
          norm_num
          ring]
        rw [show ⟪(2 : ℝ) • (T x - T y), x - y⟫_ℝ = 2 * ⟪T x - T y, x - y⟫_ℝ by
          rw [real_inner_smul_left]]
        ring
      have hfirm' : ‖T x - T y‖ ^ (2 : ℕ) ≤ ⟪T x - T y, x - y⟫_ℝ := by
        simpa [real_inner_comm] using hfirm
      nlinarith [hfirm', hnorm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  -- Convert the ambient nonexpansive inequality into `LipschitzWith 1` on `Set.univ`.
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  simpa [R, reflectedSelfMap, Subtype.dist_eq, dist_eq_norm, one_mul] using
    hReflect (x : H) (y : H)

/-- Helper for Corollary 5.17: the reflector `2T - Id` has the same fixed points as `T`. -/
private theorem image_fixedPoints_reflectedSelfMap_eq {T : H → H} :
    Subtype.val '' fixedPoints (reflectedSelfMap T) = fixedPoints T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (((reflectedSelfMap T) x : (Set.univ : Set H)) : H) = x := by
      exact congrArg Subtype.val hx
    change T (x : H) = (x : H)
    change ((2 : ℝ) • T x - x : H) = x at hx'
    have hzero : (2 : ℝ) • (T x - x) = 0 := by
      calc
        (2 : ℝ) • (T x - x) = (2 : ℝ) • T x - (2 : ℝ) • x := by
          rw [smul_sub]
        _ = ((2 : ℝ) • T x - x : H) - x := by
          simp [two_smul, sub_eq_add_neg, add_assoc]
        _ = 0 := by
          rw [hx', sub_self]
    rcases smul_eq_zero.mp hzero with htwo | hsub
    · norm_num at htwo
    · exact sub_eq_zero.mp hsub
  · intro hy
    refine ⟨⟨y, Set.mem_univ _⟩, ?_, rfl⟩
    apply Subtype.ext
    change ((2 : ℝ) • T y - y : H) = y
    rw [hy]
    simp [two_smul]

/-- Helper for Corollary 5.17: a fixed point of `T` is also a fixed point of the reflector. -/
private theorem fixedPoints_reflectedSelfMap_nonempty {T : H → H}
    (hfix : (fixedPoints T).Nonempty) :
    (fixedPoints (reflectedSelfMap T)).Nonempty := by
  rcases hfix with ⟨z, hz⟩
  refine ⟨⟨z, Set.mem_univ _⟩, ?_⟩
  apply Subtype.ext
  change ((2 : ℝ) • T z - z : H) = z
  rw [hz]
  simp [two_smul]

/-- Helper for Corollary 5.17: one Krasnosel'skii-Mann step for the reflector with parameter
`λₙ / 2` is exactly one relaxed step for `T` with parameter `λₙ`. -/
private theorem relaxedOperatorIteration_eq_krasnoselskiiMannIteration_reflected
    {T : H → H} (relax : ℕ → ℝ)
    (hrelax : ∀ n, relax n ∈ Set.Icc (0 : ℝ) 2) (x0 : H) :
    relaxedOperatorIteration (fun _ ↦ T) relax x0 =
      fun n ↦
        (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
          (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H) := by
  funext n
  induction n with
  | zero =>
      simp
  | succ n ihn =>
      rw [relaxedOperatorIteration_succ, krasnoselskiiMannIteration_succ, ihn]
      let x_n : H :=
        (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
          (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H)
      have hstep :
          (halfRelax relax n) • (((reflectedSelfMap T) ⟨x_n, Set.mem_univ _⟩ : H) - x_n) =
            relax n • (T x_n - x_n) := by
        have hreflect :
            ((reflectedSelfMap T) ⟨x_n, Set.mem_univ _⟩ : H) - x_n =
              (2 : ℝ) • (T x_n - x_n) := by
          change ((2 : ℝ) • T x_n - x_n : H) - x_n = (2 : ℝ) • (T x_n - x_n)
          simp [sub_eq_add_neg, two_smul, add_assoc, add_left_comm, add_comm]
        calc
          (halfRelax relax n) • (((reflectedSelfMap T) ⟨x_n, Set.mem_univ _⟩ : H) - x_n)
              = (halfRelax relax n) • ((2 : ℝ) • (T x_n - x_n)) := by rw [hreflect]
          _ = relax n • (T x_n - x_n) := by
                rw [smul_smul]
                congr 1
                simp [halfRelax]
      simpa [x_n] using hstep.symm

/-- Helper for Corollary 5.17: halving the reflector residual recovers the residual of `T`. -/
private theorem half_smul_reflected_residual_eq_residual {T : H → H} (x : H) :
    (1 / 2 : ℝ) • (((reflectedSelfMap T) ⟨x, Set.mem_univ _⟩ : H) - x) = T x - x := by
  change (1 / 2 : ℝ) • (((2 : ℝ) • T x - x : H) - x) = T x - x
  calc
    (1 / 2 : ℝ) • (((2 : ℝ) • T x - x : H) - x)
        = (1 / 2 : ℝ) • ((2 : ℝ) • (T x - x)) := by
            simp [sub_eq_add_neg, two_smul, add_assoc, add_left_comm, add_comm]
    _ = ((1 / 2 : ℝ) * (2 : ℝ)) • (T x - x) := by
          rw [smul_smul]
    _ = T x - x := by
          norm_num

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Proof sketch: replace the relaxed iteration for `T` by the Krasnosel'skii-Mann iteration of
-- the reflector `R = 2T - Id` with parameters `λₙ / 2`, then use that `Fix R = Fix T`.
/-- Corollary 5.17 (1): for a firmly nonexpansive self-map, the relaxed iteration generated by
relaxation parameters in `[0, 2]` is Fejér monotone with respect to the fixed-point set of `T`. -/
theorem fejerMonotone_fixedPoints_of_relaxedOperatorIteration_of_firmlyNonexpansive
    {T : H → H} (hT : AmbientFirmlyNonexpansive T)
    (relax : ℕ → ℝ) (hrelax : ∀ n, relax n ∈ Set.Icc (0 : ℝ) 2) (x0 : H) :
    FejerMonotone (fixedPoints T) (relaxedOperatorIteration (fun _ ↦ T) relax x0) := by
  -- Apply Theorem 5.15 to the reflector `R = 2T - Id`.
  have hKM :
      FejerMonotone (Subtype.val '' fixedPoints (reflectedSelfMap T))
        (fun n ↦
          (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
            (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H)) := by
    -- The KM Fejér theorem applies because the reflector is nonexpansive.
    exact krasnoselskiiMannIteration_fejerMonotone convex_univ (reflectedSelfMap T)
      (reflectedSelfMap_lipschitz_of_firmlyNonexpansive hT) (halfRelax relax)
      (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩
  -- Rewrite the orbit and the fixed-point set back to the original firmly nonexpansive map.
  simpa [relaxedOperatorIteration_eq_krasnoselskiiMannIteration_reflected relax hrelax x0,
    image_fixedPoints_reflectedSelfMap_eq (T := T)] using hKM

-- Proof sketch: apply the KM residual theorem to the reflector `R = 2T - Id` and the
-- halved parameters `λₙ / 2`, then rescale the reflector residual back to `T xₙ - xₙ`.
/-- Corollary 5.17 (2): for a firmly nonexpansive self-map with a fixed point, if
`∑ λₙ (2 - λₙ) = +∞`, then the residuals `T xₙ - xₙ` of the relaxed iteration converge strongly
to `0`. -/
theorem residual_tendsto_zero_of_relaxedOperatorIteration_of_firmlyNonexpansive
    {T : H → H} (hT : AmbientFirmlyNonexpansive T)
    (hfix : (fixedPoints T).Nonempty)
    (relax : ℕ → ℝ) (hrelax : ∀ n, relax n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, relax n * (2 - relax n)) atTop atTop)
    (x0 : H) :
    Tendsto
      (fun n ↦
        T (relaxedOperatorIteration (fun _ ↦ T) relax x0 n) -
          relaxedOperatorIteration (fun _ ↦ T) relax x0 n)
      atTop (𝓝 (0 : H)) := by
  have hKM :
      Tendsto
        (fun n ↦
          ((reflectedSelfMap T)
              (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
                (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n) : H) -
            (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
              (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H))
        atTop (𝓝 (0 : H)) := by
    -- The KM asymptotic-regularity theorem applies to the reflector orbit.
    exact krasnoselskiiMannIteration_residual_tendsto_zero convex_univ (reflectedSelfMap T)
      (reflectedSelfMap_lipschitz_of_firmlyNonexpansive hT)
      (fixedPoints_reflectedSelfMap_nonempty hfix) (halfRelax relax)
      (halfRelax_mem_Icc hrelax)
      (tendsto_partialSum_halfRelax_mul_one_sub_halfRelax_atTop hdiv) ⟨x0, Set.mem_univ _⟩
  have hscaled :
      Tendsto
        (fun n ↦
          (1 / 2 : ℝ) •
            (((reflectedSelfMap T)
                (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
                  (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n) : H) -
              (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
                (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H)))
        atTop (𝓝 (0 : H)) := by
    -- Scalar multiplication preserves convergence to `0`.
    simpa using hKM.const_smul (1 / 2 : ℝ)
  have hresidual :
      (fun n ↦
        (1 / 2 : ℝ) •
          (((reflectedSelfMap T)
              (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
                (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n) : H) -
            (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
              (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H))) =
        (fun n ↦
          T (relaxedOperatorIteration (fun _ ↦ T) relax x0 n) -
            relaxedOperatorIteration (fun _ ↦ T) relax x0 n) := by
    funext n
    let xn : H :=
      (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
        (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H)
    have hxn :
        relaxedOperatorIteration (fun _ ↦ T) relax x0 n = xn := by
      simpa [xn] using
        congrArg (fun f : ℕ → H ↦ f n)
          (relaxedOperatorIteration_eq_krasnoselskiiMannIteration_reflected relax hrelax x0)
    calc
      (1 / 2 : ℝ) •
          (((reflectedSelfMap T)
              (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
                (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n) : H) -
            (krasnoselskiiMannIteration convex_univ (reflectedSelfMap T) (halfRelax relax)
              (halfRelax_mem_Icc hrelax) ⟨x0, Set.mem_univ _⟩ n : H))
          = T xn - xn := by
            simpa [xn] using half_smul_reflected_residual_eq_residual (T := T) xn
      _ = T (relaxedOperatorIteration (fun _ ↦ T) relax x0 n) -
            relaxedOperatorIteration (fun _ ↦ T) relax x0 n := by
            rw [hxn]
  rw [hresidual] at hscaled
  exact hscaled

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Corollary 5.17: whole-space firm nonexpansiveness implies whole-space
nonexpansiveness. -/
private theorem lipschitzWith_one_of_firmlyNonexpansive {T : H → H}
    (hT : AmbientFirmlyNonexpansive T) :
    LipschitzWith 1 (fun x : (Set.univ : Set H) ↦ T x) := by
  rw [AmbientFirmlyNonexpansive, ambientFirmlyNonexpansiveOn_iff] at hT
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  have hfirm :
      ‖T x - T y‖ ^ (2 : ℕ) + ‖((x : H) - T x) - ((y : H) - T y)‖ ^ (2 : ℕ) ≤
        ‖(x : H) - y‖ ^ (2 : ℕ) := by
    simpa using hT x (by simp) y (by simp)
  have hsq :
      ‖T x - T y‖ ^ (2 : ℕ) ≤ ‖(x : H) - y‖ ^ (2 : ℕ) := by
    have hnonneg : 0 ≤ ‖((x : H) - T x) - ((y : H) - T y)‖ ^ (2 : ℕ) := by
      positivity
    nlinarith
  have hnorm : ‖T x - T y‖ ≤ ‖(x : H) - y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  simpa [Subtype.dist_eq, dist_eq_norm, one_mul] using hnorm

/-- Helper for Corollary 5.17: every weak sequential cluster point of the relaxed orbit belongs to
`fixedPoints T` once the residuals tend to `0`. -/
private theorem weak_cluster_point_mem_fixedPoints_of_relaxedOperatorIteration_of_firmlyNonexpansive
    {T : H → H} (hT : AmbientFirmlyNonexpansive T) (relax : ℕ → ℝ) (x0 : H)
    (hres :
      Tendsto
        (fun n ↦
          T (relaxedOperatorIteration (fun _ ↦ T) relax x0 n) -
            relaxedOperatorIteration (fun _ ↦ T) relax x0 n)
        atTop (𝓝 (0 : H)))
    {z : H}
    (hz :
      IsSequentialClusterPt
        (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration (fun _ ↦ T) relax x0 n))
        (toWeakSpace ℝ H z)) :
    z ∈ fixedPoints T := by
  rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφz⟩
  let zD : {x : H // x ∈ (Set.univ : Set H)} := ⟨z, Set.mem_univ _⟩
  let xSub : ℕ → {x : H // x ∈ (Set.univ : Set H)} := fun n ↦
    ⟨relaxedOperatorIteration (fun _ ↦ T) relax x0 (φ n), Set.mem_univ _⟩
  have hweak :
      Tendsto
        (fun n ↦ toWeakSpace ℝ H (xSub n : H))
        atTop (𝓝 (toWeakSpace ℝ H (zD : H))) := by
    -- The subsequence witness already gives the weak convergence needed by Corollary 4.28.
    exact hφz
  have hres_sub :
      Tendsto
        (fun n ↦ (xSub n : H) - T (xSub n))
        atTop (𝓝 (0 : H)) := by
    have hres' :
        Tendsto
          (fun n ↦
            T (relaxedOperatorIteration (fun _ ↦ T) relax x0 (φ n)) -
              relaxedOperatorIteration (fun _ ↦ T) relax x0 (φ n))
          atTop (𝓝 (0 : H)) := by
      exact hres.comp hφ.tendsto_atTop
    -- Flip the residual sign to match the demiclosedness statement.
    simpa [xSub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hres'.const_smul (-1 : ℝ)
  have hz_fixed :
      T zD = (zD : H) := by
    -- Apply the demiclosedness principle on `D = Set.univ`.
    simpa [zD] using
      map_eq_of_tendsto_weakly_of_residual_tendsto_zero_of_nonexpansive
        (D := (Set.univ : Set H))
        (T := fun x : {x : H // x ∈ (Set.univ : Set H)} ↦ T x)
        (xₙ := xSub)
        (x := zD)
        isClosed_univ convex_univ
        (lipschitzWith_one_of_firmlyNonexpansive hT)
        hweak hres_sub
  rw [Function.mem_fixedPoints_iff]
  simpa [zD] using hz_fixed

-- Proof sketch: combine part (i) with part (ii), identify every weak sequential cluster point as
-- a fixed point via Corollary 4.28, and then invoke Theorem 5.5.
/-- Corollary 5.17 (3): for a firmly nonexpansive self-map with a fixed point, if
`∑ λₙ (2 - λₙ) = +∞`, then the relaxed iteration converges weakly to a fixed point of `T`. -/
theorem exists_tendsto_weakly_to_fixedPoint_of_relaxedOperatorIteration_of_firmlyNonexpansive
    {T : H → H} (hT : AmbientFirmlyNonexpansive T)
    (hfix : (fixedPoints T).Nonempty)
    (relax : ℕ → ℝ) (hrelax : ∀ n, relax n ∈ Set.Icc (0 : ℝ) 2)
    (hdiv :
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, relax n * (2 - relax n)) atTop atTop)
    (x0 : H) :
    ∃ z ∈ fixedPoints T,
      Tendsto
        (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration (fun _ ↦ T) relax x0 n))
        atTop (𝓝 (toWeakSpace ℝ H z)) := by
  -- Derive weak convergence from Fejér monotonicity plus demiclosedness.
  have hfejer :
      FejerMonotone (fixedPoints T) (relaxedOperatorIteration (fun _ ↦ T) relax x0) :=
    fejerMonotone_fixedPoints_of_relaxedOperatorIteration_of_firmlyNonexpansive
      hT relax hrelax x0
  have hres :
      Tendsto
        (fun n ↦
          T (relaxedOperatorIteration (fun _ ↦ T) relax x0 n) -
            relaxedOperatorIteration (fun _ ↦ T) relax x0 n)
        atTop (𝓝 (0 : H)) :=
    residual_tendsto_zero_of_relaxedOperatorIteration_of_firmlyNonexpansive
      hT hfix relax hrelax hdiv x0
  have hcluster :
      ∀ z : H,
        IsSequentialClusterPt
            (fun n ↦ toWeakSpace ℝ H (relaxedOperatorIteration (fun _ ↦ T) relax x0 n))
            (toWeakSpace ℝ H z) →
          z ∈ fixedPoints T := by
    intro z hz
    -- Clause (ii) feeds into Corollary 4.28 along any weakly convergent subsequence.
    exact
      weak_cluster_point_mem_fixedPoints_of_relaxedOperatorIteration_of_firmlyNonexpansive
        hT relax x0 hres hz
  -- Theorem 5.5 closes the argument once Fejér monotonicity and the cluster-point criterion hold.
  exact tendsto_weakly_of_fejerMonotone_of_weakSequentialClusterPts_mem
    hfix (relaxedOperatorIteration (fun _ ↦ T) relax x0) hfejer hcluster

end
