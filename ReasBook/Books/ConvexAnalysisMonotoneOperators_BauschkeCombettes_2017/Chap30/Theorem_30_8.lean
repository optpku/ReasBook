/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Definition_4_26
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Proposition_4_21
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap04.Proposition_4_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Proposition_5_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Corollary_29_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Definition_29_24

open Filter Function
open scoped InnerProductSpace Topology

universe u v

noncomputable section

section

variable {H : Type u} {I : Type v}

/-- The common fixed-point set `⋂ i, Fix(Tᵢ)` of a family `T`. -/
def commonFixedPointSet (T : I → H → H) : Set H :=
  ⋂ i, fixedPoints (T i)

/-- `commonFixedPointSet T` is the intersection `⋂ i, Fix(Tᵢ)`. -/
@[simp] theorem commonFixedPointSet_eq_iInter_fixedPoints (T : I → H → H) :
    commonFixedPointSet T = ⋂ i, fixedPoints (T i) :=
  rfl

/-- Membership in `commonFixedPointSet T` means being fixed by every component of `T`. -/
@[simp] theorem mem_commonFixedPointSet_iff (T : I → H → H) {x : H} :
    x ∈ commonFixedPointSet T ↔ ∀ i, T i x = x := by
  simp [commonFixedPointSet, Function.mem_fixedPoints, Function.IsFixedPt]

/-- The source block-control condition: each block of `m` consecutive iterates contains every index
of the control set `I`. -/
def VisitsEveryIndexInEachBlock (control : ℕ → I) (m : ℕ) : Prop :=
  ∀ j : I, ∀ n : ℕ, ∃ k : Fin m, control (n + k) = j

/-- `VisitsEveryIndexInEachBlock control m` unfolds to the source block-coverage condition. -/
@[simp] theorem visitsEveryIndexInEachBlock_iff (control : ℕ → I) (m : ℕ) :
    VisitsEveryIndexInEachBlock control m ↔
      ∀ j : I, ∀ n : ℕ, ∃ k : Fin m, control (n + k) = j :=
  Iff.rfl

/-- The block-coverage condition already forces the block length to be positive. -/
theorem visitsEveryIndexInEachBlock_pos {control : ℕ → I} {m : ℕ}
    (hcontrol : VisitsEveryIndexInEachBlock control m) :
    0 < m := by
  rcases hcontrol (control 0) 0 with ⟨k, _⟩
  exact k.pos

end

section

variable {H : Type u} [NormedAddCommGroup H]
variable {I : Type v}

/-- The residual map `Id - T` of a self-map `T : H → H`, viewed on the canonical domain
`Set.univ`. -/
def residualMapOnUniv (T : H → H) : {x : H // x ∈ (Set.univ : Set H)} → H :=
  fun x ↦ (x : H) - T (x : H)

/-- `residualMapOnUniv T` acts by `x ↦ x - T x`. -/
@[simp] theorem residualMapOnUniv_apply (T : H → H) (x : {x : H // x ∈ (Set.univ : Set H)}) :
    residualMapOnUniv T x = (x : H) - T x :=
  rfl

variable [InnerProductSpace ℝ H]

/-- The Haugazeau iteration attached to a family of self-maps `T`, a control map
`control : ℕ → I`, and an initial point `x₀`, with recursion
`xₙ₊₁ = Q(x₀, xₙ, T_{control n}(xₙ))`. -/
noncomputable def haugazeauIteration (T : I → H → H) (control : ℕ → I) (x0 : H) : ℕ → H
  | 0 => x0
  | n + 1 =>
      let xn := haugazeauIteration T control x0 n
      specialPolyhedronQ x0 xn (T (control n) xn)

/-- The Haugazeau iteration starts at the prescribed initial point. -/
@[simp] theorem haugazeauIteration_zero (T : I → H → H) (control : ℕ → I) (x0 : H) :
    haugazeauIteration T control x0 0 = x0 :=
  rfl

/-- The Haugazeau iteration satisfies the recursion
`xₙ₊₁ = Q(x₀, xₙ, T_{control n}(xₙ))`. -/
@[simp] theorem haugazeauIteration_succ (T : I → H → H) (control : ℕ → I) (x0 : H) (n : ℕ) :
    haugazeauIteration T control x0 (n + 1) =
      specialPolyhedronQ x0 (haugazeauIteration T control x0 n)
        (T (control n) (haugazeauIteration T control x0 n)) :=
  rfl

/-- Helper for Theorem 30.8: a point `w` of the halfspace `H(x, y)` satisfies
`‖x - y‖ ^ 2 + ‖w - y‖ ^ 2 ≤ ‖x - w‖ ^ 2`. -/
private theorem normSq_add_normSq_le_of_mem_halfspace {x y w : H}
    (hw : w ∈ specialPolyhedronHalfspace x y) :
    ‖x - y‖ ^ 2 + ‖w - y‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
  have hexpand := norm_sub_sq_real (x - y) (w - y)
  rw [sub_sub_sub_cancel_right] at hexpand
  have hinner : ⟪x - y, w - y⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact hw
  linarith

/-- Helper for Theorem 30.8: every common fixed point lies in the halfspace `H(x, Tᵢ x)`. -/
private theorem commonFixedPointSet_subset_halfspace_apply
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i)) (i : I) (x : H) :
    commonFixedPointSet T ⊆ specialPolyhedronHalfspace x (T i x) := by
  intro z hz
  have hfirm := firmlyQuasinonexpansive_iff.1 (hT i) x z ((mem_commonFixedPointSet_iff T).1 hz i)
  have hexpand := norm_sub_sq_real (x - T i x) (z - T i x)
  rw [sub_sub_sub_cancel_right] at hexpand
  rw [norm_sub_rev (T i x) z, norm_sub_rev (T i x) x] at hfirm
  rw [mem_specialPolyhedronHalfspace_iff, real_inner_comm]
  linarith

/-- Helper for Theorem 30.8: if the two halfspaces defining `Q(x, y, z)` meet, then the feasible
branch of Corollary 29.25 holds. -/
private theorem feasible_case_of_halfspaceInter_nonempty {x y z : H}
    (hne : (specialPolyhedronHalfspace x y ∩ specialPolyhedronHalfspace y z).Nonempty) :
    (specialPolyhedronRho x y z = 0 ∧ 0 ≤ specialPolyhedronChi x y z) ∨
      0 < specialPolyhedronRho x y z := by
  rcases specialPolyhedronHalfspaceInter_case_partition (x := x) (y := y) (z := z) with
    hempty | hfeasible
  · rw [specialPolyhedronHalfspaceInter_eq_empty_of_rho_eq_zero_of_chi_neg hempty.1.1
      hempty.1.2] at hne
    exact absurd hne Set.not_nonempty_empty
  · exact hfeasible.1

/-- Helper for Theorem 30.8: along the Haugazeau iteration, every common fixed point stays in the
halfspace `H(x₀, xₙ)`. -/
private theorem commonFixedPointSet_subset_halfspace_haugazeauIteration
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hC_nonempty : (commonFixedPointSet T).Nonempty) (control : ℕ → I) (x0 : H) (n : ℕ) :
    commonFixedPointSet T ⊆
      specialPolyhedronHalfspace x0 (haugazeauIteration T control x0 n) := by
  induction n with
  | zero =>
      intro w _
      rw [mem_specialPolyhedronHalfspace_iff, haugazeauIteration_zero, sub_self, inner_zero_right]
  | succ n ih =>
      -- `xₙ₊₁` is the projection of `x₀` onto two halfspaces that both contain the fixed points.
      have hsub := Set.subset_inter ih
        (commonFixedPointSet_subset_halfspace_apply hT (control n)
          (haugazeauIteration T control x0 n))
      rw [haugazeauIteration_succ]
      exact hsub.trans (specialPolyhedronHalfspaceInter_subset_halfspace_specialPolyhedronQ
        (feasible_case_of_halfspaceInter_nonempty (hC_nonempty.mono hsub)))

/-- Helper for Theorem 30.8: the next Haugazeau iterate lies in both halfspaces used to define
it. -/
private theorem haugazeauIteration_succ_mem_halfspaceInter
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hC_nonempty : (commonFixedPointSet T).Nonempty) (control : ℕ → I) (x0 : H) (n : ℕ) :
    haugazeauIteration T control x0 (n + 1) ∈
      specialPolyhedronHalfspace x0 (haugazeauIteration T control x0 n) ∩
        specialPolyhedronHalfspace (haugazeauIteration T control x0 n)
          (T (control n) (haugazeauIteration T control x0 n)) := by
  have hsub := Set.subset_inter
    (commonFixedPointSet_subset_halfspace_haugazeauIteration hT hC_nonempty control x0 n)
    (commonFixedPointSet_subset_halfspace_apply hT (control n)
      (haugazeauIteration T control x0 n))
  rw [haugazeauIteration_succ]
  exact specialPolyhedronQ_mem_halfspaceInter_of_feasible_case
    (feasible_case_of_halfspaceInter_nonempty (hC_nonempty.mono hsub))

/-- Helper for Theorem 30.8: successive Haugazeau iterates become arbitrarily close. -/
private theorem tendsto_norm_haugazeauIteration_succ_sub
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hC_nonempty : (commonFixedPointSet T).Nonempty) (control : ℕ → I) (x0 : H) :
    Tendsto (fun n ↦ ‖haugazeauIteration T control x0 (n + 1) -
      haugazeauIteration T control x0 n‖) atTop (𝓝 0) := by
  set x := haugazeauIteration T control x0 with hx
  -- `‖x₀ - xₙ‖ ^ 2` increases by at least `‖xₙ₊₁ - xₙ‖ ^ 2` at each step, and it is bounded.
  have hstep : ∀ n, ‖x0 - x n‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 ≤ ‖x0 - x (n + 1)‖ ^ 2 := fun n ↦
    normSq_add_normSq_le_of_mem_halfspace
      (haugazeauIteration_succ_mem_halfspaceInter hT hC_nonempty control x0 n).1
  have hmono : Monotone fun n ↦ ‖x0 - x n‖ ^ 2 :=
    monotone_nat_of_le_succ fun n ↦ by linarith [hstep n, sq_nonneg ‖x (n + 1) - x n‖]
  obtain ⟨w, hw⟩ := hC_nonempty
  have hbdd : BddAbove (Set.range fun n ↦ ‖x0 - x n‖ ^ 2) := by
    refine ⟨‖x0 - w‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := normSq_add_normSq_le_of_mem_halfspace
      (commonFixedPointSet_subset_halfspace_haugazeauIteration hT ⟨w, hw⟩ control x0 n hw)
    linarith [sq_nonneg ‖w - x n‖]
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hdiff : Tendsto (fun n ↦ ‖x0 - x (n + 1)‖ ^ 2 - ‖x0 - x n‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hsq : Tendsto (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ by linarith [hstep n]) hdiff
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

/-- Helper for Theorem 30.8: the residuals `xₙ - T_{control n}(xₙ)` converge to `0`. -/
private theorem tendsto_norm_haugazeauIteration_sub_apply
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hC_nonempty : (commonFixedPointSet T).Nonempty) (control : ℕ → I) (x0 : H) :
    Tendsto (fun n ↦ ‖haugazeauIteration T control x0 n -
      T (control n) (haugazeauIteration T control x0 n)‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_norm_haugazeauIteration_succ_sub hT hC_nonempty control x0)
  -- `xₙ₊₁ ∈ H(xₙ, T_{control n}(xₙ))`, so the residual is at most the step length.
  have hle := normSq_add_normSq_le_of_mem_halfspace
    (haugazeauIteration_succ_mem_halfspaceInter hT hC_nonempty control x0 n).2
  rw [norm_sub_rev (haugazeauIteration T control x0 (n + 1))]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [sq_nonneg ‖haugazeauIteration T control x0 (n + 1) -
    T (control n) (haugazeauIteration T control x0 n)‖]

/-- Helper for Theorem 30.8: every weak sequential cluster point of the Haugazeau iteration is a
common fixed point. -/
private theorem mem_commonFixedPointSet_of_isSequentialClusterPt
    {T : I → H → H} (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hDemiclosed : ∀ i, DemiclosedAt (Set.univ : Set H) (residualMapOnUniv (T i)) 0)
    (hC_nonempty : (commonFixedPointSet T).Nonempty)
    {m : ℕ} {control : ℕ → I} (hcontrol : VisitsEveryIndexInEachBlock control m)
    (x0 : H) {w : H}
    (hw : IsSequentialClusterPt
      (fun n ↦ toWeakSpace ℝ H (haugazeauIteration T control x0 n)) (toWeakSpace ℝ H w)) :
    w ∈ commonFixedPointSet T := by
  set x := haugazeauIteration T control x0 with hx
  obtain ⟨φ, hφ, hlim⟩ := hw
  refine (mem_commonFixedPointSet_iff T).2 fun j ↦ ?_
  -- Within `m` steps after `φ n`, the control visits `j`, at time `φ n + k n`.
  choose k hk using fun n ↦ hcontrol j (φ n)
  have hstep := tendsto_norm_haugazeauIteration_succ_sub hT hC_nonempty control x0
  have hφ_atTop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hp_atTop : Tendsto (fun n ↦ φ n + k n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) hφ_atTop
  -- At most `m` short steps separate `x (φ n)` from `x (φ n + k n)`.
  have hclose : Tendsto (fun n ↦ x (φ n + k n) - x (φ n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ∑ l ∈ Finset.range m, ‖x (φ n + l + 1) - x (φ n + l)‖) atTop
        (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range m)]
      exact tendsto_finsetSum _ fun l _ ↦
        hstep.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) hφ_atTop)
    refine squeeze_zero_norm (fun n ↦ ?_) hsum
    calc ‖x (φ n + k n) - x (φ n)‖
        = dist (x (φ n)) (x (φ n + k n)) := by rw [dist_comm, dist_eq_norm]
      _ ≤ ∑ i ∈ Finset.Ico (φ n) (φ n + k n), dist (x i) (x (i + 1)) :=
          dist_le_Ico_sum_dist x (Nat.le_add_right _ _)
      _ = ∑ l ∈ Finset.range (k n), ‖x (φ n + l + 1) - x (φ n + l)‖ := by
          rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [dist_comm, dist_eq_norm]
      _ ≤ ∑ l ∈ Finset.range m, ‖x (φ n + l + 1) - x (φ n + l)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (k n).2.le) fun _ _ _ ↦ norm_nonneg _
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n + k n))) atTop
      (𝓝 (toWeakSpace ℝ H w)) := by
    have hsmall := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hclose
    have hadd := hlim.add hsmall
    rw [map_zero, add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    change toWeakSpace ℝ H (x (φ n)) + toWeakSpace ℝ H (x (φ n + k n) - x (φ n)) = _
    rw [← map_add, add_sub_cancel]
  -- At those times the residual of `T j` is the residual of the iteration, which tends to `0`.
  have hresidual : Tendsto (fun n ↦ x (φ n + k n) - T j (x (φ n + k n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hcomp := (tendsto_norm_haugazeauIteration_sub_apply hT hC_nonempty control x0).comp
      hp_atTop
    refine hcomp.congr fun n ↦ ?_
    change ‖x (φ n + k n) - T (control (φ n + k n)) (x (φ n + k n))‖ = _
    rw [hk n]
  have hzero := hDemiclosed j (xₙ := fun n ↦ ⟨x (φ n + k n), Set.mem_univ _⟩)
    (x := ⟨w, Set.mem_univ _⟩) hweak hresidual
  rw [residualMapOnUniv_apply, sub_eq_zero] at hzero
  exact hzero.symm

/-- The common fixed-point set of a family of firmly quasinonexpansive self-maps is closed and
convex. -/
theorem isClosed_and_convex_commonFixedPointSet_of_firmlyQuasinonexpansive
    (T : I → H → H) (hT : ∀ i, FirmlyQuasinonexpansive (T i)) :
    IsClosed (commonFixedPointSet T) ∧ Convex ℝ (commonFixedPointSet T) := by
  have hfixed : ∀ i, IsClosed (fixedPoints (T i)) ∧ Convex ℝ (fixedPoints (T i)) := by
    intro i
    have hquasi : QuasinonexpansiveOn (Set.univ : Set H) (T i) :=
      quasinonexpansiveOn_univ_of_firmlyQuasinonexpansive (T i) (hT i)
    simpa [fixedPointSetOn_eq_inter_fixedPoints] using
      isClosed_and_convex_fixedPointSetOn_of_quasinonexpansive
        hquasi isClosed_univ convex_univ
  refine ⟨isClosed_iInter (fun i ↦ (hfixed i).1), convex_iInter fun i ↦ (hfixed i).2⟩

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v}

/-- The common fixed-point set of a family of firmly quasinonexpansive self-maps is
Chebyshev whenever it is nonempty. -/
theorem iInter_fixedPoints_isChebyshev_of_firmlyQuasinonexpansive
    (T : I → H → H) (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hC_nonempty : (commonFixedPointSet T).Nonempty) :
    IsChebyshev (commonFixedPointSet T) := by
  exact
    isChebyshev_of_nonempty_isClosed_convex hC_nonempty
      (isClosed_and_convex_commonFixedPointSet_of_firmlyQuasinonexpansive T hT).1
      (isClosed_and_convex_commonFixedPointSet_of_firmlyQuasinonexpansive T hT).2

-- Proof sketch: by Corollary 29.25, `xₙ₊₁` is the projection of `x₀` onto the intersection of
-- `H(x₀, xₙ)` and `H(xₙ, T_{control n}(xₙ))`, and both halfspaces contain the common fixed points.
-- So `‖x₀ - xₙ‖` increases and is bounded by the distance from `x₀` to every common fixed point,
-- which makes the steps `xₙ₊₁ - xₙ` and the residuals `xₙ - T_{control n}(xₙ)` tend to `0`. The
-- block condition and demiclosedness then place every weak cluster point in the common fixed-point
-- set, and Proposition 4.21 gives strong convergence.
/-- Theorem 30.8: for a family of firmly quasinonexpansive operators `T`, if every residual map
`Id - T_i` is demiclosed at `0`, if the common fixed-point set
`commonFixedPointSet T = ⋂ i, Fix T_i` is nonempty, and if the control map
`control : ℕ → I` satisfies `VisitsEveryIndexInEachBlock control m` for some block length `m`
(hence automatically `0 < m` by `visitsEveryIndexInEachBlock_pos`), then the Haugazeau
iteration `xₙ₊₁ = Q(x₀, xₙ, T_{control n}(xₙ))` converges strongly to the metric projection of
`x₀` onto `commonFixedPointSet T`. -/
theorem haugazeau_iteration_tendsto_projection_iInter_fixedPoints
    (T : I → H → H) (hT : ∀ i, FirmlyQuasinonexpansive (T i))
    (hDemiclosed : ∀ i, DemiclosedAt (Set.univ : Set H) (residualMapOnUniv (T i)) 0)
    (hC_nonempty : (commonFixedPointSet T).Nonempty)
    {m : ℕ} (control : ℕ → I) (hcontrol : VisitsEveryIndexInEachBlock control m)
    (x0 : H) :
    Tendsto (haugazeauIteration T control x0) atTop
      (𝓝 (P[commonFixedPointSet T,
        iInter_fixedPoints_isChebyshev_of_firmlyQuasinonexpansive T hT hC_nonempty] x0)) := by
  have hC := isClosed_and_convex_commonFixedPointSet_of_firmlyQuasinonexpansive T hT
  refine tendsto_projectionPoint_of_limsup_norm_sub_le_infDist_of_weakSequentialClusterPts_mem
    hC_nonempty hC.1 hC.2 x0 _ ?_ fun w hw ↦
      mem_commonFixedPointSet_of_isSequentialClusterPt hT hDemiclosed hC_nonempty hcontrol x0 hw
  -- Every iterate is at most as far from `x₀` as the common fixed-point set is.
  refine limsup_le_of_le (h := Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  refine (Metric.le_infDist hC_nonempty).2 fun w hw ↦ ?_
  have hle := normSq_add_normSq_le_of_mem_halfspace
    (commonFixedPointSet_subset_halfspace_haugazeauIteration hT hC_nonempty control x0 n hw)
  rw [norm_sub_rev, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith [sq_nonneg ‖w - haugazeauIteration T control x0 n‖]

end
