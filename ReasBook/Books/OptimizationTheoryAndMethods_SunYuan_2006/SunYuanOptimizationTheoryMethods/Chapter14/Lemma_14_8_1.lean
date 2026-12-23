/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.Separation
import ReasLib.Analysis.Convex.Compactness
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_2.Secant
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_4

noncomputable section

open Filter Topology
open scoped GeneralizedJacobian

/-- The raw Jacobian limits form a bounded closed slice of the closure of the
graph of the derivative on its differentiability set. This works for rectangular maps. -/
theorem LocallyLipschitzAt.compact_generalizedJacobian
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (h : LocallyLipschitzAt f x) : IsCompact ((∂ f) x) := by
  obtain ⟨r, hr, K, hf⟩ := locallyLipschitzAt_iff.mp h
  let G : Set (E × (E →L[ℝ] F)) := {q | DifferentiableAt ℝ f q.1 ∧ fderiv ℝ f q.1 = q.2}
  let T := (fun A : E →L[ℝ] F => (x, A)) ⁻¹' closure G
  have hT : IsClosed T := isClosed_closure.preimage (by fun_prop)
  have he : (∂ f) x = convexHull ℝ T := by
    unfold generalizedJacobian
    congr 1
    ext A
    change _ ↔ (x, A) ∈ closure G
    rw [mem_closure_iff_seq_limit]
    constructor
    · rintro ⟨z, hz, hd, ha⟩
      exact ⟨fun i => (z i, fderiv ℝ f (z i)), fun i => ⟨hd i, rfl⟩, hz.prodMk_nhds ha⟩
    · rintro ⟨z, hz, hd⟩
      rw [nhds_prod_eq] at hd
      exact ⟨fun i => (z i).1, hd.fst, fun i => (hz i).1,
        hd.snd.congr' (Eventually.of_forall fun i => (hz i).2.symm)⟩
  rw [he]
  apply ReasLib.Analysis.Convex.isCompact_convexHull_of_isCompact
  refine (isCompact_closedBall (0 : E →L[ℝ] F) (K : ℝ)).of_isClosed_subset hT ?_
  intro A hA
  obtain ⟨z, hz, hd⟩ := mem_closure_iff_seq_limit.mp (show (x, A) ∈ closure G from hA)
  rw [nhds_prod_eq] at hd
  apply Metric.isClosed_closedBall.mem_of_tendsto hd.snd
  filter_upwards [hd.fst.eventually (Metric.ball_mem_nhds x hr)] with i hi
  have hmem := mem_interior_iff_mem_nhds.mp (Metric.ball_subset_interior_closedBall hi)
  simpa [Metric.mem_closedBall, ← (hz i).2] using
    (norm_fderiv_le_of_lipschitzOn ℝ hmem hf)

section Chapter14Lemma1481

variable {n m : ℕ}

open scoped GeneralizedJacobian

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "JacobianMap" => Point →L[ℝ] ValuePoint
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

variable (F : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin m))) (x : (EuclideanSpace ℝ (Fin n)))

/-- Helper for Chapter14 Lemma 14.8.1: the distance between two rays with the same base point
reduces to the scalar factor times the distance between the directions. -/
lemma rayDist_add_smul_eq (t : ℝ) (h1 h2 : Point) :
    ∀ x : Point, dist ((x + t • h1 : Point)) (x + t • h2) = |t| * ‖h1 - h2‖ := by
  intro x
  -- Expand the translated difference and factor out the common scalar `t`.
  have hsub : ((x + t • h1) - (x + t • h2) : Point) = t • (h1 - h2) := by
    rw [smul_sub]
    abel_nf
  calc
    dist ((x + t • h1 : Point)) (x + t • h2)
        = ‖((x + t • h1) - (x + t • h2) : Point)‖ := by
          simp [dist_eq_norm]
    _ = ‖t • (h1 - h2)‖ := by rw [hsub]
    _ = |t| * ‖h1 - h2‖ := by
      rw [norm_smul, Real.norm_eq_abs]

/-- Helper for Chapter14 Lemma 14.8.1: at a fixed positive time `t`, once the two ray points lie
in the same Lipschitz closed ball, the corresponding difference quotient is bounded by
`K * ‖h₁ - h₂‖`. -/
lemma differenceQuotient_norm_le_of_mem_closedBall
    (F : Point → ValuePoint) (x : Point)
    {ε : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K F (Metric.closedBall x ε))
    {t : ℝ} (ht : 0 < t)
    {h1 h2 : Point}
    (ht1 : x + t • h1 ∈ Metric.closedBall x ε)
    (ht2 : x + t • h2 ∈ Metric.closedBall x ε) :
    ‖((1 / t) • (F (x + t • h1) - F (x + t • h2)) : ValuePoint)‖ ≤ (K : ℝ) * ‖h1 - h2‖ := by
  -- Apply the Lipschitz bound to the two ray points before dividing by the positive time `t`.
  have hdist :
      ‖F (x + t • h1) - F (x + t • h2)‖ ≤
        (K : ℝ) * dist ((x + t • h1 : Point)) (x + t • h2) := by
    simpa [dist_eq_norm] using hK.dist_le_mul (x + t • h1) ht1 (x + t • h2) ht2
  have htinv_nonneg : 0 ≤ (1 / t : ℝ) := one_div_nonneg.mpr ht.le
  have hcancel : (1 / t : ℝ) * t = 1 := by
    field_simp [ht.ne']
  -- Route correction: normalize the translated ray distance once via `rayDist_add_smul_eq`
  -- instead of re-entering ad hoc subtraction rewrites.
  calc
    ‖((1 / t) • (F (x + t • h1) - F (x + t • h2)) : ValuePoint)‖
        = ‖1 / t‖ * ‖F (x + t • h1) - F (x + t • h2)‖ := by
          rw [norm_smul]
    _ = |1 / t| * ‖F (x + t • h1) - F (x + t • h2)‖ := by
      rw [Real.norm_eq_abs]
    _ = (1 / t) * ‖F (x + t • h1) - F (x + t • h2)‖ := by
      rw [abs_of_pos (one_div_pos.mpr ht)]
    _ ≤ (1 / t) * ((K : ℝ) * dist (x + t • h1) (x + t • h2)) := by
      exact mul_le_mul_of_nonneg_left hdist htinv_nonneg
    _ = (1 / t) * ((K : ℝ) * (|t| * ‖h1 - h2‖)) := by
      rw [rayDist_add_smul_eq (t := t) (h1 := h1) (h2 := h2) x]
    _ = (K : ℝ) * ‖h1 - h2‖ := by
      rw [abs_of_pos ht]
      calc
        (1 / t) * ((K : ℝ) * (t * ‖h1 - h2‖))
            = ((1 / t) * t) * ((K : ℝ) * ‖h1 - h2‖) := by ring
        _ = (K : ℝ) * ‖h1 - h2‖ := by rw [hcancel, one_mul]

/-- Helper for Chapter14 Lemma 14.8.1: for sufficiently small positive times, the fixed ray
through `h` stays inside every positive-radius closed ball around `x`. -/
lemma eventually_mem_closedBall_along_ray
    (x h : Point) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • h ∈ Metric.closedBall x ε := by
  have hdenom : 0 < ‖h‖ + 1 := by positivity
  have hsmall :
      {t : ℝ | t ≤ ε / (‖h‖ + 1)} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    have hratio : 0 < ε / (‖h‖ + 1) := div_pos hε hdenom
    refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hratio)) ?_
    intro t ht
    exact le_of_lt (show t < ε / (‖h‖ + 1) from ht)
  -- A positive time bounded by `ε / (‖h‖ + 1)` keeps the ray point in the target closed ball.
  filter_upwards [self_mem_nhdsWithin, hsmall] with t ht_pos ht_bound
  have hmul :
      t * (‖h‖ + 1) ≤ ε := by
    have := mul_le_mul_of_nonneg_right ht_bound hdenom.le
    have hright : (ε / (‖h‖ + 1)) * (‖h‖ + 1) = ε := by
      field_simp [hdenom.ne']
    simpa [hright] using this
  have hdist :
      dist (x + t • h) x ≤ ε := by
    calc
      dist (x + t • h) x = ‖t • h‖ := by
        simp [dist_eq_norm]
      _ = |t| * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = t * ‖h‖ := by
        rw [abs_of_pos ht_pos]
      _ ≤ t * (‖h‖ + 1) := by
        have hnorm_le : ‖h‖ ≤ ‖h‖ + 1 := by linarith
        exact mul_le_mul_of_nonneg_left hnorm_le ht_pos.le
      _ ≤ ε := hmul
  exact Metric.mem_closedBall.2 hdist

/-- Helper for Chapter14 Lemma 14.8.1: on any closed ball where `F` is `K`-Lipschitz, the
difference quotient in two directions is eventually bounded by `K * ‖h₁ - h₂‖` as `t ↓ 0`. -/
lemma differenceQuotient_norm_le_of_closedBallLipschitz
    (F : Point → ValuePoint) (x : Point)
    {ε : ℝ} {K : NNReal} (hε : 0 < ε)
    (hK : LipschitzOnWith K F (Metric.closedBall x ε))
    (h1 h2 : Point) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖(1 / t) • (F (x + t • h1) - F (x + t • h2))‖ ≤ (K : ℝ) * ‖h1 - h2‖ := by
  -- Intersect the positive-time filter with the two ray-membership events before using the
  -- fixed-time estimate.
  have hmem1 :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • h1 ∈ Metric.closedBall x ε :=
    eventually_mem_closedBall_along_ray x h1 (ε := ε) hε
  have hmem2 :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + t • h2 ∈ Metric.closedBall x ε :=
    eventually_mem_closedBall_along_ray x h2 (ε := ε) hε
  filter_upwards [self_mem_nhdsWithin, hmem1, hmem2] with t ht ht1 ht2
  exact differenceQuotient_norm_le_of_mem_closedBall F x hK ht ht1 ht2

/-- Helper for Chapter14 Lemma 14.8.1: along the open right-neighborhood `t ↓ 0`, the secant
quotient for direction `h` converges to the chapter's one-sided directional derivative. -/
lemma tendsto_secantQuotient_to_oneSidedDirectionalDeriv
    (F : Point → ValuePoint) (x : Point)
    (h : Point)
    (h_dir : HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h) :
    Filter.Tendsto
      (fun t : ℝ ↦ (1 / t) • (F (x + t • h) - F x))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (oneSidedDirectionalDeriv F x h)) := by
  -- Move the derivative from the chapter owner `Ici 0` to the open right-neighborhood `Ioi 0`.
  have hderivIoi :
      HasDerivWithinAt (fun t : ℝ ↦ F (x + t • h))
        (oneSidedDirectionalDeriv F x h) (Set.Ioi 0) 0 := by
    simpa [HasOneSidedDirectionalDerivAt] using h_dir.Ioi_of_Ici
  -- The secant quotient is exactly the slope at `0` along the positive side.
  have hslope :
      Filter.Tendsto (slope (fun t : ℝ ↦ F (x + t • h)) 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (oneSidedDirectionalDeriv F x h)) := by
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hderivIoi
  have hEq :
      (fun t : ℝ ↦ (1 / t) • (F (x + t • h) - F x))
        =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] slope (fun t : ℝ ↦ F (x + t • h)) 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_module]
  exact Filter.Tendsto.congr' hEq.symm hslope

/-- Helper for Chapter14 Lemma 14.8.1: subtracting two common-base secant quotients at the same
time is the same as taking the single secant quotient of the two ray values. -/
lemma sub_secantQuotient_eq_differenceQuotient (t : ℝ) (h1 h2 : Point) :
    ∀ F : Point → ValuePoint, ∀ x : Point,
      (((1 / t) • (F (x + t • h1) - F x)) - ((1 / t) • (F (x + t • h2) - F x)) : ValuePoint) =
        (1 / t) • (F (x + t • h1) - F (x + t • h2)) := by
  intro F x
  -- Pull the common scalar outside and cancel the shared base value `F x`.
  rw [← smul_sub]
  abel_nf

/-- Part (1) of Chapter14 Lemma 14.8.1: if `F : ℝ^n → ℝ^m` is locally Lipschitz at `x` and has a right
directional derivative in every direction at `x`, then the map `h ↦ F'(x; h)` is Lipschitz. -/
theorem oneSidedDirectionalDeriv_lipschitz
    (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h) :
    ∃ L : NNReal, LipschitzWith L (fun h ↦ oneSidedDirectionalDeriv F x h) := by
  rcases (locallyLipschitzAt_iff.mp h_local) with ⟨ε, hε, K, hK⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul ?_⟩
  intro h1 h2
  -- Compare the two directional-derivative limits through their common-time secant difference.
  have hlim₁ :
      Filter.Tendsto
        (fun t : ℝ ↦ (1 / t) • (F (x + t • h1) - F x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (oneSidedDirectionalDeriv F x h1)) :=
    tendsto_secantQuotient_to_oneSidedDirectionalDeriv F x h1 (h_dir h1)
  have hlim₂ :
      Filter.Tendsto
        (fun t : ℝ ↦ (1 / t) • (F (x + t • h2) - F x))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (oneSidedDirectionalDeriv F x h2)) :=
    tendsto_secantQuotient_to_oneSidedDirectionalDeriv F x h2 (h_dir h2)
  have hsecant :
      Filter.Tendsto
        (fun t : ℝ ↦ (1 / t) • (F (x + t • h1) - F (x + t • h2)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (oneSidedDirectionalDeriv F x h1 - oneSidedDirectionalDeriv F x h2)) := by
    -- The common-base secant difference matches the single quotient from the fixed-time estimate.
    exact Filter.Tendsto.congr'
      (Filter.Eventually.of_forall fun t ↦ (sub_secantQuotient_eq_differenceQuotient
        (t := t) (h1 := h1) (h2 := h2) F x)) (hlim₁.sub hlim₂)
  have hbound :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖(1 / t) • (F (x + t • h1) - F (x + t • h2))‖ ≤ (K : ℝ) * ‖h1 - h2‖ :=
    differenceQuotient_norm_le_of_closedBallLipschitz F x
      (ε := ε) hε hK h1 h2
  -- Pass the eventual norm bound to the limit using the order-closed real line.
  have hnorm :
      ‖oneSidedDirectionalDeriv F x h1 - oneSidedDirectionalDeriv F x h2‖ ≤
        (K : ℝ) * ‖h1 - h2‖ := by
    exact le_of_tendsto (tendsto_norm.comp hsecant) hbound
  simpa [dist_eq_norm] using hnorm

/-- The derivative in a single direction belongs to the image of the generalized
Jacobian in that direction. Separating this image would give a strict upper
bound for every sufficiently short secant by the parallel-segment estimate. -/
lemma oneSidedDirectionalDeriv_mem_generalizedJacobianImageAtDirection
    (h_local : LocallyLipschitzAt F x) (h : Point)
    (hdir : HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h) :
    oneSidedDirectionalDeriv F x h ∈ ((fun A : JacobianMap ↦ A h) '' (∂ F) x) := by
  let eval := ContinuousLinearMap.apply ℝ ValuePoint h
  have hc : Convex ℝ (eval '' (∂ F) x) :=
    (convex_convexHull ℝ _).linear_image eval.toLinearMap
  have hk : IsCompact (eval '' (∂ F) x) :=
    h_local.compact_generalizedJacobian.image eval.continuous
  by_contra hn
  obtain ⟨L, c, hlt, hgt⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
  obtain ⟨r, hr, K, hf⟩ := locallyLipschitzAt_iff.mp h_local
  let U := {A : JacobianMap | L (A h) < c}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hx : x ∈ interior (Metric.closedBall x r) :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)
  have hu : (∂ F) x ⊆ U := fun A ha => hlt _ ⟨A, ha, rfl⟩
  let V := {z : Point | DifferentiableAt ℝ F z → fderiv ℝ F z ∈ U}
  have hv : x ∈ interior V := mem_interior_iff_mem_nhds.mpr (hf.eventually_fderiv_mem hx ho hu)
  have ht : Tendsto (fun t : ℝ => x + t • h) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • h) from by fun_prop).tendsto 0
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp
    (ht ((isOpen_interior.inter isOpen_interior).mem_nhds
      (show x ∈ interior (Metric.closedBall x r) ∩ interior V from ⟨hx, hv⟩)))
  refine (not_le_of_gt hgt) (le_of_tendsto
    (L.continuous.continuousAt.tendsto.comp
      (tendsto_secantQuotient_to_oneSidedDirectionalDeriv F x h hdir)) ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht'
  have hpoint (a : ℝ) (ha : a ∈ Set.Icc 0 t) :
      x + a • h ∈ interior (Metric.closedBall x r) ∩ interior V :=
    hd (Metric.mem_ball.mpr (by
      simpa [Real.dist_eq, abs_of_nonneg ha.1] using ha.2.trans_lt ht'.2))
  have hs := hf.eval_segment_le L (c := c) ht'.1.le (fun a ha => (hpoint a ha).1)
    (fun a ha => by
      filter_upwards [mem_interior_iff_mem_nhds.mp (hpoint a ha).2] with z hz hd'
      exact le_of_lt (hz hd'))
  simp only [Function.comp_apply, map_smul, smul_eq_mul, one_div, inv_mul_le_iff₀ ht'.1]
  simpa using hs

/-- Chapter14 Lemma 14.8.1: if `F : ℝ^n → ℝ^m` is locally Lipschitz at `x` and has a right
directional derivative in every direction at `x`, then for every direction `h` there is a
generalized-Jacobian operator `A ∈ (∂ F) x = ∂F(x)` such that `F'(x; h) = A h`. This is part (2)
of the source lemma. -/
theorem exists_mem_generalizedJacobian_eq_oneSidedDirectionalDeriv
    (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h)
    (h : Point) :
    ∃ A : JacobianMap, A ∈ (∂ F) x ∧
      oneSidedDirectionalDeriv F x h = A h := by
  obtain ⟨A, hA, ha⟩ := oneSidedDirectionalDeriv_mem_generalizedJacobianImageAtDirection
    F x h_local h (h_dir h)
  exact ⟨A, hA, ha.symm⟩

/-- The matrix-coordinate companion to Lemma 14.8.1 (2): the intrinsic operator statement for
`(∂ F) x = ∂F(x)` specializes to a standard-basis matrix in the bridge view
`generalizedJacobianMatrix F x` with the same action on the direction `h`. -/
theorem exists_mem_generalizedJacobianMatrix_eq_oneSidedDirectionalDeriv
    (h_local : LocallyLipschitzAt F x)
    (h_dir :
      ∀ h : Point, HasOneSidedDirectionalDerivAt F (oneSidedDirectionalDeriv F x h) x h)
    (h : Point) :
    ∃ V : JacobianMatrix, V ∈ generalizedJacobianMatrix F x ∧
      oneSidedDirectionalDeriv F x h = Matrix.toEuclideanLin V h := by
  -- Reuse the operator-valued existence theorem and convert its witness to matrix coordinates.
  rcases exists_mem_generalizedJacobian_eq_oneSidedDirectionalDeriv
      (F := F) (x := x) h_local h_dir h with ⟨A, hA, hEq⟩
  refine ⟨jacobianMatrixOfMap A, ?_, ?_⟩
  · exact (mem_generalizedJacobianMatrix_iff F x (jacobianMatrixOfMap A)).2 ⟨A, hA, rfl⟩
  · change oneSidedDirectionalDeriv F x h = jacobianMapOfMatrix (jacobianMatrixOfMap A) h
    rwa [jacobianMapOfMatrix_jacobianMatrixOfMap]

#print axioms generalizedJacobian
#print axioms generalizedJacobianMatrix
#print axioms oneSidedDirectionalDeriv

end Chapter14Lemma1481
