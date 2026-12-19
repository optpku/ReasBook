/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Lemma_5_2_2.OriginalTail
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3
/-!
# An infinite centered path for the negative logarithm

The original odd-weight bound grows faster along this path than the
sum of the preceding stage estimates. The step itself and all the
decrement tests are unchanged.
-/

noncomputable section

open Set InnerProductSpace
open scoped Gradient NewtonDecrement

namespace PathTail.LogPath

local instance sc : IsSelfConcordantOnWith (Ioi 0) 1 F :=
  negLog_isSelfConcordantBarrierOnWith_nonnegativeRay.toIsStandardSelfConcordantOn

local instance scUnit : IsSelfConcordantOnWith (Ioi 0) ((1:NNRealˣ):NNReal) F := sc

attribute [local instance] PathTail.pos

def start : Ioi (0:ℝ) := ⟨1, by norm_num⟩
def τ : ℝ := 1/10
def γ := pathFollowingGammaRadius τ
def β := pathFollowingCenteringBeta τ
def damp (q : ℝ) := 1 / (1 + q^2 / (1 + q))

theorem constants : 8/100 ≤ γ ∧ 11/1000 ≤ β ∧ β + γ = 1/10 ∧ 3/100 ≤ pathFollowingKappa τ := by
  norm_num [γ, β, τ, pathFollowingCenteringBeta, pathFollowingGammaRadius, pathFollowingKappa]

structure State where
  x : ℝ
  t : ℝ
  lower : 1 ≤ x
  time : t ∈ Icc (0:ℝ) 1
  center : 1 - t*x ∈ Icc (0:ℝ) β

namespace State
variable (s : State)

def q := 1 - s.t * s.x + γ
def nextT := s.t - γ/s.x
def nextX := s.x + s.x * (damp s.q * s.q)

theorem positive : 0 < s.x := lt_of_lt_of_le one_pos s.lower

theorem bounds : 8/100 ≤ s.q ∧ s.q ≤ 1/10 := by
  unfold q
  constructor <;> linarith only [s.center.1, s.center.2, constants.1, constants.2.2.1]

theorem bridge : s.nextT * s.x = 1 - s.q := by
  unfold nextT q
  have hp := s.positive
  field_simp
  ring

theorem damp_bounds : 9/10 ≤ damp s.q ∧ damp s.q ≤ 1 := by
  have hq := s.bounds
  have hp : 0 < s.q := by linarith
  have h : s.q^2 / (1 + s.q) ≤ 1/10 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hq.2)]
  unfold damp
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith [show 0 ≤ s.q^2 / (1+s.q) by positivity]

theorem factor : 7/100 ≤ damp s.q * s.q ∧ damp s.q * s.q ≤ 1/10 := by
  have hq : 0 ≤ s.q := by linarith [s.bounds.1]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right s.damp_bounds.1 hq, s.bounds.1],
    (mul_le_of_le_one_left hq s.damp_bounds.2).trans s.bounds.2⟩

theorem growth : s.x + 7/100 ≤ s.nextX := by
  unfold nextX
  exact add_le_add le_rfl (s.factor.1.trans
    (le_mul_of_one_le_left (by linarith [s.factor.1]) s.lower))

theorem time_next : s.nextT ∈ Icc (0:ℝ) 1 := by
  constructor
  · apply nonneg_of_mul_nonneg_left _ s.positive
    rw [bridge]
    linarith [s.bounds.2]
  · exact (sub_le_self _ (div_nonneg (by linarith [constants.1]) s.positive.le)).trans s.time.2

theorem center_next : 1 - s.nextT * s.nextX ∈ Icc (0:ℝ) β := by
  have hp : 0 < s.q := by linarith [s.bounds.1]
  have he : 1 - s.nextT * s.nextX = s.q^2 * (1+2*s.q) / (1+s.q+s.q^2) := by
    unfold nextX
    rw [mul_add, ← mul_assoc, bridge]
    unfold damp
    field_simp
    ring
  rw [he]
  refine ⟨by positivity, le_trans ?_ constants.2.1⟩
  rw [div_le_iff₀ (by positivity)]
  have hu : s.q^2 ≤ 1/100 := by nlinarith [s.bounds.2]
  nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1+2*s.q), s.bounds.2]

def next : State := ⟨s.nextX, s.nextT, by linarith [s.growth, s.lower], s.time_next, s.center_next⟩

end State

def state : ℕ → State
  | 0 => ⟨1, 1, le_rfl, ⟨zero_le_one, le_rfl⟩, by
      rw [mem_Icc]; constructor <;> linarith [constants.2.1]⟩
  | k+1 => (state k).next

theorem rising (k : ℕ) : 1 + (k:ℝ) * (7/100) ≤ (state k).x := by
  induction k with
  | zero => norm_num [state]
  | succ k ih =>
    change 1 + _ ≤ (state k).nextX
    push_cast
    linarith [(state k).growth]

theorem inverse {x : ℝ} (hx : x ∈ Ioi 0) :
    (hessian F x).inverse = (x^2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
  have hx' : 0 < x := hx
  rw [curvature hx]
  apply ContinuousLinearMap.inverse_eq
  · apply ContinuousLinearMap.ext
    intro u
    simp [smul_eq_mul]
    field_simp
  · apply ContinuousLinearMap.ext
    intro u
    simp [smul_eq_mul]
    field_simp

theorem grad {x : ℝ} (_hx : x ∈ Ioi 0) : ∇ F x = -(1 / x) := by
  unfold F
  rw [gradient_eq_deriv']
  simp

theorem smooth {x : ℝ} (hx : x ∈ Ioi 0) : ContDiffAt ℝ 2 F x :=
  (selfConcordant_contDiffAt_two (dom := Ioi 0) (M := 1) (f := F)).out x hx

theorem base_norm {x : ℝ} (hx : x ∈ Ioi 0) :
    pathFollowingObjectiveNorm F start x hx = x := by
  unfold pathFollowingObjectiveNorm
  rw [HessianDualLocalNorm.ofPosDefMem_def, LinearIsometryEquiv.symm_apply_apply,
    InnerProductSpace.toDual_apply_apply, grad start.2, inverse hx]
  simpa [start, Real.inner_apply] using Real.sqrt_sq (le_of_lt (show 0 < x from hx))

theorem initial_decrement {x : ℝ} (hx : x ∈ Ioi 0) : λ[F; x | hx] = 1 := by
  have hx' : 0 < x := hx
  rw [NewtonDecrement.ofPosDefMem_def, grad hx, inverse hx, Real.inner_apply,
    smul_apply, one_apply_eq_self, smul_eq_mul]
  convert Real.sqrt_one using 2
  field_simp

theorem residual {x : ℝ} (hx : x ∈ Ioi 0) (t : ℝ) :
    ∇ (auxiliaryCentralPathObjective F start t) x = -(1-t*x)/x := by
  rw [auxiliaryCentralPathObjective_gradient_eq _ _ _ _ ((smooth hx).differentiableAt (by norm_num)),
    grad hx, grad start.2, smul_eq_mul]
  have hx' : 0 < x := hx
  change -(1/x) - t * -(1/1) = _
  field_simp
  ring

theorem tilted_inverse {x : ℝ} (hx : x ∈ Ioi 0) (t : ℝ) :
    (hessian (auxiliaryCentralPathObjective F start t) x).inverse =
    (x^2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
  rw [auxiliaryCentralPathObjective_hessian_eq _ _ _ _ (smooth hx), inverse hx]

theorem tilted_norm {x : ℝ} (hx : x ∈ Ioi 0) (t : ℝ) (ht : 0 ≤ 1 - t*x) :
    let ψ := auxiliaryCentralPathObjective F start t
    Real.sqrt (inner ℝ (∇ ψ x) ((hessian ψ x).inverse (∇ ψ x))) = 1 - t*x := by
  have hx' : 0 < x := hx
  dsimp only
  rw [residual hx, tilted_inverse hx, Real.inner_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
  convert Real.sqrt_sq ht using 2
  field_simp

theorem norm_pos (s : State) : 0 < pathFollowingObjectiveNorm F start s.x
    (show s.x ∈ Ioi 0 from s.positive) := by
  rw [base_norm]
  exact s.positive

theorem update (s : State) :
    (s.nextT, s.nextX) =
      pathFollowingUpdate F 1 start ⟨s.t, s.time⟩ s.x s.positive (norm_pos s) γ := by
  have hm : s.x ∈ Ioi 0 := s.positive
  have ht : s.nextT =
      (pathFollowingUpdate F 1 start ⟨s.t, s.time⟩ s.x hm (norm_pos s) γ).1 := by
    change s.nextT = s.t - γ / (((1:NNRealˣ) : ℝ) * pathFollowingObjectiveNorm F start s.x hm)
    rw [base_norm]
    simp [State.nextT]
  refine Prod.ext ht ?_
  rw [pathFollowingUpdate_snd, selfConcordantNewtonNextPoint_def]
  simp only [NewtonDecrement.ofDetNeZero, HessianDualLocalNorm.ofDetNeZero_def,
    LinearIsometryEquiv.symm_apply_apply, InnerProductSpace.toDual_apply_apply, ← ht]
  have he : 1 - s.nextT*s.x = s.q := by rw [s.bridge]; ring
  rw [tilted_norm hm s.nextT (by rw [he]; linarith [s.bounds.1]), residual hm,
    tilted_inverse hm, he, smul_apply, one_apply_eq_self, smul_eq_mul, smul_eq_mul]
  simp only [selfConcordantNewtonShift, Units.val_one, NNReal.coe_one, one_pow, one_mul]
  have hx := s.positive
  unfold State.nextX damp
  field_simp
  ring


def path : SelfConcordantPathFollowingProcess F 1 start τ where
  t k := ⟨(state k).t, (state k).time⟩
  y k := (state k).x
  mem_domain k := (state k).positive
  objectiveNorm_pos k := norm_pos (state k)
  t_zero := rfl
  y_zero := rfl
  step_eq k := update (state k)

theorem centered (j : ℕ) : satisfies_approximate_centering_condition F start (path.t j)
    (path.y j) (path.mem_domain j) 1 (pathFollowingCenteringBeta τ) := by
  unfold satisfies_approximate_centering_condition
  dsimp only
  rw [tilted_norm (path.mem_domain j) (path.t j) (state j).center.1]
  simp only [Units.val_one, NNReal.coe_one, div_one]
  exact (state j).center.2

theorem stage (j : ℕ) : 1 / (2 * ((1 : NNRealˣ) : ℝ)) ≤ λ[F; path.y j | path.mem_domain j] := by
  rw [initial_decrement]
  norm_num

local instance reg : Fact (∀ x ∈ Ioi (0:ℝ), ContDiffAt ℝ 2 F x) :=
  selfConcordant_contDiffAt_two (M := 1)

theorem norm_shift (j : ℕ) :
    λ[auxiliaryCentralPathObjective F start (path.t (j+1)); path.y j | path.mem_domain j] =
      (state j).q := by
  have he : 1 - (path.t (j+1) : ℝ) * path.y j = (state j).q := by
    change 1 - (state j).nextT * (state j).x = _
    rw [State.bridge]
    ring
  rw [NewtonDecrement.ofPosDefMem_def,
    tilted_norm (path.mem_domain j) _ (by rw [he]; linarith [(state j).bounds.1]), he]

theorem prefix_pair (j : ℕ) : (path.t (j+1) : ℝ) *
    inner ℝ (∇ F (start : ℝ)) (path.y j - path.y (j+1)) ≤ 1/10 := by
  let s := state j
  rw [grad start.2, Real.inner_apply]
  change s.nextT * (-(1/1) * (s.x - s.nextX)) ≤ _
  have he : s.nextT * (-(1/1) * (s.x - s.nextX)) = (1-s.q) * (damp s.q * s.q) := by
    rw [← s.bridge]
    unfold State.nextX
    ring
  rw [he]
  exact (mul_le_of_le_one_left (by linarith [s.factor.1] : 0 ≤ damp s.q * s.q)
    (by linarith [s.bounds.1])).trans s.factor.2

theorem terminal (j : ℕ) : F (path.y j) - F (path.y (j+1)) ≤ 1/10 := by
  let s := state j
  have hp := s.positive
  have hx : 0 < s.nextX := s.next.positive
  change -Real.log s.x - -Real.log s.nextX ≤ _
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have he : s.nextX / s.x = 1 + damp s.q * s.q := by
    unfold State.nextX
    field_simp
  rw [he] at h
  linarith only [h, s.factor.2]

end PathTail.LogPath
