/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict failure of the bound from sufficiently accurate landings
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Topology
open Filter

def ViolatedAt (B : ℕ) : Prop :=
  ∃ (f : Plane → ℝ) (m : AcceleratedCubicNewtonMethod f 1 0) (z : Plane) (k : ℕ),
    f ∈ C22[1] ∧ ConvexOn ℝ Set.univ f ∧ IsMinOn f Set.univ z ∧ 1 ≤ k ∧
      (B ≤ k ∧ ∃ s, Orbit f m.x s) ∧ 14 * ‖(0:Plane)-z‖^3 / ((k:ℝ)*(k+1)*(k+2)) < f (m k)-f z

namespace Landing

def room (l : Landing) := 14*(l.c+gate/l.J)^3

def level (l : Landing) (i : ℕ) :=
  volume l.J⁻¹ i * (tilt l.η (l.P i) - l.η*gate)

theorem violation (l : Landing) (i : ℕ) {B : ℕ} (hB : B ≤ l.M) (hs : l.η ≤ margin)
    (he : l.room < l.level i) : ViolatedAt B := by
  obtain ⟨m,hm⟩ := l.steps.realize (scaled_unit l.pos) (scaled_convex l.pos)
  obtain ⟨z,hz,hd,hv⟩ := optimizer l.pos l.center l.small hs
  let k := l.M+i
  refine ⟨_,m,z,k,scaled_unit l.pos,scaled_convex l.pos,hz,l.time_pos i,⟨by unfold k; omega,l.S,by rw [hm]; exact l.steps⟩,?_⟩
  have hk : 0 < k := l.time_pos i
  have hw : 0 < (k:ℝ)*(k+1)*(k+2) := by positivity
  have ht : 14*‖(0:Plane)-z‖^3 ≤ l.room := by
    rw [zero_sub,norm_neg,room]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 3) (by norm_num)
  rw [div_lt_iff₀ hw,mul_comm (scaled _ _ _ _ - _)]
  refine (ht.trans_lt he).trans_le ?_
  unfold level
  rw [l.volume_eq,mul_assoc,mul_sub]
  change _ ≤ _ * (scaled _ _ _ (m.x k) - _)
  rw [hm,scaled]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) hw.le

variable {l : ℕ → Landing}

theorem Approximates.room_limit (a : Approximates l) :
    Tendsto (fun n => (l n).room) atTop (𝓝 14) := by
  simpa [room,div_eq_mul_inv] using
    ((a.origin.add (a.time.const_mul gate)).pow 3).const_mul 14

theorem Approximates.level_limit (a : Approximates l) (i : ℕ) :
    Tendsto (fun n => (l n).level i) atTop (𝓝 (27*object (point (run i)))) := by
  have hp := (a.trajectory i).1
  have ht := regular.continuous.continuousAt.tendsto.comp hp
  have hc := (atCoord 0).continuous.continuousAt.tendsto.comp hp
  have he := (a.volume_limit i).mul ((ht.add (a.slope.mul hc)).sub (a.slope.mul_const gate))
  simp only [zero_mul,add_zero,sub_zero] at he
  exact he

theorem Approximates.late (a : Approximates l) (B : ℕ) : ViolatedAt B := by
  obtain ⟨i,hi⟩ := run_exceeds
  have ht := a.time.eventually_lt_const (show (0:ℝ) < ((B:ℝ)+1)⁻¹ by positivity)
  obtain ⟨n,hh,hs,he⟩ := (ht.and ((a.slope.eventually_lt_const margin_pos).and
    (a.room_limit.eventually_lt (a.level_limit i) hi))).exists
  have hB : (B:ℝ)+1 < (l n).J :=
    (inv_lt_inv₀ (l n).pos (by positivity)).mp hh
  have hB' : (B:ℝ) ≤ (l n).M := by
    rw [(l n).clock]
    linarith only [hB,(l n).pos]
  exact (l n).violation i (by exact_mod_cast hB') hs.le he

theorem Approximates.violation (a : Approximates l) : ViolatedAt 1 := a.late 1

end Landing

end Profile

end AcceleratedCubic.Excursion
