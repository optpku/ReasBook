/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.Levels

open Filter Topology Asymptotics
namespace BFGS.Levels
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
  {o : ℕ → Orientation ℝ V (Fin 2)} {g x : ℕ → V} {δ p : ℕ → ℝ}
  {η : ℝ} {ω : ℝ → ℝ} (h : Levels o g x δ p η ω) (he : η < 1 / 8)
include h

theorem cap (k : ℕ) : δ k ≤ η := h.init ▸ h.dec.antitone (Nat.zero_le k)

theorem lower (k : ℕ) : ‖g k‖ ≤ ‖x k‖ := by
  rw [(h.errors k).1]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by nlinarith))

theorem xpos (k : ℕ) : 0 < ‖x k‖ := (norm_pos_iff.mpr (h.nonzero k)).trans_le (h.lower k)

include he

theorem upper (k : ℕ) : ‖x k‖ ≤ 2 * ‖g k‖ := by
  rw [(h.errors k).1]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [h.cap k, h.pos k]⟩

theorem gap (k : ℕ) : ‖x (k + 1)‖ < ‖x k‖ / 4 := by
  have hd : |δ k - p k| ≤ η := by
    cases k with
    | zero => rw [h.zero, sub_zero, abs_of_pos (h.pos 0), h.init]
    | succ j =>
      rw [h.prev j, abs_of_neg (sub_neg.mpr (h.dec (Nat.lt_succ_self j)))]
      linarith [h.pos (j + 1), h.cap j]
  have hr := h.contraction k
  have hh : ‖g (k + 1)‖ / ‖g k‖ < 1 / 8 := by
    rw [hr]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by nlinarith))).trans_lt
      (hd.trans_lt he)
  have ht := (div_lt_iff₀ (norm_pos_iff.mpr (h.nonzero k))).mp hh
  linarith [h.upper he (k + 1), h.lower k]

theorem zero_limit : Tendsto (fun k => ‖x k‖) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (show (1 : ℝ) / 4 < 1 by norm_num)
  filter_upwards with k
  simp only [norm_norm]
  linarith [h.gap he k]

variable (hx : ‖x 0‖ < 1)
include hx

theorem below (k : ℕ) : ‖x k‖ < 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => linarith [h.gap he k]

theorem power (k : ℕ) (hk : 0 < k) : δ k ≤ ‖x k‖ ^ k := by
  by_cases hodd : k % 2 = 1
  · have hle : ‖g (k + 1)‖ ≤ ‖x k‖ := by linarith [h.lower (k + 1), h.gap he k, h.xpos k]
    calc
      _ ≤ ‖g (k + 1)‖ ^ (k + 1) := (h.odd k hodd).2
      _ ≤ ‖x k‖ ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hle _
      _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg _) (h.below he hx k).le (by omega)
  · obtain _|j := k
    · omega
    exact (h.dec (Nat.lt_succ_self j)).le.trans
      ((h.odd j (by omega)).2.trans (pow_le_pow_left₀ (norm_nonneg _) (h.lower (j + 1)) _))

theorem flat (m : ℝ) : δ =o[atTop] (fun k => ‖x k‖ ^ m) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_gt_atTop 0, (h.zero_limit he).eventually_le_const hc,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (m + 1))] with k hk ht hm
  simp only [Real.norm_eq_abs, abs_of_pos (h.pos k), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) m)]
  calc
    _ ≤ ‖x k‖ ^ k := h.power he hx k hk
    _ = ‖x k‖ ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ‖x k‖ ^ (m + 1) := Real.rpow_le_rpow_of_exponent_ge (h.xpos k) (h.below he hx k).le hm
    _ ≤ _ := by
      rw [Real.rpow_add_one (h.xpos k).ne', mul_comm]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem small : Tendsto δ atTop (𝓝 0) := by
  simpa using (h.flat he hx 0).tendsto_div_nhds_zero

theorem rates (hw : ∀ t, 0 < t → 0 < ω t) :
    Tendsto (fun k => ‖x (k + 1)‖ / ‖x k‖) atTop (𝓝 0) ∧
    UnboundedOften (fun k => ‖x (k + 1)‖ / (‖x k‖ * ω ‖x k‖)) ∧
    ∀ q : ℝ, 1 < q → (fun k => ‖x (k + 2)‖) =o[atTop] (fun k => ‖x k‖ ^ q) := by
  have hs := h.scalar (h.small he hx)
  refine ⟨hs.ratio_zero, hs.failure hw ?_, ?_⟩
  · rw [frequently_atTop]
    intro N
    let k := 2 * N + 2
    refine ⟨k, by unfold k; omega, h.even k (by unfold k; omega) (by unfold k; omega)
      _ (h.xpos _) (h.upper he _), ?_⟩
    rw [abs_of_pos (h.pos _), abs_of_pos (h.pos _)]
    simpa only [h.prev] using (h.odd (k + 1) (by unfold k; omega)).1.le
  · intro q hq
    simpa only [sub_add_cancel] using hs.two_step (sub_pos.mpr hq) (h.flat he hx (q - 1)).isBigO

end BFGS.Levels
