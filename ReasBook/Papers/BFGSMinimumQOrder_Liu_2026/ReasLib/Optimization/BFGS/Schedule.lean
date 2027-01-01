/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.PairBounds
import Mathlib.Topology.Order.OrderClosed

open Filter Topology
noncomputable section
namespace BFGS.Sextic

def floorT (n : ℕ) : ℝ := (1 / 8) ^ n * (2 / 3)
def floorE (n : ℕ) : ℕ → ℝ
  | 0 => floorT n / 2
  | j + 1 => floorT n * floorE n j ^ 6 / 4

theorem floor_pos (n j : ℕ) : 0 < floorE n j := by
  have ht : 0 < floorT n := by unfold floorT; positivity
  induction j <;> rw [floorE] <;> positivity

variable {E t : ℕ → ℝ} {m : ℕ → ℕ}

theorem Pairs.floor_level (h : Pairs E t m) (i j : ℕ) (hj : j ≤ m i) :
    floorT (m i) ≤ t j := by
  have aux (d k : ℕ) (he : k + d = m i) : floorT d ≤ t k := by
    induction d generalizing k with
    | zero =>
      simp only [Nat.add_zero] at he
      simpa [floorT, he] using h.high i
    | succ d ih =>
      have := ih (k + 1) (by omega)
      unfold floorT at *
      rw [pow_succ]
      linarith [h.level_bound k]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      (Nat.sub_le (m i) j)) (by norm_num : (0 : ℝ) ≤ 2 / 3)) (aux (m i - j) j (by omega))

theorem Pairs.floor_error (h : Pairs E t m) (i j : ℕ) (hj : j ≤ m i + 1) :
    floorE (m i) j ≤ E (2 * j) := by
  induction j with
  | zero =>
    rw [floorE, Nat.mul_zero]
    exact le_trans (by gcongr; exact h.floor_level i 0 (Nat.zero_le _)) h.init
  | succ j ih =>
    rw [floorE, show 2 * (j + 1) = 2 * j + 2 by omega]
    refine le_trans ?_ (h.even_bounds j).1
    have := (h.level j).1
    have := floor_pos (m i) j
    gcongr
    · exact h.floor_level i j (by omega)
    · exact ih (by omega)

theorem Pairs.decay (h : Pairs E t m) (d j : ℕ)
    (hn : ∀ k, j ≤ k → k < j + d → k ∉ Set.range m) :
    t j ≤ (1 / 2 : ℝ) ^ d * (9 / 8) := by
  induction d generalizing j with
  | zero => simpa using (h.level j).2
  | succ d ih =>
    have ht := ih (j + 1) (fun k hk hl => hn k (by omega) (by omega))
    rw [pow_succ]
    linarith [(h.low j (hn j le_rfl (by omega))).2]

def Good (ω : ℝ → ℝ) (m : ℕ → ℕ) :=
  StrictMono m ∧ ∀ i, m i + 1 < m (i + 1) ∧
    ∀ s : ℝ, 0 < s → s ≤ 3 * (1 / 2 : ℝ) ^ (m (i + 1) - (m i + 1)) →
      ((i : ℝ) + 1) * ω s ≤ floorE (m i) (m i + 1) ^ 6 / 16

theorem schedule (N : ℕ) {ω : ℝ → ℝ} (hw : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ m, m 0 = N ∧ Good ω m := by
  have choose (i n : ℕ) : ∃ d : ℕ, 0 < d ∧
      ∀ s : ℝ, 0 < s → s ≤ 3 * (1 / 2 : ℝ) ^ d →
        ((i : ℝ) + 1) * ω s ≤ floorE n (n + 1) ^ 6 / 16 := by
    have hl := hw.const_mul ((i : ℝ) + 1)
    rw [mul_zero] at hl
    have := floor_pos n (n + 1)
    obtain ⟨a, ha, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hl.eventually_le_const (show 0 < floorE n (n + 1) ^ 6 / 16 by positivity))
    have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 3
    rw [mul_zero] at hd
    obtain ⟨d, h1, h2⟩ := ((eventually_gt_atTop 0).and (hd.eventually_lt_const ha)).exists
    exact ⟨d, h1, fun s hs hu => hb ⟨hs, hu.trans_lt h2⟩⟩
  choose d hd hg using choose
  let m := Nat.rec (motive := fun _ => ℕ) N (fun i n => n + 1 + d i n)
  have step (i : ℕ) : m (i + 1) = m i + 1 + d i (m i) := rfl
  have gap (i : ℕ) : m i + 1 < m (i + 1) := by rw [step]; exact Nat.lt_add_of_pos_right (hd i _)
  refine ⟨m, rfl, strictMono_nat_of_lt_succ (fun i => by have := gap i; omega), fun i => ⟨gap i, ?_⟩⟩
  rw [step, Nat.add_sub_cancel_left]
  exact hg i _

variable {ω : ℝ → ℝ}

theorem Pairs.both (h : Pairs E t m) (hm : Good ω m) (hw : ∀ s, 0 < s → 0 < ω s) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => E (s i + 1) / (E (s i) * ω (E (s i)))) atTop atTop ∧
      Tendsto (fun i => E (s i + 2) / (E (s i) ^ 4 * ω (E (s i)))) atTop atTop := by
  let s := fun i => 2 * (m i + 1) + 1
  have hs : StrictMono s := by
    intro a b hab
    have := hm.1 hab
    unfold s
    omega
  have aux (i : ℕ) :
      (i : ℝ) ≤ E (s i + 1) / (E (s i) * ω (E (s i))) ∧
      (i : ℝ) ≤ E (s i + 2) / (E (s i) ^ 4 * ω (E (s i))) := by
    let j := m i + 1
    obtain ⟨hgap, hw'⟩ := hm.2 i
    have hout (k : ℕ) (hk : j ≤ k) (hu : k < m (i + 1)) : k ∉ Set.range m := by
      rintro ⟨l, rfl⟩
      by_cases hl : l ≤ i
      · have := hm.1.monotone hl; unfold j at hk; omega
      · exact (not_lt.mpr (hm.1.monotone (show i + 1 ≤ l by omega))) hu
    have ht := h.decay (m (i + 1) - j) j (fun k hk hu => hout k hk (by unfold j at *; omega))
    have hp := h.positive (2 * j)
    have hq := h.positive (2 * j + 1)
    have hω := hw _ hq
    have h1 : E (2 * j) ≤ 1 := by linarith [(h.step (2 * j)).1]
    have hb : E (2 * j + 1) ≤ 3 * (1 / 2 : ℝ) ^ (m (i + 1) - j) := by
      have h3 : E (2 * j) ^ 3 ≤ 1 := pow_le_one₀ hp.le h1
      have := (h.level j).1
      linarith [(h.odd j).2, mul_le_mul_of_nonneg_left h3 this.le,
        pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (m (i + 1) - j)]
    have hsmall : (i : ℝ) * ω (E (2 * j + 1)) ≤ E (2 * j) ^ 6 / 16 := by
      have hf := pow_le_pow_left₀ (floor_pos (m i) j).le (h.floor_error i j le_rfl) 6
      linarith [hw' _ hq hb]
    have hlo := h.odd_lower j (hout j le_rfl hgap)
    have hhalf : (i : ℝ) * ω (E (2 * j + 1)) ≤ E (2 * j) ^ 3 / 2 := by
      linarith [pow_le_pow_of_le_one hp.le h1 (by decide : 3 ≤ 6), pow_pos hp 3]
    change (i : ℝ) ≤ E (2 * j + 2) / (E (2 * j + 1) * ω (E (2 * j + 1))) ∧
      (i : ℝ) ≤ E (2 * j + 3) / (E (2 * j + 1) ^ 4 * ω (E (2 * j + 1)))
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith [(h.even j).1, mul_le_mul_of_nonneg_right hhalf hq.le]
    · rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hsmall (pow_nonneg hq.le 4)]
  exact ⟨s, hs, tendsto_atTop_mono (fun i => (aux i).1) tendsto_natCast_atTop_atTop,
    tendsto_atTop_mono (fun i => (aux i).2) tendsto_natCast_atTop_atTop⟩

end BFGS.Sextic
