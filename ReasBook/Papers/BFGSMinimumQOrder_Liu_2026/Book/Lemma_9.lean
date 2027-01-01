/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Lemma_8
import ReasLib.Optimization.BFGS.BranchFixedPoint
import ReasLib.Optimization.BFGS.Schedule

open Filter Topology QConvergence
open scoped EuclideanSpace
noncomputable section
namespace BFGS.Sextic

def weave (p q : ℕ → Space 2) (k : ℕ) :=
  if k % 2 = 0 then p (k / 2) else q (k / 2)

@[simp] theorem weave_even (p q : ℕ → Space 2) (j : ℕ) :
    weave p q (2 * j) = p j := by simp [weave]

@[simp] theorem weave_odd (p q : ℕ → Space 2) (j : ℕ) :
    weave p q (2 * j + 1) = q j := by
  unfold weave
  rw [if_neg (by omega), show (2 * j + 1) / 2 = j by omega]

theorem split_index (k : ℕ) : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := by
  exact ⟨k / 2, by omega⟩

structure Assembled (R C : ℝ) (m : ℕ → ℕ) (x : ℕ → Space 2) (t : ℕ → ℝ) : Prop where
  pairs : Pairs (fun k => ‖x k‖) t m
  inside : ‖x 0‖ < R
  geometry : Geometry sextic x ⊤
  ratio : ∀ j, t j = (gradient sextic (x (2 * j))) 1 / ((gradient sextic (x (2 * j))) 0) ^ 3
  err1 : ∀ j, Estimate C ‖x (2 * j)‖ ‖x (2 * j + 1)‖ (t j * ‖x (2 * j)‖ ^ 3)
  err2 : ∀ j, Estimate C ‖x (2 * j)‖ ‖x (2 * j + 2)‖ (‖x (2 * j + 1)‖ * ‖x (2 * j)‖ ^ 3)

variable {ε R C : ℝ} {B : Branches ε} {m : ℕ → ℕ} {X : Path}
  {p q : ℕ → Space 2}

def Links (C : ℝ) (X : Path) (p q : ℕ → Space 2) :=
  ∀ j, Link C (X j).1 (X j).2.1 (X j).2.2 (X (j + 1)).1 (X (j + 1)).2.1 (X (j + 1)).2.2
    (p j) (q j) (p (j + 1))

theorem Orbit.initial (h : Orbit B m X) :
    (X 0).1 ≠ 0 ∧ (X 0).2.1 ≤ 5 / 4 * |(X 0).1| ∧ (X 0).2.1 + (X 0).2.2 * (X 0).1 = 0 := by
  have hz := (h.box 0).2.2
  have hp : 0 < (X 0).2.2 := by linarith [hz.1]
  have ht := h.positive 0
  have he := h.start
  unfold ratio at he
  have ha : (X 0).1 < 0 := he.trans_lt (neg_neg_of_pos (div_pos ht hp))
  have eq : (X 0).2.1 + (X 0).2.2 * (X 0).1 = 0 := by
    rw [he, mul_neg, mul_div_cancel₀ _ hp.ne', add_neg_cancel]
  rw [abs_of_neg ha]
  exact ⟨ha.ne, by nlinarith [hz.2], eq⟩

theorem InverseData.links (D : InverseData ε) (h : Orbit D.toBranches m X) :
    ∃ q, Links D.C X (fun j => D.point (X j).1 (X j).2.1) q := by
  have aux (j : ℕ) := D.pair (signAt m j) _ _ _ (input_box h.box j) _ _ _ (h.step j)
  have hn (j : ℕ) : (X j).1 ≠ 0 := by
    induction j with
    | zero => exact h.initial.1
    | succ j ih => exact (aux j ih (h.positive j)).1
  choose q hq using fun j => (aux j (hn j) (h.positive j)).2
  exact ⟨q, hq⟩

theorem Links.nonzero (l : Links C X p q) (j : ℕ) :
    (X j).1 ≠ 0 → gradient sextic (p j) ≠ 0 := by
  intro ha hg
  exact ha ((l j).gx.symm.trans (by rw [hg]; rfl))

theorem Links.odd_ne (l : Links C X p q) (j : ℕ) : gradient sextic (q j) ≠ 0 := by
  obtain ⟨b, hb, he⟩ := (l j).odd
  rw [he]
  apply smul_ne_zero hb
  intro hz
  have hh := congrArg (fun w : Space 2 => w 1) hz
  simp [oddDir] at hh

theorem assemble (h : Orbit B m X) (l : Links C X p q) (hε : ε ≤ 1 / 8) (hr : 2 * ε < R) :
    Assembled R C m (weave p q) (fun j => (X j).2.1) := by
  have hn (j : ℕ) : (X j).1 ≠ 0 := by
    induction j with
    | zero => exact h.initial.1
    | succ j ih =>
      intro hz
      have eq := (l (j + 1)).size.2
      rw [hz, abs_zero, mul_zero] at eq
      have hp := lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (abs_pos.mpr ih)) (l j).size.1
      have ht := h.positive j
      have hq := lt_of_lt_of_le (by positivity : 0 < (X j).2.1 * ‖p j‖ ^ 3 / 2) (l j).err1.lower
      exact (not_lt.mpr eq) (lt_of_lt_of_le (by positivity) (l j).err2.lower)
  have he (j : ℕ) : weave p q (2 * j + 2) = p (j + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, weave_even]
  have hp0 := (l 0).size
  have hb := (h.box 0).1
  have pos (k : ℕ) : 0 < ‖weave p q k‖ := by
    obtain ⟨j, hk|hk⟩ := split_index k
    · rw [hk, weave_even]
      exact lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr (hn j))) (l j).size.1
    · rw [hk, weave_odd]
      exact norm_pos_iff.mpr (fun hz => l.odd_ne j (by rw [hz, stationary]))
  have pair : Pairs (fun k => ‖weave p q k‖) (fun j => (X j).2.1) m := by
    refine ⟨pos, ?_, ?_, fun j => ⟨h.positive j, (h.box j).2.1.2⟩, h.high, h.low, ?_, ?_⟩
    · change (X 0).2.1 / 2 ≤ ‖p 0‖
      linarith [hp0.1, h.initial.2.1, abs_nonneg (X 0).1]
    · change ‖p 0‖ ≤ 1 / 4
      linarith [hp0.2]
    · intro j
      rw [weave_even, weave_odd]
      exact ⟨(l j).err1.lower, by linarith [(l j).err1.upper]⟩
    · intro j
      rw [weave_even, weave_odd, he]
      exact ⟨(l j).err2.lower, by linarith [(l j).err2.upper]⟩
  refine ⟨pair, show ‖p 0‖ < R by linarith [hp0.2], ?_, ?_, ?_, ?_⟩
  · have hd : Module.finrank ℝ (Space 2) = 2 := by simp [Space]
    letI : Fact (Module.finrank ℝ (Space 2) = 2) := ⟨hd⟩
    have ha : StrictAnti (fun k => ‖weave p q k‖) := by
      apply strictAnti_nat_of_succ_lt
      intro k
      exact lt_of_le_of_lt (pair.step k).2 (half_lt_self (pos k))
    refine ⟨by simp [Space], fun i j hij => ha.injective (congrArg norm hij),
      fun _ => Submodule.mem_top, fun _ => Submodule.mem_top, ?_, ?_, ?_, ?_⟩
    · intro k
      obtain ⟨j, hk|hk⟩ := split_index k
      · rw [hk, weave_even]; exact l.nonzero j (hn j)
      · rw [hk, weave_odd]; exact l.odd_ne j
    · change q 0 - p 0 ∈ Submodule.span ℝ {gradient sextic (p 0)}
      apply Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero
        (l.odd_ne 0) (l.nonzero 0 (hn 0)) (l 0).comp1
      obtain ⟨b, _, hg⟩ := (l 0).odd
      rw [hg, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [oddDir, Fin.isValue, Matrix.cons_val_zero, (l 0).gx, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, (l 0).gy, mul_one, mul_eq_zero]
      right; linear_combination (X 0).1 ^ 3 * h.initial.2.2
    · intro k
      obtain ⟨j, hk|hk⟩ := split_index k
      · rw [hk, weave_even, weave_odd]; exact (l j).comp1
      · rw [hk, weave_odd, he]; exact (l j).comp2
    · intro k
      obtain ⟨j, hk|hk⟩ := split_index k
      · rw [hk, weave_even, weave_odd, he]; exact (l j).chord1
      · rw [hk, weave_odd, he, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, weave_odd]
        obtain ⟨b, _, hg⟩ := (l (j + 1)).odd
        rw [hg]
        exact Submodule.smul_mem _ b (l j).chord2
  · intro j
    rw [weave_even, (l j).gx, (l j).gy, mul_div_cancel_right₀ _ (pow_ne_zero _ (hn j))]
  · intro j; rw [weave_even, weave_odd]; exact (l j).err1
  · intro j; rw [weave_even, weave_odd, he]; exact (l j).err2

theorem lemma9 (hr : 0 < R) :
    ∃ (N : ℕ) (K : ℝ), ∀ m : ℕ → ℕ, StrictMono m → N ≤ m 0 →
      ∃ x t, Assembled R K m x t ∧ (∃ B α, BFGS.IsTrajectory sextic 1 x B α) ∧
        StrictAnti (fun j => ‖x j‖) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hs, hi, ⟨D⟩⟩ := local_branches R hr
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const (9 / 8)
  rw [zero_mul] at hg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually_le_const (show 0 < δ * (3 / 4) by positivity))
  refine ⟨N, D.C, ?_⟩
  intro m hm hn
  obtain ⟨X, hx⟩ := D.toBranches.orbit m hδ (by linarith) hm (hN _ hn)
  obtain ⟨q, hq⟩ := D.links hx
  have ha := assemble hx hq hs hi
  refine ⟨_, _, ha, ha.geometry.realize diff objective, ?_, ?_⟩
  · exact strictAnti_nat_of_succ_lt (fun k => lt_of_le_of_lt (ha.pairs.step k).2
      (half_lt_self (ha.pairs.positive k)))
  · rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_zero_right] using ha.pairs.zero

end BFGS.Sextic
