/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.MinMax

open Filter Topology
noncomputable section
namespace BFGS.Sextic

abbrev Triple := ℝ × ℝ × ℝ
abbrev Path := ℕ → Triple

def Box (ε : ℝ) (x : Triple) : Prop :=
  |x.1| ≤ ε ∧ x.2.1 ∈ Set.Icc (0 : ℝ) (9 / 8) ∧ x.2.2 ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)

theorem dist_iff {x y : Triple} {r : ℝ} : dist x y ≤ r ↔
    |x.1 - y.1| ≤ r ∧ |x.2.1 - y.2.1| ≤ r ∧ |x.2.2 - y.2.2| ≤ r := by
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]

/-- Picard iteration with one uniform bound for all coordinates. -/
theorem picard {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (T : Path → Path)
    (into : ∀ X, (∀ j, Box ε (X j)) → ∀ j, Box ε (T X j))
    (half : ∀ X Y, (∀ j, Box ε (X j)) → (∀ j, Box ε (Y j)) →
      ∀ r : ℝ, (∀ j, dist (X j) (Y j) ≤ r) → ∀ j, dist (T X j) (T Y j) ≤ r / 2) :
    ∃ X, (∀ j, Box ε (X j)) ∧ T X = X := by
  let U : ℕ → Path := Nat.rec (motive := fun _ => Path) (fun _ => (0, 0, 1)) (fun _ X => T X)
  have hu (n j : ℕ) : Box ε (U n j) := by
    induction n generalizing j with
    | zero => change Box ε (0, 0, 1); norm_num [Box, hε.le]
    | succ n ih => exact into _ ih j
  have steps (n j : ℕ) : dist (U n j) (U (n + 1) j) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    induction n generalizing j with
    | zero =>
      obtain ⟨a, ⟨b, c⟩, d, e⟩ := hu 1 j
      rw [dist_iff]
      change |0 - (U 1 j).1| ≤ _ ∧ |0 - (U 1 j).2.1| ≤ _ ∧ |1 - (U 1 j).2.2| ≤ _
      rw [zero_sub, abs_neg]
      exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      exact half _ _ (hu n) (hu (n + 1)) _ ih j
  have conv (j : ℕ) : ∃ x, Tendsto (fun n => U n j) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num)
      (fun n => steps n j))
  choose X hx using conv
  have hv (j : ℕ) : Box ε (X j) := by
    refine ⟨le_of_tendsto (hx j).fst_nhds.abs (Eventually.of_forall fun n => (hu n j).1), ?_, ?_⟩
    · exact isClosed_Icc.mem_of_tendsto (hx j).snd_nhds.fst_nhds (Eventually.of_forall fun n => (hu n j).2.1)
    · exact isClosed_Icc.mem_of_tendsto (hx j).snd_nhds.snd_nhds (Eventually.of_forall fun n => (hu n j).2.2)
  refine ⟨X, hv, ?_⟩
  funext j
  have err (n j : ℕ) : dist (U n j) (X j) ≤ 2 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) :=
    dist_le_of_le_geometric_of_tendsto (1 / 2) 2 (by norm_num) (fun k => steps k j) (hx j) n
  have ht : Tendsto (fun n => U (n + 1) j) atTop (𝓝 (T X j)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hl := (((hg.const_mul 2).div_const (1 - 1 / 2)).div_const 2)
    simp only [mul_zero, zero_div] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => dist_nonneg)
      (fun n => half _ _ (hu n) hv _ (err n) j)
  exact tendsto_nhds_unique ht ((hx j).comp (tendsto_add_atTop_nat 1))

def ratio (x : Triple) := x.2.1 / x.2.2
def input (X : Path) (j : ℕ) : Triple := ((X j).1, (X (j + 1)).2)

/-- Input (a,t',z') and output (a',t,z). The sign is true at the plus indices. -/
structure Branches (ε : ℝ) where
  f : Bool → Triple → Triple
  into : ∀ b x, Box ε x → Box ε (f b x)
  large : ∀ x, Box ε x → 2 / 3 ≤ (f true x).2.1
  small : ∀ x, Box ε x → x.2.1 / 8 ≤ (f false x).2.1 ∧ (f false x).2.1 ≤ x.2.1 / 2
  lip : ∀ b x y, Box ε x → Box ε y →
    dist (f b x) (f b y) ≤ dist x y / 2 ∧ |ratio (f b x) - ratio (f b y)| ≤ dist x y / 2

def signAt (m : ℕ → ℕ) (j : ℕ) : Bool := by
  classical
  exact decide (j ∈ Set.range m)

@[simp] theorem sign_high (m : ℕ → ℕ) (i : ℕ) : signAt m (m i) = true := by
  classical
  exact decide_eq_true (show m i ∈ Set.range m from ⟨i, rfl⟩)

theorem sign_low {m : ℕ → ℕ} {j : ℕ} (h : j ∉ Set.range m) : signAt m j = false := by
  classical
  exact decide_eq_false h

variable {ε : ℝ} (B : Branches ε) (m : ℕ → ℕ)
def out (X : Path) (j : ℕ) := B.f (signAt m j) (input X j)

/-- The initial component is clipped while iterating. At the fixed point the
long initial run of minus signs makes this clipping inactive. -/
def updatePath (X : Path) : Path
  | 0 => (max (-ratio (out B m X 0)) (-ε), (out B m X 0).2)
  | j + 1 => ((out B m X j).1, (out B m X (j + 1)).2)

theorem input_box {X : Path} (h : ∀ j, Box ε (X j)) (j : ℕ) : Box ε (input X j) :=
  ⟨(h j).1, (h (j + 1)).2⟩

theorem Branches.fixed (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ X : Path, (∀ j, Box ε (X j)) ∧ updatePath B m X = X := by
  apply picard hε h1
  · intro X hX j
    have h (i : ℕ) : Box ε (out B m X i) := B.into _ _ (input_box hX i)
    cases j with
    | zero =>
      have hr : 0 ≤ ratio (out B m X 0) := div_nonneg (h 0).2.1.1
        (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (h 0).2.2.1)
      exact ⟨abs_le.mpr ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩, (h 0).2⟩
    | succ j => exact ⟨(h j).1, (h (j + 1)).2⟩
  · intro X Y hX hY r hr j
    have ho (k : ℕ) : dist (out B m X k) (out B m Y k) ≤ r / 2 ∧
        |ratio (out B m X k) - ratio (out B m Y k)| ≤ r / 2 := by
      have hi : dist (input X k) (input Y k) ≤ r :=
        dist_iff.mpr ⟨(dist_iff.mp (hr k)).1, (dist_iff.mp (hr (k + 1))).2⟩
      obtain ⟨u, v⟩ := B.lip (signAt m k) _ _ (input_box hX k) (input_box hY k)
      exact ⟨u.trans (by gcongr), v.trans (by gcongr)⟩
    rw [dist_iff]
    cases j with
    | zero =>
      refine ⟨(abs_max_sub_max_le_abs _ _ _).trans ?_, (dist_iff.mp (ho 0).1).2⟩
      rw [neg_sub_neg, abs_sub_comm]
      exact (ho 0).2
    | succ j => exact ⟨(dist_iff.mp (ho j).1).1, (dist_iff.mp (ho (j + 1)).1).2⟩

structure Orbit (B : Branches ε) (m : ℕ → ℕ) (X : Path) : Prop where
  box : ∀ j, Box ε (X j)
  start : (X 0).1 = -ratio (X 0)
  step : ∀ j, out B m X j = ((X (j + 1)).1, (X j).2)
  positive : ∀ j, 0 < (X j).2.1
  high : ∀ i, 2 / 3 ≤ (X (m i)).2.1
  low : ∀ j, j ∉ Set.range m → (X (j + 1)).2.1 / 8 ≤ (X j).2.1 ∧ (X j).2.1 ≤ (X (j + 1)).2.1 / 2

theorem Branches.orbit (hε : 0 < ε) (h1 : ε ≤ 1) (hm : StrictMono m)
    (hn : (1 / 2 : ℝ) ^ (m 0) * (9 / 8) ≤ ε * (3 / 4)) : ∃ X, Orbit B m X := by
  obtain ⟨X, hx, hf⟩ := B.fixed m hε h1
  have hy (j : ℕ) := congrFun hf j
  have hs (j : ℕ) : (out B m X j).2 = (X j).2 := by
    have e := congrArg Prod.snd (hy j)
    cases j <;> exact e
  have high (i : ℕ) : 2 / 3 ≤ (X (m i)).2.1 := by
    rw [← hs, out, sign_high]
    exact B.large _ (input_box hx _)
  have low (j : ℕ) (hj : j ∉ Set.range m) :
      (X (j + 1)).2.1 / 8 ≤ (X j).2.1 ∧ (X j).2.1 ≤ (X (j + 1)).2.1 / 2 := by
    rw [← hs j, out, sign_low hj]
    exact B.small _ (input_box hx j)
  have ht (d j : ℕ) (he : j + d = m 0) : (X j).2.1 ≤ (1 / 2 : ℝ) ^ d * (9 / 8) := by
    induction d generalizing j with
    | zero => simpa using (hx j).2.1.2
    | succ d ih =>
      have hno : j ∉ Set.range m := by
        rintro ⟨i, hi⟩
        have := hm.monotone (Nat.zero_le i)
        omega
      rw [pow_succ]
      linarith [(low j hno).2, ih (j + 1) (by omega)]
  have hpos (d j : ℕ) (he : j + d ∈ Set.range m) : 0 < (X j).2.1 := by
    induction d generalizing j with
    | zero =>
      rw [Nat.add_zero] at he
      obtain ⟨i, rfl⟩ := he
      linarith [high i]
    | succ d ih =>
      by_cases h : j ∈ Set.range m
      · obtain ⟨i, rfl⟩ := h
        linarith [high i]
      · have hp := ih (j + 1) (by rw [show j + 1 + d = j + (d + 1) by omega]; exact he)
        linarith [(low j h).1]
  refine ⟨X, hx, ?_, fun j => Prod.ext (by have e := congrArg Prod.fst (hy (j + 1)); exact e) (hs j), ?_, high, low⟩
  · have hz := (hx 0).2.2.1
    have hr : ratio (X 0) ≤ ε := (div_le_iff₀ (show 0 < (X 0).2.2 by linarith)).mpr
      ((ht _ 0 (Nat.zero_add _)).trans (hn.trans (mul_le_mul_of_nonneg_left hz hε.le)))
    have he : max (-ratio (out B m X 0)) (-ε) = (X 0).1 := congrArg Prod.fst (hy 0)
    have eq : ratio (out B m X 0) = ratio (X 0) := by unfold ratio; rw [hs]
    rwa [eq, max_eq_left (neg_le_neg hr), eq_comm] at he
  · intro j
    exact hpos (m j - j) j ⟨j, (Nat.add_sub_of_le (hm.id_le j)).symm⟩

end BFGS.Sextic
