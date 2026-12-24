/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4

universe u

open Filter Set
open scoped Topology

/-- Real-valued form of Ekeland's variational principle: a lower semicontinuous function that is
bounded below on a complete metric space has, below any point `y`, a point `z` that is a strict
minimizer after adding the penalty `c * dist x z`. -/
private theorem exists_ekeland_point_real {X : Type u} [MetricSpace X] [CompleteSpace X]
    {g : X → ℝ} (hg_lsc : LowerSemicontinuous g) {m : ℝ} (hg_bdd : ∀ x, m ≤ g x)
    {c : ℝ} (hc : 0 < c) (y : X) :
    ∃ z, g z + c * dist y z ≤ g y ∧ ∀ x, x ≠ z → g z < g x + c * dist x z := by
  -- `S u` is the set of points that improve on `u` even after paying `c` per unit of distance.
  let S : X → Set X := fun u ↦ {x | g x + c * dist u x ≤ g u}
  have hS_closed : ∀ u, IsClosed (S u) := fun u ↦
    (hg_lsc.add (continuous_const.mul
      (continuous_const.dist continuous_id)).lowerSemicontinuous).isClosed_preimage (g u)
  have hS_refl : ∀ u, u ∈ S u := fun u ↦ by simp [S]
  have hS_trans : ∀ {u v w : X}, v ∈ S u → w ∈ S v → w ∈ S u := by
    intro u v w hv hw
    have hv' : g v + c * dist u v ≤ g u := hv
    have hw' : g w + c * dist v w ≤ g v := hw
    change g w + c * dist u w ≤ g u
    nlinarith [dist_triangle u v w]
  -- Each `S u` contains an approximate minimizer of `g` on `S u`.
  have hnext : ∀ u, ∀ ε > 0, ∃ v ∈ S u, ∀ x ∈ S u, g v ≤ g x + ε := by
    intro u ε hε
    have hbdd : BddBelow (g '' S u) := ⟨m, by rintro _ ⟨x, -, rfl⟩; exact hg_bdd x⟩
    have hne : (g '' S u).Nonempty := Set.Nonempty.image g ⟨u, hS_refl u⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
    exact ⟨v, hv, fun x hx ↦ by linarith [csInf_le hbdd ⟨x, hx, rfl⟩]⟩
  choose! next hnext_mem hnext_min using hnext
  -- Iterate from `y`, with tolerances `1 / (n + 1)`.
  let v : ℕ → X := fun n ↦ Nat.rec y (fun n u ↦ next u (1 / ((n : ℝ) + 1))) n
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  have hmem : ∀ n, v (n + 1) ∈ S (v n) := fun n ↦ hnext_mem _ _ (hpos n)
  have hchain : ∀ {n k : ℕ}, n ≤ k → v k ∈ S (v n) := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact hS_refl _
    | succ k _ ih => exact hS_trans ih (hmem k)
  -- The sets `S (v (n + 1))` shrink, because `v (n + 1)` almost minimizes `g` on `S (v n)`.
  have hclose : ∀ n, ∀ x ∈ S (v (n + 1)), dist (v (n + 1)) x ≤ 1 / ((n : ℝ) + 1) / c := by
    intro n x hx
    have hmin : g (v (n + 1)) ≤ g x + 1 / ((n : ℝ) + 1) :=
      hnext_min _ _ (hpos n) x (hS_trans (hmem n) hx)
    have hx' : g x + c * dist (v (n + 1)) x ≤ g (v (n + 1)) := hx
    rw [le_div_iff₀ hc]
    linarith
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) / c) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const c
  -- Hence the iterates converge, and the limit lies in every `S (v n)`.
  have hcauchy : CauchySeq fun n ↦ v (n + 1) :=
    cauchySeq_of_le_tendsto_0' _
      (fun n k hnk ↦ hclose n _ (hchain (Nat.succ_le_succ hnk))) hzero
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : ∀ n, z ∈ S (v n) := fun n ↦
    (hS_closed (v n)).mem_of_tendsto hz
      (eventually_atTop.2 ⟨n, fun k hk ↦ hchain (hk.trans (Nat.le_succ k))⟩)
  refine ⟨z, hz_mem 0, fun x hxz ↦ ?_⟩
  -- A point that improves on `z` lies in every `S (v n)`, so it is a limit of the iterates too.
  by_contra hx
  have hx_mem : x ∈ S z := by
    change g x + c * dist z x ≤ g z
    rw [dist_comm]
    exact not_lt.1 hx
  refine hxz (tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) hz)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ hclose n x (hS_trans (hz_mem (n + 1)) hx_mem)) hzero

/-- Theorem 1.46 (Ekeland): on a complete metric space, a proper lower semicontinuous
extended-real-valued function that is bounded below satisfies Ekeland's variational principle.
If `y ∈ ERealFunction.dom f` and `f y ≤ α + inf f(X)` with `α > 0` and `β > 0`, then there
exists `z` such that
`f z + (α / β) d(y, z) ≤ f y`, `d(y, z) ≤ β`, and
`f z < f x + (α / β) d(x, z)` for every `x ≠ z`. -/
-- Proof sketch: follow the textbook construction of the inductive minimizing sequence
-- `x₀ = y`, `xₙ₊₁ ∈ Cₙ`; use the descent inequality along the sequence to prove it is Cauchy,
-- pass to the limit `z` by completeness, apply lower semicontinuity to obtain the first
-- inequality, deduce the distance bound from the approximate minimality of `y`, and then prove
-- the strict variational inequality by contradiction using the nested sets `Cₙ`.
theorem exists_ekeland_variational_point {X : Type u} [MetricSpace X] [CompleteSpace X]
    (f : X → EReal) (hf_proper : ERealFunction.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_bddBelow : BddBelow (Set.range f)) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {y : X}
    (hy : y ∈ ERealFunction.dom f) (hy_approx : f y ≤ (α : EReal) + sInf (Set.range f)) :
    ∃ z : X,
      f z + ((α / β) * dist y z : ℝ) ≤ f y ∧
        dist y z ≤ β ∧
          ∀ ⦃x : X⦄, x ≠ z → f z < f x + ((α / β) * dist x z : ℝ) := by
  -- The infimum of `f` is a real number `m`.
  have hy_top : f y ≠ ⊤ := (ERealFunction.mem_dom_iff_ne_top f y).1 hy
  have hinf_le : ∀ x, sInf (Set.range f) ≤ f x := fun x ↦ sInf_le ⟨x, rfl⟩
  have hinf_bot : sInf (Set.range f) ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.add_bot, le_bot_iff] at hy_approx
    exact hf_proper.1 y hy_approx
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) = sInf (Set.range f) :=
    ⟨_, EReal.coe_toReal (ne_top_of_le_ne_top hy_top (hinf_le y)) hinf_bot⟩
  -- On the closed set `{x | f x ≤ f y}` the function is real-valued; apply the real version there.
  haveI : CompleteSpace {x : X | f x ≤ f y} :=
    (hf_lsc.isClosed_preimage (f y)).completeSpace_coe
  let g : {x : X | f x ≤ f y} → ℝ := fun x ↦ (f x).toReal
  have hg : ∀ x, (g x : EReal) = f x := fun x ↦
    EReal.coe_toReal (ne_top_of_le_ne_top hy_top x.2) (hf_proper.1 x)
  have hg_lsc : LowerSemicontinuous g := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun t ↦ ?_
    have hpre : g ⁻¹' Iic t = (↑) ⁻¹' (f ⁻¹' Iic (t : EReal)) := by
      ext x
      rw [mem_preimage, mem_Iic, mem_preimage, mem_preimage, mem_Iic, ← hg, EReal.coe_le_coe_iff]
    rw [hpre]
    exact (hf_lsc.isClosed_preimage _).preimage continuous_subtype_val
  have hg_bdd : ∀ x, m ≤ g x := fun x ↦ by
    rw [← EReal.coe_le_coe_iff, hg, hm]
    exact hinf_le x
  obtain ⟨⟨z, hzy⟩, hz, hz_min⟩ :=
    exists_ekeland_point_real hg_lsc hg_bdd (div_pos hα hβ) ⟨y, le_refl (f y)⟩
  have hz' : g ⟨z, hzy⟩ + α / β * dist y z ≤ g ⟨y, le_refl (f y)⟩ := hz
  refine ⟨z, ?_, ?_, fun x hxz ↦ ?_⟩
  · have hcoe := EReal.coe_le_coe_iff.2 hz'
    rw [EReal.coe_add, hg, hg] at hcoe
    exact hcoe
  · -- `f y ≤ α + m ≤ α + f z`, so the penalty paid from `y` to `z` is at most `α`.
    have hy_real : g ⟨y, le_refl (f y)⟩ ≤ α + m := by
      rw [← EReal.coe_le_coe_iff, hg, EReal.coe_add, hm]
      exact hy_approx
    have hpenalty : α / β * dist y z ≤ α := by linarith [hg_bdd ⟨z, hzy⟩]
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at hpenalty
    exact le_of_mul_le_mul_left hpenalty hα
  · by_cases hx : f x ≤ f y
    · have hcoe := EReal.coe_lt_coe_iff.2 (hz_min ⟨x, hx⟩ fun h ↦ hxz (congrArg Subtype.val h))
      rw [EReal.coe_add, hg, hg] at hcoe
      exact hcoe
    · exact (hzy.trans_lt (not_le.1 hx)).trans_le
        (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
