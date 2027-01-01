/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.AnalyticLift
import ReasLib.Optimization.BFGS.BranchFixedPoint
import ReasLib.Optimization.BFGS.SexticBranches
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic

abbrev Params := ℝ × ℝ
def rect : Set Params := Set.Icc (0 : ℝ) (9 / 8) ×ˢ Set.Icc (3 / 4 : ℝ) (5 / 4)
theorem rect_compact : IsCompact rect := isCompact_Icc.prod isCompact_Icc

theorem uniform_box {P : Triple → Prop}
    (h : ∀ y ∈ rect, ∀ᶠ x in 𝓝 ((0 : ℝ), y), P x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, Box ε x → P x := by
  have hset : {x | P x} ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ rect := by
    apply rect_compact.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    exact h y hy
  obtain ⟨U, hU, V, hV, hs⟩ := Filter.mem_prod_iff.mp hset
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hε
  intro x hx
  exact hs ⟨hu (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hx.1.trans_lt hε),
    subset_of_mem_nhdsSet hV hx.2⟩

theorem box_convex (ε : ℝ) : Convex ℝ {x | Box ε x} := by
  have he : {x | Box ε x} = Set.Icc (-ε) ε ×ˢ rect := by
    ext x
    exact and_congr_left' abs_le
  rw [he]
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

def root (b : Bool) (s : ℝ) := if b then plus s else minus s

theorem root_eq (b : Bool) {s : ℝ} (h : s ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    6 * root b s * (1 - root b s) = s := by
  cases b
  · exact (roots h).1
  · exact (roots h).2.1

theorem root_bounds {s : ℝ} (h : s ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    0 ≤ minus s ∧ minus s ≤ 1 / 4 ∧ 3 / 4 ≤ plus s ∧ plus s ≤ 1 := by
  obtain ⟨h0, h1⟩ := h
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 2 * s / 3 by linarith)
  have hp := Real.sqrt_nonneg (1 - 2 * s / 3)
  have hu : Real.sqrt (1 - 2 * s / 3) ≤ 1 := by nlinarith
  have hl : 1 / 2 ≤ Real.sqrt (1 - 2 * s / 3) := by nlinarith
  unfold minus plus
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem jacobian (b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    3 ≤ |12 * root b s - 6| := by
  obtain ⟨a, c, d, e⟩ := root_bounds hs
  cases b <;> simp only [root, Bool.false_eq_true, if_false, if_true]
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

theorem root_lip (b : Bool) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (9 / 8))
    (ht : t ∈ Set.Icc (0 : ℝ) (9 / 8)) : |root b s - root b t| ≤ |s - t| / 3 := by
  have eq : s - t = (root b s - root b t) * (6 - 6 * (root b s + root b t)) := by
    linear_combination root_eq b ht - root_eq b hs
  have h : 3 ≤ |6 - 6 * (root b s + root b t)| := by
    obtain ⟨a, c, d, e⟩ := root_bounds hs
    obtain ⟨i, k, l, m⟩ := root_bounds ht
    cases b <;> simp only [root, Bool.false_eq_true, if_false, if_true]
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  rw [eq, abs_mul, le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem root_analytic (b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    ContDiffAt ℝ ω (root b) s := by
  have hu : 1 - 2 * s / 3 ≠ 0 := by linarith [hs.2]
  have h : ContDiffAt ℝ ω (fun t : ℝ => 1 - 2 * t / 3) s := by fun_prop
  have ha := h.sqrt hu
  cases b
  · exact (contDiffAt_const.sub ha).div_const 2
  · exact (contDiffAt_const.add ha).div_const 2

def SmallLip (f : Triple → ℝ) (ε : ℝ) :=
  ∀ x y, Box ε x → Box ε y → |f x - f y| ≤ dist x y / 6

theorem small_lip {g : Triple → ℝ} (ha : ∀ y ∈ rect, ContDiffAt ℝ ω g (0, y)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SmallLip (fun x => x.1 ^ 3 * g x) ε := by
  let f := fun x : Triple => x.1 ^ 3 * g x
  have aux (y : Params) (hy : y ∈ rect) : ∀ᶠ x in 𝓝 ((0 : ℝ), y),
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ 1 / 6 := by
    have hg := ha y hy
    have hc : ContDiffAt ℝ ω f (0, y) := by unfold f; fun_prop
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), y))).pow 3
    have hf : fderiv ℝ f (0, y) = 0 := by
      have h := (hd.mul (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
      change fderiv ℝ f (0, y) = _ at h
      rw [h]
      norm_num
    have hl := (hc.continuousAt_fderiv (by simp)).norm
    filter_upwards [hc.eventually (by simp), hl.eventually_le_const
      (show ‖fderiv ℝ f (0, y)‖ < 1 / 6 by rw [hf]; norm_num)] with x hx hb
    exact ⟨hx.differentiableAt (by simp), hb⟩
  filter_upwards [uniform_box aux] with ε he
  intro x y hx hy
  have h := (box_convex ε).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (he u hu).1) (fun u hu => (he u hu).2) hy hx
  change |f x - f y| ≤ _
  rw [Real.norm_eq_abs] at h
  rw [dist_eq_norm]
  linarith

end BFGS.Sextic
