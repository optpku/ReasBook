/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList

/-! A common closed ball for convex sets containing the standard simplex.
The norm on the coordinate space is the supremum norm. -/
namespace FlatnessBits.UnitSimplex

variable {n : ℕ} {K : Set (Fin n → ℝ)}

theorem contains (hK : Convex ℝ K) (h0 : (0 : Fin n → ℝ) ∈ K)
    (he : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ K) :
    {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} ⊆ K := by
  rintro x ⟨hx,hs⟩
  let w : Fin (n + 1) → ℝ := Fin.cons (1 - ∑ i, x i) x
  let v : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 (fun i ↦ Pi.single i (1 : ℝ))
  have hw : ∀ i, 0 ≤ w i := Fin.forall_fin_succ.mpr ⟨sub_nonneg.mpr hs, hx⟩
  have hv : ∀ i, v i ∈ K := Fin.forall_fin_succ.mpr ⟨h0, he⟩
  have hw1 : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_succ]
    simp [w]
  have hx' : (∑ i, w i • v i) = x := by
    rw [Fin.sum_univ_succ]
    ext j
    simp [w, v, Finset.sum_apply, Pi.single_apply]
  rw [← hx']
  exact hK.sum_mem (fun i _ ↦ hw i) hw1 (fun i _ ↦ hv i)

noncomputable def radius (n : ℕ) : ℝ := 1 / (2 * ((n : ℝ) + 1))

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem closedBall_subset (hK : Convex ℝ K) (h0 : (0 : Fin n → ℝ) ∈ K)
    (he : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ K) :
    Metric.closedBall (fun _ : Fin n ↦ radius n) (radius n) ⊆ K := by
  refine Set.Subset.trans ?_ (contains hK h0 he)
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h (i : Fin n) : |x i - radius n| ≤ radius n := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x - fun _ ↦ radius n) i).trans hx
  refine ⟨fun i ↦ by linarith [(abs_le.mp (h i)).1], ?_⟩
  calc
    ∑ i, x i ≤ ∑ _i : Fin n, 2 * radius n :=
      Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (h i)).2]
    _ = (n : ℝ) * (2 * radius n) := by simp
    _ ≤ ((n : ℝ) + 1) * (2 * radius n) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (radius_pos n).le)
    _ = 1 := by
      unfold radius
      field_simp

theorem interior_mem (hK : Convex ℝ K) (h0 : (0 : Fin n → ℝ) ∈ K)
    (he : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ K) :
    (fun _ : Fin n ↦ radius n) ∈ interior K :=
  mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨_, radius_pos n, Metric.ball_subset_closedBall.trans (closedBall_subset hK h0 he)⟩)

end FlatnessBits.UnitSimplex
