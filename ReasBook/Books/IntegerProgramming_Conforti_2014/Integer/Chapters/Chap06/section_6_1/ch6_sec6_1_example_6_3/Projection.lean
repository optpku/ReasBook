/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_5.ch6_sec6_5_exercise_6_3

namespace Example63Projection
noncomputable section

def M := example_6_3_nonbasic_projection '' example_6_3_relaxation

lemma graph (x : Fin 6 → ℝ) (hx : x ∈ example_6_3_relaxation) :
    exercise_6_3_original_to_modular (example_6_3_original_projection x) =
      example_6_3_nonbasic_projection x := by
  obtain ⟨⟨a,b,c⟩,-,-⟩ := (example_6_3_relaxation_iff x).mp hx
  ext i; fin_cases i <;> simp [a,b,c]

lemma lower : M ⊆ exercise_6_3_modular_corner := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨⟨a,b,c⟩,hi,hn⟩ := (example_6_3_relaxation_iff x).mp hx
  refine ⟨hn,?_⟩
  have u : 0 ≤ x 3 := hn 0
  have v : 0 ≤ x 4 := hn 1
  have w : 0 ≤ x 5 := hn 2
  obtain ⟨k,hk⟩ := hi 2
  change x 2 = (k : ℝ) at hk
  change 2 ≤ x 3 + x 4 + x 5
  have le : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
  by_cases h : k ≤ 0
  · have g : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  have g : k = 1 := by omega
  rw [g,Int.cast_one] at hk
  obtain ⟨z,hz⟩ := hi 0
  change x 0 = (z : ℝ) at hz
  have e : 2*z = 1 := by exact_mod_cast (show 2*(z : ℝ) = 1 by linarith)
  omega

lemma of_solution (a b c : ℤ) (u v w : ℝ)
    (hu : u = (b:ℝ) - c/2) (hv : v = 1-(a:ℝ)-c/2) (hw : w = 1+(a:ℝ)-b-c)
    (lu : 0 ≤ u) (lv : 0 ≤ v) (lw : 0 ≤ w) : ![u,v,w] ∈ M := by
  refine ⟨![(a:ℝ),b,c,u,v,w],?_,rfl⟩
  rw [example_6_3_relaxation_iff]
  refine ⟨⟨hu,hv,hw⟩,?_,?_⟩
  · intro i; fin_cases i
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩
  intro i; fin_cases i
  · exact lu
  · exact lv
  · exact lw

def axis (j : Fin 3) (t : ℝ) : Fin 3 → ℝ := Pi.single j t

lemma odd_axis (j : Fin 3) (t : ℕ) : axis j (2*(2*(t:ℝ)+1)) ∈ M := by
  fin_cases j
  · have h (v : ℝ) : axis 0 v = ![v,0,0] := by ext i; fin_cases i <;> simp [axis]
    erw [h]
    apply of_solution (1+t) (2+3*t) (-2*t) <;> push_cast <;> first | positivity | ring
  · have h (v : ℝ) : axis 1 v = ![0,v,0] := by ext i; fin_cases i <;> simp [axis]
    erw [h]
    apply of_solution (-1-3*t) (-t) (-2*t) <;> push_cast <;> first | positivity | ring
  · have h (v : ℝ) : axis 2 v = ![0,0,v] := by ext i; fin_cases i <;> simp [axis]
    erw [h]
    apply of_solution (1+t) (-t) (-2*t) <;> push_cast <;> first | positivity | ring

/-- Level 4 on the first axis is not itself a feasible modular point. -/
theorem axis_four_not_feasible : ![(4 : ℝ),0,0] ∉ M := by
  rintro ⟨x,hx,eq⟩
  obtain ⟨⟨a,b,c⟩,hi,-⟩ := (example_6_3_relaxation_iff x).mp hx
  have u : x 3 = 4 := congrFun eq 0
  have v : x 4 = 0 := congrFun eq 1
  have w : x 5 = 0 := congrFun eq 2
  obtain ⟨z,hz⟩ := hi 0
  change x 0 = (z : ℝ) at hz
  have e : 2*z = 3 := by exact_mod_cast (show 2*(z : ℝ) = 3 by linarith)
  omega

lemma axis_hull (j : Fin 3) (k : ℕ) (hk : 0 < k) : axis j (2*k) ∈ convexHull ℝ M := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have eq : axis j (2*((t+1 : ℕ) : ℝ)) =
      (1/2 : ℝ) • axis j (2*(2*((0 : ℕ) : ℝ)+1)) +
      (1/2 : ℝ) • axis j (2*(2*(t:ℝ)+1)) := by
    ext i; by_cases h : i = j <;> simp [axis,Pi.single_apply,h]; ring
  rw [eq]
  exact convex_convexHull ℝ M (subset_convexHull ℝ M (odd_axis j 0))
    (subset_convexHull ℝ M (odd_axis j t)) (by norm_num) (by norm_num) (by norm_num)

theorem nonbasic_corner :
    example_6_3_nonbasic_projection '' example_6_3_tableau_corner =
      exercise_6_3_modular_corner := by
  change example_6_3_nonbasic_projection '' convexHull ℝ example_6_3_relaxation = _
  rw [LinearMap.image_convexHull]
  change convexHull ℝ M = _
  apply Set.Subset.antisymm
  · apply convexHull_min lower
    rintro x ⟨h,hx⟩ y ⟨g,hy⟩ a b ha hb e
    refine ⟨fun i => add_nonneg (mul_nonneg ha (h i)) (mul_nonneg hb (g i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  rintro x ⟨hx,hs⟩
  obtain ⟨n,hn,l,r⟩ := exercise_6_3_exists_adjacentEvenLevels hs
  apply convexHull_min (Set.Subset.refl (convexHull ℝ M)) (convex_convexHull ℝ M)
  apply exercise_6_3_mem_convexHull_of_sumStrip hx hn l r
  · intro k hk
    convert axis_hull 0 k hk using 1
    ext i; fin_cases i <;> simp [axis]
  · intro k hk
    convert axis_hull 1 k hk using 1
    ext i; fin_cases i <;> simp [axis]
  intro k hk
  convert axis_hull 2 k hk using 1
  ext i; fin_cases i <;> simp [axis]

theorem original_corner :
    example_6_3_original_projection '' example_6_3_tableau_corner = example_6_3_corner := by
  have inj : Function.Injective exercise_6_3_original_to_modular := by
    intro x y eq
    have a := congrFun eq 0
    have b := congrFun eq 1
    have c := congrFun eq 2
    simp at a b c
    ext i; fin_cases i <;> simp <;> linarith
  have im : exercise_6_3_original_to_modular ''
      (example_6_3_original_projection '' example_6_3_relaxation) = M := by
    rw [Set.image_image]
    exact Set.image_congr (fun x hx => graph x hx)
  rw [exercise_6_3_original_corner_eq_preimage_modular_corner,← nonbasic_corner]
  change example_6_3_original_projection '' convexHull ℝ example_6_3_relaxation =
    _ ⁻¹' (example_6_3_nonbasic_projection '' convexHull ℝ example_6_3_relaxation)
  rw [LinearMap.image_convexHull,LinearMap.image_convexHull]
  change _ = _ ⁻¹' (convexHull ℝ M)
  rw [← im,← AffineMap.image_convexHull,Set.preimage_image_eq _ inj]

end
end Example63Projection
