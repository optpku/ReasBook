/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap06.section_6_1.ch6_sec6_1_example_6_3.Projection

/-! Exercise 6.3. The congruences use continuous, nonnegative nonbasic variables.
The axis points of even positive levels belong only to the convex hull. -/
namespace Exercise63Modular

open Example63Projection
noncomputable section

def modOne (a b : ℝ) : Prop := ∃ z : ℤ, b - a = (z : ℝ)

/-- The three rows of (6.6) reduced modulo one as in (6.7). -/
def feasible : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧
    modOne ((-x 0 + 3*x 1 - x 2)/4) (1/2) ∧
    modOne ((-3*x 0 + x 1 + x 2)/4) (1/2) ∧
    modOne ((x 0 + x 1 + x 2)/2) 1}

theorem reformulation : feasible = M := by
  ext x
  constructor
  · rintro ⟨hn,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    have he : ![x 0,x 1,x 2] = x := by ext i; fin_cases i <;> rfl
    rw [← he]
    exact of_solution a b c _ _ _ (by linarith) (by linarith) (by linarith)
      (hn 0) (hn 1) (hn 2)
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨⟨hu,hv,hw⟩,hi,hn⟩ := (example_6_3_relaxation_iff y).mp hy
    obtain ⟨a,ha⟩ := hi 0
    obtain ⟨b,hb⟩ := hi 1
    obtain ⟨c,hc⟩ := hi 2
    change y 0 = (a : ℝ) at ha
    change y 1 = (b : ℝ) at hb
    change y 2 = (c : ℝ) at hc
    refine ⟨hn,⟨a,?_⟩,⟨b,?_⟩,⟨c,?_⟩⟩ <;> simp <;> linarith

/-- Each solution lies in one of the positive integral levels. -/
theorem level {x : Fin 3 → ℝ} (h : x ∈ feasible) :
    ∃ k : ℕ, 0 < k ∧ x ∈ exercise_6_3_simplex k := by
  obtain ⟨z,hz⟩ := h.2.2.2
  have hs := (lower (reformulation ▸ h : x ∈ M)).2
  change 2 ≤ x 0 + x 1 + x 2 at hs
  have hz0 : z ≤ 0 := by exact_mod_cast (show (z : ℝ) ≤ 0 by linarith)
  refine ⟨(1-z).toNat,by omega,h.1,?_⟩
  have he : (((1-z).toNat : ℕ) : ℝ) = 1 - (z : ℝ) := by
    exact_mod_cast (show ((1-z).toNat : ℤ) = 1-z by omega)
  linarith

/-- For any of the three axes the first congruence forces the level to be odd. -/
theorem axis_iff (j : Fin 3) (k : ℕ) : axis j (2*k) ∈ feasible ↔ Odd k := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.2.1
    have hs : axis j (2*k) 0 + axis j (2*k) 1 + axis j (2*k) 2 = 2*k := by
      fin_cases j <;> simp [axis]
    have hv : ∃ v : ℤ, axis j (2*k) 1 = (v : ℝ) := by
      refine ⟨if (1 : Fin 3) = j then 2*(k : ℤ) else 0,?_⟩
      by_cases hj : (1 : Fin 3) = j <;> simp [axis,Pi.single_apply,hj]
    obtain ⟨v,hv⟩ := hv
    have he : 1 + (k : ℤ) = 2*(z+v) := by
      exact_mod_cast (show 1 + (k : ℝ) = 2*((z : ℝ)+v) by linarith)
    exact ⟨k/2,by omega⟩
  · rintro ⟨t,rfl⟩
    rw [reformulation]
    push_cast
    exact odd_axis j t

theorem axis_in_hull (j : Fin 3) (k : ℕ) (hk : 0 < k) :
    axis j (2*k) ∈ convexHull ℝ feasible := by
  rw [reformulation]
  exact axis_hull j k hk

theorem corner : convexHull ℝ feasible = exercise_6_3_modular_corner := by
  rw [reformulation]
  have h := nonbasic_corner
  change example_6_3_nonbasic_projection '' convexHull ℝ example_6_3_relaxation = _ at h
  rw [LinearMap.image_convexHull] at h
  exact h

theorem original :
    example_6_3_original_projection '' example_6_3_tableau_corner =
      exercise_6_3_original_to_modular ⁻¹' convexHull ℝ feasible := by
  rw [corner,original_corner,exercise_6_3_original_corner_eq_preimage_modular_corner]

end
end Exercise63Modular
