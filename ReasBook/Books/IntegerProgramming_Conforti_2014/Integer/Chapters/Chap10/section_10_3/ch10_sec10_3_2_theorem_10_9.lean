/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap05.section_5_4.ch5_sec5_4_definition_5_4_extra_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap10.section_10_3.ch10_sec10_3_2_lemma_10_8

recall coordinate_lift_project_hull_def

namespace MixedLovaszSchrijver
open scoped Matrix
variable {n d m : ℕ}

theorem convex_projected (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (k : Fin d) :
    Convex ℝ (projected A b k) := by
  rintro x ⟨u,hu,hu₁,hu₀⟩ z ⟨v,hv,hv₁,hv₀⟩ a c ha hc hac
  have mix {u v : Fin d → ℝ} {r s : ℝ} (h₁ : A *ᵥ u ≤ r • b) (h₂ : A *ᵥ v ≤ s • b) :
      A *ᵥ (a • u + c • v) ≤ (a*r+c*s) • b := by
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,add_smul,← smul_smul,← smul_smul]
    exact add_le_add (fun i => mul_le_mul_of_nonneg_left (h₁ i) ha)
      (fun i => mul_le_mul_of_nonneg_left (h₂ i) hc)
  refine ⟨a • u + c • v, by simp [hu,hv],mix hu₁ hv₁,?_⟩
  have ht := mix hu₀ hv₀
  rw [smul_sub, smul_sub, sub_add_sub_comm,
    show a * (1 - x k) + c * (1 - z k) = 1 - (a * x k + c * z k) by linarith] at ht
  exact ht

/-- Theorem 10.9. Identify the actual projection with the two-face hull. -/
theorem projected_eq_hull (h : n ≤ d) (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hb : polyhedron_le_set A b ⊆ prefix_unit_box h) (j : Fin n) :
    let k := Fin.castLE h j
    let P := polyhedron_le_set A b
    projected A b k = convexHull ℝ ((P ∩ {x | x k = 0}) ∪ (P ∩ {x | x k = 1})) := by
  intro k P
  apply Set.Subset.antisymm
  · intro x hx'
    have hx := projected_subset A b k hx'
    obtain ⟨u,hd,hu,hv⟩ := hx'
    obtain ⟨hl,hr⟩ := hb hx j
    have h₁ := (column_iff_mulVec_le A b ⟨x,hx⟩).mpr ⟨hl,hu⟩
    have h₀ := (column_iff_mulVec_le A b ⟨x,hx⟩).mpr ⟨sub_nonneg.mpr hr,hv⟩
    rcases h₁ with ⟨hp,y,hy,he⟩ | ⟨he,_⟩
    · rcases h₀ with ⟨hq,z,hz,hf⟩ | ⟨hf,_⟩
      · have hyk : y k = 1 := by
          apply mul_left_cancel₀ hp.ne'
          rw [mul_one]
          exact (congrFun he k).symm.trans hd
        have hzk : z k = 0 := by
          apply mul_left_cancel₀ hq.ne'
          rw [mul_zero]
          exact (congrFun hf k).symm.trans (sub_eq_zero.mpr hd.symm)
        have hsum : x k • y + (1 - x k) • z = x := by rw [← he,← hf,add_sub_cancel]
        rw [← hsum]
        have hc : Convex ℝ (convexHull ℝ ((P ∩ {x | x k = 0}) ∪ (P ∩ {x | x k = 1}))) :=
          convex_convexHull ℝ _
        refine hc (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) hp.le hq.le (by ring)
        · exact Or.inr ⟨hy,hyk⟩
        · exact Or.inl ⟨hz,hzk⟩
      · exact subset_convexHull ℝ _ (Or.inr ⟨hx,(sub_eq_zero.mp hf).symm⟩)
    · exact subset_convexHull ℝ _ (Or.inl ⟨hx,he⟩)
  · apply convexHull_min _ (convex_projected A b k)
    rintro x (⟨hx,hz⟩ | ⟨hx,ho⟩)
    · change x k = 0 at hz
      exact ⟨0,by simp [hz],by simp [hz],by simpa [hz] using (show A *ᵥ x ≤ b from hx)⟩
    · change x k = 1 at ho
      exact ⟨x,rfl,by simpa [ho] using (show A *ᵥ x ≤ b from hx),by simp [ho]⟩

end MixedLovaszSchrijver
