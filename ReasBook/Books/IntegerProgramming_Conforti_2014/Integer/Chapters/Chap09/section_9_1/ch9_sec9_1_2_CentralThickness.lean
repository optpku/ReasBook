/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralBox

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι]

theorem thickness {S : State ι} {w : ι → ℝ} {ρ : ℝ} (hp : 0 < ρ)
    (hb : Box S w ρ) (v : ι → ℝ) (j : ι) :
    |v j| * ρ ≤ rad (v ᵥ* realMat S.1) := by
  classical
  have h (a : ℝ) (ha : |a| ≤ ρ) (u : ι → ℝ) :
      u ⬝ᵥ w + u j * a - u ⬝ᵥ col S.2 ≤ rad (u ᵥ* realMat S.1) := by
    have he : ∀ i, |(w + (Pi.single j a : ι → ℝ) : ι → ℝ) i - w i| ≤ ρ := by
      intro i
      rw [Pi.add_apply,add_sub_cancel_left]
      by_cases hij : i = j
      · subst i
        rw [Pi.single_eq_same]
        exact ha
      · rw [Pi.single_eq_of_ne hij,abs_zero]
        exact hp.le
    simpa only [dotProduct_sub,dotProduct_add,dotProduct_single] using hb _ he u
  have g (a : ℝ) (ha : |a| ≤ ρ) : v j * a ≤ rad (v ᵥ* realMat S.1) := by
    have f := h (-a) (by rwa [abs_neg]) (-v)
    have hn : rad (-v ᵥ* realMat S.1) = rad (v ᵥ* realMat S.1) := by
      simp [Matrix.neg_vecMul,rad]
    rw [hn,neg_dotProduct,neg_dotProduct,Pi.neg_apply] at f
    linarith [h a ha v]
  rw [← abs_of_pos hp,← abs_mul]
  exact abs_le.mpr ⟨by linarith [g (-ρ) (by simp [abs_of_pos hp])],g ρ (abs_of_pos hp).le⟩

end FlatnessBits.Central
