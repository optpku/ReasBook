/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueCost

/-! Maximizing with a height penalty selects the entire zero-height
optimal face. At height zero the returned vector is a genuine direction. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

open Slack (score valueWidth costVector exponent strong_penalty erase_slack)

lemma zero_slice (P : Set (V n)) (d : V n) :
    (Fin.cons 0 d : V (n+1)) ∈ sectionP P ↔ d ∈ Truncate.region (directions P) 0 := by
  simp [sectionP,Truncate.region,perspective,Fin.forall_fin_succ,
    show rest (Fin.cons 0 d : V (n+1)) = d by ext; simp [rest]]

theorem penalty {P : Set (V n)} {k H : ℕ} {v : Fin k → Vec (n+1)}
    (e : sectionP P = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ H) (c : Vec n) {y : Vec (n+1)}
    (hy : Optimizes (sectionP P) (costVector c H) (.vertex y)) :
    Axis.Correct (Truncate.region (directions P) 0) c (.finite (tail y) (costVector c H ⬝ᵥ y)) := by
  let J := valueWidth (rationalVector c) H
  let a := realVec (costVector c H)
  let z := realVec y
  have hm (i) : realVec (v i) ∈ sectionP P := by
    rw [e]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have hv (i) : |realVec c ⬝ᵥ rest (realVec (v i))| ≤ (2:ℝ)^J := by
    change |realVec c ⬝ᵥ realVec (tail (v i))| ≤ _
    rw [← cast_dot]
    exact abs_le_pow ((dot_bits _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((tail_bits _).trans (hw i)) _)) _))
  have lower : 0 ≤ a ⬝ᵥ z := by simpa using hy.2 _ (cone_zero P)
  have tight : a ⬝ᵥ z + z 0 ≤ a ⬝ᵥ z := by
    have hy' := hy.1
    rw [e] at hy'
    change z ∈ {u : V (n+1) | a ⬝ᵥ u+u 0 ≤ a ⬝ᵥ z}
    refine convexHull_min ?_ ?_ hy'
    · rintro _ ⟨i,rfl⟩
      change a ⬝ᵥ realVec (v i)+realVec (v i) 0 ≤ a ⬝ᵥ z
      rcases (hm i).1.1.eq_or_lt with ht|ht
      · rw [← ht,add_zero]
        exact hy.2 _ (hm i)
      · have hb := strong_penalty (rationalVector c) H ((coord_bits _ 0).trans (hw i)) ht
        apply le_trans _ lower
        unfold a
        rw [Slack.score]
        have hh : realVec (v i) 0 ≤ 2 := by simpa using (le_abs_self _).trans ((hm i).2 0)
        change 4*(2:ℝ)^J ≤ _ * realVec (v i) 0 at hb
        linarith only [hb,hh,(abs_le.mp (hv i)).2,
          show 1 ≤ (2:ℝ)^J from one_le_pow₀ (by norm_num)]
    · intro x hx y hy r s hr hs hrs
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢
      linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
        congrArg (fun t : ℝ => t*(a ⬝ᵥ z)) hrs]
  have hz : realVec y 0 = 0 := le_antisymm (by change z 0 ≤ 0; linarith only [tight]) hy.1.1.1
  refine ⟨⟨⟨hy.1.1.2.1 hz,fun i => hy.1.2 i.succ⟩,fun x hx => ?_⟩,
    erase_slack c (by exact_mod_cast (show (y 0:ℝ) = 0 from hz))⟩
  have h := hy.2 _ ((zero_slice P x).mpr hx)
  rw [Slack.score,Slack.score,hz,Fin.cons_zero,mul_zero,zero_add,zero_add,
    show rest (Fin.cons 0 x : V (n+1)) = x by funext; simp [rest]] at h
  exact h

end EllipsoidCut.Grid.Opaque
