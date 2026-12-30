/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.LiftOracle

/-! Specialization of §7.26 Slack.penalty to the preserved box. Its
coefficient and positive rational gap estimates are unchanged. The only
geometric facts needed are the zero face and the slack bounds. -/
namespace Subtour723.PhaseI
open EncodingSize FixedQuery EllipsoidCut EllipsoidCut.Grid Homogeneous
open Slack (costVector valueWidth strong_penalty exponent)
open scoped Matrix
variable {n m : ℕ}

theorem penalty {k H : ℕ} (E : Edges n m) (hne : (poly E).Nonempty)
    {v : Fin k → Vec (m+1)} (e : body E = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ H) (c : Vec m) {y : Vec (m+1)}
    (hy : Optimizes (body E) (costVector c H) (.vertex y)) :
    y 0 = 0 ∧ Optimizes (poly E) c (.vertex (tail y)) := by
  let J := valueWidth (rationalVector c) H
  let a := realVec (costVector c H)
  let z := realVec y
  have hm (i) : realVec (v i) ∈ body E := by
    rw [e]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have hv (i) : |realVec c ⬝ᵥ rest (realVec (v i))| ≤ (2:ℝ)^J := by
    change |realVec c ⬝ᵥ realVec (tail (v i))| ≤ _
    rw [← cast_dot]
    exact abs_le_pow ((dot_bits _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((tail_bits _).trans (hw i)) _)) _))
  have lower : -(2:ℝ)^J ≤ a ⬝ᵥ z := by
    obtain ⟨x,hx⟩ := hne
    have hx' := (zero_mem E x).mpr hx
    apply le_trans _ (hy.2 _ hx')
    rw [Slack.score,Fin.cons_zero,mul_zero,zero_add]
    change (Fin.cons 0 x : EllipsoidCut.V (m+1)) ∈ {u | -(2:ℝ)^J ≤ realVec c ⬝ᵥ rest u}
    rw [e] at hx'
    refine convexHull_min ?_ ?_ hx'
    · rintro _ ⟨i,rfl⟩
      exact (abs_le.mp (hv i)).1
    · intro x hx y hy r s hr hs hrs
      change -(2:ℝ)^J ≤ realVec c ⬝ᵥ (r • rest x+s • rest y)
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      exact (show -(2:ℝ)^J = r*(-(2:ℝ)^J)+s*(-(2:ℝ)^J) by rw [← add_mul,hrs,one_mul]).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs))
  have tight : a ⬝ᵥ z + z 0 ≤ a ⬝ᵥ z := by
    have hy' := hy.1
    rw [e] at hy'
    change z ∈ {u : EllipsoidCut.V (m+1) | a ⬝ᵥ u+u 0 ≤ a ⬝ᵥ z}
    refine convexHull_min ?_ ?_ hy'
    · rintro _ ⟨i,rfl⟩
      change a ⬝ᵥ realVec (v i)+realVec (v i) 0 ≤ a ⬝ᵥ z
      have hh := ((local_iff E _).mp (hm i).1).1 0
      rcases hh.1.eq_or_lt with ht|ht
      · rw [← ht,add_zero]
        exact hy.2 _ (hm i)
      · have hb := strong_penalty (rationalVector c) H ((coord_bits _ 0).trans (hw i)) ht
        apply le_trans _ lower
        unfold a
        rw [Slack.score]
        change 4*(2:ℝ)^J ≤ _ * realVec (v i) 0 at hb
        linarith only [hb,hh.2,(abs_le.mp (hv i)).2,
          show 1 ≤ (2:ℝ)^J from one_le_pow₀ (by norm_num)]
    · intro x hx y hy r s hr hs hrs
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢
      linarith only [mul_le_mul_of_nonneg_left hx hr,mul_le_mul_of_nonneg_left hy hs,
        congrArg (fun t : ℝ => t*(a ⬝ᵥ z)) hrs]
  have hz : realVec y 0 = 0 := le_antisymm (by change z 0 ≤ 0; linarith only [tight])
    (((local_iff E _).mp hy.1.1).1 0).1
  refine ⟨by exact_mod_cast (show (y 0:ℝ) = 0 from hz),
    (zero_face E _ hz).mp hy.1,fun x hx => ?_⟩
  have h := hy.2 _ ((zero_mem E x).mpr hx)
  rw [Slack.score,Slack.score,hz,Fin.cons_zero,mul_zero,zero_add,zero_add,
    show rest (Fin.cons 0 x : Fin (m+1) → ℝ) = x by funext; simp [rest]] at h
  exact h

/-- Test the slack numerator. Only copy the tail and the value on success. -/
def recover (y : Vec (m+1)) (z : ℚ) : Axis.Result m × ℕ :=
  let w := 1+rational (y 0)
  if y 0 = 0 then (.finite (tail y) z,w+rationalVector (tail y)+rational z)
  else (.empty,w)

theorem recover_spec {k H : ℕ} (E : Edges n m)
    {v : Fin k → Vec (m+1)} (e : body E = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ H) (c : Vec m) {y : Vec (m+1)}
    (hy : Optimizes (body E) (costVector c H) (.vertex y)) :
    Axis.Correct (poly E) c (recover y (costVector c H ⬝ᵥ y)).1 := by
  unfold recover
  dsimp only
  split
  next h =>
    have hz : realVec y 0 = 0 := by simp [realVec,h]
    have ne : (poly E).Nonempty := ⟨_,(zero_face E _ hz).mp hy.1⟩
    exact ⟨(penalty E ne e hw c hy).2,Slack.erase_slack c h⟩
  next h =>
    exact Set.not_nonempty_iff_eq_empty.mp (fun hn => h (penalty E hn e hw c hy).1)

theorem recover_cost (y : Vec (m+1)) (z : ℚ) :
    (recover y z).2 ≤ 1 + (rationalVector y + rational z) := by
  rw [split_bits]
  simp only [recover]
  split <;> dsimp only <;> omega

end Subtour723.PhaseI
