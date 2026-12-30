/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedWords

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

variable [DecidableEq ι]

theorem path_bound (b : ℕ) (ask : (ι → ℚ) → (ι → ℚ)) (j q : ℕ) (S : State ι)
    (hs : bounded S (2 ^ q))
    (hw : ∀ i, EncodingSize.rational (S.2 i) ≤ width (Fintype.card ι) b q) :
    ∀ z ∈ path b ask j S, ∀ i, EncodingSize.rational (z i) ≤
      width (Fintype.card ι) b (q + j * (Fintype.card ι + 4)) := by
  induction j generalizing S q with
  | zero => simp [path]
  | succ j ih =>
    intro z hz i
    rw [path,List.mem_cons] at hz
    rcases hz with rfl | h
    · apply (hw i).trans
      unfold width
      omega
    · have ht := ih _ _ (step_bound b S (ask S.2) hs)
        (width_step b q S (ask S.2) hs).2 _ h i
      rw [Nat.succ_mul,← add_assoc,add_right_comm]
      exact ht

open BallSpace

def pointWidth (n l : ℕ) :=
  width (dim n) (15 + l * 11) (radiusBits n l + count n l * (dim n + 4))

theorem point_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (l : ℕ) :
    ∀ z ∈ points A b l, ∀ i, EncodingSize.rational (z i) ≤ pointWidth n l := by
  have h := path_bound (15 + l * 11) (normalAt A b) (count n l) (radiusBits n l)
    _ (init_bound _) (by
      intro i
      change EncodingSize.rational 0 ≤ _
      rw [show EncodingSize.rational 0 = 2 by decide]
      unfold width
      omega)
  rw [dimension] at h
  exact h

end FlatnessBits.Rounded
