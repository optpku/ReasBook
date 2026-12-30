/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralOutput

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open EncodingSize
def clear (T : Space n ℚ) := ∏ i, (T i).den

theorem clear_bound (T : Space n ℚ) (s : ℕ) (ht : ∀ i, EncodingSize.rational (T i) ≤ s) :
    0 < clear T ∧ clear T ≤ 2 ^ (s * dim n) := by
  refine ⟨Finset.prod_pos fun i _ => (T i).den_pos,?_⟩
  calc
    _ ≤ ∏ _ : Index n, 2 ^ s := by
      apply Finset.prod_le_prod'
      intro i _
      have h := ht i
      rw [EncodingSize.rational_eq] at h
      exact (Nat.size_le.mp (show (T i).den.size ≤ s by omega)).le
    _ = _ := by simp [dim,pow_mul]

theorem clear_entry (T : Space n ℚ) (s : ℕ) (ht : ∀ i, EncodingSize.rational (T i) ≤ s)
    (i : Index n) :
    ∃ a : ℤ, (a : ℚ) = (clear T : ℚ) * T i ∧ a.natAbs ≤ 2 ^ (s * dim n + s) := by
  have hd : (T i).den ∣ clear T := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c,hc⟩ := hd
  refine ⟨(c : ℤ) * (T i).num,?_,?_⟩
  · rw [hc,Nat.cast_mul,mul_comm ((T i).den : ℚ),mul_assoc,Rat.den_mul_eq_num]
    push_cast
    rfl
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  have hu : c ≤ clear T := by rw [hc]; exact Nat.le_mul_of_pos_left c (T i).den_pos
  have he := ht i
  rw [EncodingSize.rational_eq] at he
  exact Nat.mul_le_mul (hu.trans (clear_bound T s ht).2)
    (Nat.size_le.mp (show (T i).num.natAbs.size ≤ s by omega)).le

end FlatnessBits.Central
