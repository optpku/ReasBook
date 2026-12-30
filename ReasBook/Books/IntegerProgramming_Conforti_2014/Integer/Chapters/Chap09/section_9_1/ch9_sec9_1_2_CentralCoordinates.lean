/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralDeterminant

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem fraction (q : ℚ) (a d : ℤ) (hd : d ≠ 0) (he : q * d = a) :
    EncodingSize.rational q ≤ a.natAbs.size + d.natAbs.size + 1 := by
  have hq : Rat.divInt a d = q := by
    rw [Rat.divInt_eq_div,div_eq_iff (by exact_mod_cast hd : (d : ℚ) ≠ 0),he]
  obtain ⟨k,hk,hn,hd'⟩ := Rat.divInt_num_den (n' := q.num) (d' := q.den)
    (z' := q.den_nz) (c := q.reduced) hd hq
  have hp := Int.natAbs_pos.mpr hk
  have hu : q.num.natAbs ≤ a.natAbs := by
    rw [hn,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hp
  have hv : q.den ≤ d.natAbs := by
    rw [hd',Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hp
  rw [EncodingSize.rational_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.size_le_size hu) (Nat.size_le_size hv)) _

theorem vertex (D : Shape n) (y : Fin n → ℚ) (s : ℕ)
    (ht : ∀ i, EncodingSize.rational (pack D y i) ≤ s) (hd : IsUnit D.det) (j : Fin n) :
    EncodingSize.rational ((Checked.shapeInverse D *ᵥ y) j) ≤ 2 * detBits n s + 1 := by
  obtain ⟨d,he,hf⟩ := scaled _ _ ht D (fun i k => ⟨(i,some k),rfl⟩)
  obtain ⟨a,ha,hb⟩ := scaled _ _ ht (D.updateCol j y) (by
    intro i k
    by_cases hk : k = j
    · subst k
      exact ⟨(i,none),Matrix.updateCol_self⟩
    · exact ⟨(i,some k),Matrix.updateCol_ne hk⟩)
  have hp : 0 < (clear (pack D y) : ℚ) := by exact_mod_cast (clear_bound _ _ ht).1
  have hn : d ≠ 0 := by
    have hu : (d : ℚ) ≠ 0 := he.symm ▸ mul_ne_zero (pow_ne_zero n hp.ne') hd.ne_zero
    exact_mod_cast hu
  apply le_trans (fraction _ a d hn ?_) (by omega)
  rw [he,ha,mul_left_comm,CramerIdentity.entry D y j hd]

end FlatnessBits.Central
