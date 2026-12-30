/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionFit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InitialBalls
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CertificateBound

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open EncodingSize
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def bits := InitialCenter.exponent A b + 2
noncomputable def cap := (2 : ℝ) ^ bits A b

theorem dims : (m : ℝ) ≤ cap A b ∧ (n : ℝ) + 2 ≤ cap A b := by
  have h := vector_size_ge b
  have h1 : m ≤ bits A b ∧ n + 2 ≤ bits A b := by
    unfold bits InitialCenter.exponent InitialCenter.width InitialCenter.base
      VertexBudget.size rational_linear_system_encoding_size
    omega
  have h2 : bits A b ≤ 2 ^ bits A b := Nat.lt_two_pow_self.le
  unfold cap
  exact ⟨by exact_mod_cast h1.1.trans h2, by exact_mod_cast h1.2.trans h2⟩

theorem input_abs (q : ℚ) (h : EncodingSize.rational q ≤ bits A b) :
    |(q : ℝ)| ≤ cap A b := by
  have ha : EncodingSize.rational |q| = EncodingSize.rational q := by
    rw [rational_eq,rational_eq]
    rcases le_total 0 q with hp|hp
    · rw [abs_of_nonneg hp]
    · simp [abs_of_nonpos hp]
  unfold cap
  exact_mod_cast DyadicSize.upper |q| (bits A b) (ha.le.trans h)

theorem inputs : (∀ i j, |(A i j : ℝ)| ≤ cap A b) ∧ (∀ i, |(b i : ℝ)| ≤ cap A b) := by
  have h (v : Fin n → ℚ) (j : Fin n) : EncodingSize.rational (v j) ≤ rationalVector v :=
    Finset.single_le_sum (f := fun k => EncodingSize.rational (v k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  constructor
  · intro i j
    apply input_abs
    have hi : rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k => rationalVector (A k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    apply ((h (A i) j).trans hi).trans
    unfold bits InitialCenter.exponent InitialCenter.width InitialCenter.base
      VertexBudget.size rational_linear_system_encoding_size
    omega
  · intro i
    apply input_abs
    have hi : EncodingSize.rational (b i) ≤ rationalVector b :=
      Finset.single_le_sum (f := fun k => EncodingSize.rational (b k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold bits InitialCenter.exponent InitialCenter.width InitialCenter.base
      VertexBudget.size rational_linear_system_encoding_size
    omega

theorem point (hc : IsCompact (rational_matrix_polyhedron A b)) (x : Fin n → ℝ)
    (hx : x ∈ rational_matrix_polyhedron A b) (i : Fin n) : |x i| ≤ cap A b := by
  apply (PointEncoding.coordinate A b hc i x hx).trans
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  unfold bits InitialCenter.exponent InitialCenter.width InitialCenter.base
  omega

end FlatnessBits.Precision
