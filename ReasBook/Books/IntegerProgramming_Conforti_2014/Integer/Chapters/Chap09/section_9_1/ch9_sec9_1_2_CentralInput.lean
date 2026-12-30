/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralCoordinates

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open EncodingSize
def ceilingBits (n s : ℕ) := n * (2 * detBits n s + 1)

theorem ceiling_vertex (r : Fin n → Fin m) (hd : IsUnit (A.submatrix r id).det) :
    rationalVector (VertexTest.candidate A b r) ≤
      ceilingBits n (rational_linear_system_encoding_size A b) := by
  let s := rational_linear_system_encoding_size A b
  have he (i) : EncodingSize.rational (pack (A.submatrix r id) (b ∘ r) i) ≤ s := by
    rcases i with ⟨i,_|j⟩
    · have h : EncodingSize.rational (b (r i)) ≤ rationalVector b :=
        Finset.single_le_sum (f := fun k => EncodingSize.rational (b k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (r i))
      exact h.trans (Nat.le_add_left _ _)
    · have h : EncodingSize.rational (A (r i) j) ≤ rationalVector (A (r i)) :=
        Finset.single_le_sum (f := fun k => EncodingSize.rational (A (r i) k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h' : rationalVector (A (r i)) ≤ rational_matrix_encoding_size A :=
        Finset.single_le_sum (f := fun k => rationalVector (A k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (r i))
      exact (h.trans h').trans (Nat.le_add_right _ _)
  simpa [ceilingBits,s,VertexTest.candidate,rationalVector_eq_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => vertex _ _ s he hd j)

theorem peak_bound :
    PeakSize.peak (VertexList.points A b) ≤ ceilingBits n (rational_linear_system_encoding_size A b) := by
  have aux (xs : List (Fin n → ℚ)) (h : ∀ y ∈ xs, y ∈ VertexList.points A b) :
      PeakSize.peak xs ≤ ceilingBits n (rational_linear_system_encoding_size A b) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (h y List.mem_cons_self)
      have hu := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr).2).1
      rw [PeakSize.peak]
      exact max_le (ceiling_vertex A b r (isUnit_iff_ne_zero.mpr hu))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  exact aux _ (fun _ h => h)

def precision (n m s : ℕ) := 32 * (1 + (n + s) + ceilingBits n s) + m * n + 2

theorem enough : Precision.bits A b ≤ precision n m (rational_linear_system_encoding_size A b) := by
  unfold Precision.bits InitialCenter.exponent InitialCenter.width InitialCenter.base
    VertexBudget.size precision
  have h := peak_bound A b
  omega

end FlatnessBits.Central
