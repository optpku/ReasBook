/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recovery

/-! A completeness result for finite witness search. The two constants
depend only on Corollary 4.37. The search radius has polynomial bit length,
but the number of candidates can be exponential. This is not a time bound. -/
namespace FlatnessBits.BranchSearch

variable {m n : ℕ}

theorem nat_majorant (p : Polynomial ℕ) :
    ∃ c k : ℕ, ∀ x : ℕ, p.eval x ≤ c * (x+1)^k := by
  induction p using Polynomial.induction_on' with
  | monomial k c =>
    refine ⟨c,k,fun x ↦ ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  | add p q hp hq =>
    obtain ⟨a,i,ha⟩ := hp
    obtain ⟨b,j,hb⟩ := hq
    refine ⟨a+b,i+j,fun x ↦ ?_⟩
    rw [Polynomial.eval_add,add_mul]
    exact Nat.add_le_add
      ((ha x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((hb x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

def interval (r : ℕ) : List ℤ :=
  (List.range (2*r+1)).map (fun i : ℕ ↦ (i : ℤ) - r)

theorem mem_interval (r : ℕ) (z : ℤ) : z ∈ interval r ↔ z.natAbs ≤ r := by
  simp only [interval, List.mem_map]
  constructor
  · rintro ⟨i, hi, hz⟩
    have hi2 := List.mem_range.mp hi
    omega
  · intro h
    exact ⟨(z + (r : ℤ)).toNat, List.mem_range.mpr (by omega), by omega⟩

def radius (c k n s : ℕ) : ℕ := 2 ^ (c * (n + s + 1)^k)

def finiteSearch (c k : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :=
  solve (enumerate A b (fun _ ↦ interval (radius c k n (rational_linear_system_encoding_size A b))))

theorem length_entry {j : ℕ} (v : Fin j → ℚ) (i : Fin j) :
    EncodingSize.rational (v i) ≤ EncodingSize.rationalVector v := by
  unfold EncodingSize.rationalVector
  exact Finset.single_le_sum (f := fun i ↦ EncodingSize.rational (v i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem finiteSearch_complete :
    ∃ c k : ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (∀ z, (finiteSearch c k A b).answer = some z →
        Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
      ((finiteSearch c k A b).answer = none ↔
        ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  obtain ⟨p,hp⟩ := rational_linear_inequality_system_has_small_integral_solution
  obtain ⟨c,k,hck⟩ := nat_majorant p
  refine ⟨c,k,?_⟩
  intro m n A b
  let s := rational_linear_system_encoding_size A b
  have hA (i : Fin m) (j : Fin n) : EncodingSize.rational (A i j) ≤ s := by
    have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun i ↦ EncodingSize.rationalVector (A i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact (length_entry (A i) j).trans (hr.trans (Nat.le_add_right _ _))
  have hb (i : Fin m) : EncodingSize.rational (b i) ≤ s :=
    (length_entry b i).trans (Nat.le_add_left _ _)
  unfold finiteSearch
  apply bounded_search
  intro hf
  obtain ⟨x,hx,hsize⟩ := hp A b s hA hb (contains_integral_point_iff.mp hf)
  refine ⟨x,hx,fun i ↦ (mem_interval _ _).mpr ?_⟩
  exact (natAbs_lt_twoPow_of_integerVectorEncoding_le (hsize.trans (hck (n+s))) i).le

end FlatnessBits.BranchSearch
