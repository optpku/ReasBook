/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionTrace
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GridSize

/-! The bit length of the first successful level is polynomial. This
bounds the fields of every visited record, not the number of records. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial Columns AxisCost MomentBatch RationalGrid EncodingSize

theorem scalar_at (q : ℚ) (k : ℕ) (h : EncodingSize.rational q ≤ k) :
    q ∈ scalars (2 ^ k) := by
  rw [rational_eq] at h
  have hn : q.num.natAbs < 2 ^ k := Nat.size_le.mp (by omega)
  have hd : q.den < 2 ^ k := Nat.size_le.mp (by omega)
  have hp := q.den_pos
  refine List.mem_map.mpr ⟨(q.num,q.den-1), List.mem_product.mpr
    ⟨(BranchSearch.mem_interval _ _).mpr hn.le, List.mem_range.mpr (by omega)⟩,?_⟩
  change (q.num : ℚ) / ↑(q.den-1+1) = q
  rw [Nat.sub_add_cancel hp,Rat.num_div_den]

theorem vector_at (v : Fin n → ℚ) (k : ℕ) (h : rationalVector v ≤ k) :
    v ∈ vectors (scalars (2 ^ k)) n := by
  apply (vectors_mem _ _).mpr
  intro i
  apply scalar_at
  exact le_trans (Finset.single_le_sum (f := fun j => EncodingSize.rational (v j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

theorem matrix_at (M : Shape n) (k : ℕ) (h : rational_matrix_encoding_size M ≤ k) :
    M ∈ (vectors (vectors (scalars (2 ^ k)) n) n).map Matrix.of := by
  refine List.mem_map.mpr ⟨Matrix.of.symm M,(vectors_mem _ _).mpr ?_,Matrix.of.apply_symm_apply _⟩
  intro i
  apply vector_at
  exact le_trans (Finset.single_le_sum (f := fun j => rationalVector (M j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

theorem stop : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    (level A b hi hc).size ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := compact_size
  refine ⟨p + 1,?_⟩
  intro r d A b hi hc
  obtain ⟨D,a,z,_,he,hb⟩ := hp A b hi hc
  let k := p.eval (rational_linear_system_encoding_size A b)
  unfold MomentCode.size AxisInner.size rational_linear_system_encoding_size at hb
  have ht : (D⁻¹,D,a,z) ∈ trials r d (2 ^ k) := by
    unfold k rational_linear_system_encoding_size
    exact List.mem_product.mpr ⟨matrix_at _ _ (by omega),List.mem_product.mpr
      ⟨matrix_at _ _ (by omega),List.mem_product.mpr
        ⟨vector_at _ _ (by omega),vector_at _ _ (by omega)⟩⟩⟩
  have hh : hit A b (2 ^ k) = true := List.any_eq_true.mpr ⟨_,ht,he⟩
  have hs : level A b hi hc ≤ 2 ^ k := Nat.find_min' ((domain A b).mpr ⟨hi,hc⟩) hh
  rw [eval_add,eval_one]
  exact Nat.size_le.mpr (hs.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self k)))

end FlatnessBits.Precision
