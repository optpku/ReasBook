/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordFixed
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RowGraph
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DomainTest

/-! Detect a fixed row by projecting onto the original rational row.
Clearing denominators is unnecessary for this decision. In particular,
the program does not compute the LCM used in the reference selector. -/
namespace FlatnessBits.WordRows
open Polynomial

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def flag (i : Fin m) := WordFixed.flag (A i) (RowGraph.extrema A b i)

def scan : Option (Option (Fin m) × ℕ) := do
  let (flags,t) ← FractionValue.tabulate m (fun i ↦ WordFixed.run (A i) (RowGraph.graph A b i))
  return ((List.finRange m).find? flags,t)

def cost := ∑ i, WordFixed.cost (A i) (RowGraph.graph A b i)

theorem execution :
    scan A b = some ((List.finRange m).find? (flag A b),cost A b) := by
  have h := FractionValue.tabulate_spec m (fun i ↦ WordFixed.run (A i) (RowGraph.graph A b i))
    (flag A b) (fun i ↦ WordFixed.cost (A i) (RowGraph.graph A b i))
    (fun i ↦ WordFixed.execution _ _)
  unfold scan
  rw [h]
  rfl

theorem entry_size (i : Fin m) (j : Fin n) :
    EncodingSize.rational (A i j) ≤ rational_linear_system_encoding_size A b := by
  have hv : EncodingSize.rational (A i j) ≤ EncodingSize.rationalVector (A i) :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (A i k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hv.trans (hr.trans (Nat.le_add_right _ _))

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    cost U v ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := WordFixed.polynomial d
  refine ⟨X*p,?_⟩
  intro r U v
  let x := rational_linear_system_encoding_size U v
  have h : r ≤ x := by
    have := vector_size_ge v
    unfold x rational_linear_system_encoding_size
    omega
  rw [eval_mul,eval_X]
  calc
    _ ≤ ∑ _ : Fin r, p.eval x :=
      Finset.sum_le_sum fun i _ ↦ hp _ _ x (entry_size U v i)
        (by rw [RowGraph.size]; omega) (RowGraph.fits U v i)
    _ = r * p.eval x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ h

section Positive
variable (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)

theorem fixed (i : Fin m) : BranchSearch.fixedRow U v i = true ↔
    common_denominator_scaled_vector (U i) ≠ 0 ∧
      ∃ l, Projection.extrema U v (common_denominator_scaled_vector (U i)) = some (l,l) := by
  unfold BranchSearch.fixedRow
  by_cases hz : common_denominator_scaled_vector (U i) = 0
  · simp [hz]
  cases he : Projection.extrema U v (common_denominator_scaled_vector (U i)) with
  | none => simp [hz,he]
  | some p =>
    obtain ⟨l,u⟩ := p
    simp [hz,he,eq_comm]

theorem scan_spec (hc : IsCompact (rational_matrix_polyhedron U v))
    (hne : (rational_matrix_polyhedron U v).Nonempty) :
    scan U v = some (BranchSearch.scan U v,cost U v) := by
  have hf : flag U v = BranchSearch.fixedRow U v := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [flag,WordFixed.flag_iff,RowGraph.fixed_iff U v i hc hne,
      ne_eq, RowGraph.zero_iff, fixed]
  rw [execution,hf]
  rfl

end Positive
end FlatnessBits.WordRows
