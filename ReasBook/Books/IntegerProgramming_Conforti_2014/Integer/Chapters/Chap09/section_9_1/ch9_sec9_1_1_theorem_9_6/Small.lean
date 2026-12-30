/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_1_theorem_9_6
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! Conforti 9.6. The input is already reduced in dimensions zero and one.
In these dimensions the implementation reads and re-emits every matrix bit
and executes a final halt. Its reduction trace has no swaps. -/
namespace Conforti96.Small
open FlatnessBits FlatnessBits.Stream
variable {n : ℕ}

def copyQ : Block := copyBit ⊙ₛ copyNat ⊙ₛ copyNat

theorem copy_q (q : ℚ) : Reads copyQ (rational q) (rational q) :=
  (copy_bit _).seq ((copy_nat _).seq (copy_nat _))

def copyMatrix (n : ℕ) : Block :=
  copyNat ⊙ₛ copyNat ⊙ₛ repeatB (repeatB copyQ n) n

theorem copy_matrix (A : Matrix (Fin n) (Fin n) ℚ) :
    Reads (copyMatrix n) (data A) (data A) := by
  have row (v : Fin n → ℚ) : Reads (repeatB copyQ n) (rationals v) (rationals v) := by
    simpa [rationals] using mapReads copy_q (List.ofFn v)
  simpa [copyMatrix,data] using (copy_nat n).seq ((copy_nat n).seq
    (mapReads row (List.ofFn (fun i ↦ A i))))

def charge (B : RationalBasis n) : ℕ := 1 + (data B.basisMatrix).length + (data B.basisMatrix).length

theorem execute_copy (B : RationalBasis n) :
    run (program (copyMatrix n)) (data B.basisMatrix) (charge B) =
      some (data B.basisMatrix,charge B) := by
  simpa [charge] using (copy_matrix B.basisMatrix).exact_run []

theorem charge_exact (B : RationalBasis n) :
    charge B = 4 * B.encodingSize + 2 * n * n + 8 * n.size + 5 := by
  simp only [charge, data, List.length_append, natural_length, flat_length, rationals_length,
    RationalBasis.encodingSize, rational_matrix_encoding_size, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem charge_bound (B : RationalBasis n) : charge B ≤ 14 * B.encodingSize + 5 := by
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : n * n ≤ B.encodingSize := by
    calc
      n * n = ∑ _i : Fin n, n := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ vector_size_ge (B.basisMatrix i)
  have h' : n ≤ n*n := by nlinarith
  rw [charge_exact, Nat.mul_assoc 2]; omega

theorem condition_i (hn : n ≤ 1) (B : RationalBasis n) : basis_reduction_condition_i B.basis := by
  intro j k h
  omega

theorem condition_ii (hn : n ≤ 1) (B : RationalBasis n) : basis_reduction_condition_ii B.basis := by
  intro j
  have hj := j.isLt
  omega

noncomputable def algorithm (hn : n ≤ 1) : LovaszBasisReductionAlgorithm n where
  basisAt B _ := B.basis
  terminationIndex _ := 0
  bitOperationCount := charge
  starts_from_input _ := rfl
  preserves_lattice B _ := B.inputBasis_span
  size_reduction B _ _ := condition_i hn B
  termination_condition_i := condition_i hn
  termination_condition_ii := condition_ii hn
  polynomial_iteration_bound := ⟨0,fun _ ↦ Nat.zero_le _⟩
  polynomial_bit_bound := by
    refine ⟨Polynomial.C 14 * Polynomial.X + Polynomial.C 5, fun B ↦ ?_⟩
    simpa using charge_bound B

theorem measured (hn : n ≤ 1) (B : RationalBasis n) :
    let A := algorithm hn
    A.basisAt B (A.terminationIndex B) = B.basis ∧
    IsReducedBasis B.basis ∧
    run (program (copyMatrix n)) (data B.basisMatrix) (A.bitOperationCount B) =
      some (data B.basisMatrix,A.bitOperationCount B) ∧
    A.bitOperationCount B ≤ 14 * B.encodingSize + 5 :=
  ⟨rfl, (algorithm hn).reducedBasisAtTermination B, execute_copy B, charge_bound B⟩
end Conforti96.Small
