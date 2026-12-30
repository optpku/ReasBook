/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OutputExact

/-! Conforti, Cornuéjols, Zambelli, Theorem 9.6 (pp. 354–358).
The elapsed bit count is the second component returned by the interpreter.
The bound and the executable code precede the quantification over dimension. -/

namespace FlatnessBits.PrintedOutput
open Conforti96 PrintedHistory PrintedTermination AxisCost Stream
variable {d : ℕ}

theorem reduced_iff_stable {B : Frame d} :
    IsReducedBasis B ↔ FlatnessTransference.PrintedReduced B := by
  exact ⟨fun h => ⟨h.1, condition_ii_stable h.2⟩,
    fun h => ⟨h.condition_i, stable_condition_ii h.stable⟩⟩

theorem textbook_accepted (B : RationalBasis d) :
    IsReducedBasis (returned B).basis := by
  rw [returned_basis, reduced_iff_stable]
  exact PrintedTermination.reduced B

/-- Read the elapsed steps of a successful execution, without a failure default. -/
def elapsed (g : BitRoutine) (B : RationalBasis d)
    (h : (IndexedCode.compute g (data B.basisMatrix)).isSome) : ℕ :=
  ((IndexedCode.compute g (data B.basisMatrix)).get h).2

theorem elapsed_eq {g : BitRoutine} {B : RationalBasis d} {t : ℕ}
    (h : (IndexedCode.compute g (data B.basisMatrix)).isSome)
    (ht : Trace g (data B.basisMatrix) (data (returned B).basisMatrix) t) :
    elapsed g B h = t := by
  simp [elapsed, ht.1]

/-- Termination, actual return value and cost of the same program on every rational basis. -/
theorem certified :
    ∃ (g : BitRoutine) (a f : Polynomial ℕ) (A : ∀ n, LovaszBasisReductionAlgorithm n),
      ∀ {n : ℕ} (B : RationalBasis n),
        (A n).basisAt B = basisAt B ∧
        (A n).terminationIndex B = index B ∧
        0 < (A n).terminationIndex B ∧
        (A n).terminationIndex B ≤ a.eval B.encodingSize ∧
        (∀ j, 0 < j → (IsReducedBasis ((A n).basisAt B j) ↔ (A n).terminationIndex B ≤ j)) ∧
        (A n).basisAt B ((A n).terminationIndex B) = (returned B).basis ∧
        Trace g (data B.basisMatrix) (data (returned B).basisMatrix) ((A n).bitOperationCount B) ∧
        (data B.basisMatrix).length + (A n).bitOperationCount B +
          (data (returned B).basisMatrix).length ≤ f.eval B.encodingSize := by
  obtain ⟨g, a, f, h⟩ := textbook
  have ok {n : ℕ} (B : RationalBasis n) :
      (IndexedCode.compute g (data B.basisMatrix)).isSome := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h B
    rw [ht.1]
    rfl
  have paid {n : ℕ} (B : RationalBasis n) :
      Trace g (data B.basisMatrix) (data (returned B).basisMatrix) (elapsed g B (ok B)) ∧
      (data B.basisMatrix).length + elapsed g B (ok B) +
        (data (returned B).basisMatrix).length ≤ f.eval B.encodingSize := by
    obtain ⟨_,_,_,_,_,_,_,_,_,t,ht,hl,_⟩ := h B
    rw [elapsed_eq (ok B) ht]
    exact ⟨ht,hl⟩
  let A : ∀ n, LovaszBasisReductionAlgorithm n := fun n => {
    basisAt := basisAt
    terminationIndex := index
    bitOperationCount := fun B => elapsed g B (ok B)
    starts_from_input := starts
    preserves_lattice := preserves
    size_reduction := sized
    termination_condition_i := fun B => sized B _ (positive B)
    termination_condition_ii := fun B =>
      stable_condition_ii ((stable_iff B _ (positive B)).mpr le_rfl)
    polynomial_iteration_bound := ⟨a,fun B => (h B).2.1⟩
    polynomial_bit_bound := ⟨f,fun B => by
      have hb := (paid B).2
      omega⟩ }
  refine ⟨g, a, f, A, ?_⟩
  intro n B
  refine ⟨rfl,rfl,positive B,(h B).2.1,?_,(returned_basis B).symm,paid B⟩
  intro j hj
  change IsReducedBasis (basisAt B j) ↔ index B ≤ j
  exact ⟨fun hr => (stable_iff B j hj).mp (condition_ii_stable hr.2),
    fun hl => ⟨sized B j hj, stable_condition_ii ((stable_iff B j hj).mpr hl)⟩⟩

end FlatnessBits.PrintedOutput

/-- Theorem 9.6 with the stopping inequality of (9.4)(ii). -/
theorem ch9_sec9_1_1_theorem_9_6 (n : ℕ) :
    Nonempty (LovaszBasisReductionAlgorithm n) := by
  obtain ⟨_,_,_,A,_⟩ := FlatnessBits.PrintedOutput.certified
  exact ⟨A n⟩
