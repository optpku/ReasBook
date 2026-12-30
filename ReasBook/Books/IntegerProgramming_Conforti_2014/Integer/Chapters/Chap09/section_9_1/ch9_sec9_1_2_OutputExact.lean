/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OutputEncoding

namespace FlatnessBits.PrintedOutput
open Conforti96 Binary Stream PrintedHistory PrintedTermination AxisCost
open Polynomial IntegerTable.Passes
variable {n : ℕ}

/-- Typed result of the existing execution, independent of a choice of decoding. -/
def returned (B : RationalBasis n) :=
  BasisCheck.result B (matrixAt B (index B)) (valid B (index B))

theorem returned_basis (B : RationalBasis n) :
    (returned B).basis = basisAt B (index B) :=
  BasisCheck.same_basis B _ _

theorem returned_data (B : RationalBasis n) :
    data (returned B).basisMatrix = PrintedContract.tape B := rfl

theorem basis_prefix {B D : RationalBasis n} {s t : Bits}
    (h : data B.basisMatrix ++ s = data D.basisMatrix ++ t) : B = D ∧ s = t := by
  obtain ⟨e, ht⟩ := matrix_prefix h
  cases B
  cases D
  cases e
  exact ⟨rfl, ht⟩

/-- Even if the output is embedded in a stream, both dimensions are forced. -/
theorem dimensions {m n i j : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}
    {B : Matrix (Fin i) (Fin j) ℚ} {s t : Bits}
    (h : data A ++ s = data B ++ t) : m = i ∧ n = j := by
  simp only [data, List.append_assoc] at h
  have h₁ := congrArg readNat h
  rw [readNat_natural, readNat_natural] at h₁
  obtain ⟨hr, htail⟩ := Prod.mk.inj (Option.some.inj h₁)
  have h₂ := congrArg readNat htail
  rw [readNat_natural, readNat_natural] at h₂
  exact ⟨hr, (Prod.mk.inj (Option.some.inj h₂)).1⟩

/-- Full characterization of successful calls, with an arbitrary fuel limit,
claimed rational output, and claimed execution cost. -/
theorem answer_iff {g : BitRoutine} {B : RationalBasis n} {t : ℕ}
    (ht : Trace g (data B.basisMatrix) (PrintedContract.tape B) t)
    (l : ℕ) (D : RationalBasis n) (u : ℕ) :
    IndexedCode.evalCode g.code (data B.basisMatrix) l = some (data D.basisMatrix, u) ↔
      t ≤ l ∧ D = returned B ∧ u = t := by
  rw [ht.2.2 l]
  split
  · rename_i hl
    constructor
    · intro h
      obtain ⟨he, hu⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← returned_data] at he
      have ha := basis_prefix (B := D) (D := returned B) (s := []) (t := []) (by simpa using he.symm)
      exact ⟨hl, ha.1, hu.symm⟩
    · rintro ⟨_, rfl, rfl⟩
      rw [returned_data]
  · rename_i hl
    simp [hl]

attribute [local irreducible] returned basisProgram matrixAt index basisAt

/-- The execution count is read directly from the interpreter. The same
routine, iteration polynomial and cost polynomial work at all dimensions. -/
theorem textbook :
    ∃ (g : BitRoutine) (a f : Polynomial ℕ), ∀ {d : ℕ} (B : RationalBasis d),
      0 < index B ∧ index B ≤ a.eval B.encodingSize ∧
      PrintedRun.run B = some (matrixAt B (index B), index B - 1) ∧
      basisAt B 0 = B.basis ∧
      (∀ j, (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
          Submodule.span ℤ (Set.range (basisAt B j))) ∧
      (∀ j, 0 < j → basis_reduction_condition_i (basisAt B j)) ∧
      (∀ j, 0 < j → (Stable (basisAt B j) ↔ index B ≤ j)) ∧
      (returned B).basis = basisAt B (index B) ∧
      FlatnessTransference.PrintedReduced (returned B).basis ∧
      ∃ t, Trace g (data B.basisMatrix) (data (returned B).basisMatrix) t ∧
        (data B.basisMatrix).length + t + (data (returned B).basisMatrix).length ≤
          f.eval B.encodingSize ∧
        ∀ l (D : RationalBasis d) u,
          IndexedCode.evalCode g.code (data B.basisMatrix) l = some (data D.basisMatrix, u) ↔
            t ≤ l ∧ D = returned B ∧ u = t := by
  obtain ⟨r,s,p,q,a,f,h⟩ := printed_trace
  refine ⟨basisProgram r s p q,a,f,?_⟩
  intro d B
  obtain ⟨hi,ha,he,hl,hs,hr,t,ht,hf⟩ := h B
  refine ⟨hi,ha,he,starts B,hl,hs,stable_iff B,returned_basis B,?_,t,?_,?_,answer_iff ht⟩
  · rwa [returned_basis]
  · rwa [returned_data]
  · rwa [returned_data]

end FlatnessBits.PrintedOutput
