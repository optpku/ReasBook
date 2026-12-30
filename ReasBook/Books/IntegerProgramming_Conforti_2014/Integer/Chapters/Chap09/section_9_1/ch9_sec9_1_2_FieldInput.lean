/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldRows

namespace FlatnessBits.FieldInput
open BranchSearch Polynomial DescentControl
open DescentShared (raw)
open ProjectionPolynomial (size)
variable {m n : ℕ}

def invoke (n : ℕ) (xs : Bits) (d : Fin (n+1) → ℤ) (s : SystemReader.Input) :=
  if h : s.n = n+1 then
    let A : Matrix (Fin s.m) (Fin (n+1)) ℚ :=
      cast (congrArg (fun k => Matrix (Fin s.m) (Fin k) ℚ) h) s.A
    LevelProjection.evaluate (FieldRows.run A s.b d) (DirectionExtrema.run n xs)
  else none

def read (n : ℕ) := LevelInput.readWith n (invoke n)

theorem agrees (n : ℕ) : read n = LevelInput.read n := by
  have h : invoke n = LevelInput.invoke n := by
    funext xs d s
    unfold invoke LevelInput.invoke
    split
    · simp only [FieldRows.agrees,LevelProjection.run]
    · rfl
  rw [read,h]
  rfl

def applyRoutine (n : ℕ) (f : BitRoutine) (xs : Bits) :=
  LevelJobs.chain (read n xs) (IndexedCode.compute f)

theorem measured (n : ℕ) (f : BitRoutine) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    ∀ y, f.Emits (raw A b d) y →
    ∃ t, applyRoutine n f (DirectionBits.input A b d) = some (y,t) ∧
      y.length < t ∧ t ≤ p.eval (size A b d) := by
  obtain ⟨p,hp⟩ := LevelInput.certified n
  obtain ⟨q,hq⟩ := f.polynomial
  refine ⟨p + q.comp p,?_⟩
  intro m A b hc d hd y hy
  obtain ⟨t,ht,lt,bt⟩ := hp A b hc d hd
  obtain ⟨u,hu,lu,bu⟩ := IndexedCode.measured hy
  rw [← hq] at bu
  rw [applyRoutine,agrees,eval_add,eval_comp]
  exact ⟨_,LevelJobs.combined ht hu,lu.trans_le (Nat.le_add_left _ _),
    Nat.add_le_add bt (bu.trans (evalMono _ (lt.le.trans bt)))⟩

end FlatnessBits.FieldInput
