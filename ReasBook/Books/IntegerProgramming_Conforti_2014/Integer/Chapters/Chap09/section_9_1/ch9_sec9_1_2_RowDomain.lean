/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowBounded

namespace FlatnessBits.RowDomain
open BitRoutine FieldBranch GraphJoin RowBounded Polynomial
variable {m n : ℕ}

def noRow (n : ℕ) :=
  (RowFamily.visit n (RowSingleton.row n (EndMachine.routine n))).seq
    (FlagInterval.seen.seq (branch (tag true erase) (tag false erase)))

theorem none_fixed (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (hn : (rational_matrix_polyhedron A b).Nonempty) :
    (noRow (n+1)).Emits (system A b) [DomainTest.noFixed A b] := by
  have h := RowFamily.flags A b (WordRows.flag A b)
    (RowSingleton.marked (EndMachine.tests _) A b)
  have e := (WordRows.execution A b).symm.trans (WordRows.scan_spec A b hc hn)
  have g := FlagInterval.any_spec (List.ofFn (WordRows.flag A b))
  rw [RowLocate.seen,(Prod.mk.inj (Option.some.inj e)).1] at g
  refine chain h (chain g ?_)
  rw [DomainTest.noFixed]
  cases BranchSearch.scan A b with
  | none => exact selected _ _ false (tagged true (a := erase) ⟨1,rfl⟩)
  | some i => exact selected _ _ true (tagged false (a := erase) ⟨1,rfl⟩)

def check (n : ℕ) :=
  let ok := both (RowDecision.feasible n) (RowBounded.routine n)
  (together ok MatrixCommit.copyBits).seq (branch (tag false erase) (noRow n))

theorem emits (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) :
    (check (n+1)).Emits (system A b) [DomainTest.check A b] := by
  have h := concat (and_bits (RowSingleton.checked (EndMachine.tests _) A b)
    (RowBounded.tested A b)) (MatrixCommit.copy_spec _)
  unfold DomainTest.check
  rcases ZeroImage.zero_cases A b with ⟨he,_⟩ | ⟨he,hn⟩
  · rw [he] at h ⊢
    simp only [Option.isSome_none,Bool.and_false,Bool.false_and]
    exact chain h (selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩))
  · rw [he] at h ⊢
    cases hb : BoundedTest.check A b with
    | false =>
      rw [hb] at h
      exact chain h (selected _ _ false (tagged false (a := erase) ⟨1,rfl⟩))
    | true =>
      rw [hb] at h
      exact chain h (selected _ _ true (none_fixed A b (BoundedTest.sound A b hb) hn))

/-- Unrestricted rational input in every positive fixed dimension. -/
theorem measured (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    ∃ ok t, IndexedCode.compute (check (n+1)) (system A b) = some ([ok],t) ∧
      (ok = true ↔ (interior (rational_matrix_polyhedron A b)).Nonempty ∧
        IsCompact (rational_matrix_polyhedron A b)) ∧
      1 < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := (check (n+1)).textbook (n+1)
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨t,h,hl,hb⟩ := hp A b _ (emits A b)
  exact ⟨_,t,by rw [IndexedCode.compute,IndexedCode.exact_run,h],DomainTest.check_iff A b,hl,hb⟩

end FlatnessBits.RowDomain
