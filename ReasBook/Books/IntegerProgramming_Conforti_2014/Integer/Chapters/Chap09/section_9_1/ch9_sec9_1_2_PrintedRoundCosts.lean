/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedStateSize

namespace FlatnessBits.PrintedRoundCosts
open Conforti96 RationalSweep RationalAdjacent PrintedHistory PrintedTermination
open WordPrinted (debit total)
open Polynomial SharpState
variable {n : ℕ} (B : RationalBasis n)

theorem sum_rounds (m : ℕ) (U : Change n) {V : Change n} {s : ℕ}
    (h : PrintedRun.loop B m U = some (V, s)) :
    total B m U = ∑ i ∈ Finset.range (s + 1), debit B (atRound B U i) := by
  induction m generalizing U s with
  | zero => simp [PrintedRun.loop] at h
  | succ m ih =>
    rw [PrintedRun.loop] at h
    cases hp : pick B (sweep B U n) with
    | none =>
      have he : (sweep B U n, 0) = (V, s) := by simpa [hp] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [total, hp, atRound]
    | some i =>
      cases hr : PrintedRun.loop B m (PrintedRun.interchange (sweep B U n) i) with
      | none => simp [hp, hr] at h
      | some pair =>
        obtain ⟨T,r⟩ := pair
        have he : (T,r+1) = (V,s) := by simpa [hp,hr] using h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he.symm
        rw [total, Finset.sum_range_succ']
        simp only [hp, ih _ hr, atRound]
        exact Nat.add_comm _ _

theorem total_eq :
    WordPrinted.cost B = ∑ i ∈ Finset.range (index B), debit B (atRound B 1 i) := by
  obtain ⟨V,s,_,hr,_⟩ := PrintedRun.finished B
  rw [index_eq B hr]
  exact sum_rounds B (PrintedRun.limit B) 1 hr

theorem same_run : WordPrinted.run B =
    some (matrixAt B (index B), index B - 1,
      ∑ i ∈ Finset.range (index B), debit B (atRound B 1 i)) := by
  rw [WordPrinted.execution, terminal, total_eq]
  rfl

/-- A single polynomial for these two subtotals, counting the final check.
The interpreter's actual time is accounted for separately in PrintedContract. -/
theorem uniform : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (a : Fin d → ℚ),
    (∑ i ∈ Finset.range (index M), (debit M (atRound M 1 i) +
      (state (atRound M 1 i) M.basisMatrix a).length)) ≤
      p.eval (rational_linear_system_encoding_size M.basisMatrix a) := by
  obtain ⟨p,hp⟩ := PrintedUniform.certified
  obtain ⟨q,hq⟩ := PrintedStateSize.cumulative
  refine ⟨p + q,?_⟩
  intro d M a
  rw [Finset.sum_add_distrib, ← total_eq, eval_add]
  have hm : M.encodingSize ≤ rational_linear_system_encoding_size M.basisMatrix a :=
    Nat.le_add_right _ _
  exact Nat.add_le_add ((hp M).trans (evalMono p hm)) (hq M a)

end FlatnessBits.PrintedRoundCosts
