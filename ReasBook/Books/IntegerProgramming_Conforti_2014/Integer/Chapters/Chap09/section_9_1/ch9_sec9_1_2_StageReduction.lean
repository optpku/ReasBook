/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StageControl

namespace FlatnessBits.StageReduction
open ChildStep StageControl StageSelect Polynomial

/-- Assemble the finitely many stages below the requested dimension. -/
theorem assemble (n : ℕ) (h : ∀ i < n, ∃ r, Prepares i r) :
    ∃ stage : ℕ → BitRoutine, ∀ i < n, Prepares i (stage i) := by
  induction n with
  | zero => exact ⟨fun _ => GraphJoin.erase,by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨r,hr⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun i => if i = n then r else f i,?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      simpa using hr
    · simp only [if_neg e]
      exact hf i (by omega)

/-- Conditional reduction only. The three premises concern one stage's
arithmetic. None takes a recursive search or a lifted point as input. -/
theorem search (n : ℕ)
    (hi : ∀ i < n, ∃ f, Inspects i f)
    (hp : ∀ i < n, ∃ g, Projects i g)
    (hf : ∀ i < n, FixedDimensionFlatness (i+1)) :
    LenstraSearch n ∧ ∃ (r : BitRoutine) (p : Polynomial ℕ), ∀ {m : ℕ}
      (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      ∃ y t, IndexedCode.compute r (system A b) = some (y,t) ∧
        ChildAnswers.Correct A b y ∧ y.length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨s,hs⟩ := assemble n (fun i h => arithmetic (hi i h) (hp i h) (hf i h))
  exact ⟨ChildRecursion.reduction s n hs,ChildRecursion.machine s n,
    ChildRecursion.measured s n hs⟩

end FlatnessBits.StageReduction
