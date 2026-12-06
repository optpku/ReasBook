/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Theta

/-! The binary greedy root algorithm. Each position decides one root bit.
A power test may multiply the candidate e times, using O(len(n)²) work in all. -/

@[expose] public section

namespace Nat

open Filter Asymptotics

def nthRootInitialStep (e n : ℕ) : ℕ := if e = 0 then 0 else (n.size - 1) / e

def nthRootDigitBase (_e i : ℕ) : ℕ := 2^i

def nthRootTest (e n i m : ℕ) : ℕ := if (m + 2^i)^e ≤ n then 1 else 0

def nthRootRun (e n : ℕ) : ℕ → ℕ
  | 0 => 2 ^ nthRootInitialStep e n
  | t + 1 =>
      let m := nthRootRun e n t
      if t < nthRootInitialStep e n then
        let i := nthRootInitialStep e n - t - 1
        m + nthRootTest e n i m * 2^i
      else m

def nthRootDigit (e n t : ℕ) : ℕ :=
  nthRootTest e n (nthRootInitialStep e n - t - 1) (nthRootRun e n t)

def nthRootResult (e n : ℕ) : ℕ := nthRootRun e n (nthRootInitialStep e n)

/-- A uniform bit-operation envelope for the elementary power test. -/
def nthRootTestCost (_e n _t : ℕ) : ℕ := n.size^2

def nthRootDigitWork (e n t : ℕ) : ℕ :=
  if t < nthRootInitialStep e n then nthRootTestCost e n t + n.size else 0

def nthRootWork (e n : ℕ) : ℕ := n.size + ∑ t ∈ Finset.range (nthRootInitialStep e n), nthRootDigitWork e n t

theorem nthRootResult_eq_nthRoot (e n : ℕ) (he : 0 < e) (hn : 2^e ≤ n) :
    nthRootResult e n = nthRoot e n := by sorry

theorem nthRootWork_le_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ e n : ℕ, 0 < e → 2^e ≤ n →
      (nthRootWork e n : ℝ) ≤ C * (n.size : ℝ)^3 / e := by sorry

theorem isBigO_nthRootWork_cube_of_pos (e : ℕ) (he : 0 < e) :
    IsBigO atTop (fun n : ℕ ↦ (nthRootWork e n : ℝ))
      (fun n : ℕ ↦ (n.size : ℝ)^3 / e) := by sorry

end Nat
