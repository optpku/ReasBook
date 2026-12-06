/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Remark_12_3_1_JacobiLoop
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! The signed Jacobi-symbol loop of Shoup §12.3 and its bit-work bound. -/

open NumberTheorySymbols Asymptotics Filter

@[expose] public section

/-- The terminal state reached by the §12.3 Jacobi loop from the initial state
`jacobiInitialResidue a n`. Each pass reduces the modulus once the numerator is nonzero, so the
recursion is well founded; terminal states are returned unchanged. -/
def jacobiRunAux : JacobiState → JacobiState
  | s =>
    if h : s.done = true then s
    else
      let s' := jacobiStep s
      if hn : s.n = 0 then s'
      else if hlt : s'.n < s.n then jacobiRunAux s'
      else s'
termination_by s => s.n
decreasing_by
  first
  | exact hlt
  | exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (Nat.zero_le _)

/-- Defining equation of the run at a terminal state. -/
theorem jacobiRunAux_done {s : JacobiState} (h : s.done = true) : jacobiRunAux s = s := by
  unfold jacobiRunAux
  simp [h]

/-- First take the signed residue in the source algorithm. All later numerators are natural. -/
def jacobiInitialResidue (a : ℤ) (n : ℕ) : JacobiState :=
  jacobiInit (a % (n : ℤ)).toNat n

def jacobiRun (a : ℤ) (n : ℕ) : JacobiState :=
  jacobiRunAux (jacobiInitialResidue a n)

/-- Bit-work model with a schoolbook remainder bound and linear work for scans, shifts and signs. -/
def jacobiStepCost (s : JacobiState) : ℕ :=
  if s.done then 0
  else
    let input := jacobiLen (s.a : ℤ)
    let modulus := jacobiLen (s.n : ℤ)
    (input - modulus + 1) * modulus + input + modulus + 8

def jacobiPassCost (a : ℤ) (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, jacobiStepCost (jacobiStep^[j] (jacobiInitialResidue a n))

/-- Account for signed initial reduction and every pass through the terminal branch.
Each two nonterminal passes reduce the modulus by at least a factor of two. -/
def jacobiRunCost (a : ℤ) (n : ℕ) : ℕ :=
  jacobiLen a * jacobiLen (n : ℤ) + jacobiPassCost a n (2 * Nat.size n + 1)

theorem jacobiRunCost_def (a : ℤ) (n : ℕ) :
    jacobiRunCost a n =
      jacobiLen a * jacobiLen (n : ℤ) + jacobiPassCost a n (2 * Nat.size n + 1) := rfl

theorem jacobiStepCost_def (s : JacobiState) :
    jacobiStepCost s = if s.done then 0
      else (jacobiLen (s.a : ℤ) - jacobiLen (s.n : ℤ) + 1) * jacobiLen (s.n : ℤ) +
        jacobiLen (s.a : ℤ) + jacobiLen (s.n : ℤ) + 8 := rfl

/-- The run from the initial state always terminates. -/
theorem jacobiRun_done (a : ℤ) (n : ℕ) (hn : 0 < n) : (jacobiRun a n).done = true := sorry

/-- The runner returns the Jacobi symbol: the accumulated sign of the terminal state of the
actual loop run is `J(a | n)`. -/
theorem jacobiRun_value (a : ℤ) (n : ℕ) (hn_pos : 0 < n) (hn_odd : Odd n) :
    (jacobiRun a n).σ = J(a | n) := sorry

/-- If the loop halts with modulus `1`, the runner returns the accumulated sign, matching the
source branch `if n = 1 then return σ`. -/
theorem jacobiRun_value_of_one (a : ℤ) (n : ℕ) (hn_pos : 0 < n) (hn_odd : Odd n)
    (hone : (jacobiRun a n).n = 1) :
    (jacobiRun a n).σ = jacobiValue (jacobiRun a n) := sorry

/-- If the loop halts with modulus at least `2`, the reduced numerator is `0` and the returned
value is `0`, matching the source branch returning `0` when `n ≠ 1`. -/
theorem jacobiRun_value_of_pos (a : ℤ) (n : ℕ) (hn_pos : 0 < n) (hn_odd : Odd n)
    (hpos : 1 < (jacobiRun a n).n) :
    (jacobiRun a n).σ = 0 := sorry

/-- The number of loop passes of the actual run is at most twice the digit length of the initial modulus plus one. -/
theorem jacobiRun_iterations_bound (a : ℤ) (n : ℕ) (hn_pos : 0 < n) (hn_odd : Odd n) :
    ∃ k : ℕ, k ≤ 2 * Nat.size n + 1 ∧ jacobiRun a n = jacobiStep^[k] (jacobiInitialResidue a n) ∧
      ∀ j : ℕ, j < k → (jacobiStep^[j] (jacobiInitialResidue a n)).done = false := sorry

/-- Each pass costs at most a constant times the digit lengths of the current numerator and
modulus. -/
theorem jacobiStepCost_le_lengths (s : JacobiState) :
    jacobiStepCost s ≤ 13 * (jacobiLen (s.a : ℤ) + 1) * (Nat.size s.n + 1) := sorry

/-- Exercise 12.3.1 (2): the running time of the Jacobi algorithm is `O(len(a) len(n))`. The
concrete work counted by `jacobiRunCost` is the per-pass budget of the actual run, bounded along
`Filter.atTop` by a constant times `jacobiLen a * jacobiLen n`. -/
theorem jacobiRunCost_isBigO (a : ℤ) :
    (fun n : ℕ ↦ (jacobiRunCost a n : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ ((jacobiLen a * jacobiLen (n : ℤ) : ℕ) : ℝ)) := sorry

/-- The textbook bound has one constant for both the numerator and the modulus. -/
theorem jacobiRunCost_uniform :
    ∃ C : ℕ, 0 < C ∧ ∀ (a : ℤ) (n : ℕ), 0 < n → Odd n →
      jacobiRunCost a n ≤ C * jacobiLen a * jacobiLen (n : ℤ) := by sorry


end
