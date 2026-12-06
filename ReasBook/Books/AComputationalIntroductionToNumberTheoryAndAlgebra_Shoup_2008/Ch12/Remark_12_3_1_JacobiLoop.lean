/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Int.NatAbs

/-!
# The Jacobi-symbol loop of §12.3

Concrete data for the algorithm of `Remark 12.3.1` (Shoup, §12.3 "Computing the Jacobi
symbol"). The state `(a, n, σ, done)` records the current numerator `a : ℕ`, the odd positive
modulus `n`, the accumulated sign `σ`, and whether the terminal branch `a = 0` has been reached.
One `jacobiStep` is exactly one pass of the source loop: reduce `a` modulo `n`; on `a = 0`
finish (keeping `σ` only when `n = 1`); otherwise split off the two-part
`a = 2 ^ h * a₀`, update `σ` by the `(2 | n)` and reciprocity signs, and swap `(a, n)` for
`(n, a₀)`.

`len` is the source's integer digit length; for `a : ℤ` we use the total
`jacobiLen a = max 1 (Nat.size a.natAbs)`.
-/

open NumberTheorySymbols

public section

/-- The source's digit length of the integer `a`, i.e. the digit length of its absolute value. -/
def jacobiLen (a : ℤ) : ℕ :=
  max 1 (Nat.size a.natAbs)

/-- Defining equation of the integer digit length `jacobiLen`. -/
theorem jacobiLen_def (a : ℤ) : jacobiLen a = max 1 (Nat.size a.natAbs) := by
  rfl

/-- The digit length of a nonzero integer is positive. -/
theorem jacobiLen_pos {a : ℤ} (ha : a ≠ 0) : 0 < jacobiLen a := by
  unfold jacobiLen
  omega

/-- The two-adic part of a natural number: the exponent `h` and the odd cofactor `a₀` with
`a = 2 ^ h * a₀`. At `0` both components are defined to be `0`. -/
def jacobiTwosPart (a : ℕ) : ℕ × ℕ :=
  (a.factorization 2, a / 2 ^ a.factorization 2)

/-- Defining equation of the two-adic part of `a`. -/
theorem jacobiTwosPart_def (a : ℕ) :
    jacobiTwosPart a = (a.factorization 2, a / 2 ^ a.factorization 2) := by
  simp only [jacobiTwosPart]

/-- The two-adic part reconstructs `a`: `a = 2 ^ h * a₀`. -/
theorem jacobiTwosPart_eq_mul {a : ℕ} (ha : a ≠ 0) :
    a = 2 ^ (jacobiTwosPart a).1 * (jacobiTwosPart a).2 := sorry

/-- The cofactor `a₀` of the two-adic part of a nonzero number is odd. -/
theorem jacobiTwosPart_odd {a : ℕ} (ha : a ≠ 0) : Odd (jacobiTwosPart a).2 := sorry

/-- The `(2 | n)` sign of the loop: `-1` exactly when the two-adic exponent `h` is odd and
`n` is not `±1` modulo `8`. -/
def jacobiTwoSign (h : ℕ) (n : ℕ) : ℤ :=
  if h % 2 = 1 ∧ (n % 8 = 3 ∨ n % 8 = 5) then -1 else 1

/-- The reciprocity sign of the loop for the exchange `(a, n) ← (n, a₀)`: `-1` exactly when
`a₀` is not `1` modulo `4` and `n` is not `1` modulo `4`. For an odd cofactor `a₀` the first
condition means `a₀ = 3` modulo `4`, so the sign applies exactly on the source's flanking case
`a₀ ≡ 3 ∧ n ≡ 3 (mod 4)`. -/
def jacobiReciprocitySign (a₀ : ℕ) (n : ℕ) : ℤ :=
  if a₀ % 4 = 3 ∧ n % 4 = 3 then -1 else 1

/-- The state of the Jacobi-symbol loop: current numerator `a`, odd positive modulus `n`,
accumulated sign `σ`, and terminal flag `done`. -/
structure JacobiState where
  /-- Current numerator. -/
  a : ℕ
  /-- Current modulus. -/
  n : ℕ
  /-- Accumulated sign. -/
  σ : ℤ
  /-- Whether the terminal branch `a = 0` has been reached. -/
  done : Bool

/-- The initial state of the loop for numerator `a` and modulus `n`. -/
def jacobiInit (a : ℕ) (n : ℕ) : JacobiState where
  a := a
  n := n
  σ := 1
  done := false

/-- The state reached at the terminal branch `a = 0`: the answer is `σ` when `n = 1` and `0`
otherwise. -/
def jacobiHalt (s : JacobiState) : JacobiState where
  a := 0
  n := s.n
  σ := if s.n = 1 then s.σ else 0
  done := true

/-- One pass of the source loop, starting from a nonterminal state. Reduces `a` modulo `n`,
stops when the reduced numerator is `0`, and otherwise strips the two-adic part, updates the
sign, and swaps `(a, n)` for `(n, a₀)`. -/
def jacobiStep (s : JacobiState) : JacobiState :=
  if s.done then s
  else
    let a := s.a % s.n
    if a = 0 then jacobiHalt s
    else
      let h := (jacobiTwosPart a).1
      let a₀ := (jacobiTwosPart a).2
      { a := s.n, n := a₀, σ := s.σ * jacobiTwoSign h s.n * jacobiReciprocitySign a₀ s.n,
        done := false }

/-- The answer extracted from a state: the accumulated sign at termination, and the partially
accumulated value of the running product `σ * J(a | n)` while the loop is still running. -/
def jacobiValue (s : JacobiState) : ℤ :=
  s.σ * J((s.a : ℤ) | s.n)

/-- Defining equation of the loop body. -/
theorem jacobiStep_def (s : JacobiState) :
    jacobiStep s = if s.done then s
      else if s.a % s.n = 0 then jacobiHalt s
      else
        { a := s.n, n := (jacobiTwosPart (s.a % s.n)).2,
          σ := s.σ * jacobiTwoSign (jacobiTwosPart (s.a % s.n)).1 s.n
            * jacobiReciprocitySign (jacobiTwosPart (s.a % s.n)).2 s.n, done := false } := by
  unfold jacobiStep
  simp only

/-- Evaluation of the loop body at a nonterminal state with reduced numerator `0`. -/
theorem jacobiStep_eq_halt (s : JacobiState) (hdone : s.done = false) (hzero : s.a % s.n = 0) :
    jacobiStep s = jacobiHalt s := by
  simp [jacobiStep, hdone, hzero]

/-- The terminal branch returns `σ` when the modulus is `1`: after reduction `a = 0`,
`J(0 | 1) = 1` so the answer is the accumulated sign. -/
theorem jacobiHalt_value_one (s : JacobiState) (h : s.n = 1) : jacobiValue (jacobiHalt s) = s.σ := by
  simp [jacobiValue, jacobiHalt, h]

/-- The terminal branch returns `0` when the modulus is at least `2`: after reduction `a = 0`
with `n ≥ 2`, the Jacobi symbol `J(0 | n)` vanishes. -/
theorem jacobiHalt_value {s : JacobiState} (h : s.n ≠ 1) (hn : 0 < s.n) :
    jacobiValue (jacobiHalt s) = 0 := sorry

/-- The loop body preserves the running product `σ * J(a | n)`: it is the source algorithm's
invariant, obtained from the Jacobi-symbol laws of Theorem 12.2.1. -/
theorem jacobiStep_value (s : JacobiState) (hn : 0 < s.n) (hn_odd : Odd s.n)
    (ha : s.a < s.n) (hpos : s.a ≠ 0) :
    jacobiValue (jacobiStep s) = jacobiValue s := sorry

/-- In a nonterminal exchange the next numerator is the old modulus. -/
theorem jacobiStep_a {s : JacobiState} (hdone : s.done = false) (ha : s.a < s.n)
    (hpos : s.a ≠ 0) : (jacobiStep s).a = s.n := by sorry

/-- The loop body keeps the modulus positive: the new modulus is the odd cofactor `a₀`. -/
theorem jacobiStep_n_pos {s : JacobiState} (hn : 0 < s.n) (hn_odd : Odd s.n) (ha : s.a < s.n)
    (hpos : s.a ≠ 0) : 0 < (jacobiStep s).n := sorry

/-- The loop body keeps the modulus odd. -/
theorem jacobiStep_n_odd {s : JacobiState} (ha : s.a < s.n) (hpos : s.a ≠ 0) :
    Odd (jacobiStep s).n := sorry

/-- The loop body keeps the modulus strictly smaller than the current modulus: the next
modulus is the odd cofactor `a₀`, which divides `a < n`. -/
theorem jacobiStep_n_lt (s : JacobiState) (hn_odd : Odd s.n) (ha : s.a < s.n) (hpos : s.a ≠ 0) :
    (jacobiStep s).n < s.n := sorry

/-- The loop body, applied `k + 1` times, is the loop body applied `k` times and then once more. -/
theorem iterate_jacobiStep_succ (k : ℕ) (s : JacobiState) :
    jacobiStep^[k + 1] s = jacobiStep (jacobiStep^[k] s) := by
  rw [Function.iterate_succ_apply']

/-- Iterating the loop body is a closed recurrence available for evaluation and cost accounting. -/
theorem iterate_jacobiStep (k : ℕ) (s : JacobiState) :
    jacobiStep^[k] s = (if k = 0 then s else jacobiStep (jacobiStep^[k - 1] s)) := sorry

end
