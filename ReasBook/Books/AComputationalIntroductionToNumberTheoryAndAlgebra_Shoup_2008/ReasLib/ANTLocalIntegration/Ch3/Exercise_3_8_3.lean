/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_8_2_RightToLeft
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Exercise 3.8.3: exponentiation in `Z_p` in time `O(len e · len p + len p ^ 3)`

Source Exercise 3.34 (section 3.4): for a prime `p`, an element `α ∈ Z_p`, and an integer
`e ≥ p`, we can compute `α ^ e` in time `O(len e · len p + len p ^ 3)`.

Translation used here. The source's length `len a` is the bit length with `len 0 = 1`; it is
realized as `len p` below, which agrees with `Nat.size` on positive arguments (`p` is prime) and
extends it at `0` by the source's convention. The source's cost model for `Z_p` (§3.4) charges
`O(len p)` for an addition or subtraction and `O(len p ^ 2)` for a multiplication of residues.

The algorithm is the chapter's repeated squaring. When `α` is nonzero its powers have period
dividing `p - 1` (Fermat's little theorem `ZMod.pow_card`), so the exponent is first reduced to its
least residue `e % (p - 1)`, which is at most `p - 1`; the loop then runs over `len (p - 1)` bit
positions rather than `len e` of them, and the case `α = 0` is handled separately. The source's
`e ≥ p` assumption is retained as the stated input domain; it makes `e` positive, so `0 ^ e = 0`.
The modular power `powMod p α e` implements the branch explicitly: `p = 2` yields the nonzero value
`α` (and `1` at exponent `0`), `α = 0` yields `0`, and otherwise it runs `npowBinRec` at
`powExp p e`. The cost is bounded by a multiple of
`len e · len p + len p ^ 3`: one exponent reduction modulo `p - 1` costs `O(len e · len p)`, the
square-and-multiply loop performs at most `len p` squarings and `len p` multiplications at cost
`O(len p ^ 2)` each, additions/subtractions of residues cost `O(len p)`, and the zero, `p = 2`
and primality tests are constant-cost.

The declarations below are:

- the data owners `len e` (the source's length), `powExp p e` (the reduced exponent),
  `powMod p α e` (the computed power with its zero and `p = 2` branches), `powCost p e`
  (the number of `Z_p` multiplications in the reduced-exponent square-and-multiply loop) and
  `totalCost p e` (the modelled running time: exponent reduction, loop multiplications, and
  residue additions), all deterministic functions of their inputs;
- the spec lemmas `powMod_of_ne_zero`, `powMod_zero`, `powMod_of_eq_two`,
  `powMod_zero_of_eq_two`, `powCost_def`, `totalCost_def`, `powExp_le` and `len_pos`;
- the correctness facts `pow_value_eq_of_ne_zero`, `pow_value_eq` and `pow_zero_pow`, which certify
  that the algorithm returns `α ^ e`;
- the labeled source deliverable `pow_cost_prime_1` (output correctness) and
  `pow_cost_prime_2` (the cost bound).
-/

public section

namespace Ch3

/-- The source's length `len a`: the bit length of `|a|`, with `len 0 = 1` by convention. -/
def len (a : ℕ) : ℕ :=
  if a = 0 then 1 else a.size

/-- The exponent actually processed by repeated squaring in `Z_p` for the source's exponent `e`:
the least residue `e % (p - 1)`, which represents `e` modulo `p - 1` by Fermat's little theorem. For
`p = 2` the modulus `p - 1 = 1` gives `e % 1 = 0`, and `α ^ 0 = 1 = α ^ e` for the only nonzero
residue `α = 1`; the reduced exponent `0` is the source's "code `0`" representative. -/
def powExp (p e : ℕ) : ℕ :=
  e % (p - 1)

/-- The source's computation of `α ^ e` in `Z_p` for `p` prime and `e ≥ p`: with `p = 2` the only
nonzero residue is `1`, so the output is `α` (and `1` at `e = 0`); for `p ≥ 3` and `α = 0` the
output is `0`; otherwise it is the repeated-squaring value `npowBinRec (powExp p e) α`. The
`p = 2` and zero branches are required because reducing the exponent modulo `p - 1` alone returns
`1` rather than `0 ^ e`, and gives exponent `0` at `p = 2`. -/
def powMod (p : ℕ) (α : ZMod p) (e : ℕ) : ZMod p :=
  if p = 2 then (if e = 0 then 1 else α)
  else if α = 0 then 0
  else npowBinRec (powExp p e) α

/-- The number of multiplications in `Z_p` performed by left-to-right repeated squaring at the
reduced exponent `powExp p e`: one squaring for each bit position below `len (powExp p e)`, and one
conditional multiplication by `α` for each set bit of `powExp p e` (the counts `squareCount` and
`multCount` of `Ch3.RightToLeftPow`). -/
def powCost (p e : ℕ) : ℕ :=
  RightToLeftPow.squareCount (powExp p e) + RightToLeftPow.multCount (powExp p e)

/-- The source's running-time model for computing `α ^ e` in `Z_p`: reducing the exponent modulo
`p - 1` (one division with remainder of integers of length `len e` and `len p`), the model's
`powCost p e` multiplications in `Z_p` at cost `(len p) ^ 2` each, and one residue
addition/subtraction per loop multiplication at cost `len p` each, together with the constant-cost
zero, `p = 2` and primality tests. It is recorded as the number of bit operations
`len e * len p + powCost p e * (len p) ^ 2 + powCost p e * len p + 1`. -/
def totalCost (p e : ℕ) : ℕ :=
  len e * len p + powCost p e * (len p) ^ 2 + powCost p e * len p + 1

/-- Unfolding of the computed power: for a prime `p` with `p ≠ 2` and a nonzero `α ∈ Z_p`, the
branch-free part of `powMod` runs left-to-right repeated squaring at the reduced exponent,
`powMod p α e = npowBinRec (powExp p e) α`. -/
theorem powMod_of_ne_zero {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (α : ZMod p) (hα : α ≠ 0)
    (e : ℕ) :
    powMod p α e = npowBinRec (powExp p e) α :=
  sorry

/-- Unfolding of the computed power at zero base: for a prime `p` with `p ≠ 2`, the computed
power at the zero residue is `0`: `powMod p 0 e = 0`. -/
theorem powMod_zero {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (e : ℕ) :
    powMod p (0 : ZMod p) e = 0 :=
  sorry

/-- The `p = 2` branch of the algorithm reads off the source value at a nonzero base: the only
nonzero residue of `ZMod 2` is `1`, so `powMod 2 α e = α ^ e`. -/
theorem powMod_of_eq_two {α : ZMod 2} (hα : α ≠ 0) (e : ℕ) :
    powMod 2 α e = α ^ e :=
  sorry

/-- The `p = 2` branch of the algorithm at zero base: on `ZMod 2` the only residue is `0`, so for
`e ≠ 0` the computed power equals `(0 : ZMod 2) ^ e`. -/
theorem powMod_zero_of_eq_two {e : ℕ} (he : e ≠ 0) :
    powMod 2 (0 : ZMod 2) e = (0 : ZMod 2) ^ e :=
  sorry

/-- Unfolding of the cost owner `powCost`. -/
theorem powCost_def (p e : ℕ) :
    powCost p e =
      RightToLeftPow.squareCount (powExp p e) + RightToLeftPow.multCount (powExp p e) :=
  sorry

/-- Unfolding of the running-time owner `totalCost`. -/
theorem totalCost_def (p e : ℕ) :
    totalCost p e = len e * len p + powCost p e * (len p) ^ 2 + powCost p e * len p + 1 :=
  sorry

/-- The source's `len` is positive on every input: `len a ≥ 1`, with `len 0 = 1`. -/
theorem len_pos (a : ℕ) : 0 < len a :=
  sorry

/-- The reduced exponent is bounded by `p - 1`: for any `p` and `e`, `powExp p e = e % (p - 1)`
satisfies `powExp p e ≤ p - 1`. Together with `len (p - 1) ≤ len p` this keeps the loop length
within `len p`, and hence the cost within `O(len p ^ 3)`. -/
theorem powExp_le (p e : ℕ) : powExp p e ≤ p - 1 :=
  sorry

/-- Correct reduction of the value: for a prime `p` and a nonzero `α ∈ Z_p`, the reduced exponent
`powExp p e = e % (p - 1)` gives the same power as `e`, because `orderOf α` divides `p - 1`:
`α ^ powExp p e = α ^ e`. The base must be a unit; for `α = 0` the identity fails in general. -/
theorem pow_value_eq_of_ne_zero {p : ℕ} (hp : p.Prime) (α : ZMod p) (hα : α ≠ 0) (e : ℕ) :
    α ^ powExp p e = α ^ e :=
  sorry

/-- The branch-free reduced exponent reads off the source value at a nonzero base: for a prime `p`,
`α ∈ Z_p` with `α ≠ 0`, and `e ≥ p`, left-to-right repeated squaring at the reduced exponent
`powExp p e` returns `α ^ e`. The hypothesis `p ≤ e` is the source's stated input domain. -/
theorem pow_value_eq {p : ℕ} (hp : p.Prime) (α : ZMod p) (e : ℕ) (he : p ≤ e) :
    α ≠ 0 → npowBinRec (powExp p e) α = α ^ e :=
  sorry

/-- The zero-base branch of the algorithm: for a prime `p` and `e ≥ p`, the source exponent is
positive, so the power at zero base is `0`: `(0 : ZMod p) ^ e = 0`. -/
theorem pow_zero_pow {p : ℕ} (hp : p.Prime) (e : ℕ) (he : p ≤ e) :
    (0 : ZMod p) ^ e = 0 :=
  sorry

/-- Exercise 3.8.3 (1): for a prime `p`, an element `α ∈ Z_p`, and an integer `e ≥ p`, the
explicit algorithm `powMod` computes `α ^ e` in `Z_p`. Its output handles `p = 2` by returning the
nonzero value `α` (the only nonzero residue), handles `α = 0` by returning `0` (since `e ≥ p > 0`),
and otherwise runs repeated squaring at the reduced exponent `powExp p e = e % (p - 1)`. -/
theorem pow_cost_prime_1 (p : ℕ) (hp : p.Prime) (α : ZMod p) (e : ℕ) (he : p ≤ e) :
    powMod p α e = α ^ e :=
  sorry

/-- Exercise 3.8.3 (2): for a prime `p`, an element `α ∈ Z_p`, and an integer `e ≥ p`, there is a
positive constant `C` such that the explicit algorithm `powMod` runs in time
`O(len e · len p + len p ^ 3)`, i.e. the modelled bit-operation count `totalCost p e` is at most
`C * (len e * len p + (len p) ^ 3)`. The model counts the exponent reduction, the
`powCost p e` reduced-loop multiplications at cost `(len p) ^ 2` each, the residue additions at cost
`len p` each, and the constant-cost zero, `p = 2` and primality tests. -/
theorem pow_cost_prime_2 (p : ℕ) (hp : p.Prime) (α : ZMod p) (e : ℕ) (he : p ≤ e) :
    ∃ C : ℕ, 0 < C ∧ totalCost p e ≤ C * (len e * len p + (len p) ^ 3) :=
  sorry


/-- Reduction modulo the prime's predecessor precedes exponentiation for a nonzero base. -/
theorem prime_power_with_long_exponent_time :
    ∃ program : ANTLocal.IntRAM.Program, ∃ K C d : ℕ, 0 < K ∧ 0 < C ∧
      ∀ p : ℕ, p.Prime → ∀ (α : ZMod p) (e : ℕ), p ≤ e →
        ANTLocal.IntRAM.ComputesWithin program [(p : ℤ), (α.val : ℤ), (e : ℤ)]
          [((α ^ e).val : ℤ)] ((K : ℝ) * ((len e : ℝ) * (len p : ℝ) + (len p : ℝ) ^ 3))
          C d := by
  sorry

end Ch3
