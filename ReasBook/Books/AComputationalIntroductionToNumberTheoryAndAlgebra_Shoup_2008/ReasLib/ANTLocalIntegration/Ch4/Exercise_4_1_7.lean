/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_1_7_Machine
public import Mathlib.Data.Nat.Size

public section

/-!
# Exercise 4.1.7 (source Exercise 4.6, §4.1): the binary gcd algorithm

Source (Shoup, Exercise 4.6): run the *binary gcd algorithm* on positive integers `a`, `b`,

```
r ← a,  r' ← b,  e ← 0
while 2 ∣ r and 2 ∣ r' do  r ← r/2,  r' ← r'/2,  e ← e+1
repeat
  while 2 ∣ r  do r ← r/2
  while 2 ∣ r' do r' ← r'/2
  if r' < r then (r, r') ← (r', r)
  r' ← r' - r
until r' = 0
d ← 2^e · r
output d
```

and show that this algorithm correctly computes `gcd(a, b)`, and runs in time `O(ℓ²)`, where
`ℓ = max (len a, len b)`.

The algorithm's state sequence `(r, r', e)` and its update lines are owned explicitly and
`sorryAx`-free by the sibling foundation module `Ch4.Exercise_4_1_7_Machine`
(`Nat.MachineGcd.strip2`, `Nat.MachineGcd.stripCommon2`, `Nat.MachineGcd.evenStep`,
`Nat.MachineGcd.subtractStep`, `Nat.MachineGcd.step`, `Nat.MachineGcd.state`). The source's two
independent clauses are recorded here as atomic labeled entries:

* `Nat.MachineGcd.machineGcd_output_eq_gcd` — the correctness clause "correctly computes
  `gcd(a, b)`", read at the algorithm's own stopping index `MachineGcd.loopCount a b`, where
  the output is `d = 2 ^ e * r` for the triple
  `MachineGcd.state a b (MachineGcd.loopCount a b)`;
* `Nat.MachineGcd.machineGcd_opCount_quadratic` — the running-time clause: the explicit operation
  count `MachineGcd.opCount a b` is asymptotically quadratic in `ℓ` (the number of bits
  of the larger input, `MachineGcd.sizeParam a b`), satisfying the explicit bit-length bound
  `MachineGcd.opCount a b ≤ 4 * ((MachineGcd.sizeParam a b + 1) ^ 2 + 1)`;
* the function-level asymptotic form of that claim, `MachineGcd.opCount_isBigO`, recorded below as
  a `#check`, together with the degree-two bound `MachineGcd.opCount_le_max_bitBound`, the older
  cubic bound `MachineGcd.opCount_le_cubic`, and the gcd invariant `MachineGcd.gcd_state` that
  drives the correctness clause.

The operation count follows the source's cost model: one operation per halving of the initial
common strip, one per halving of each inner strip loop, one per outer iteration, and one final
multiplication (`MachineGcd.opCount`, `MachineGcd.stepCost`, `MachineGcd.stepsCost`).

Statements only; every proof body is `:= sorry`.
-/

namespace Nat

/-- Exercise 4.1.7 (1): the binary gcd algorithm correctly computes `gcd(a, b)`. For positive
inputs `a`, `b`, let `(r, r', e) = MachineGcd.state a b (MachineGcd.loopCount a b)` be the
state at the algorithm's first terminal index (`MachineGcd.loopCount_spec` gives `r' = 0`); then
the output `d = 2 ^ e * r` is the greatest common divisor of the inputs: `2 ^ e * r = Nat.gcd a b`.
This is the source's "Show that this algorithm correctly computes `gcd(a, b)`", read at the
`repeat ... until r' = 0` loop exit. -/
theorem MachineGcd.machineGcd_output_eq_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ^ (MachineGcd.state a b (MachineGcd.loopCount a b)).2.2 *
        (MachineGcd.state a b (MachineGcd.loopCount a b)).1 =
      Nat.gcd a b :=
  sorry

/-- Exercise 4.1.7 (2): the binary gcd algorithm runs in time `O(ℓ²)`, where
`ℓ = max (len a, len b)` is the number of bits of the larger input, read as the repository's
`len` owner `Nat.size`: `ℓ = MachineGcd.sizeParam a b = max (Nat.size a) (Nat.size b)`. On the
positive inputs `a`, `b` the explicit operation count `MachineGcd.opCount a b` satisfies the
quadratic-in-`ℓ` bound `MachineGcd.opCount a b ≤ 4 * ((ℓ + 1) ^ 2 + 1)`, which is `O(ℓ²)`
as `ℓ ⟶ ∞`; the `+ 1` keeps the bound honest for the small bit lengths `ℓ = 0, 1`.
The genuinely asymptotic function-level counterpart on inputs of unbounded bit length is
`MachineGcd.opCount_isBigO`. -/
theorem MachineGcd.machineGcd_opCount_quadratic {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    MachineGcd.opCount a b ≤ 4 * ((MachineGcd.sizeParam a b + 1) ^ 2 + 1) :=
  sorry

/- Exercise 4.1.7: the cost statement supporting clause (2) and the gcd invariant supporting clause
(1). The degree-two bound `MachineGcd.opCount_le_max_bitBound` is the explicit form of
clause (2), `MachineGcd.opCount_isBigO` is its function-level asymptotic counterpart,
`MachineGcd.opCount_le_cubic` is the older cubic bound, and `MachineGcd.gcd_state` is the
loop invariant behind clause (1). -/
#check @MachineGcd.opCount_le_max_bitBound
#check @MachineGcd.opCount_le_cubic
#check @MachineGcd.opCount_isBigO
#check @MachineGcd.gcd_state


open ANTLocal.IntRAM in
/-- General multiplication and division are excluded; multiplication and
division by two are the shift primitives. -/
def MachineGcd.isShiftArithmetic : Instruction → Prop
  | .arithmetic .div _ right _ => right = .constant 2
  | .arithmetic .mul left right _ => left = .constant 2 ∨ right = .constant 2
  | _ => True

open ANTLocal.IntRAM in
theorem MachineGcd.binary_gcd_actual_time :
    ∃ program : Program, (∀ instruction ∈ program, MachineGcd.isShiftArithmetic instruction) ∧
      ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
        ∀ a b : ℕ, 0 < a → 0 < b →
          let last := (MachineGcd.terminalRun (MachineGcd.stripCommon2 a b)
            (MachineGcd.loopCountBound a b)).1
          last.2.1 = 0 ∧ 2 ^ last.2.2 * last.1 = Nat.gcd a b ∧
          ComputesWithin program [(a : ℤ), (b : ℤ)] [(Nat.gcd a b : ℤ)]
            (K * (max (bitLength a) (bitLength b) : ℝ) ^ 2) C d := by
  sorry

end Nat

end
