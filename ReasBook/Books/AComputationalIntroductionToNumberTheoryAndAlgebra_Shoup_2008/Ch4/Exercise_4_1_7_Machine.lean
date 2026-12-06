/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.MaxPowDiv
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Filter.AtTopBot.Basic

public section

open Filter Asymptotics
open scoped Topology

/-!
# The binary (Stein) gcd algorithm as an explicit state owner

Source (Shoup, Exercise 4.6, §4.1) runs the *binary gcd algorithm* on positive integers `a`, `b`,
using only subtraction and multiplication/division by powers of two:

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

The observable "which/how" content of the program is the state sequence `(r, r', e)`. This module
owns that data explicitly:

* `MachineGcd.strip2 n = n / 2 ^ padicValNat 2 n` — the "while `2 ∣ r` do `r ← r/2`" removal of the
  maximal power of two;
* `MachineGcd.stripCommon2 a b` — the initial common-power removal, returning `(r, r', e)`;
* `MachineGcd.evenStep` / `MachineGcd.subtractStep` — the two update lines of the loop body;
* `MachineGcd.step` — one full `repeat` iteration, terminal on `r' = 0`;
* `MachineGcd.state a b : ℕ → ℕ × ℕ × ℕ` — the sequence of states, `state a b 0` after the common
  strip and `state a b (j+1) = step (state a b j)`, defined by structural recursion on the index
  (the state sequence is total as a function of the index; termination of the *loop* is the
  separate `Prop` claim `machineGcd_reaches_terminal`);
* `MachineGcd.loopCount a b` and `MachineGcd.opCount a b` — the explicit `ℕ`-valued loop count
  and total operation count that carry the source's `O(ℓ²)` claim.

Only `Prop`-valued assertions (loop termination, terminal characterization, partial correctness,
and the `O(ℓ²)` cost comparison) are deferred with `:= sorry`; the algorithm data itself is
explicit and `sorryAx`-free.
-/

namespace Nat

/-- The source's "while `2 ∣ r` do `r ← r/2`": remove the maximal power of two from the natural
number `n`, giving the odd core `n / 2 ^ padicValNat 2 n`. -/
@[expose] def MachineGcd.strip2 (n : ℕ) : ℕ :=
  n / 2 ^ padicValNat 2 n

/-- Unfolding of `MachineGcd.strip2` as the division by the maximal power of two: the source's inner
"while `2 ∣ ·` do `·/2`" loop output. -/
theorem MachineGcd.strip2_eq_div (n : ℕ) :
    MachineGcd.strip2 n = n / 2 ^ padicValNat 2 n :=
  rfl

/-- Stripping the maximal power of two of `n` never increases it, so `MachineGcd.strip2 n ≤ n`. -/
theorem MachineGcd.strip2_le (n : ℕ) : MachineGcd.strip2 n ≤ n :=
  Nat.div_le_self n _

/-- Stripping the maximal power of two of a nonzero `n` leaves a positive odd core: the source's
inner "while `2 ∣ ·` do `·/2`" loop terminates on a nonzero input without reaching `0`. -/
theorem MachineGcd.strip2_pos {n : ℕ} (hn : 0 < n) : 0 < MachineGcd.strip2 n := by
  have h := Nat.divMaxPow_mul_pow_padicValNat 2 n
  have hdm : 0 < n.divMaxPow 2 := by
    by_contra hc
    have h0 : n.divMaxPow 2 = 0 := Nat.eq_zero_of_not_pos hc
    rw [h0, zero_mul] at h; omega
  have hle : 2 ^ padicValNat 2 n ≤ n := by
    calc 2 ^ padicValNat 2 n = 1 * 2 ^ padicValNat 2 n := by ring
      _ ≤ n.divMaxPow 2 * 2 ^ padicValNat 2 n := Nat.mul_le_mul_right _ hdm
      _ = n := h
  rw [MachineGcd.strip2]
  exact Nat.div_pos hle (Nat.pow_pos (by norm_num : (0:ℕ) < 2))

/-- The source's initial assignment `r ← a, r' ← b, e ← 0` followed by the common-power loop
`while 2 ∣ r and 2 ∣ r' do r ← r/2, r' ← r'/2, e ← e+1`: strip the *common* power of two from both
inputs, counting it in the exponent `e`. The pair `(r, r', e)` is the explicit data the program
carries. -/
@[expose] def MachineGcd.stripCommon2 (a b : ℕ) : ℕ × ℕ × ℕ :=
  let e := min (padicValNat 2 a) (padicValNat 2 b)
  (a / 2 ^ e, b / 2 ^ e, e)

/-- First component of `MachineGcd.stripCommon2`, i.e. the source's `r` after the common-power
loop. -/
theorem MachineGcd.stripCommon2_fst (a b : ℕ) :
    (MachineGcd.stripCommon2 a b).1 = a / 2 ^ min (padicValNat 2 a) (padicValNat 2 b) :=
  rfl

/-- Second component of `MachineGcd.stripCommon2`, i.e. the source's `r'` after the common-power
loop. -/
theorem MachineGcd.stripCommon2_snd (a b : ℕ) :
    (MachineGcd.stripCommon2 a b).2.1 = b / 2 ^ min (padicValNat 2 a) (padicValNat 2 b) :=
  rfl

/-- Third component of `MachineGcd.stripCommon2`, i.e. the source's `e`, the common power of two
removed from both inputs. -/
theorem MachineGcd.stripCommon2_thd (a b : ℕ) :
    (MachineGcd.stripCommon2 a b).2.2 = min (padicValNat 2 a) (padicValNat 2 b) :=
  rfl

/-- The source's two inner while loops `while 2 ∣ r do r ← r/2` and `while 2 ∣ r' do r' ← r'/2`
followed by the conditional swap `if r' < r then (r, r') ← (r', r)`: strip both entries of their
maximal power of two and reorder so the first component is the smaller one. The exponent `e` is
carried along unchanged. -/
@[expose] def MachineGcd.evenStep (r r' e : ℕ) : ℕ × ℕ × ℕ :=
  let r0 := MachineGcd.strip2 r
  let r1 := MachineGcd.strip2 r'
  if r1 < r0 then (r1, r0, e) else (r0, r1, e)

/-- Unfolding of `MachineGcd.evenStep` in terms of the two inner `strip2` loops and the conditional
swap, so downstream users get the source's three update lines without unfolding the definition. -/
theorem MachineGcd.evenStep_eq (r r' e : ℕ) :
    MachineGcd.evenStep r r' e =
      (if MachineGcd.strip2 r' < MachineGcd.strip2 r
        then (MachineGcd.strip2 r', MachineGcd.strip2 r, e)
        else (MachineGcd.strip2 r, MachineGcd.strip2 r', e)) :=
  rfl

/-- The subtraction line `r' ← r' - r` of the source's loop body, carried out on the (already
ordered) pair, leaving `e` unchanged. -/
@[expose] def MachineGcd.subtractStep (r r' e : ℕ) : ℕ × ℕ × ℕ :=
  (r, r' - r, e)

/-- Unfolding of `MachineGcd.subtractStep`: it is exactly the source's `r' ← r' - r`. -/
theorem MachineGcd.subtractStep_eq (r r' e : ℕ) :
    MachineGcd.subtractStep r r' e = (r, r' - r, e) :=
  rfl

/-- One full iteration of the source's `repeat … until r' = 0` loop: if the second component is
already `0` the state is terminal and returned unchanged; otherwise strip both evens, order the
pair, and subtract. -/
@[expose] def MachineGcd.step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if s.2.1 = 0 then s
  else
    let t := MachineGcd.evenStep s.1 s.2.1 s.2.2
    MachineGcd.subtractStep t.1 t.2.1 t.2.2

/-- The source's sequence of states `(r, r', e)`: `MachineGcd.state a b 0` is the state after the
initial common-power removal, and `MachineGcd.state a b (j+1)` is one more `repeat` iteration
applied to `MachineGcd.state a b j`. This is total as a function of the index `j`; that the loop
actually reaches `r' = 0` is the separate claim `MachineGcd.machineGcd_reaches_terminal`. -/
@[expose] def MachineGcd.state (a b : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => MachineGcd.stripCommon2 a b
  | j + 1 => MachineGcd.step (MachineGcd.state a b j)

/-- Defining equation of `MachineGcd.state` at the initial index: the source's state right after the
`while 2 ∣ r and 2 ∣ r'` common-power loop. -/
theorem MachineGcd.state_zero (a b : ℕ) :
    MachineGcd.state a b 0 = MachineGcd.stripCommon2 a b :=
  rfl

/-- Defining equation of `MachineGcd.state` at a successor index: one more iteration of the source's
`repeat` loop. -/
theorem MachineGcd.state_succ (a b j : ℕ) :
    MachineGcd.state a b (j + 1) = MachineGcd.step (MachineGcd.state a b j) :=
  rfl

/-- One step of the source's loop, from a state with a positive first component and nonzero second
component, strictly lowers the measure `r + r'`: stripping evens cannot raise either entry, and the
ordered subtraction replaces the maximum by the difference, which is below the sum. This is the
well-founded decrease that drives the loop's termination. -/
theorem MachineGcd.step_measure_lt (s : ℕ × ℕ × ℕ) (h : s.2.1 ≠ 0) (h0 : 0 < s.1) :
    (MachineGcd.step s).1 + (MachineGcd.step s).2.1 < s.1 + s.2.1 :=
  sorry

/-- A state with `r' = 0` is terminal: `MachineGcd.step` fixes it. This is the source's loop guard
`until r' = 0`. -/
theorem MachineGcd.step_eq_self_of_terminal (s : ℕ × ℕ × ℕ) (h : s.2.1 = 0) :
    MachineGcd.step s = s := by
  rw [MachineGcd.step, if_pos h]

/-- The source's loop terminates: for positive inputs `a`, `b` the state sequence
`MachineGcd.state a b` eventually satisfies `r' = 0`. The source's argument is that the measure
`r + r'` strictly decreases (`MachineGcd.step_measure_lt`) while `r > 0` and `r' ≥ 0` are preserved,
so the loop cannot run forever. -/
theorem MachineGcd.machineGcd_reaches_terminal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ j, (MachineGcd.state a b j).2.1 = 0 :=
  sorry

/-- Follow the loop in order, stopping at the first terminal state. -/
def MachineGcd.terminalRun (state : ℕ × ℕ × ℕ) : ℕ → (ℕ × ℕ × ℕ) × ℕ
  | 0 => (state, 0)
  | fuel + 1 =>
    if state.2.1 = 0 then (state, 0)
    else
      let (final, steps) := MachineGcd.terminalRun (MachineGcd.step state) fuel
      (final, steps + 1)

/-- The iteration count of the run with a linear bit-length fuel bound. -/
def MachineGcd.loopCount (a b : ℕ) : ℕ :=
  (MachineGcd.terminalRun (MachineGcd.stripCommon2 a b) (2 * max a.size b.size + 2)).2

/-- Specification of `MachineGcd.loopCount` on positive inputs: it is a terminal index of the state
sequence, i.e. the source's loop has stopped at `r' = 0`. -/
theorem MachineGcd.loopCount_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (MachineGcd.state a b (MachineGcd.loopCount a b)).2.1 = 0 :=
  sorry

/-- Minimality of `MachineGcd.loopCount` on positive inputs: it is the *first* terminal index of
the state sequence, so the algorithm performs exactly that many loop iterations. -/
theorem MachineGcd.loopCount_minimal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {m : ℕ}
    (hm : (MachineGcd.state a b m).2.1 = 0) :
    MachineGcd.loopCount a b ≤ m :=
  sorry

/-- The number of halvings performed by the source's inner `while 2 ∣ · do ·/2` loop on `n`, which
is `v₂(n)`: the cost of one `MachineGcd.strip2` pass. -/
@[expose] def MachineGcd.strip2Count (n : ℕ) : ℕ :=
  padicValNat 2 n

/-- Unfolding of `MachineGcd.strip2Count` as the `2`-adic valuation, the number of halvings of the
inner strip loop. -/
theorem MachineGcd.strip2Count_def (n : ℕ) :
    MachineGcd.strip2Count n = padicValNat 2 n :=
  rfl

/-- The cost of one full `repeat` iteration of the source's loop on a state `(r, r', e)`: when
`r' ≠ 0` it is the halvings of the two inner strip loops together with the comparison, the
subtraction and the terminal test, i.e. `strip2Count r + strip2Count r' + 1`; at a terminal state it
is `0`. -/
@[expose] def MachineGcd.stepCost (s : ℕ × ℕ × ℕ) : ℕ :=
  if s.2.1 = 0 then 0
  else MachineGcd.strip2Count s.1 + MachineGcd.strip2Count s.2.1 + 1

/-- The operations performed by the first `j` iterations of the source's loop, starting from the
initial state `MachineGcd.stripCommon2 a b`. Each iteration costs `MachineGcd.stepCost` of its
current state. -/
@[expose] def MachineGcd.stepsCost (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => MachineGcd.stepsCost a b j + MachineGcd.stepCost (MachineGcd.state a b j)

/-- The total number of elementary operations the binary gcd algorithm performs on the positive
inputs `a`, `b`: the halvings of the initial common-power strip, the operations of the
`MachineGcd.loopCount a b` full iterations of the `repeat` loop, and the final multiplication
`2 ^ e * r`. This is the explicit operation-count owner used to state the source's `O(ℓ²)` claim. -/
@[expose] def MachineGcd.opCount (a b : ℕ) : ℕ :=
  min (padicValNat 2 a) (padicValNat 2 b) +
    MachineGcd.stepsCost a b (MachineGcd.loopCount a b) + 1

/-- Specification of `MachineGcd.opCount`: it is the initial strip cost, the accumulated cost of
the loop iterations, plus the final multiplication. -/
theorem MachineGcd.opCount_eq (a b : ℕ) :
    MachineGcd.opCount a b =
      min (padicValNat 2 a) (padicValNat 2 b) +
        MachineGcd.stepsCost a b (MachineGcd.loopCount a b) + 1 :=
  rfl
/-- The source's cost parameter `ℓ = max (len a) (len b)` read through the repository's `len`
owner `Nat.size`: the number of bits of the larger input. -/
def MachineGcd.sizeParam (a b : ℕ) : ℕ :=
  max (Nat.size a) (Nat.size b)

/-- The named upper bound on the number of `repeat` iterations of the binary gcd algorithm on the
positive inputs `a`, `b`, in terms of the cost parameter `ℓ = MachineGcd.sizeParam a b`: at most
`2 * ℓ + 2`. This is the source's "each iteration removes at least one bit from the maximum" step,
recorded as a named data owner so that the `O(ℓ²)` cost clause is stated over a genuine bound on
`MachineGcd.loopCount`. -/
def MachineGcd.loopCountBound (a b : ℕ) : ℕ :=
  2 * MachineGcd.sizeParam a b + 2

/- The quadratic running-time bound of the binary gcd algorithm, accumulated bound form. -/

/-- The iteration bound `MachineGcd.loopCountBound a b = 2 * ℓ + 2` really bounds the number of
iterations the binary gcd algorithm performs on the positive inputs `a`, `b`. -/
theorem MachineGcd.loopCount_le_loopBound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    MachineGcd.loopCount a b ≤ MachineGcd.loopCountBound a b :=
  sorry

/-- The accumulated cost bound behind the source's `O(ℓ²)` claim: on the positive inputs `a`, `b`
the explicit operation count `MachineGcd.opCount` is at most cubic in the cost parameter
`ℓ = MachineGcd.sizeParam a b`, namely `opCount ≤ 3 * (ℓ + 1) ^ 3`. It follows from the iteration
bound `MachineGcd.loopCount_le_loopBound`, from each inner strip loop halving at most `ℓ + 1`
times, and from the final multiplication. The degree-two-per-size-sample bound behind the
source's `O(ℓ²)` claim is `MachineGcd.opCount_le_max_bitBound`. -/
theorem MachineGcd.opCount_le_cubic {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    MachineGcd.opCount a b ≤ 3 * (MachineGcd.sizeParam a b + 1) ^ 3 :=
  sorry

/-- The explicit quadratic bit-length bound behind the source's "runs in time `O(ℓ²)`" clause: on
the positive inputs `a`, `b` with `ℓ = MachineGcd.sizeParam a b = max (Nat.size a) (Nat.size b)`,
the operation count `MachineGcd.opCount a b` is at most `4 * ((ℓ + 1) ^ 2 + 1)`. Each of the at
most `2 * ℓ + 2` iterations spends at most `ℓ + 1` halvings on each of its two inner strip loops
plus a constant number of comparisons and subtractions, and the initial strip spends at most `ℓ`.
The `+ 1` keeps the bound honest at `ℓ = 0`. -/
theorem MachineGcd.opCount_le_max_bitBound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    MachineGcd.opCount a b ≤ 4 * ((MachineGcd.sizeParam a b + 1) ^ 2 + 1) :=
  sorry

/-- The source's "runs in time `O(ℓ²)`" as a genuinely asymptotic claim, stated on a parameterized
family of inputs: for `n : ℕ` consider the binary gcd algorithm on `(2 ^ n, 2 ^ n - 1)`, whose
bit length is `n + 1`; the operation count on this family is big-`O` of the square of the bit
length parameter `n + 1`. Together with the uniform input-indexed bound
`MachineGcd.opCount_le_max_bitBound`, this is the function-level form of the source's claim. -/
theorem MachineGcd.opCount_isBigO :
    (fun n : ℕ ↦ ((MachineGcd.opCount (2 ^ n) (2 ^ n - 1) : ℕ) : ℝ))
        =O[atTop]
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)) :=
  sorry

/-- Terminal characterization: a state of the sequence is terminal (has `r' = 0`) exactly when it
is a fixed point of `MachineGcd.step`. -/
theorem MachineGcd.machineGcd_terminal_iff {a b j : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (MachineGcd.state a b j).2.1 = 0 ↔
      MachineGcd.step (MachineGcd.state a b j) = MachineGcd.state a b j :=
  sorry

/-- The subtraction-invariance bridge the source's loop relies on: after the ordered swap the
subtraction `r' ← r' - r` preserves the gcd, `Nat.gcd r r' = Nat.gcd r (r' - r)` when `r ≤ r'`. -/
theorem MachineGcd.gcd_eq_gcd_sub {r r' : ℕ} (h : r ≤ r') :
    Nat.gcd r r' = Nat.gcd r (r' - r) :=
  sorry

/-- The inner `strip2` loops preserve the gcd: removing the maximal powers of two from the two
components and reordering leaves `Nat.gcd` unchanged when at least one entry is odd. This is the gcd bridge for
`MachineGcd.evenStep`. -/
theorem MachineGcd.gcd_evenStep {r r' e : ℕ} (h : ¬ (2 ∣ r ∧ 2 ∣ r')) :
    Nat.gcd (MachineGcd.evenStep r r' e).1 (MachineGcd.evenStep r r' e).2.1 = Nat.gcd r r' :=
  sorry

/-- The loop-body gcd invariant: one `MachineGcd.step` of the source's `repeat` loop preserves the
gcd of the two components while `r' ≠ 0` and at least one entry is odd. -/
theorem MachineGcd.gcd_step_eq (s : ℕ × ℕ × ℕ) (h : s.2.1 ≠ 0)
    (hodd : ¬ (2 ∣ s.1 ∧ 2 ∣ s.2.1)) :
    Nat.gcd (MachineGcd.step s).1 (MachineGcd.step s).2.1 = Nat.gcd s.1 s.2.1 :=
  sorry

/-- The common power of two removed by `MachineGcd.stripCommon2` matches the source's `e`: stripping
the common `2`-power and then the gcd commute, so the algorithm's final `d = 2^e · r` carries the
whole common factor `2 ^ min (v₂ a) (v₂ b)`. -/
theorem MachineGcd.gcd_eq_pow_mul_gcd_stripCommon2 {a b : ℕ} :
    Nat.gcd a b =
      2 ^ min (padicValNat 2 a) (padicValNat 2 b) *
        Nat.gcd (a / 2 ^ min (padicValNat 2 a) (padicValNat 2 b))
          (b / 2 ^ min (padicValNat 2 a) (padicValNat 2 b)) :=
  sorry

/-- The saved common power of two restores the gcd of the original inputs. -/
theorem MachineGcd.gcd_state {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    let s := MachineGcd.state a b j
    2 ^ s.2.2 * Nat.gcd s.1 s.2.1 = Nat.gcd a b :=
  sorry

theorem MachineGcd.state_no_common_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    let s := MachineGcd.state a b j
    ¬ (2 ∣ s.1 ∧ 2 ∣ s.2.1) := by
  sorry

/-- The output `d = 2^e · r` of the algorithm at a terminal state equals the source's gcd: if
`MachineGcd.state a b j = (g, 0, e)`, then `2 ^ e * g = Nat.gcd a b`. This is the source's
`d ← 2^e · r; output d` read at termination. -/
theorem MachineGcd.output_eq_gcd_of_terminal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {j g e : ℕ}
    (h : MachineGcd.state a b j = (g, 0, e)) :
    2 ^ e * g = Nat.gcd a b :=
  sorry

end Nat
