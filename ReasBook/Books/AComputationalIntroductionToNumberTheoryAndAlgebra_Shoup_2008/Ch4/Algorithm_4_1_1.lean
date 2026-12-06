/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_1_1_Trace

/-!
# Algorithm 4.1.1 (Shoup §4.1): Euclid's algorithm

Source. On input integers `a ≥ b ≥ 0`, compute `d = gcd(a, b)` by

`r ← a`, `r' ← b`; while `r' ≠ 0` do `r'' ← r mod r'`, `(r, r') ← (r', r'')`;
then `d ← r` and output `d`.

Here `EuclidSequence.euclidGcd` is the concrete output of that loop, computed by recursion on the
first register: with registers `(a, b)` it returns `a` when `b = 0` and otherwise continues with
`(b, a % b)`. The register-wise trace of the same loop, with its iteration count `E.stepCount`,
is the bundled structure `EuclidSequence.euclid` in `Ch4/Algorithm_4_1_1_Trace.lean`; the bridge
`EuclidSequence.euclidGcd_eq_last` identifies the two outputs. Correctness `d = gcd(a, b)` is
recorded as a companion theorem on the source input regime.

Statements only: every theorem-like proof body is `:= sorry`.
-/

@[expose] public section

namespace EuclidSequence

/-- The output `d ← r` of the Euclidean algorithm, computed by the source's
two-register loop `r ← a`, `r' ← b`, `while r' ≠ 0 do (r, r') ← (r', r mod r')`, followed by
`d ← r`. The recursion terminates because the second register `a % b` of the next pair is
strictly smaller than `b`. -/
def euclidGcd (a b : ℕ) : ℕ :=
  if h : b = 0 then a
  else
    have : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
    euclidGcd b (a % b)
termination_by b
decreasing_by exact this

/-- Algorithm 4.1.1 (1): the loop output `d ← r` is `gcd(a, b)`, stated on the source input regime
`a ≥ b ≥ 0` (including the degenerate case `b = 0`, where the output is `a = gcd(a, 0)`). -/
theorem euclidGcd_eq_gcd {a b : ℕ} (hb : b ≤ a) : euclidGcd a b = Nat.gcd a b :=
  sorry

/-- Algorithm 4.1.1 (2): the loop output coincides with the last value `E.r E.stepCount` of the
first register of the bundled two-register trace of the same loop. -/
theorem euclidGcd_eq_last {a b : ℕ} {hab : b ≤ a} (E : euclid a b hab) :
    euclidGcd a b = E.r E.stepCount :=
  sorry

/-- Algorithm 4.1.1 (3): the loop terminates, `E.r' E.stepCount = 0`, for `b > 0` and `b ≤ a`. -/
theorem euclid_ofPos_loop_stop {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    (euclid.ofPos hb hab).r' (euclid.ofPos hb hab).stepCount = 0 :=
  sorry

end EuclidSequence
