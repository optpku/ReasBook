/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin


/-!
# Algorithm 10.1.2 (source §10.2)

The source tests membership of `α ∈ Zₙ⁺` in `L′ₙ = Ch10.millerRabinSet n` by iterating
`β ← α ^ t`, then test `β` and `β ← β ^ 2` for `j = 0, …, h - 1` (with `n - 1 = t · 2 ^ h`,
`t = millerRabinOddPart n`, `h = millerRabinTwoExp n`), returning `true` at the initial `β = 1`
test or whenever `β = -1`, returning `false` whenever `β = 1` is met inside the loop, and
returning `false` after the loop. The executable loop is the bounded recursion
`millerRabinLoopStep`, packaged with the initial test as `millerRabinLoopTest`; the predicate
`millerRabinFirstMinusZone` describes its `-1` hits and
`millerRabinLoopTest_mem_millerRabinSet_iff` records the source's correctness claim.
Only `Prop`-valued specifications are deferred.
-/

public section

namespace Ch10

/-- Algorithm 10.1.2, the initial step: with `β = α ^ t`, `t = millerRabinOddPart n`, output
`true` exactly when `β = 1`. -/
def millerRabinInitialTest (n : ℕ) (a : ZMod n) : Bool :=
  decide (a ^ millerRabinOddPart n = 1)

/-- The initial test of Algorithm 10.1.2 returns `true` if and only if `α ^ t = 1`. -/
theorem millerRabinInitialTest_eq_true_iff (n : ℕ) (a : ZMod n) :
    millerRabinInitialTest n a = true ↔ a ^ millerRabinOddPart n = 1 :=
  sorry

/-- The source's loop body of Algorithm 10.1.2 with `k` remaining iterations, entered at
index `j` in state `β`: while `j < h` (equivalently, while `k` is positive), return `true` if
`β = -1`, return `false` if `β = 1`, and otherwise continue at index `j + 1` with `β ^ 2`,
decreasing `k`. On exhaustion the loop returns `false`. -/
def millerRabinLoopStep (n : ℕ) (a : ZMod n) : ℕ → ℕ → ZMod n → Bool
  | 0, _, _ => false
  | k + 1, j, β =>
    if β = -1 then true
    else if β = 1 then false
    else millerRabinLoopStep n a k (j + 1) (β ^ 2)

/-- One step of the loop of Algorithm 10.1.2 while iterations remain, at index `j` in state `β`:
it returns `true` when `β = -1`, returns `false` when `β = 1`, and otherwise squares `β` and
continues with one fewer remaining iteration. -/
theorem millerRabinLoopStep_succ_eq (n : ℕ) (a : ZMod n) (k j : ℕ) (β : ZMod n) :
    millerRabinLoopStep n a (k + 1) j β =
      if β = -1 then true
      else if β = 1 then false
      else millerRabinLoopStep n a k (j + 1) (β ^ 2) :=
  sorry

/-- The loop state of Algorithm 10.1.2 at index `j`: the current value `β_j = α ^ (t · 2 ^ j)`,
with `t = millerRabinOddPart n`. -/
def millerRabinLoopState (n : ℕ) (a : ZMod n) (j : ℕ) : ZMod n :=
  a ^ (millerRabinOddPart n * 2 ^ j)

/-- The state at index `j` of Algorithm 10.1.2 is `-1`, and every earlier state `i < j` is
neither `-1` nor `1`: the exact first-hit condition under which the `if β = -1 then return true`
branch fires at step `j`. -/
def millerRabinFirstMinusZone (n : ℕ) (a : ZMod n) (j : ℕ) : Prop :=
  millerRabinLoopState n a j = -1 ∧ ∀ i ∈ Finset.range j, millerRabinLoopState n a i ≠ -1 ∧
    millerRabinLoopState n a i ≠ 1

/-- The state at index `j` of Algorithm 10.1.2 is `+1`, and every earlier state `i < j` is
neither `-1` nor `1`: the exact first-hit condition under which the loop's
`if β = +1 then return false` branch fires at step `j`. -/
def millerRabinFirstPlusZone (n : ℕ) (a : ZMod n) (j : ℕ) : Prop :=
  millerRabinLoopState n a j = 1 ∧ ∀ i ∈ Finset.range j, millerRabinLoopState n a i ≠ -1 ∧
    millerRabinLoopState n a i ≠ 1

/-- The loop of Algorithm 10.1.2, entered with `β = α ^ t` at `j = 0` after the initial `β = 1`
test: it runs `h = millerRabinTwoExp n` squaring steps of `millerRabinLoopStep`, testing each
state `β_j = α ^ (t · 2 ^ j)` for `j < h` in the source's order (`-1` first, then `+1`) before
squaring it. If no state in the loop is `-1` or `1`, the loop is exhausted and returns `false`. -/
def millerRabinLoop (n : ℕ) (a : ZMod n) : Bool :=
  millerRabinLoopStep n a (millerRabinTwoExp n) 0 (a ^ millerRabinOddPart n)

/-- Algorithm 10.1.2: the computable procedure deciding whether a residue `α` passes the
Miller–Rabin test. It starts with `β ← α ^ t`, returns `true` if `β = 1`, and otherwise runs the
loop of `millerRabinLoop` over `j = 0, …, h - 1`. -/
def millerRabinLoopTest (n : ℕ) (a : ZMod n) : Bool :=
  if millerRabinInitialTest n a then true else millerRabinLoop n a

/-- The loop of Algorithm 10.1.2 preserves the source invariant: the state at index `j` is
`α ^ (t · 2 ^ j)`, and one squaring gives the state at index `j + 1`. -/
theorem millerRabinLoopState_succ (n : ℕ) (a : ZMod n) (j : ℕ) :
    millerRabinLoopState n a (j + 1) = (millerRabinLoopState n a j) ^ 2 :=
  sorry

/-- Algorithm 10.1.2, positive verdict of the loop: the loop returns `true` if and only if some
state `β_j = α ^ (t · 2 ^ j)` with `j < h` equals `-1` and every earlier state is neither `1` nor
`-1`. -/
theorem millerRabinLoop_eq_true_iff (n : ℕ) (a : ZMod n) :
    millerRabinLoop n a = true ↔
      ∃ j ∈ Finset.range (millerRabinTwoExp n), millerRabinFirstMinusZone n a j :=
  sorry

/-- Algorithm 10.1.2, negative verdict of the loop: the loop returns `false` if and only if
either some state `β_j = α ^ (t · 2 ^ j)` with `j < h` is the first state equal to `+1` (so the
`if β = +1 then return false` branch fires), or no state `β_j` with `j < h` is `1` or `-1` at
all (so the loop exhausts and returns `false`). -/
theorem millerRabinLoop_eq_false_iff (n : ℕ) (a : ZMod n) :
    millerRabinLoop n a = false ↔
      (∃ j ∈ Finset.range (millerRabinTwoExp n), millerRabinFirstPlusZone n a j) ∨
        ((∀ j ∈ Finset.range (millerRabinTwoExp n), millerRabinLoopState n a j ≠ 1) ∧
          ∀ j ∈ Finset.range (millerRabinTwoExp n), millerRabinLoopState n a j ≠ -1) :=
  sorry

/-- Algorithm 10.1.2, positive verdict of the procedure: for odd `n ≥ 2` and source input
`α ∈ Zₙ⁺ = millerRabinNonzero n`, the procedure returns `true` if and only if either the initial
test `α ^ t = 1` fires, or the loop's `-1` branch fires at a state `β_j` with `j < h` whose
predecessors are all neither `1` nor `-1`. The loop's `+1` branch and exhaustion both give
`false`. -/
theorem millerRabinLoopTest_eq_true_iff {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    {a : ZMod n} (ha : a ∈ millerRabinNonzero n) :
    millerRabinLoopTest n a = true ↔
      a ^ millerRabinOddPart n = 1 ∨
        ∃ j ∈ Finset.range (millerRabinTwoExp n), millerRabinFirstMinusZone n a j :=
  sorry

/-- Algorithm 10.1.2, negative verdict of the procedure: the procedure returns `false` if and
only if the initial test fails and the loop returns `false`, i.e. the procedure hits neither
`α ^ t = 1` nor a first state equal to `-1` inside the loop. -/
theorem millerRabinLoopTest_eq_false_iff' {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    {a : ZMod n} (ha : a ∈ millerRabinNonzero n) :
    millerRabinLoopTest n a = false ↔
      a ^ millerRabinOddPart n ≠ 1 ∧ millerRabinLoop n a = false :=
  sorry

/-- Algorithm 10.1.2, correctness of the positive verdict as membership in `L′ₙ`: for odd `n ≥ 2`
and `α ∈ Zₙ⁺`, the procedure returns `true` if and only if `α ∈ L′ₙ = millerRabinSet n`. -/
theorem millerRabinLoopTest_mem_millerRabinSet_iff {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    {a : ZMod n} (ha : a ∈ millerRabinNonzero n) :
    millerRabinLoopTest n a = true ↔ a ∈ millerRabinSet n :=
  sorry

/-- Algorithm 10.1.2, correctness of the negative verdict: for odd `n ≥ 2` and `α ∈ Zₙ⁺`, the
procedure returns `false` if and only if `α ∉ L′ₙ = millerRabinSet n`. -/
theorem millerRabinLoopTest_not_mem_millerRabinSet_iff {n : ℕ} (hn : 2 ≤ n) (hodd : ¬ 2 ∣ n)
    {a : ZMod n} (ha : a ∈ millerRabinNonzero n) :
    millerRabinLoopTest n a = false ↔ a ∉ millerRabinSet n :=
  sorry

end Ch10

end
