/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Algorithm_11_5_1_State
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_2_BetaSequence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Algorithm 11.5.1 (§11.2.5): the space-efficient square-root time algorithm

Source (Shoup, §11.2.5, *A space-efficient square-root time algorithm*): with `p` a prime, `q` a
prime dividing `p - 1`, `γ ∈ Z_p^*` generating the subgroup `G := Subgroup.zpowers γ ≤ Z_p^*` of
order `q`, `α ∈ G`, and `F : G → {0, …, q - 1}`, the algorithm runs

`i ← 1`, `x ← 0, β ← α`, `x' ← F(β), β' ← H(β)`; then, while `β ≠ β'`,
`x ← (x + F(β)) mod q, β ← H(β)`, twice `x' ← (x' + F(β')) mod q, β' ← H(β')`, and `i ← i + 1`;
finally it outputs `(x - x')·i⁻¹ mod q` when `i < q`, and `"fail"` otherwise. Here `H` is the step
function `β ↦ β·α·γ^{F(β)}` of Definition 11.5.1.

Formalization map. `Z_p^*` is `(ZMod p)ˣ`, the generated subgroup `G` is `Subgroup.zpowers γ`
(its order `q` is `Nat.card_zpowers`), `{0, …, q - 1}` is `Fin q`, and `mod q` is `Fin q`
arithmetic. The reusable primitives `stepAdvance`, `stepI`, and the state record
`DiscreteLog.State` (with `State.init` and the one-visit transition `State.visit`) live in the
sibling foundation module `Ch11.Algorithm_11_5_1_State`; the labeled entry
`DiscreteLog.algorithm_11_5_1` is the source's initialised state built from the concrete step
function `H`, and its companions record the initialisation, the loop dynamics, and the exit value.
The constant `"fail"` string of the source's `else` branch is represented by `none` in the
`Option (Fin q)`-valued `algorithm_11_5_1_return`, whose successful value `exitValue x x' i _` is
the source's residue `(x - x')·i⁻¹ mod q` in `{0, …, q - 1}`. The loop guard `β ≠ β'` is
control flow: the `n`-visit dynamics are recorded unconditionally, and termination is not
asserted. The loop's exit time is the companion `DiscreteLog.algorithm_11_5_1_exitTime`, the
first visit `n < q` at which `β = β'` (`none` when no such visit exists), with the semantic
specifications `algorithm_11_5_1_exitTime_spec` and `algorithm_11_5_1_exitTime_none_iff`; the
`"fail"` branch `q ≤ i` is recorded by
`algorithm_11_5_1_trace_fail`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Algorithm 11.5.1 (§11.2.5): the initialised state of the space-efficient square-root time
algorithm. Given the prime `p`, the prime `q ∣ p - 1`, the generator `γ : (ZMod p)ˣ` with
`orderOf γ = q` (so the source's `G := Subgroup.zpowers γ` has order `q`), the input `α ∈ G`, and
`F : G → Fin q`, this is `State.init` for the concrete step function
`H = β ↦ β·α·γ^{F(β)}` of Definition 11.5.1: main pair `(x, β) = (0, α)` (the `0` of `Fin q`
comes from `hq.pos`), ahead pair
`(x', β') = (F α, H α)`, and counter `i = 1`. -/
noncomputable def algorithm_11_5_1 (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) : State (Subgroup.zpowers γ) q :=
  State.init q hq (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F α

/-- Companion of Algorithm 11.5.1 (1): the initialised main pointer is `x = 0, β = α`, the
source's `x ← 0, β ← α`. -/
theorem algorithm_11_5_1_main (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    (algorithm_11_5_1 p q hq hqdiv γ horder α F).main = (⟨0, hq.pos⟩, α) :=
  sorry

/-- Companion of Algorithm 11.5.1 (2): the initialised two-step-ahead pointer is
`x' = F α, β' = H α`, the source's `x' ← F(β), β' ← H(β)` at `β = α`. -/
theorem algorithm_11_5_1_ahead (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    (algorithm_11_5_1 p q hq hqdiv γ horder α F).ahead =
      (F α, stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F α) :=
  sorry

/-- Companion of Algorithm 11.5.1 (3): the initialised loop counter is `i = 1`, the source's
`i ← 1`. -/
theorem algorithm_11_5_1_i (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    (algorithm_11_5_1 p q hq hqdiv γ horder α F).i = 1 :=
  sorry

/-- Algorithm 11.5.1 (§11.2.5): the source's loop body as one visit of the algorithm, i.e. the
joint transition of the main pair `(x, β)`, the two-step-ahead pair `(x', β')`, and the counter
`i`. The main pair advances once by `x ← (x + F β) mod q, β ← H β`, the ahead pair advances
twice (the source's `repeat 2 times`) by `x' ← (x' + F β') mod q, β' ← H β'`, and the counter
updates by `i ← i + 1`; this is `State.visit H F` for the concrete step function `H` of
Definition 11.5.1. -/
noncomputable def algorithm_11_5_1_step (p q : ℕ) [Fact p.Prime] (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    State (Subgroup.zpowers γ) q → State (Subgroup.zpowers γ) q :=
  State.visit (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F

/-- Companion of Algorithm 11.5.1 (4): the `n`-fold run of the labelled step is the `n`-fold
iterate of the one-visit transition `State.visit H F`, giving a single named orbit for later
downstream work. -/
theorem algorithm_11_5_1_step_iterate (p q : ℕ) [Fact p.Prime] (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ) (s : State (Subgroup.zpowers γ) q) :
    (algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n] s =
      ((State.visit (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F)^[n] s) :=
  sorry

/-- Companion of Algorithm 11.5.1 (5): after `n` visits of the labelled step starting from the
initialised state, the main pointer is the
`n`-fold iterate of the source's update `x ← (x + F(β)) mod q, β ← H(β)` starting at `(0, α)`,
i.e. `x` and `β` have been updated together in step with the counter. -/
theorem algorithm_11_5_1_main_step (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ) :
    ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main =
      (stepAdvance (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F)^[n]
        (⟨0, hq.pos⟩, α) :=
  sorry

/-- Companion of Algorithm 11.5.1 (6): after `n` visits of the labelled step the two-step-ahead
pointer is the `2n`-fold iterate of the same update `x' ← (x' + F(β')) mod q, β' ← H(β')`
starting at `(F α, H α)`: `(x', β')` is advanced twice per visit, the source's
`repeat 2 times`. -/
theorem algorithm_11_5_1_ahead_step (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ) :
    ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead =
      (stepAdvance (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F)^[2 * n]
        (F α, stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F α) :=
  sorry

/-- Companion of Algorithm 11.5.1 (7): after `n` visits of the labelled step the counter is `n + 1`,
the source's `i ← 1` followed by `n` executions of `i ← i + 1`. -/
theorem algorithm_11_5_1_counter (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ) :
    ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).i = n + 1 :=
  sorry

/-- The source's exit residue `(x - x')·i⁻¹ mod q` at counter value `i < q`, as a concrete
element of `Fin q`. The repair step of Algorithm 11.5.1 only takes this branch under `i < q`, so
the coefficient is the nonzero element `⟨i, hi⟩ : Fin q`. The value is the representative in
`{0, …, q - 1}` of `(x - x')·i⁻¹` in `ZMod q`, computed as `ZMod.val` of that residue; the
source setup `q.Prime` (in particular `q ≠ 0`) makes this representative available. -/
noncomputable def exitValue {q : ℕ} [Fact q.Prime] (x x' : Fin q) (i : ℕ) (hi : i < q) :
    Fin q :=
  ⟨(((x : ZMod q) - (x' : ZMod q)) * ((⟨i, hi⟩ : Fin q) : ZMod q)⁻¹).val,
    ZMod.val_lt _⟩

/-- Normal form of `exitValue`: lifted to `ZMod q` it is exactly the source residue
`(x - x')·i⁻¹ mod q` in the source's modular arithmetic. -/
theorem exitValue_apply {q : ℕ} [Fact q.Prime] (x x' : Fin q) (i : ℕ) (hi : i < q) :
    (exitValue x x' i hi : ZMod q) =
      ((x : ZMod q) - (x' : ZMod q)) * ((⟨i, hi⟩ : Fin q) : ZMod q)⁻¹ :=
  sorry

/-- Characterization of `exitValue`: two counter values below `q` yield the same output exactly
when the source residues `(x - x')·i⁻¹` and `(y - y')·j⁻¹` agree in `ZMod q`. -/
theorem exitValue_eq_iff {q : ℕ} [Fact q.Prime] (x x' y y' : Fin q) (i j : ℕ) (hi : i < q)
    (hj : j < q) :
    exitValue x x' i hi = exitValue y y' j hj ↔
      ((x : ZMod q) - (x' : ZMod q)) * ((⟨i, hi⟩ : Fin q) : ZMod q)⁻¹ =
        ((y : ZMod q) - (y' : ZMod q)) * ((⟨j, hj⟩ : Fin q) : ZMod q)⁻¹ :=
  sorry

/-- Algorithm 11.5.1 (§11.2.5), final output selection: the source's `if i < q` test with its
output `(x - x')·i⁻¹ mod q` in the first branch and the source's literal `"fail"` in the
`else` branch. The output is `Option (Fin q)`: `some` of the concrete residue `exitValue` when
the counter `i` is below `q`, and `none` (standing for `"fail"`) when `q ≤ i`. The loop guard
`β ≠ β'` is control flow, not part of the `if` test: the exit of the `while` loop is recorded
separately by `algorithm_11_5_1_exitTime`. -/
noncomputable def algorithm_11_5_1_return {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) : Option (Fin q) :=
  if hi : s.i < q then some (exitValue s.main.1 s.ahead.1 s.i hi)
  else none

/-- Successful-branch companion of `algorithm_11_5_1_return`: on the branch `i < q` the output is
the source's residue `exitValue x x' i _`, where `x = s.main.1` and `x' = s.ahead.1`. -/
theorem algorithm_11_5_1_return_eq_some {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) (hlt : s.i < q) :
    algorithm_11_5_1_return s =
      some (exitValue s.main.1 s.ahead.1 s.i hlt) :=
  sorry

/-- Failure-branch companion of `algorithm_11_5_1_return`: when `q ≤ i`, the output is `none`, the
source's `"fail"`. -/
theorem algorithm_11_5_1_return_eq_none {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) (hge : q ≤ s.i) :
    algorithm_11_5_1_return s = none :=
  sorry

/-- Characterization of the output of Algorithm 11.5.1: an output `some r` occurs exactly when
the counter satisfies `i < q` and the residue equals `r`, i.e. exactly the successful branch of the
source's `if i < q` test. -/
theorem algorithm_11_5_1_return_some_iff {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) (r : Fin q) :
    algorithm_11_5_1_return s = some r ↔
      ∃ hlt : s.i < q, exitValue s.main.1 s.ahead.1 s.i hlt = r :=
  sorry

/-- Output characterization of Algorithm 11.5.1: the algorithm returns a residue (`isSome`) exactly
when the counter satisfies `i < q`; otherwise it outputs `"fail"`, i.e. `none`. -/
theorem algorithm_11_5_1_return_isSome_iff {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) :
    (algorithm_11_5_1_return s).isSome = true ↔ s.i < q :=
  sorry

/-- Running form of Algorithm 11.5.1 (initialised run): after `n` visits of the loop body
(`n` executions of `x ← (x + F β) mod q, β ← H β`, twice
`x' ← (x' + F β') mod q, β' ← H β'`, and `i ← i + 1`) starting from the initialised state, if the
exit guard `β = β'` holds and `i < q`, then the output is the source's value
`(x - x')·i⁻¹ mod q` read from the resulting state. -/
theorem algorithm_11_5_1_trace_return {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ)
    (hexit : ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 =
      ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2)
    (hi : ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).i < q) :
    algorithm_11_5_1_return
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)) =
      some (exitValue
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.1
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.1
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).i hi) :=
  sorry

/-- Termination companion of Algorithm 11.5.1: the source's loop runs while `β ≠ β'` and stops
the first time `β = β'`. The exit time of the initialised run is the least number `n` of visits
after which the main and ahead second components agree, within the source's `q`-visit budget;
`none` means that the guard is not reached within the first `q` visits, the source's `"fail"`
case. -/
noncomputable def algorithm_11_5_1_exitTime (p q : ℕ) [Fact p.Prime] (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) : Option ℕ :=
  (List.range q).find? (fun n ↦ ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
      (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 =
    ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
      (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2)

/-- Companion of Algorithm 11.5.1 (10): if the exit time is `some m`, then after `m < q` visits the
main and ahead group elements `β` and `β'` agree, and no earlier visit `j < m` reaches the guard.
This is the semantic stopping property of `algorithm_11_5_1_exitTime`. -/
theorem algorithm_11_5_1_exitTime_spec {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (m : ℕ) :
    algorithm_11_5_1_exitTime p q hq hqdiv γ horder α F = some m ↔
      (m < q ∧
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[m]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 =
          ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[m]
            (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2 ∧
        ∀ j < m, ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[j]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 ≠
          ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[j]
            (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2) :=
  sorry

/-- Companion of Algorithm 11.5.1 (11): if the exit time is `none`, then at every visit `n < q`
the main and ahead group elements `β` and `β'` still differ, so the `while β ≠ β'` loop never
exits within the source's `q`-visit budget and the run outputs `"fail"`. -/
theorem algorithm_11_5_1_exitTime_none_iff {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    algorithm_11_5_1_exitTime p q hq hqdiv γ horder α F = none ↔
      ∀ n < q, ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 ≠
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2 :=
  sorry

/-- Companion of Algorithm 11.5.1 (12): when the initialised run exits the loop after `m` visits,
recorded by `algorithm_11_5_1_exitTime = some m`, the state at that point satisfies `β = β'` and
its counter is `i = m + 1`; hence the `"fail"` branch `q ≤ i` occurs exactly when the exit index
satisfies `q ≤ m + 1`. -/
theorem algorithm_11_5_1_run_stopped {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (m : ℕ)
    (hexit : algorithm_11_5_1_exitTime p q hq hqdiv γ horder α F = some m) :
    ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[m]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 =
      ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[m]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2 ∧
      ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[m]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).i = m + 1 :=
  sorry

/-- Companion of Algorithm 11.5.1 (13): at a guard state `β = β'` with `i < q` the algorithm
exits through the source's first branch and returns `(x - x')·i⁻¹ mod q`. -/
theorem algorithm_11_5_1_guard_some {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) (hexit : s.main.2 = s.ahead.2)
    (hlt : s.i < q) :
    algorithm_11_5_1_return s =
      some (exitValue s.main.1 s.ahead.1 s.i hlt) :=
  sorry

/-- Companion of Algorithm 11.5.1 (14): at a guard state `β = β'` with `q ≤ i` the algorithm
exits through the source's `else` branch and outputs `"fail"`. -/
theorem algorithm_11_5_1_guard_fail {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    {γ : (ZMod p)ˣ} (s : State (Subgroup.zpowers γ) q) (hexit : s.main.2 = s.ahead.2)
    (hge : q ≤ s.i) : algorithm_11_5_1_return s = none :=
  sorry

/-- Running form of Algorithm 11.5.1 (initialised run, `"fail"` branch): after `n` visits from the
initialised state, if the exit guard `β = β'` holds and the counter has reached `q ≤ i`, the
algorithm returns `none`, the source's output `"fail"`. -/
theorem algorithm_11_5_1_trace_fail {p : ℕ} [Fact p.Prime] {q : ℕ} [Fact q.Prime]
    (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) (n : ℕ)
    (hexit : ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).main.2 =
      ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).ahead.2)
    (hi : q ≤ ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
        (algorithm_11_5_1 p q hq hqdiv γ horder α F)).i) :
    algorithm_11_5_1_return
        ((algorithm_11_5_1_step p q hq hqdiv γ horder α F)^[n]
          (algorithm_11_5_1 p q hq hqdiv γ horder α F)) = none :=
  sorry

/- Source object anchors for Algorithm 11.5.1: the state, its constructor and one-visit
transition, the pair and counter transitions, the step function `H` of Definition 11.5.1, the
source's generated subgroup, and its order. -/
#check @State
#check @State.init
#check @State.visit
#check @stepAdvance
#check @stepI
#check @stepFunction
#check @Nat.iterate
#check @DiscreteLog.betaSequence
#check @exitValue
#check @exitValue_apply
#check @algorithm_11_5_1_step
#check @algorithm_11_5_1_return
#check @algorithm_11_5_1_exitTime
#check @Subgroup.zpowers
#check @orderOf
#check @Nat.card_zpowers
#check @ZMod.isCyclic_units_prime

end DiscreteLog
