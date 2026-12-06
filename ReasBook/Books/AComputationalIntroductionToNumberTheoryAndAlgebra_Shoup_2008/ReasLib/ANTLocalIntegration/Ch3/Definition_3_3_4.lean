/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import Mathlib.Logic.Relation

/-!
# RAM execution: Definition 3.3.4

A RAM starts at instruction `I₀`, follows the instructions, taking the branches prescribed by
`RAM.Step`, and stops when it reaches a `HALT` instruction. The transition relation
`RAM.Step`, the step-indexed execution `RAM.runsInSteps`, and the halting predicates
`RAM.runsToIn` and `RAM.halts` are owned by `Ch3.Remark_3_3_1_RAM`; this file names the initial
state and the state-level `HALT` predicate, and relates them to arbitrary-length reachability.
-/

public section

namespace Machine

namespace RAM

/-- The initial machine state `(0, s)` of a RAM `M` on input memory `s`: the program counter is
`0`, so execution starts at instruction `I₀`, and the memory is the input `s`. -/
def startState (M : RAM) (s : ℕ → ℤ) : ℕ × (ℕ → ℤ) :=
  (0, s)

/-- A machine state is a `HALT` state when the instruction addressed by its program counter is
`Instr.halt`. This is the state-level form of the source's "until a HALT instruction is reached". -/
def IsHaltState (M : RAM) (p : ℕ × (ℕ → ℤ)) : Prop :=
  M.program p.1 = Instr.halt

/-- The normal form of the initial state: a RAM on input `s` starts from `(0, s)`. -/
theorem startState_apply (M : RAM) (s : ℕ → ℤ) : startState M s = (0, s) :=
  sorry

/-- A machine state is a `HALT` state exactly when its program counter addresses the `HALT`
instruction. -/
theorem isHaltState_iff (M : RAM) (p : ℕ × (ℕ → ℤ)) :
    IsHaltState M p ↔ M.program p.1 = Instr.halt :=
  sorry

/-- A `HALT` state has no successor under `RAM.Step`: execution stops there. -/
theorem no_step_of_isHaltState (M : RAM) {p q : ℕ × (ℕ → ℤ)} (hp : IsHaltState M p) :
    ¬ Step M p q :=
  sorry

/-- Arbitrary-length reachability by `RAM.Step` is exactly step-indexed execution by
`RAM.runsInSteps`. -/
theorem reflTransGen_iff_runsInSteps (M : RAM) (p q : ℕ × (ℕ → ℤ)) :
    Relation.ReflTransGen (Step M) p q ↔ ∃ t : ℕ, runsInSteps M t p q :=
  sorry

/-- From the start state on input memory `s`, a `HALT` state is reachable exactly when the RAM
halts on `s`. -/
theorem reachesHalt_iff_halts (M : RAM) (s : ℕ → ℤ) :
    (∃ q : ℕ × (ℕ → ℤ),
        Relation.ReflTransGen (Step M) (startState M s) q ∧ IsHaltState M q) ↔
      halts M s :=
  sorry

/-- Definition 3.3.4 (1): a RAM on input memory `s` starts by executing instruction `I₀`,
represented by the initial program counter `0`. -/
theorem definition_3_3_4_start (M : RAM) (s : ℕ → ℤ) :
    (startState M s).1 = 0 :=
  sorry

/-- Definition 3.3.4 (2): after the start state, execution proceeds by the single-instruction
relation `RAM.Step`, which follows branching instructions as prescribed. -/
theorem definition_3_3_4_step (M : RAM) (s : ℕ → ℤ) {p q : ℕ × (ℕ → ℤ)}
    (h : Relation.ReflTransGen (Step M) (startState M s) p) (hs : Step M p q) :
    Relation.ReflTransGen (Step M) (startState M s) q :=
  sorry

/-- Definition 3.3.4 (3): execution stops at a `HALT` instruction; a state reached from the start
whose addressed instruction is `HALT` has no successor step. -/
theorem definition_3_3_4_halt (M : RAM) {p : ℕ × (ℕ → ℤ)}
    (hp : IsHaltState M p) (q : ℕ × (ℕ → ℤ)) :
    ¬ Step M p q :=
  sorry

end RAM

end Machine

end
