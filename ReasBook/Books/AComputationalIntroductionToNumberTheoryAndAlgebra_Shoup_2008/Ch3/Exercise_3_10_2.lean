/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_10_2_LogStar
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Exercise 3.10.2: Boolean circuits and the iterated logarithm `log*`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 90.













Only the definition of `log*` is a formalizable assertion here. The circuit-family description, the
"size = number of gates and wires, measured as a function of the input length" convention, the two
historical size bounds (which cite [86] and [38] without supplying a cost model), and the "constant
for all practical purposes" remark are prose: the source gives no cost model to instantiate, so no
big-O wrapper is asserted. The passage's `log₂` is mathlib's `Nat.log2` (with
`Nat.log2_eq_log_two : Nat.log2 n = Nat.log 2 n`), and "the number of applications" is the iterate
`Nat.log2^[k]` (`Nat.iterate`).

The reusable non-`Prop` data owner of `log*` is `Nat.iteratedLog`, proved in
`Ch3/Exercise_3_10_2_LogStar.lean`; this file records the standing asymptotic vocabulary as a
labeled `#check` block and re-exposes the source's defining characterization as the labeled bridge
`exercise_3_10_2_logStar_iff`.
-/

open Asymptotics Filter

public section

-- Exercise 3.10.2: the only formalizable content is the definition of the iterated logarithm
-- `log* n` as the minimum number of applications of `log₂` (= `Nat.log2`) to `n` needed to reach a
-- value ≤ 1. Its data owner `Nat.iteratedLog` lives in `Ch3.Exercise_3_10_2_LogStar` and its
-- companion spec is re-exposed below. The circuit-size claims invoke the chapter's canonical
-- big-O vocabulary `Asymptotics.IsBigO` / `Asymptotics.IsBigOWith` (owned by
-- `Ch3.Definition_3_2_1_Eventually`), which is recorded here for reuse; the source supplies no
-- cost model for the [86]/[38] bounds, so no wrapper is asserted. The circuit-family, size, and
-- "constant in practice" remarks assert no proposition; see the file docstring.
#check Nat.iteratedLog
#check Nat.log2
#check Nat.log2_eq_log_two
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 90. Lean references include `Nat.log2`, `Nat.iteratedLog`, `Ch3.Exercise_3_10_2_LogStar`.



 -/
theorem exercise_3_10_2_logStar_iff (n k : ℕ) :
    Nat.iteratedLog n ≤ k ↔ Nat.log2^[k] n ≤ 1 :=
  sorry


namespace ANT.Ch3.BooleanCircuit

inductive Gate where
  | const (value : Bool)
  | conj (left right : ℕ)
  | disj (left right : ℕ)
  | neg (source : ℕ)

structure Circuit where
  gates : List Gate
  outputs : List ℕ

def Gate.sources : Gate → List ℕ
  | .const _ => []
  | .conj i j | .disj i j => [i, j]
  | .neg i => [i]

def Gate.eval (values : List Bool) : Gate → Bool
  | .const b => b
  | .conj i j => values.getD i false && values.getD j false
  | .disj i j => values.getD i false || values.getD j false
  | .neg i => !(values.getD i false)

def gatesValid : ℕ → List Gate → Prop
  | _, [] => True
  | next, gate :: rest => (∀ i ∈ gate.sources, i < next) ∧ gatesValid (next + 1) rest

def Circuit.WellFormed (circuit : Circuit) (inputs : ℕ) : Prop :=
  gatesValid inputs circuit.gates ∧ ∀ i ∈ circuit.outputs, i < inputs + circuit.gates.length

def Circuit.eval (circuit : Circuit) (inputs : List Bool) : List Bool :=
  let values := circuit.gates.foldl (fun previous gate ↦ previous ++ [gate.eval previous]) inputs
  circuit.outputs.map (fun i ↦ values.getD i false)

def Circuit.size (circuit : Circuit) : ℕ :=
  circuit.gates.length + (circuit.gates.map (fun gate ↦ gate.sources.length)).sum +
    circuit.outputs.length

def paddedBits (ℓ n : ℕ) : List Bool :=
  (List.range ℓ).map n.testBit

def ComputesMultiplication (circuit : Circuit) (ℓ : ℕ) : Prop :=
  circuit.WellFormed (2 * ℓ) ∧ ∀ a b : ℕ, a < 2 ^ ℓ → b < 2 ^ ℓ →
    circuit.eval (paddedBits ℓ a ++ paddedBits ℓ b) = paddedBits (2 * ℓ) (a * b)

/-- The height-k tower is the input threshold for k real base-two logs to
reach at most one. -/
def logTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ logTower k

theorem exists_le_logTower (n : ℕ) : ∃ k, n ≤ logTower k := by
  sorry

noncomputable def realLogStar (n : ℕ) : ℕ :=
  Nat.find (exists_le_logTower n)

theorem realLogStar_spec (n k : ℕ) :
    realLogStar n ≤ k ↔
      ∃ j ≤ k, (fun x : ℝ ↦ Real.log x / Real.log 2)^[j] (n : ℝ) ≤ 1 := by
  sorry

open ANTLocal.IntRAM in
/-- The source's two historical bounds count actual gates and wires. -/
theorem schoenhage_strassen_circuit_bound :
    ∃ family : ℕ → Circuit, (∀ ℓ, ComputesMultiplication (family ℓ) ℓ) ∧
      (fun ℓ ↦ ((family ℓ).size : ℝ)) =O[atTop]
        (fun ℓ : ℕ ↦ (ℓ : ℝ) * (bitLength ℓ : ℝ) * (bitLength (bitLength ℓ) : ℝ)) := by
  sorry

open ANTLocal.IntRAM in
theorem fuerer_circuit_bound :
    ∃ K : ℕ, ∃ family : ℕ → Circuit, (∀ ℓ, ComputesMultiplication (family ℓ) ℓ) ∧
      (fun ℓ ↦ ((family ℓ).size : ℝ)) =O[atTop]
        (fun ℓ : ℕ ↦ (ℓ : ℝ) * (bitLength ℓ : ℝ) * (2 : ℝ) ^ (K * realLogStar ℓ)) := by
  sorry

end ANT.Ch3.BooleanCircuit
