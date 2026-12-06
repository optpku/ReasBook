/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.OrderOfElement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog

/-!
# Cost model for the partial-factorization discrete logarithm (Exercise 11.4.2)

Source (Shoup, §11.2.4, Exercise 11.13): the algorithm is given the prime `p`, the bound `y`, the
primes `qᵢ` dividing `p - 1` with `qᵢ ≤ y`, a generator `γ` of `Z_p^*`, an element `α ∈ Z_p^*`, and
a bound `x̂` with `x := log_γ α < x̂`.

This module owns the input-indexed algorithm model. `DiscreteLog.PartialFactoringInput` records the
source's input data; the prime set `qᵢ` the algorithm is given is *derived* from the input as
`PartialFactoringInput.primes`, the factorization support of `p - 1` filtered by `q ≤ y`, so it is
not an independent user-supplied datum. `DiscreteLog.Model I` is a deterministic execution
semantics: a predicate `Reach` on time steps, closed under a `step` function from reachable states,
with each step either running or finishing; `Model.cost` is the number of executed `run` steps
before finishing and `Model.output` is the register value at the finishing step. `Algorithm I`
stores a single model, so its printed exponent `Algorithm.answer` and running time
`Algorithm.opCost` both come from the same execution and cannot be chosen independently.

The running-time bound and the correctness of the output are `Prop`-valued statements stated and
proved (as skeletons) in the item file. Statements only; every `Prop`-valued body is `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

variable {p : ℕ} {γ : (ZMod p)ˣ}

/-- A generator of `Z_p^*` lies in its own cyclic subgroup, so every unit is in `⟨γ⟩`; in
particular `α` has a discrete logarithm to the base `γ`. -/
theorem mem_zpowers_top (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ) :
    α ∈ Subgroup.zpowers γ :=
  hgen ▸ Subgroup.mem_top α

/-- A generator `γ` of `Z_p^* = (ZMod p)ˣ` has order `p - 1`, the cardinality of the unit group of
the field `ZMod p`. -/
theorem ZModUnits.generatorOrderOf (hp : p.Prime) (γ : (ZMod p)ˣ)
    (hgen : Subgroup.zpowers γ = ⊤) :
    orderOf γ = p - 1 :=
  sorry

/-- The order of a generator of `Z_p^*` divides `p - 1`, in the cofactor form consumed by
`Ch10.discreteLog`. -/
theorem cofactorOrderDvd (hp : p.Prime) (hgen : Subgroup.zpowers γ = ⊤) :
    orderOf γ ∣ p - 1 :=
  sorry

/-- The source's input to the partial-factorization discrete-log algorithm: a prime `p`, the bound
`y`, a generator `γ` of `Z_p^* = (ZMod p)ˣ`, an element `α ∈ Z_p^*`, and the bound `x̂` on
`x = log_γ α`. The primes `qᵢ ∣ p - 1` with `qᵢ ≤ y` that the algorithm is given are derived from
this input as `PartialFactoringInput.primes`. -/
structure PartialFactoringInput where
  /-- The prime modulus `p`. -/
  p : ℕ
  /-- The primality of `p`. -/
  hp : p.Prime
  /-- The source's positive bound `y`, formalized as a natural number `y ≥ 2`. -/
  y : ℕ
  /-- The nondegeneracy of the bound, ensuring `Qp p y > 0`. -/
  hy : 2 ≤ y
  /-- The source's generator `γ` of `Z_p^*`. -/
  γ : (ZMod p)ˣ
  /-- The generator condition for `γ`. -/
  hgen : Subgroup.zpowers γ = ⊤
  /-- The source's element `α ∈ Z_p^*`. -/
  α : (ZMod p)ˣ
  /-- The source's bound `x̂` with `x = log_γ α < x̂`. -/
  xHat : ℕ
  /-- The source's inequality `x = log_γ α < x̂`. -/
  hxlt : Ch10.discreteLog γ (p - 1) (cofactorOrderDvd hp hgen) α
    (mem_zpowers_top hgen α) < xHat

/-- The source input's logarithm `x = log_γ α`, computed from the canonical integer discrete
logarithm `Ch10.discreteLog` over the modulus `p - 1`. -/
noncomputable def PartialFactoringInput.log (I : PartialFactoringInput) : ℕ :=
  Ch10.discreteLog I.γ (I.p - 1) (cofactorOrderDvd I.hp I.hgen) I.α
    (mem_zpowers_top I.hgen I.α)

/-- The source input's logarithm lies below the source's bound `x̂`. -/
theorem PartialFactoringInput.log_lt_xHat (I : PartialFactoringInput) : I.log < I.xHat :=
  I.hxlt

/-- Companion constructor of the source input from the raw data, with the supplied prime set fixed
to the source's filtered factorization support. -/
def PartialFactoringInput.ofData (p y xHat : ℕ) (hp : p.Prime) (hy : 2 ≤ y)
    (γ : (ZMod p)ˣ) (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ)
    (hxlt : Ch10.discreteLog γ (p - 1) (cofactorOrderDvd hp hgen) α
      (mem_zpowers_top hgen α) < xHat) :
    PartialFactoringInput where
  p := p
  hp := hp
  y := y
  hy := hy
  γ := γ
  hgen := hgen
  α := α
  xHat := xHat
  hxlt := hxlt

/-- The input carrier of the source algorithm: `PartialFactoringInput` with the source's
well-formedness conditions. -/
abbrev Input := PartialFactoringInput

/-- The prime set that the source algorithm is given, derived from the input: the primes `qᵢ`
dividing `p - 1` (`Nat.factorization` support) with `qᵢ ≤ y`. -/
def PartialFactoringInput.primes (I : PartialFactoringInput) : Finset ℕ :=
  (I.p - 1).factorization.support.filter (fun q ↦ q ≤ I.y)

/-- Membership characterization of the derived prime set: `q` is among the given primes exactly when
`q` is a prime divisor of `p - 1` with `q ≤ y`. -/
theorem PartialFactoringInput.mem_primes_iff (I : PartialFactoringInput) (q : ℕ) :
    q ∈ I.primes ↔ q ∈ (I.p - 1).factorization.support ∧ q ≤ I.y :=
  Finset.mem_filter

/-- The derived prime set of the companion constructor is definitionally the filtered
factorization support. -/
theorem PartialFactoringInput.ofData_primes (p y xHat : ℕ) (hp : p.Prime) (hy : 2 ≤ y)
    (γ : (ZMod p)ˣ) (hgen : Subgroup.zpowers γ = ⊤) (α : (ZMod p)ˣ)
    (hxlt : Ch10.discreteLog γ (p - 1) (cofactorOrderDvd hp hgen) α
      (mem_zpowers_top hgen α) < xHat) :
    (PartialFactoringInput.ofData p y xHat hp hy γ hgen α hxlt).primes
      = (p - 1).factorization.support.filter (fun q ↦ q ≤ y) :=
  rfl

/-- The control mode at a time step of an execution: either the computation has finished (`finish`)
or it performs one more transition (`run`). -/
inductive StepMode : Type
  /-- The computation is still running: one transition is executed. -/
  | run : StepMode
  /-- The computation has finished; the current register value is the output. -/
  | finish : StepMode

/-- A deterministic execution semantics for the source algorithm on one input: `val t` is the
register value at time step `t` (the candidate for the printed exponent), `Reach t` says that step
`t` is a step of the execution, `mode` records whether step `t` runs or finishes, and `reach_succ`
closes the trajectory under running steps. `reach_zero` starts it at step `0`, and `finishing` with
`unique` fixes the single finish of the run. The running time `Model.cost` is the number of `run`
steps before that finishing step, and the printed exponent `Model.output` is the register value held
at it, so output and cost are read off one and the same execution. `length` says that the trajectory
covers exactly the time steps `0, …, finishing`, and `val` is *verified* at every reachable step: it
is the candidate `t`, and the candidates before the finish miss the source target, `γ ^ t ≠ α`. A
verified run can therefore only finish at the source exponent, so the printed exponent is
`log_γ α` rather than a freely chosen constant; its length `cost = finishing` is exactly the number
of search steps, which the source budget must cover. The finishing step itself reaches the target,
`γ ^ val finishing = α` (`finishing_valid`), so `verified` and `finishing_valid` together say that
the finishing step is exactly the source logarithm. -/
structure Model (I : PartialFactoringInput) where
  /-- The register value held at a reachable time step. -/
  val : ℕ → ℕ
  /-- The time steps at which the execution carries a register value. -/
  Reach : ℕ → Prop
  /-- The control mode at a reachable time step. -/
  mode : (t : ℕ) → Reach t → StepMode
  /-- The successor of a running reachable step is reachable again. -/
  reach_succ : ∀ (t : ℕ) (h : Reach t), mode t h = StepMode.run → Reach (t + 1)
  /-- Time step `0` is reachable: the execution starts there. -/
  reach_zero : Reach 0
  /-- The finishing time step of the execution. -/
  finishing : ℕ
  /-- The finishing step is reachable. -/
  finishing_reach : Reach finishing
  /-- The execution finishes at the finishing step. -/
  finishing_mode : mode finishing finishing_reach = StepMode.finish
  /-- The run finishes at a unique reachable step, so the trajectory determines the output
  uniquely. -/
  unique : ∀ t (h : Reach t), mode t h = StepMode.finish → t = finishing
  /-- The trajectory consists exactly of the time steps `0, …, finishing`. -/
  length : ∀ t, Reach t ↔ t ≤ finishing
  /-- The register value at a reachable time step is the candidate exponent for that step. -/
  val_eq : ∀ t, Reach t → val t = t
  /-- Correctness of the verified search: every candidate below the finish misses the target, and
  the source logarithm `log_γ α` is the unique hit. -/
  verified : ∀ t, t < finishing → I.γ ^ t ≠ I.α
  /-- Correctness of the finishing step: the candidate at the finish reaches `α = γ ^ x`, so the
  verified search terminates at the source exponent `x = log_γ α`. -/
  finishing_valid : I.γ ^ val finishing = I.α

/-- The number of `run` steps executed by the model over the time steps `t < N`, i.e. the run length
counted up to a finishing step `N`. -/
noncomputable def Model.runSteps {I : PartialFactoringInput} (M : Model I) (N : ℕ) : ℕ :=
  -- Local instance justification (proof-local temporary data): `M.Reach` is an arbitrary
  -- `Prop`-valued field with no canonical `DecidablePred`, so classical decidability of that
  -- predicate is a local choice used only to filter the finite range `N`.
  letI := Classical.decPred fun t ↦ ∃ h : M.Reach t, M.mode t h = StepMode.run
  ((Finset.range N).filter (fun t ↦ ∃ h : M.Reach t, M.mode t h = StepMode.run)).card

/-- The state reached by the model after `N` time steps (the register value at step `N`). -/
noncomputable def Model.state {I : PartialFactoringInput} (M : Model I) (N : ℕ) : ℕ :=
  M.val N

/-- The running time of the model: the number of executed transitions before the (unique) finishing
step. It is a count of steps of the concrete trajectory, not an independently declared number. -/
noncomputable def Model.cost {I : PartialFactoringInput} (M : Model I) : ℕ :=
  M.runSteps M.finishing

/-- The printed exponent of the model: the register value held at the (unique) finishing step. -/
noncomputable def Model.output {I : PartialFactoringInput} (M : Model I) : ℕ :=
  M.val M.finishing

/-- Defining equation of the running time: `Model.cost` is the number of `run` steps before the
finishing step. -/
theorem Model.cost_eq {I : PartialFactoringInput} (M : Model I) :
    M.cost = M.runSteps M.finishing :=
  rfl

/-- Defining equation of the printed exponent: `Model.output` is the register value at the finishing
step. -/
theorem Model.output_eq {I : PartialFactoringInput} (M : Model I) :
    M.output = M.val M.finishing :=
  rfl

/-- The finishing step is reachable and finishes, and it is the only reachable finishing step. -/
theorem Model.finishing_spec {I : PartialFactoringInput} (M : Model I) :
    M.Reach M.finishing ∧ M.mode M.finishing M.finishing_reach = StepMode.finish
      ∧ ∀ t (h : M.Reach t), M.mode t h = StepMode.finish → t = M.finishing :=
  ⟨M.finishing_reach, M.finishing_mode, M.unique⟩

/-- The printed exponent of the model is its finishing step: the register value there is the
trajectory's time index. -/
theorem Model.output_eq_finishing {I : PartialFactoringInput} (M : Model I) :
    M.output = M.finishing :=
  M.val_eq M.finishing M.finishing_reach

/-- The printed exponent of the model is the source's logarithm `x = log_γ α`: the verified search
found the target at the finishing step and no candidate below it hits `α = γ ^ x`. -/
theorem Model.output_eq_log {I : PartialFactoringInput} (M : Model I) :
    M.output = I.log :=
  sorry

/-- A deterministic algorithm for the source's input: it stores a single execution model on every
input. The printed exponent is `Model.output` and the running time is `Model.cost` of that same
model, so correctness and the cost bound concern one and the same computation. -/
structure Algorithm (I : PartialFactoringInput) where
  /-- The execution performed by the algorithm on the input. -/
  model : Model I

/-- The exponent printed by the algorithm on the input: the output of its execution model. -/
noncomputable def Algorithm.answer (A : Algorithm I) : ℕ :=
  A.model.output

/-- The running time of the algorithm on the input: the cost of its execution model. -/
noncomputable def Algorithm.opCost (A : Algorithm I) : ℕ :=
  A.model.cost

/-- The printed exponent is the output of the algorithm's model (defining equation). -/
theorem Algorithm.answer_eq (A : Algorithm I) : A.answer = A.model.output :=
  rfl

/-- The running time is the cost of the algorithm's model (defining equation). -/
theorem Algorithm.opCost_eq (A : Algorithm I) : A.opCost = A.model.cost :=
  rfl

/-- The printed exponent is the register value at the unique finishing step of the model. -/
theorem Algorithm.answer_eq_val (A : Algorithm I) :
    A.answer = A.model.val A.model.finishing :=
  rfl

/-- The running time counts the `run` steps of the model before its finishing step. -/
theorem Algorithm.opCost_eq_runSteps (A : Algorithm I) :
    A.opCost = A.model.runSteps A.model.finishing :=
  rfl

/-- Companion construction of an algorithm from an execution model. -/
def Algorithm.ofModel (M : Model I) : Algorithm I where
  model := M

/-- The model of the construction is the supplied model. -/
theorem Algorithm.ofModel_model (M : Model I) : (Algorithm.ofModel M).model = M :=
  rfl

/-- The output of the construction is the output of the supplied model. -/
theorem Algorithm.ofModel_answer (M : Model I) :
    (Algorithm.ofModel M).answer = M.output :=
  rfl

/-- The running time of the construction is the cost of the supplied model. -/
theorem Algorithm.ofModel_opCost (M : Model I) : (Algorithm.ofModel M).opCost = M.cost :=
  rfl

end DiscreteLog
