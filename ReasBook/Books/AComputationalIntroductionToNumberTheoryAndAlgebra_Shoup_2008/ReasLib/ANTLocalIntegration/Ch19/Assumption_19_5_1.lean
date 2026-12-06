/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Assumption_19_5_1_OperationCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup

/-!
# Assumption 19.5.1: access to `p`, `w`, `q` and random elements of `F`

Shoup, §20 "Algorithms for finite fields", assumes throughout the chapter:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.




The source's explicit data — the characteristic `p`, the exponent `w`, the cardinality `q`, and a
random-element generator — are carried by `Ch19.FiniteFieldComputationModel` from
`Remark 19.5.1`, and the associated operation-cost convention by `Ch19.OperationCostModel` from
`Ch19.Assumption_19_5_1_OperationCost`. The labeled source-facing declarations state the standing
cardinality data and that each generated element counts as one further "operation in `F`".
-/

public section

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [inst : CharP F p]

/-- Assumption 19.5.1: in the finite field `F` of characteristic `p` and exponent `w`, algorithms
have access to the numbers `p`, `w`, `q`. The setup model `M` records `M.q = p ^ w` and the cost
model `C` records the same source cardinality `q`. -/
theorem assumption_19_5_1 (hprime : p.Prime)
    (M : FiniteFieldComputationModel p w F) (C : OperationCostModel p w F hprime) :
    M.q = p ^ w ∧ C.q = M.q :=
  sorry

/-- Assumption 19.5.1: generating `n` random elements of `F` counts as one further operation in
`F` for each additional generated element, alongside the usual arithmetic and comparison
operations carried by the ambient `Field F` API. The generator is the setup model's
`M.randomElement`; the charge is the cost model's `OperationCostModel.randomElementCharge`. -/
theorem assumption_19_5_1_randomElementCharge (hprime : p.Prime)
    (M : FiniteFieldComputationModel p w F) (C : OperationCostModel p w F hprime) (n : ℕ) :
    OperationCostModel.randomElementCharge C (n + 1) =
      OperationCostModel.randomElementCharge C n + 1 :=
  sorry
end Ch19

@[expose] public section
namespace ANTLocal.Ch19

open Computation FieldRAM RandomFieldRAM

/-- The program receives p, w and the actual q as its first three control registers. -/
def fieldInput {F : Type*} [Fintype F] (p w : ℕ)
    (control : List ℕ) (fields : List F) : FieldRAM.Input F :=
  ⟨p :: w :: Fintype.card F :: control, fields⟩

/-- Track the number of executed draws alongside the existing arithmetic counter.
The probability law is the actual uniform-field instruction semantics. -/
noncomputable def countedRandomStep {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (state : FieldRAM.State F × ℕ) :
    PMF (FieldRAM.State F × ℕ) :=
  let drawCount := if state.1.status = .running then
    match code[state.1.pc]? with
    | some (.uniform _) => state.2 + 1
    | _ => state.2
    else state.2
  (RandomFieldRAM.step code state.1).map fun next ↦ (next, drawCount)

noncomputable def countedRandomRun {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F) :
    ℕ → PMF (FieldRAM.State F × ℕ)
  | 0 => PMF.pure (FieldRAM.initial input, 0)
  | fuel + 1 => (countedRandomRun code input fuel).bind (countedRandomStep code)

def totalFieldOperations {F : Type*} (state : FieldRAM.State F × ℕ) : ℕ :=
  state.1.fieldOps + state.2

/-- For every history, a draw is uniform, independent of that history, and
increases the total field-operation count by exactly one. -/
theorem countedRandomStep_uniform {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (state : FieldRAM.State F) (draws addr : ℕ)
    (hr : state.status = .running) (hcode : code[state.pc]? = some (.uniform addr)) :
    countedRandomStep code (state, draws) =
      (PMF.uniformOfFintype F).map
        (fun a ↦ (FieldRAM.nextField state (state.naturals addr) a [] 0, draws + 1)) ∧
    ∀ a : F, totalFieldOperations
      (FieldRAM.nextField state (state.naturals addr) a [] 0, draws + 1) =
        totalFieldOperations (state, draws) + 1 := sorry

end ANTLocal.Ch19
end
