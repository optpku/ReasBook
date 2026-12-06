/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_15
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch17.RestrictedFFT
/-- Only addition, subtraction, comparisons/branches and halt. Indirect memory
operands are those of IntRAM; multiplication/division are absent. -/
def Restricted : IntRAM.Instruction→Prop
  | .arithmetic op _ _ _ => op=.add ∨ op=.sub
  | .branch _ _ _ _ => True
  | .halt => True
def RestrictedProgram (p : IntRAM.Program) : Prop := ∀ i∈p, Restricted i
def RestrictedRandom (p : RandomIntRAM.Program) : Prop := ∀ i∈p,
  match i with
  | .deterministic j => Restricted j
  | .bit _ => True
  | .oracle _ _ _ _ => False
def SmallWords (p : RandomIntRAM.Program) (input : List ℤ) (l K : ℕ) : Prop :=
  ∀ fuel s, s∈(RandomIntRAM.run p RandomIntRAM.noOracles input fuel).support →
    ∀ cell, Nat.size (s.core.memory cell).natAbs≤Nat.size l+K
def SmallWordRun (p : IntRAM.Program) (input output : List ℤ) (l K time : ℕ) : Prop :=
  ∃ fuel final, time=fuel+1 ∧ IntRAM.run p ⟨0,IntRAM.inputMemory input⟩ fuel=some final ∧
    p.getD final.pc .halt=.halt ∧ IntRAM.outputMatches final.memory output ∧
    ∀ elapsed, elapsed≤fuel → ∀ s,
      IntRAM.run p ⟨0,IntRAM.inputMemory input⟩ elapsed=some s →
      ∀ cell, Nat.size (s.memory cell).natAbs≤Nat.size l+K
def tableBits (l : ℕ) : ℕ := Nat.size l/8
/-- Both tables are explicit finite integer arrays, not primitive lookup oracles. -/
def tables (t : ℕ) : List ℤ :=
  let B := 2^t
  ((List.range B).flatMap fun a ↦ (List.range B).map fun b ↦ (a*b:ℕ)) ++
  ((List.range (B^2)).flatMap fun a ↦
    (List.range (B-1)).map fun j ↦ (a/(j+1):ℕ))
/-- Hint: the real table-building run costs O(sqrt l)=o(l), with t~log(l)/8.
Every cell, including table values, has at most len(l)+O(1) bits. -/
theorem build_lookup_tables :
    ∃ (code : IntRAM.Program) (C K L : ℕ), RestrictedProgram code ∧ 0<C ∧ 2≤L ∧
      ∀ l, L≤l → ∃ time, SmallWordRun code [l] (tables (tableBits l)) l K time ∧
        (time:ℝ)≤C*Real.sqrt l := by sorry
/-- Part(a) retains the previous exercise's conjecture and primality assumption;
only the instruction set and sharp word bound change. -/
theorem restricted_expected_linear (hc : IntegerFFT.Conjecture522)
    (ht : IntegerFFT.PolynomialPrimalityTest) :
    ∃ (code : RandomIntRAM.Program) (C K : ℕ), RestrictedRandom code ∧ 0<C ∧
      ∀ l a b : ℕ, 2≤l → Nat.size a≤l → Nat.size b≤l →
        RandomIntRAM.NoOracle code ∧
        RandomIntRAM.outcomeProbability code RandomIntRAM.noOracles [l,a,b]
          (fun out ↦ out=[(a*b:ℕ)])=1 ∧
        RandomIntRAM.expectedTime code RandomIntRAM.noOracles [l,a,b]≤C*l ∧
        SmallWords code [l,a,b] l K := by sorry
/-- Part(b): existential advice depends only on input length, not on operands.
The finite restricted program is uniform and deterministic; advice is data. -/
theorem rigorous_nonuniform_linear :
    ∃ (code : IntRAM.Program) (sigma : ℕ→ℕ) (C D K : ℕ),
      RestrictedProgram code ∧ 0<C ∧
      (∀ l, 2≤l → Nat.size (sigma l)≤D*Nat.size l) ∧
      ∀ l a b : ℕ, 2≤l → Nat.size a≤l → Nat.size b≤l →
        ∃ time, SmallWordRun code [l,sigma l,a,b] [a*b] l K time ∧ time≤C*l := by sorry
end ANTLocal.Ch17.RestrictedFFT
