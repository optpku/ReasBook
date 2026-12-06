/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.DeterministicFactor
/-- A uniform modular-polynomial multiplier with genuine finite executions.
The constants and code precede n: no dependence on an unbounded modulus is hidden. -/
def NearLinearModularMultiplication : Prop :=
  ∀ epsilon : ℝ, 0<epsilon →
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧
      ∀ n l : ℕ, 2≤n → 0<l → ∀ g h : (ZMod n)[X],
        g.natDegree+1≤l → h.natDegree+1≤l →
        ∃ out : FieldRAM.Output (ZMod n), polynomialOutput out (g*h) ∧
          Fast.OperationsWithin code (polynomialInput [] [g,h]) out (C*(l:ℝ)^(1+epsilon))
noncomputable def blockProduct (n l i : ℕ) : ℕ :=
  ((∏ j∈Finset.range l, ((i+1)*l-j))%n)
noncomputable def blockProducts (n l : ℕ) : List ℤ :=
  List.ofFn fun i : Fin l ↦ (blockProduct n l i.val : ℤ)
/-- Part(a): evaluate product_{j<l}(X-j) at l,2l,...,l². Integer input,
residue-vector output and all conversion costs are charged by actual IntRAM. -/
theorem batch_products_near_linear (hm : NearLinearModularMultiplication)
    (epsilon : ℝ) (he : 0<epsilon) :
    ∃ (code : IntRAM.Program) (C : ℝ) (d S e : ℕ), 0<C ∧
      ∀ n l : ℕ, 2≤n → 0<l →
        IntRAM.ComputesWithin code [n,l] (blockProducts n l)
          (C*(l:ℝ)^(1+epsilon)*(max 1 (Nat.size n))^d) S e := by sorry
/-- Part(b): n^(1/4+o(1)) means a bound for every positive epsilon.
The program returns a complete prime factor list, including multiplicities. -/
theorem deterministic_quarter_exponent (hm : NearLinearModularMultiplication)
    (epsilon : ℝ) (he : 0<epsilon) :
    ∃ (code : IntRAM.Program) (C : ℝ) (S e N : ℕ), 0<C ∧ 2≤N ∧
      ∀ n : ℕ, N≤n → ∃ factors : List ℕ,
        factors.prod=n ∧ (∀ p∈factors, p.Prime) ∧
        IntRAM.ComputesWithin code [n] (factors.map Int.ofNat)
          (C*(n:ℝ)^((1/4:ℝ)+epsilon)) S e := by sorry
end ANTLocal.Ch17.DeterministicFactor
