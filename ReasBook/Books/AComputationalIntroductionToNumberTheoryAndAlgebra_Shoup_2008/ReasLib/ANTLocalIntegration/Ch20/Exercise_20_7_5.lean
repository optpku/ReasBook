/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_4
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Deterministic
/-- The source's prime-field character separation fact, explicitly including
Legendre symbol zero at a root and the real square-root/logarithm bound. -/
theorem legendre_shift_separation (p : ℕ) [Fact p.Prime] (hp : p≠2) (a b : ℤ)
    (hab : (a:ZMod p)≠(b:ZMod p)) :
    ∃ i : ℕ, (i:ℝ)≤Real.sqrt p*(Real.log p/Real.log 2) ∧
      legendreSym p (a+i)≠legendreSym p (b+i) := by sorry
/-- Actual deterministic Legendre-shift factoring over the field-operation ADT.
The input basis and all field elements are explicit input, never an oracle. -/
theorem square_root_prime_field_operations :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0<C ∧
      ∀ (p w : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
        [Algebra (ZMod p) F] (eps : Module.Basis (Fin w) (ZMod p) F) (f : F[X]),
        p≠2 → 0<w → f.Monic → 0<f.natDegree →
        ∃ (out : FieldRAM.Output F) (a : List (F[X]×ℕ)),
          Factorization f a ∧ factorizationOutput out a ∧
          ANTLocal.Ch17.Fast.OperationsWithin code
            ⟨(polynomialInput [p,w] [f]).naturals,
              List.ofFn eps++(polynomialInput [p,w] [f]).fields⟩ out
            (C*Real.sqrt p*(f.natDegree+w+Nat.size p+1)^6) := by sorry
/-- Full deterministic binary RAM bound: sqrt(p) times a polynomial in input
size, including character exponentiation, SFD/DDF and finite-field arithmetic. -/
theorem square_root_prime_binary_time :
    ∃ (code : IntRAM.Program) (C : ℝ) (S d : ℕ), 0<C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h) (f : F[X]),
        p≠2 → Irreducible h → 0<h.natDegree → f.Monic → 0<f.natDegree →
        ∃ a : List (F[X]×ℕ), Factorization f a ∧
          IntRAM.ComputesWithin code (factorInput h hh e f) (factorizationWords h hh e a)
            (C*Real.sqrt p*(f.natDegree+h.natDegree+Nat.size p+1)^12) S d := by sorry
end ANTLocal.Ch20.Deterministic
