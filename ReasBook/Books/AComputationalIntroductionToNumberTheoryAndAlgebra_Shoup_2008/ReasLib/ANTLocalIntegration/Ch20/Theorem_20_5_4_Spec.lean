/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20
def FullFactorization {F : Type*} [Field F] (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  ∃ factors : List (F[X] × ℕ), factorizationOutput out factors ∧
    (∀ z ∈ factors, z.1.Monic ∧ Irreducible z.1 ∧ 0 < z.2) ∧
    factors.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧ (factors.map (fun z ↦ z.1^z.2)).prod=f
end ANTLocal.Ch20

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
open EdFComplexity

/-- Inputs to the actual squarings in left-to-right binary modular powering. -/
noncomputable def modularPowerSquareInputs {F : Type*} [Field F]
    (f h : F[X]) (q : ℕ) : List F[X] :=
  (((List.range (Nat.size q - 1)).reverse.foldl
    (fun (acc : F[X] × List F[X]) j ↦
      let sq := (acc.1 * acc.1) %ₘ f
      (if q.testBit j then (sq * h) %ₘ f else sq, acc.1 :: acc.2))
    (h, [])).2).reverse

/-- Every dense convolution multiplication is assigned a distinct actual
instruction in the run, with the two specified coefficients as operands. -/
def DenseSquareInstructions {F : Type*} [Field F] (code : FieldRAM.Program)
    (input : FieldRAM.Input F) (ell fuel : ℕ) (squares : List F[X]) : Prop :=
  ∃ time : (Fin squares.length × Fin ell × Fin ell) → Fin fuel,
    Function.Injective time ∧
      ∀ k : Fin squares.length × Fin ell × Fin ell,
        let state := FieldRAM.run code input (time k).val
        state.status = .running ∧
        ∃ dst lhs rhs : ℕ,
          code[state.pc]? = some (.fieldMul dst lhs rhs) ∧
          state.fields (state.naturals lhs) = (squares.get k.1).coeff k.2.1.val ∧
          state.fields (state.naturals rhs) = (squares.get k.1).coeff k.2.2.val


end ANTLocal.Ch20
