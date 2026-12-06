/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
noncomputable def distinctPolynomialFactors {F : Type*} [Field F] (f : F[X]) : ℕ :=
  Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}
def NormalBasisOutput {F : Type*} [Field F] [Fintype F]
    (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  ∃ (a : F[X]) (g : Fin f.natDegree → F[X])
    (b : Module.Basis (Fin f.natDegree) F (AdjoinRoot f)),
    a.degree < f.degree ∧
    (∀ i, (g i).degree < f.degree ∧ AdjoinRoot.mk f (g i)=b i ∧
      b i=(AdjoinRoot.mk f a)^(Fintype.card F^i.val)) ∧
    out.naturals=(a.natDegree+1)::(List.ofFn fun i ↦ (g i).natDegree+1) ∧
    out.fields=polynomialCoefficients a ++ ((List.ofFn g).map polynomialCoefficients).flatten
theorem normal_basis_random_algorithms :
    ∃ (general refined : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Irreducible f → 0 < f.natDegree →
        RandomFieldRAM.LasVegasWithin general (polynomialInput [Fintype.card F] [f])
          (NormalBasisOutput f)
          (C*f.natDegree^3*Nat.size f.natDegree*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)^2) ∧
        RandomFieldRAM.LasVegasWithin refined (polynomialInput [Fintype.card F] [f])
          (NormalBasisOutput f)
          (C*f.natDegree^3*max 1 (Nat.size (distinctPolynomialFactors ((X:F[X])^f.natDegree-1)))*
            Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem normal_basis_random_algorithms_counted :
    ∃ (general refined : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Irreducible f → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin general (polynomialInput [Fintype.card F] [f])
          (NormalBasisOutput f)
          (C*f.natDegree^3*Nat.size f.natDegree*Nat.size (Fintype.card F))
          (C*(f.natDegree+1)^2) ∧
        CountedRandomFieldRAM.LasVegasWithin refined (polynomialInput [Fintype.card F] [f])
          (NormalBasisOutput f)
          (C*f.natDegree^3*max 1 (Nat.size (distinctPolynomialFactors ((X:F[X])^f.natDegree-1)))*
            Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20
