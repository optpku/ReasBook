/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20.Proposition_20_1_3
theorem improved_random_irreducible_generation :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ANTLocal.Ch20.uniformIrreducibleGenerator (F := F) code
        (fun l ↦ C*l^3*Nat.size l*Nat.size (Fintype.card F)) := by sorry
theorem improved_random_irreducible_generation_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
        ANTLocal.Ch20.countedUniformIrreducibleGenerator (F := F) code
          (fun l ↦ C*l^3*Nat.size l*Nat.size (Fintype.card F)) := by sorry
end ANTLocal.Ch20.Proposition_20_1_3

namespace ANTLocal.Ch20.Proposition_20_1_3
noncomputable def leastFactorDegree {F : Type*} [Field F] (f : F[X]) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, ∃ g : F[X], Irreducible g ∧ g ∣ f ∧ g.natDegree=d
    then Nat.find h else 0
noncomputable def meanLeastFactorDegree {F : Type*} [Field F] [Fintype F] (l : ℕ) : ℚ :=
  (∑ a : Fin l → F,
    (leastFactorDegree ((X : F[X])^l+∑ i : Fin l, Polynomial.monomial i.val (a i)) : ℚ)) /
    (Fintype.card F)^l
theorem mean_least_factor_degree_logarithmic {F : Type*} [Field F] [Fintype F] :
    ∃ C : ℕ, 0 < C ∧ ∀ l : ℕ, 0 < l →
      meanLeastFactorDegree (F := F) l ≤ (C:ℚ)*Nat.size l := by sorry
theorem mean_least_factor_degree_uniform_logarithmic :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], ∀ l : ℕ, 0 < l →
      meanLeastFactorDegree (F := F) l ≤ (C:ℚ)*Nat.size l := by sorry
end ANTLocal.Ch20.Proposition_20_1_3
