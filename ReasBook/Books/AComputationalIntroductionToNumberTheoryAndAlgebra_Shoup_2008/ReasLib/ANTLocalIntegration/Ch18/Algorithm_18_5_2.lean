/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch18.Algorithm_18_5_2

/-- Polynomial multiplication uses real runs with both the time bound and linear workspace.
The cited fast arithmetic can be used in place, so its workspace contributes to the
linear-space minimal-polynomial bound. -/
def LinearSpaceMultiplication (F : Type*) [Field F] (bound : ℕ → ℝ) : Prop :=
  ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
    ∀ (n : ℕ) (g h : F[X]), 0 < n → g.natDegree + 1 ≤ n → h.natDegree + 1 ≤ n →
      ∃ (out : FieldRAM.Output F) (fuel ops space : ℕ),
        polynomialOutput out (g * h) ∧
        FieldRAM.Executes code (polynomialInput [] [g, h]) out fuel ops space ∧
        (ops : ℝ) ≤ bound n ∧ space ≤ (polynomialInput [] [g, h]).fields.length + C * n

theorem karatsuba_linear_space {F : Type*} [Field F] :
    ∃ C : ℝ, 0 < C ∧ LinearSpaceMultiplication F (fun n => C * (n : ℝ) ^ (Real.log 3 / Real.log 2)) :=
  sorry

/-- Just-in-time Algorithm MP with classical polynomial arithmetic. -/
theorem just_in_time_minpoly_algorithm {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f, a])
          (fun out => out.naturals = [] ∧
            out.fields = polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (C * f.natDegree ^ 3) (C * f.natDegree ^ 2) :=
  ANTLocal.Ch18.residue_minpoly_random_algorithm

theorem baby_giant_minpoly_algorithm {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f,a])
          (fun out ↦ out.naturals=[] ∧
            out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by sorry
theorem subcubic_linear_workspace {F : Type*} [Field F] [Fintype F]
    (alpha beta : ℝ) (ha : 0 < alpha) (hb1 : 1 < beta) (hb2 : beta < 2)
    (hmul : LinearSpaceMultiplication F (fun l ↦ alpha*(l:ℝ)^beta)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f,a])
          (fun out ↦ out.naturals=[] ∧
            out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (ENNReal.ofReal ((C:ℝ)*(f.natDegree:ℝ)^(beta+1))) (C*f.natDegree) := by sorry

/-- A subquadratic multiplication bound yields a subcubic minimal-polynomial bound.
The additional quadratic term covers the classical sequence reconstruction and setup. -/
theorem subcubic_of_subquadratic_multiplication {F : Type*} [Field F] [Fintype F]
    (M : ℕ → ℝ) (hmul : LinearSpaceMultiplication F M)
    (hM : Asymptotics.IsLittleO Filter.atTop M (fun n : ℕ => (n : ℝ) ^ (2 : ℕ))) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f, a])
          (fun out => out.naturals = [] ∧
            out.fields = polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (ENNReal.ofReal ((C : ℝ) * ((f.natDegree : ℝ) * M (2 * f.natDegree + 1) +
            (f.natDegree : ℝ) ^ (2 : ℕ)))) (C * f.natDegree) :=
  sorry

/-- Fast polynomial arithmetic also improves the baby-step/giant-step method. The
projection dot products take quadratic time, and the square-root many block operations
have the polynomial arithmetic bound. -/
theorem fast_baby_giant_minpoly_algorithm {F : Type*} [Field F] [Fintype F]
    (alpha beta : ℝ) (ha : 0 < alpha) (hb1 : 1 < beta) (hb2 : beta < 2)
    (hmul : LinearSpaceMultiplication F (fun n => alpha * (n : ℝ) ^ beta)) :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f, a])
          (fun out => out.naturals = [] ∧
            out.fields = polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (ENNReal.ofReal ((C : ℝ) * ((f.natDegree : ℝ) ^ (2 : ℕ) +
            (f.natDegree : ℝ) ^ (beta + 1 / 2))))
          (C * f.natDegree * (Nat.sqrt f.natDegree + 1)) :=
  sorry

end ANTLocal.Ch18.Algorithm_18_5_2
