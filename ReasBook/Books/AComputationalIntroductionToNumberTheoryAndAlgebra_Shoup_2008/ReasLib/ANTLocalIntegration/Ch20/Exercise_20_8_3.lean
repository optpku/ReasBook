/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldOperationStatements
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
/-! The three stated fast factoring bounds. Constants are uniform in F
and q; the Kaltofen–Shoup parameter regime is explicit. All outputs are full
irreducible factorizations with multiplicities. The practical variant also
retains the field-element storage bound. -/
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20.FastPolynomialFactoring
def Output {F : Type*} [Field F] (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  ∃ factors : List (F[X]×ℕ), ANTLocal.Ch20.factorizationOutput out factors ∧
    (∀ z∈factors, z.1.Monic ∧ Irreducible z.1 ∧ 0<z.2) ∧
    (factors.map Prod.fst).Nodup ∧ (factors.map (fun z => z.1^z.2)).prod=f
theorem von_zur_gathen_shoup_bound :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          Statements.RandomWithin code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*(Real.rpow f.natDegree (2+ε)+
              Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F)))) := by sorry

/-- Total operation count includes uniform draws. -/
theorem von_zur_gathen_shoup_bound_counted :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          CountedRandomFieldRAM.Within code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*(Real.rpow f.natDegree (2+ε)+
              Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F)))) := by sorry
theorem kaltofen_shoup_subquadratic :
    ∃ code : RandomFieldRAM.Program, ∀ K : ℝ, 0<K →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          (Nat.size (Fintype.card F):ℝ)≤K*Real.rpow f.natDegree (11/8) →
          Statements.RandomWithin code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*Real.rpow f.natDegree (363/200)*
              Real.rpow (Nat.size (Fintype.card F)) (407/1000))) := by sorry

/-- Total operation count includes uniform draws. -/
theorem kaltofen_shoup_subquadratic_counted :
    ∃ code : RandomFieldRAM.Program, ∀ K : ℝ, 0<K →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          (Nat.size (Fintype.card F):ℝ)≤K*Real.rpow f.natDegree (11/8) →
          CountedRandomFieldRAM.Within code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*Real.rpow f.natDegree (363/200)*
              Real.rpow (Nat.size (Fintype.card F)) (407/1000))) := by sorry
theorem practical_time_and_space :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*(Real.rpow f.natDegree (5/2)+
              Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F))))
            (Nat.ceil (C*Real.rpow f.natDegree (3/2))) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem practical_time_and_space_counted :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0<ε →
      ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0<f.natDegree → N≤f.natDegree →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f]) (Output f)
            (ENNReal.ofReal (C*(Real.rpow f.natDegree (5/2)+
              Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F))))
            (Nat.ceil (C*Real.rpow f.natDegree (3/2))) := by sorry
end ANTLocal.Ch20.FastPolynomialFactoring
