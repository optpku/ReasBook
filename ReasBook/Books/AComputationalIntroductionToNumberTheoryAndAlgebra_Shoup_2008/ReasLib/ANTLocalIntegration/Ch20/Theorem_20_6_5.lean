/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.Complete
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.SfdComplete
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_6_6
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Printed Theorem 20.12 and its preprocessing paragraph, PDF pages 560–561.
B1 constructs the basis and B2 factors the square-free input. The same
bound covers SFD and restoring the input multiplicities. -/

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20
open scoped ENNReal

/-- The B1+B2 field-operation bound, including the irreducible-input case. -/
theorem theorem_20_6_5_berlekampExpectedCost_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree →
        let ell := f.natDegree
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (Berlekamp.CompleteFactorization f)
          (C * (ell^3 + ell^2*Nat.size ell*Nat.size (Fintype.card F)))
          (C * (ell+1)^2) := by
  refine ⟨ANTLocal.Ch20.Berlekamp.Handoff.combinedTape,8192,by decide,?_⟩
  intro F _ _ f hm hs hp
  exact (ANTLocal.Ch20.Berlekamp.Handoff.combined_verified f hm hs hp).1.1


/-- Includes the source charge of one field operation per random draw. -/
theorem theorem_20_6_5_berlekampExpectedCost_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (Berlekamp.CompleteFactorization f)
          (C * (ell^3 + ell^2*Nat.size ell*Nat.size (Fintype.card F)))
          (C * (ell+1)^2) := by
  refine ⟨ANTLocal.Ch20.Berlekamp.Handoff.combinedTape,8192,by decide,?_⟩
  intro F _ _ f hm hs hp
  exact (ANTLocal.Ch20.Berlekamp.Handoff.combined_verified f hm hs hp).1

/-- The source's bound still holds after square-free preprocessing. The
program returns all irreducible factors with the correct multiplicities. -/
theorem theorem_20_6_5_sfdPreprocessedCost_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f)
          (C * (ell^3 + ell^2*Nat.size ell*Nat.size (Fintype.card F)))
          (C * (ell+1)^2) := by
  obtain ⟨code,C,pos,verified⟩ := ANTLocal.Ch20.Berlekamp.Handoff.sfd_verified
  exact ⟨code,C,pos,fun F _ _ f hm hp => (verified F f hm hp).1⟩



/-- Includes the source charge of one field operation per random draw. -/
theorem theorem_20_6_5_sfdPreprocessedCost_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f)
          (C * (ell^3 + ell^2*Nat.size ell*Nat.size (Fintype.card F)))
          (C * (ell+1)^2) := ANTLocal.Ch20.Berlekamp.Handoff.sfd_verified


namespace ANTLocal.Ch20.Berlekamp

/-- The B1 matrix implementation attains quadratic field storage on the
square-free inputs. Every completed run has stored the ell-by-ell matrix. -/
theorem matrix_berlekamp_space :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree →
        let ell := f.natDegree
        let input := polynomialInput [Fintype.card F] [f]
        RandomFieldRAM.LasVegasWithin code input (CompleteFactorization f)
          (C*(ell^3+ell^2*Nat.size ell*Nat.size (Fintype.card F))) (C*(ell+1)^2) ∧
        ∀ fuel state, state ∈ (RandomFieldRAM.run code input fuel).support →
          state.status = .done → input.fields.length + ell^2 ≤ state.fieldSpace := by
  refine ⟨ANTLocal.Ch20.Berlekamp.Handoff.combinedTape,8192,by decide,?_⟩
  intro F _ _ f hm hs hp
  have h := Handoff.combined_verified f hm hs hp
  exact ⟨h.1.1,h.2⟩


/-- Includes the source charge of one field operation per random draw. -/
theorem matrix_berlekamp_space_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree →
        let ell := f.natDegree
        let input := polynomialInput [Fintype.card F] [f]
        CountedRandomFieldRAM.LasVegasWithin code input (CompleteFactorization f)
          (C*(ell^3+ell^2*Nat.size ell*Nat.size (Fintype.card F))) (C*(ell+1)^2) ∧
        ∀ fuel state, state ∈ (RandomFieldRAM.run code input fuel).support →
          state.status = .done → input.fields.length + ell^2 ≤ state.fieldSpace := by
  refine ⟨ANTLocal.Ch20.Berlekamp.Handoff.combinedTape,8192,by decide,?_⟩
  intro F _ _ f hm hs hp
  exact (ANTLocal.Ch20.Berlekamp.Handoff.combined_verified f hm hs hp)

/-- Ordinary Cantor–Zassenhaus can stream the current gcd refinements and
store only a constant number of degree-ell coefficient arrays. -/
theorem cantor_zassenhaus_linear_space :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*ell^3*Nat.size (Fintype.card F)) (C*(ell+1)) := by
  obtain ⟨code,C,_,_,positive,_,_,run⟩ := CantorZassenhaus.complete_counted_linear
  refine ⟨code,C,positive,?_⟩
  intro F _ _ f hm hd
  exact (run F f hm hd).1.1


/-- Includes the source charge of one field operation per random draw. -/
theorem cantor_zassenhaus_linear_space_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*ell^3*Nat.size (Fintype.card F)) (C*(ell+1)) := by
  obtain ⟨code,C,_,_,positive,_,_,run⟩ := CantorZassenhaus.complete_counted_linear
  refine ⟨code,C,positive,?_⟩
  intro F _ _ f hm hd
  exact (run F f hm hd).1

/-- The speed comparison concerns the two displayed operation bounds. -/
theorem berlekamp_cz_budget_ratio (ell q : ℕ) (he : 0 < ell) (hq : 2 ≤ q) :
    ((ell : ℝ)^3 + (ell : ℝ)^2*Nat.size ell*Nat.size q) /
        ((ell : ℝ)^3*Nat.size q) =
      1 / (Nat.size q : ℝ) + (Nat.size ell : ℝ) / ell := by
  have hel : (ell : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hsize : (Nat.size q : ℝ) ≠ 0 := by
    have h : Nat.size q ≠ 0 := (Nat.size_pos.mpr (show 0 < q by omega)).ne'
    exact_mod_cast h
  field_simp

/-- Exercise 20.13's faster DDF/EDF implementation gives the final comparison. -/
theorem cantor_zassenhaus_variant_bound :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*(ell^3+ell^2*Nat.size (Fintype.card F)))
          (C*ell*(Nat.sqrt ell+1)) := fast_cantor_zassenhaus_variant


/-- The bound includes one unit per random draw. -/
theorem cantor_zassenhaus_variant_bound_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f) (C*(ell^3+ell^2*Nat.size (Fintype.card F)))
          (C*ell*(Nat.sqrt ell+1)):= fast_cantor_zassenhaus_variant_counted
end ANTLocal.Ch20.Berlekamp
