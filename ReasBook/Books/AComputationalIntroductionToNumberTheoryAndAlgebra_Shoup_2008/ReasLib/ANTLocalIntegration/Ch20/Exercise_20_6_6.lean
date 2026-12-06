/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaBand
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DdfAlgorithm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusAlgorithm
public import Mathlib.RingTheory.AdjoinRoot
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_4
public import Mathlib.Data.Nat.Dist
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
theorem irreducible_frobenius_difference {F : Type*} [Field F] [Fintype F]
    (i j : ℕ) (hij : i ≠ j) (g : F[X]) (hg : Irreducible g) :
    g ∣ X^(Fintype.card F^i)-X^(Fintype.card F^j) ↔ g.natDegree ∣ Nat.dist i j := by
  classical
  letI : Fact (Irreducible g) := ⟨hg⟩
  let q := Fintype.card F
  let x := AdjoinRoot.root g
  have test (a b : ℕ) :
      g ∣ (X ^ a - X ^ b : F[X]) ↔ x ^ a = x ^ b := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp [x, sub_eq_zero]
  have cancel (k : ℕ) : Function.Injective (fun z : AdjoinRoot g ↦ z ^ (q ^ k)) := by
    have inj : Function.Injective (FiniteField.frobeniusAlgHom F (AdjoinRoot g)) :=
      (FiniteField.frobeniusAlgHom F (AdjoinRoot g)).injective
    have it := inj.iterate k
    rw [FiniteField.coe_frobeniusAlgHom, pow_iterate] at it
    exact it
  have ordered (a b : ℕ) (le : b ≤ a) :
      x ^ (q ^ a) = x ^ (q ^ b) ↔ g.natDegree ∣ a-b := by
    have ha : a = (a-b)+b := by omega
    have unpack : x ^ (q ^ a) = (x ^ (q ^ (a-b))) ^ (q ^ b) := by
      rw [← pow_mul, ← pow_add, ← ha]
    have base := DistinctDegree.irreducible_dvd_frobenius_iff hg (a-b)
    rw [← base]
    have single := test (q^(a-b)) 1
    simp only [pow_one] at single
    rw [single, unpack]
    exact (cancel b).eq_iff
  rw [test]
  rcases le_total j i with h | h
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact ordered i j h
  · rw [Nat.dist_eq_sub_of_le h, eq_comm]
    exact ordered j i h
noncomputable def babyGiantExponents (m : ℕ) : List ℕ :=
  (List.range (m-1)).map (fun i ↦ i+1) ++ (List.range (m-1)).map (fun i ↦ (i+1)*m)
theorem baby_giant_frobenius_tables (A : ℕ) (hA : 0 < A) :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f : F[X]) (m : ℕ),
        f.Monic → 0 < f.natDegree → 0 < m → m ≤ A*(Nat.sqrt f.natDegree+1) →
        ∃ (out : FieldRAM.Output F) (b : List F[X]), b.length=(babyGiantExponents m).length ∧
          out.naturals=b.map (fun g ↦ g.natDegree+1) ∧
          out.fields=(b.map polynomialCoefficients).flatten ∧
          (∀ i : Fin b.length, (b.get i).degree < f.degree ∧
            AdjoinRoot.mk f (b.get i)=(AdjoinRoot.root f)^
              (Fintype.card F^((babyGiantExponents m)[i.val]?.getD 0))) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [m,Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  exact FastFactor.frobenius_tables_algorithm A hA
theorem fast_distinct_degree_factorization :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          factorizationOutput out factors ∧ distinctDegreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  exact FastFactor.fast_ddf_algorithm
theorem fast_cantor_zassenhaus_variant :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f]) (FullFactorization f)
          (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨P,C,hC,all⟩ := FastFactor.full_public_bounds FastFactor.Agenda.program _ FastFactor.Agenda.uniform_band
  refine ⟨P,C,hC,?_⟩
  intro F _ _ f mon pos
  classical
  exact (all F f mon pos).2.1

/-- Includes the source charge of one field operation per random draw. -/
theorem fast_cantor_zassenhaus_variant_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X], f.Monic → 0 < f.natDegree →
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f]) (FullFactorization f)
          (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨P,C,hC,all⟩ := FastFactor.full_public_bounds FastFactor.Agenda.program _ FastFactor.Agenda.uniform_band
  refine ⟨P,C,hC,?_⟩
  intro F _ _ f mon pos
  classical
  exact (all F f mon pos).1
end ANTLocal.Ch20
