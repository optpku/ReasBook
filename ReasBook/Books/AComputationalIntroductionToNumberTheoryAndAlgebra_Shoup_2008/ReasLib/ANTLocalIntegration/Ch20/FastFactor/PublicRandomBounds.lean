/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FullFromEdf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
import Mathlib.Tactic

/-! The public counted/ordinary theorems use the same input, tape, bound and
outputs. Removing draw charges compares the actual expectations of those runs. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation EDFMachine CantorZassenhaus
open scoped ENNReal
universe u

private theorem public_band {F : Type*} [Field F] (g : F[X]) (k : ℕ) (h : EqualDegreeInput g k) : Band g k := by
  obtain ⟨mon,sq,deg,idx,parts⟩:=h
  have nonunit : ¬IsUnit g := fun hu => by rw [natDegree_eq_zero_of_isUnit hu] at deg;omega
  obtain ⟨p,ir,div⟩:=WfDvdMonoid.exists_irreducible_factor nonunit mon.ne_zero
  exact ⟨mon,sq,deg,idx,parts p ir div ▸ natDegree_le_of_dvd div mon.ne_zero,parts⟩

/-- The ordinary and counted measurements for one execution, including the
comparison between the expectations on the actual two random semantics. -/
def BothRandomBounds {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (spec : FieldRAM.Output F→Prop) (ops : ℝ≥0∞) (space : ℕ) : Prop :=
  CountedRandomFieldRAM.LasVegasWithin P I spec ops space ∧ RandomFieldRAM.LasVegasWithin P I spec ops space ∧
    RandomFieldRAM.expectedFieldOps P I ≤ CountedRandomFieldRAM.expectedOperations P I ∧
    CountedRandomFieldRAM.expectedOperations P I ≤ ops

theorem both_of_counted {F : Type*} [Field F] [Fintype F] {P : Program} {I : FieldRAM.Input F}
    {spec : FieldRAM.Output F→Prop} {ops : ℝ≥0∞} {space : ℕ}
    (run : CountedRandomFieldRAM.LasVegasWithin P I spec ops space) : BothRandomBounds P I spec ops space :=
  ⟨run,run.1,Proposal.TrialAccounting.expectedFieldOps_le_counted P I,run.2⟩

/-- One uniform child accepts the private finite scratch suffix and the book's
three-word public format, which is precisely the empty suffix. -/
theorem equal_degree_public_bounds (E : Program) (B : ℕ)
    (child : ∀ (F : Type u) [Field F] [Fintype F], BandChild E B F) :
    ∃ C : ℕ, 0<C ∧ ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      ∀ (g : F[X]) (k : ℕ), EqualDegreeInput g k →
        BothRandomBounds E (polynomialInput [k,Fintype.card F] [g]) (EqualDegreeOutput g k)
          (C*(Nat.size k*g.natDegree^2*(Nat.sqrt g.natDegree+1)+g.natDegree^2*Nat.size (Fintype.card F)))
          (C*g.natDegree*(Nat.sqrt g.natDegree+1)) := by
  refine ⟨B+1,Nat.succ_pos _,?_⟩
  intro F _ _ _ g k valid
  let q:=Fintype.card F
  let d:=g.natDegree
  let n:=blockPrice d k q
  have base:=child F g k [] (public_band g k valid)
  have input : callerInput k q g []=polynomialInput [k,q] [g] := by simp [callerInput,polynomialInput]
  rw [show callerInput k (Fintype.card F) g []=polynomialInput [k,q] [g] from input] at base
  have fee : (B:ℝ≥0∞)*(n:ℝ≥0∞)≤((B+1:ℕ):ℝ≥0∞)*((k.size:ℝ≥0∞)*(d:ℝ≥0∞)^2*((d.sqrt:ℝ≥0∞)+1)+
      (d:ℝ≥0∞)^2*(q.size:ℝ≥0∞)) := by
    exact_mod_cast (show B*n≤(B+1)*n from Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply both_of_counted
  refine ⟨⟨base.1.1,base.1.2.1,base.1.2.2.1.trans fee,?_⟩,base.2.trans fee⟩
  intro time s reach
  exact (base.1.2.2.2 time s reach).trans <| Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ B))) _

/-- The same single EDF certificate gives both public full-factorization contracts. -/
theorem full_public_bounds (E : Program) (B : ℕ)
    (child : ∀ (F : Type u) [Field F] [Fintype F], BandChild E B F) :
    ∃ (P : Program) (C : ℕ), 0<C ∧ ∀ (F : Type u) [Field F] [Fintype F],
      ∀ f : F[X], f.Monic → 0<f.natDegree →
        BothRandomBounds P (polynomialInput [Fintype.card F] [f]) (FullFactorization f)
          (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨P,C,hC,run⟩:=full_counted_of_fast_edf E B child
  exact ⟨P,C,hC,fun F _ _ f mon pos=>both_of_counted (run F f mon pos)⟩

end ANTLocal.Ch20.FastFactor
