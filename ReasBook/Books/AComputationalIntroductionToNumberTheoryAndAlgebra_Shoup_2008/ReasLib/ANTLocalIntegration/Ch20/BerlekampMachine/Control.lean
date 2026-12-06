/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Prepare
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Dispatch
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisCommon
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Factors

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

abbrev passLimitReg := 350
abbrev parityReg := 351
abbrev halvingReg := 352
abbrev twoReg := 353

theorem eq_branch_run {F : Type*} [Field F] (P : Program) (s : State F)
    {pc a b yes no : ℕ} (find : P[pc]?=some (det (.branchNatEq a b yes no)))
    (atPc : s.pc=pc) (running : s.status=.running) :
    DetPath P s {s with pc:=if s.naturals a=s.naturals b then yes else no} 1 := by
  apply DetPath.one (by simpa [atPc] using find)
  simp [FieldRAM.step,atPc,running,det_fetch find]

theorem lt_branch_run {F : Type*} [Field F] (P : Program) (s : State F)
    {pc a b yes no : ℕ} (find : P[pc]?=some (det (.branchNatLt a b yes no)))
    (atPc : s.pc=pc) (running : s.status=.running) :
    DetPath P s {s with pc:=if s.naturals a<s.naturals b then yes else no} 1 := by
  apply DetPath.one (by simpa [atPc] using find)
  simp [FieldRAM.step,atPc,running,det_fetch find]

theorem jump_run {F : Type*} [Field F] (P : Program) (s : State F)
    {pc target : ℕ} (find : P[pc]?=some (det (.jump target)))
    (atPc : s.pc=pc) (running : s.status=.running) :
    DetPath P s {s with pc:=target} 1 := by
  apply DetPath.one (by simpa [atPc] using find)
  simp [FieldRAM.step,atPc,running,det_fetch find]

theorem finite_after {F : Type*} [Field F] {P : Program} {s z : State F} {ticks : ℕ}
    (path : DetPath P s z ticks) (finite : FiniteMemory s) : FiniteMemory z := by
  induction path with
  | nil => exact finite
  | cons _ equal _ ih =>
    apply ih
    rw [← equal]
    exact finite.step _

theorem space_after {F : Type*} [Field F] [Fintype F] {P : Program} {s z : State F} {ticks : ℕ}
    (path : DetPath P s z ticks) : s.fieldSpace≤z.fieldSpace := by
  induction path with
  | nil => rfl
  | @cons s m _ n _ fetch tick _ ih =>
    have step := counted_det s 0 fetch
    rw [tick] at step
    have found : (m,0) ∈ (ANTLocal.Ch19.countedRandomStep P (s,0)).support := by rw [step]; simp
    exact (ANTLocal.Ch20.Proposal.TrialAccounting.counted_step_resources P (s,0) (m,0) found).1.trans ih


abbrev maxSpace (d : ℕ) : ℕ := 520*(d+1)^2

structure LiveAt {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (s : State F) (pc done : ℕ) (parts : List F[X]) : Prop where
  here : s.pc=pc
  live : s.status=.running
  controls : AgendaControls s (f.natDegree+1) r (Fintype.card F) done parts.length
  basis : BasisStored f g s
  pool : FactorPool s (f.natDegree+1) parts
  gap : GapZero s (f.natDegree+1)
  width : s.naturals binaryWidthReg=Nat.log 2 (Fintype.card F)
  parity : s.naturals parityReg=Fintype.card F%2
  memory : FiniteMemory s
  space : s.fieldSpace ≤ maxSpace f.natDegree

theorem clearReserve_fits (d : ℕ) : 80*(d+1) ≤ maxSpace d := by
  rw [maxSpace,pow_two,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  omega

theorem archive_after_pool (d n : ℕ) (bound : n ≤ d) :
    (128+n+1)*(d+1) ≤ archivedFieldBase (d+1) := by
  have coeff : 128+n+1 ≤ 512*(d+1) := by omega
  exact Nat.mul_le_mul_right _ coeff

theorem archive_fits (d : ℕ) : archivedFieldBase (d+1) ≤ maxSpace d := by
  rw [maxSpace,pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem archiveNat_after_pool (d r n : ℕ) (bound : n ≤ d) :
    widthAddress n < archivedWidthBase (d+1) r := by
  dsimp only [widthAddress,archivedWidthBase]
  omega

theorem poolBelowBudget {F : Type*} [Field F] {f : F[X]} {ps : List F[X]}
    (a : BlockAgenda f ps) :
    (128+ps.length+1)*(f.natDegree+1) ≤ maxSpace f.natDegree :=
  (archive_after_pool _ _ a.slotCount).trans (archive_fits _)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
