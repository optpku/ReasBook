/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableFinish
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableStep
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Persistent registers and nonoverlapping storage for the complete DDF loop. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EdFComplexity Polynomial ANTLocal.Computation.FieldRAM DdfMachine DistinctDegree

structure TableLayout where
  degree : ℕ
  m : ℕ
  positive : 0 < degree
  blockPositive : 0 < m
  covers : degree ≤ (m-1)*m

def TableLayout.n (w : TableLayout) := w.degree+1
def TableLayout.U (w : TableLayout) := 2*w.n+2
def TableLayout.A (w : TableLayout) := factorFieldBase w.degree+2*w.degree+1
def TableLayout.B (w : TableLayout) := w.A+(w.m-1)*w.n
def TableLayout.cap (w : TableLayout) := w.B+w.m*w.n

theorem TableLayout.before_output (w : TableLayout) : w.U+w.n < factorFieldBase w.degree := by
  dsimp [U,n,factorFieldBase];omega

theorem TableLayout.table_start (w : TableLayout) :
    factorFieldBase w.degree+2*w.degree ≤ w.A ∧ w.A ≤ w.B ∧ w.B ≤ w.cap := by
  dsimp [A,B,cap];omega

/-- Global memory bound for the padded table layout with the compact output reserve. -/
theorem TableLayout.space_bound (w : TableLayout) (small : w.m ≤ 2*(Nat.sqrt w.degree+1)) :
    w.cap ≤ 40*w.degree*(Nat.sqrt w.degree+1) := by
  have pos := w.positive
  have wn : w.n ≤ 2*w.degree := by dsimp [n];omega
  have rows : w.m*w.n ≤ (2*(Nat.sqrt w.degree+1))*(2*w.degree) := Nat.mul_le_mul small wn
  have prev : (w.m-1)*w.n ≤ w.m*w.n := Nat.mul_le_mul_right w.n (Nat.sub_le ..)
  have unit : w.degree ≤ w.degree*(Nat.sqrt w.degree+1) := by nlinarith
  dsimp only [cap,B,A,factorFieldBase]
  nlinarith

structure TableRegs {F : Type*} (s : State F) (w : TableLayout) (d k : ℕ) : Prop where
  degree : s.naturals 60=w.degree
  residual : s.naturals 61=d
  zero : s.naturals 62=0
  one : s.naturals 63=1
  block : s.naturals 64=w.m
  index : s.naturals 65=k
  source : s.naturals 66=w.U
  row : s.naturals 72=w.n
  giant : s.naturals 82=w.A
  baby : s.naturals 83=w.B

structure TableBanks {F : Type*} [Field F] (s : State F) (w : TableLayout) (g : F[X]) (G H : ℕ → F[X]) : Prop where
  low : ∀ i < w.n, s.fields i=g.coeff i
  second : ∀ i < w.n, s.fields (w.n+i)=g.coeff i
  source : ∀ i < w.n, s.fields (w.U+i)=g.coeff i
  giant : ∀ j, 0 < j → j < w.m → ∀ i < w.n, s.fields (w.A+(j-1)*w.n+i)=(G j).coeff i
  baby : ∀ j, j < w.m → ∀ i < w.n, s.fields (w.B+j*w.n+i)=(H j).coeff i

structure TableReady {F : Type*} [Field F] [Fintype F] [DecidableEq F] (s : State F) (loop : ℕ) (w : TableLayout)
    (D : DdfState F) (G H : ℕ → F[X]) : Prop where
  pc : s.pc=loop
  live : s.status=.running
  regs : TableRegs s w D.f.natDegree D.k
  banks : TableBanks s w D.f G H
  stored : TableStored s w.degree D.L

/-- Register and coefficient invariants are unchanged across miscellaneous
natural instruction blocks which frame their persistent cells. -/
theorem TableRegs.transfer {F : Type*} {s z : State F} {w : TableLayout} {d k : ℕ}
    (v : TableRegs s w d k)
    (r : ∀ i, i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨ i=66 ∨ i=72 ∨ i=82 ∨ i=83 → z.naturals i=s.naturals i) :
    TableRegs z w d k := by
  exact ⟨(r _ (by decide)).trans v.degree,(r _ (by decide)).trans v.residual,
    (r _ (by decide)).trans v.zero,(r _ (by decide)).trans v.one,(r _ (by decide)).trans v.block,
    (r _ (by decide)).trans v.index,(r _ (by decide)).trans v.source,(r _ (by decide)).trans v.row,
    (r _ (by decide)).trans v.giant,(r _ (by decide)).trans v.baby⟩

theorem TableStored.transfer {F : Type*} [Semiring F] {s z : State F} {N : ℕ} {L : List (F[X]×ℕ)}
    (v : TableStored s N L) (reg : ∀ j, j=86 ∨ j=87 ∨ factorNatBase N ≤ j → z.naturals j=s.naturals j)
    (cells : ∀ j, factorFieldBase N ≤ j → z.fields j=s.fields j) : TableStored z N L := by
  exact ⟨(reg _ (Or.inl rfl)).trans v.fieldCount,(reg _ (Or.inr (Or.inl rfl))).trans v.naturalCount,
    fun j hj => by rw [cells _ (by omega)];exact v.fieldValues j hj,
    fun j hj => by rw [reg _ (Or.inr (Or.inr (by omega)))];exact v.naturalValues j hj⟩

def tableRoundCode (e finish : ℕ) : Program := tableGuardCode e finish ++
  ((tablePrepare.map EDFMachine.NatCommand.emit) ++ (tableStepCode (e+9) (e+107) ++
  (tableAppendCode (e+107) ++ (tableReloadCode (e+141) ++ tableReenterCode e))))

def tableLoopCode (e : ℕ) : Program := tableRoundCode e (e+195) ++ tableFinishCode (e+195)

theorem tableRoundCode_length (e finish : ℕ) : (tableRoundCode e finish).length=195 := by
  simp only [tableRoundCode,List.length_append,tableStepCode_length];rfl

theorem tableLoopCode_length (e : ℕ) : (tableLoopCode e).length=281 := by
  rw [tableLoopCode,List.length_append,tableRoundCode_length];rfl

end ANTLocal.Ch20.FastFactor
