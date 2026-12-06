/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BankPlan
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentMerge
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp
open ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.B1Machine

/-- Persistent pointers on the loop boundary. Four work rows precede the
single-step seed and the two rows holding the current binary accumulator. -/
structure SegmentLayout {F : Type*} (s : State F) (src p h : ℕ) : Prop where
  table : s.naturals 780=src
  work₁ : s.naturals 781=p
  archive : s.naturals 782=p+h*h
  work₂ : s.naturals 783=p+2*(h*h)
  keepLeft : s.naturals 784=p+3*(h*h)
  one₁ : s.naturals 785=p+4*(h*h)
  one₂ : s.naturals 786=p+5*(h*h)
  cur₁ : s.naturals 787=p+6*(h*h)
  cur₂ : s.naturals 788=p+7*(h*h)
  temp : s.naturals 789=p+8*(h*h)
  width : s.naturals 790=h

theorem SegmentLayout.keep {F : Type*} {s z : State F} {src p h : ℕ}
    (layout : SegmentLayout s src p h) (regs : ∀ i, 753 < i → z.naturals i=s.naturals i) :
    SegmentLayout z src p h := by
  constructor
  all_goals rw [regs _ (by decide)]
  all_goals first | exact layout.table | exact layout.work₁ | exact layout.archive |
    exact layout.work₂ | exact layout.keepLeft | exact layout.one₁ | exact layout.one₂ |
    exact layout.cur₁ | exact layout.cur₂ | exact layout.temp | exact layout.width

structure SegmentBase {F : Type*} [Field F] (s : State F) (e : ℕ) (f : F[X]) : Prop where
  pc : s.pc=e
  live : s.status=.running
  ctrl : RowControls s f.natDegree
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  modulus : ∀ j<f.natDegree, s.fields j=f.coeff j
  clear : ∀ j<2*f.natDegree, s.fields (6*f.natDegree+1+j)=0

def SegmentResult.base {F : Type*} [Field F] {s : State F} {e : ℕ} {f v : F[X]}
    (a : SegmentResult s e f v) : SegmentBase s e f :=
  ⟨a.pc,a.live,a.ctrl,a.zero,a.one,a.modulus,a.clear⟩

structure SegmentRows {F : Type*} [Field F] (s : State F) (p d w : ℕ) (one cur : F[X] × F[X]) : Prop where
  seedX : ∀ j < d, s.fields (p+4*w+j)=one.1.coeff j
  seedY : ∀ j < d, s.fields (p+5*w+j)=one.2.coeff j
  curX : ∀ j < d, s.fields (p+6*w+j)=cur.1.coeff j
  curY : ∀ j < d, s.fields (p+7*w+j)=cur.2.coeff j
  padX : ∀ j, d≤j → j<w → s.fields (p+j)=0
  padY : ∀ j, d≤j → j<w → s.fields (p+2*w+j)=0

theorem copiedCells_hit {F : Type*} (v : ℕ → F) (a b d i : ℕ) (hi : i<d) :
    copiedCells a b d v (b+i)=v (a+i) := by simp [copiedCells,hi]
theorem copiedCells_skip {F : Type*} (v : ℕ → F) (a b d i : ℕ) (hi : i < b ∨ b + d ≤ i) :
    copiedCells a b d v i=v i := by simp only [copiedCells,if_neg (by omega : ¬ (b ≤ i ∧ i < b + d))]

abbrev stagePlan : List BankPair := [(787,21),(791,781),(792,783),(788,784),(93,18)]

def stagePorts : List NatCommand :=
  [.copy powerSlot 780,.copy powerLeft 790,.copy hornerTable 780,.copy hornerCoeffs 781,
   .copy hornerTemp 789,.copy hornerWidth 790,.copy hornerLeft 790]

def stageSegmentCode (e : ℕ) : Program :=
  bankPlanCode e stagePlan ++ ([det (.fieldConst 18 1)] ++ controlCode stagePorts)

end ANTLocal.Ch20.FastFactor
end
