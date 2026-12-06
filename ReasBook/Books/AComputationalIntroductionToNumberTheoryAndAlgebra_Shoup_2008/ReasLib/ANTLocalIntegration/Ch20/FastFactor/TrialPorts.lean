/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SegmentLayout
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SqrtControl
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B1Machine ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

def trialSrc (W d : ℕ) := 162*W+9*d+4
def trialCoef (W d h : ℕ) := trialSrc W d+h*d

def trialLayoutPorts : List NatCommand :=
  [.copy 790 85,.constant 754 162,.mul 780 200 754,.constant 754 9,.mul 754 120 754,
   .add 780 780 754,.constant 754 4,.add 780 780 754,.mul 754 790 120,
   .add 781 780 754,.mul 754 790 790,.add 782 781 754,.add 783 782 754,
   .add 784 783 754,.add 785 784 754,.add 786 785 754,.add 787 786 754,
   .add 788 787 754,.add 789 788 754]

set_option maxRecDepth 4096 in
theorem trial_layout_ports {F : Type*} (s : State F) (W d h : ℕ)
    (sw : s.naturals 200=W) (dd : s.naturals 120=d)
    (hh : s.naturals 85=h) (zero : s.naturals ctlZero=0) :
    let z := controlState trialLayoutPorts s
    SegmentLayout z (trialSrc W d) (trialCoef W d h) h ∧
      (∀ i, i≠754 → (i < 780 ∨ 790 < i) → z.naturals i=s.naturals i) := by
  dsimp only
  constructor
  · constructor
    all_goals simp [trialLayoutPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      sw,dd,hh,zero,trialSrc,trialCoef] <;> ring
  · intro i a range
    simp only [trialLayoutPorts,controlState,List.foldl_cons,List.foldl_nil,NatCommand.copy,
      NatCommand.apply,NatCommand.effect]
    repeat rw [Function.update_of_ne (by omega)]

def trialPowerPorts : List NatCommand :=
  [.copy 14 202,.constant 15 0,.copy 17 120,.add 21 17 ctlOne,.add 22 21 17,.add 18 22 17,
   .add 23 18 17,.add 19 23 17,.add 93 19 17,.add 24 93 17,.add 20 24 17,.add 20 20 17,
   .add 756 21 ctlOne,.constant 755 8,.mul 755 755 17,.add 755 755 ctlOne,.add 755 755 ctlOne,
   .sub 754 789 781,.copy 799 201,.constant 800 1,.constant 801 2]

structure TrialPorts {F : Type*} (s : State F) (d k q : ℕ) : Prop where
  power : PowerRegs s d q 0
  row : RowControls s d
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1
  baseX : s.naturals 756=d+2
  lowLength : s.naturals 755=8*d+2
  reverse : s.naturals 799=k
  numeral : s.naturals 800=1
  two : s.naturals 801=2

set_option maxRecDepth 4096 in
theorem trial_power_ports {F : Type*} (s : State F) (d k q src p h : ℕ)
    (L : SegmentLayout s src p h) (dd : s.naturals 120=d) (kk : s.naturals 201=k)
    (qq : s.naturals 202=q) (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1) :
    let z := controlState trialPowerPorts s
    TrialPorts z d k q ∧ z.naturals 754=8*(h*h) ∧ SegmentLayout z src p h ∧
      (∀ i, 810 ≤ i → z.naturals i=s.naturals i) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | constructor | skip
    all_goals simp [trialPowerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      dd,kk,qq,zero,one] <;> omega
  · simp [trialPowerPorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,L.temp,L.work₁]
  · constructor
    all_goals simp only [trialPowerPorts,controlState,List.foldl_cons,List.foldl_nil,NatCommand.copy,
      NatCommand.apply,NatCommand.effect,Function.update_of_ne]
    all_goals first | exact L.table | exact L.work₁ | exact L.archive | exact L.work₂ |
      exact L.keepLeft | exact L.one₁ | exact L.one₂ | exact L.cur₁ | exact L.cur₂ | exact L.temp | exact L.width
  · intro i hi
    simp only [trialPowerPorts,controlState,List.foldl_cons,List.foldl_nil,NatCommand.copy,
      NatCommand.apply,NatCommand.effect]
    repeat rw [Function.update_of_ne (by omega)]

end ANTLocal.Ch20.FastFactor
end
