/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPPorts
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F]

structure transfer where
  source : ℕ
  ofs : ℕ
  into : ℕ
  offset : ℕ
  count : ℕ
  incA : ℕ
  incB : ℕ
  back : Bool
  mode : MPArray.Value

def transferHead (cfg : transfer) : List NatCommand :=
  [.add 91 (150+cfg.source) (150+cfg.ofs),.add 93 (150+cfg.into) (150+cfg.offset),
   .add 90 (150+cfg.count) 193,.constant 92 cfg.incA,.constant 94 cfg.incB,.constant 95 1,.constant 96 0]

def arrStage (a : transfer) (e ret : ℕ) : Program :=
  controlCode (transferHead a) ++ deterministic (MPArray.code a.mode a.back false (e+7) ret)

def address (back : Bool) (start stride i : ℕ) := if back then start-stride*i else start+stride*i

theorem arr_stage (P : Program) (a : transfer) (e ret : ℕ) (s : State F) {A B n cap : ℕ}
    (loc : Placed P e (arrStage a e ret)) (pc : s.pc=e) (lv : s.status=.running)
    (zero : s.naturals 193=0) (src : s.naturals (150+a.source)+s.naturals (150+a.ofs)=A)
    (dst : s.naturals (150+a.into)+s.naturals (150+a.offset)=B) (len : s.naturals (150+a.count)=n)
    (room : s.fieldSpace≤cap) (size : ∀ i<n, address a.back A a.incA i<cap ∧ B+a.incB*i<cap)
    (apart : a.mode=.copy → ∀ i<n, ∀ j<n, address a.back A a.incA i≠B+a.incB*j)
    (up : 0<a.incB) :
    ∃ ticks y, DetPath P s y ticks ∧ y.pc=ret ∧ y.status=.running ∧
      (∀ k,150≤k → y.naturals k=s.naturals k) ∧
      (∀ i<n, y.fields (B+a.incB*i)=MPArray.valueAt a.mode s (address a.back A a.incA i)) ∧
      (∀ k, (∀ i<n,k≠B+a.incB*i) → y.fields k=s.fields k) ∧ y.fieldOps=s.fieldOps ∧ y.fieldSpace≤cap := by
  obtain ⟨lh,lp⟩:=placed_append loc
  let ss:=controlState (transferHead a) s
  have prep:=control_run P e (transferHead a) s lh pc lv
  obtain ⟨sp,sl,sf,sc,sr⟩:=controlledState_frame (transferHead a) s
  have nt (j : ℕ) (hj : 150≤j) : ss.naturals j=s.naturals j := by
    simp (disch := omega) [ss,transferHead,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have cursor : MPArray.At ss (e+7) (address a.back A a.incA 0) (B+a.incB*0) a.incA a.incB n := by
    refine ⟨sp.trans (by rw [pc]; rfl),sl.trans lv,?_,?_,rfl,?_,rfl,rfl,rfl⟩ <;>
      simp (disch := omega) [ss,transferHead,controlState,NatCommand.apply,NatCommand.effect,
        Function.update_of_ne,zero,src,dst,len,address]
  have port : MPArray.placed (RandomFieldRAM.deterministicCode P) a.mode a.back false (e+7) ret:=placed_code lp
  obtain ⟨pp,ll,vs,frm,nn,ops,space⟩:=MPArray.array_run (RandomFieldRAM.deterministicCode P) a.mode a.back false
    (e+7) ret ss (address a.back A a.incA) (fun i ↦ B+a.incB*i) a.incA a.incB n cap port cursor
    (sr.trans_le room) size (fun i _ ↦ by cases h : a.back <;> simp [address,MPArray.shift,h,Nat.mul_succ] <;> omega)
    (fun i _ ↦ by simp [MPArray.shift,Nat.mul_succ,Nat.add_assoc]) apart (fun i _ j _ eq ↦
      Nat.eq_of_mul_eq_mul_left up (Nat.add_left_cancel eq))
  have path:=path_of_running P ss _ ll
  refine ⟨_,_,prep.trans path,pp,ll,?_,?_,?_,ops.trans sc,space⟩
  · intro j hj
    exact (nn j (by omega) (by omega) (by omega)).trans (nt j hj)
  · intro i hi
    rw [vs _ hi]
    cases h : a.mode <;> simp [MPArray.valueAt,show ss.fields=s.fields from sf]
  · intro j hj; exact (frm j hj).trans (congrFun sf j)
end ANTLocal.Ch18.MPReal
