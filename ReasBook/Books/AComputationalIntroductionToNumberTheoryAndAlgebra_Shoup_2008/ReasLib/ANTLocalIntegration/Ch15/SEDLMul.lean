/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCellWrite
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

/-- A fresh modular product. The output bank may contain a previous
residue. Its full two-word span is reset before the real MAC executes. -/
def mulTape (pc:ℕ):Program:=
  RandomIntRAM.deterministicCode (eraseCell.emit pc) ++ RandomIntRAM.deterministicCode (coefficientUpdate.emit (pc+9))
def mulTicks (w:ℕ):ℕ:=(4+6*(2*w))+coefficientTicks w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
theorem mul_run {P:Program} {pc q ax ay out tmp mod w L stop B:ℕ} [Fact q.Prime]
    {m:Memory} (x y:ZMod q) (loc:Placed P pc (mulTape pc))
    (geom:CoefficientLayout ax ay out tmp mod w L stop B) (outCap:out+2*w≤B)
    (cfg:CoefficientControls m ax ay out tmp mod w)
    (left:NaturalWord m ax w x.val) (right:NaturalWord m ay (2*w) y.val)
    (div:NaturalWord m mod w q) (fit:2*q≤2^w)
    (protect:∀j<w,Outside (ax+j) out (2*w) ∧ Outside (mod+j) out (2*w))
    (rhs:∀j<2*w,Outside (ay+j) out (2*w)) (hp:BinaryHeap stop m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+146,z⟩ (mulTicks w) B ∧
      NaturalWord z out (2*w) (x*y).val ∧ BinaryHeap stop z ∧
      ∀i,128≤ i → Outside i out (2*w) → Outside i tmp (2*w) → z i=m i := by
  obtain ⟨zeroSite,macSite⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (eraseCell.emit pc)) loc
  have len:(RandomIntRAM.deterministicCode (eraseCell.emit pc)).length=9:=rfl
  rw [len] at macSite
  have big:=geom.remainderFits.1
  obtain ⟨s,erased,blank,frame⟩:=stagedTransfer_run P pc out out (2*w) B ⟨182,182,186⟩ m true
    (fun i=>zeroSite i.val i.isLt) (by decide) (by decide) (by decide) cfg.oReg cfg.oReg cfg.uReg
    big big outCap outCap (.inl le_rfl) safe
  have keep(i)(lo:128≤ i)(hi:i<259):s i=m i:=frame i lo (.inl (by omega))
  have regs:CoefficientControls s ax ay out tmp mod w:=by
    constructor
    all_goals apply (keep _ (by decide) (by decide)).trans
    all_goals first|exact cfg.qReg|exact cfg.bReg|exact cfg.oReg|exact cfg.tReg|exact cfg.dReg|exact cfg.wReg|exact cfg.uReg|exact cfg.zeroReg|exact cfg.oneReg|exact cfg.seedReg
  have cpy {a k v:ℕ} (word:NaturalWord m a k v) (lo:259≤a) (off:∀j<k,Outside (a+j) out (2*w)):
      NaturalWord s a k v:=word.transport (fun j hi=>frame _ (by omega) (off j hi))
  have hp':BinaryHeap stop s:=by
    intro j lo hi
    by_cases hh:out≤j ∧ j<out+2*w
    · have z:=blank (j-out) (by omega)
      rw [Nat.add_sub_of_le hh.1] at z
      change s j=0 at z
      omega
    · rw [frame j (by omega) (by omega)];exact hp j lo hi
  have qp:0<q:=(Fact.out:q.Prime).pos
  obtain ⟨z,ran,written,heap,fr⟩:=coefficient_update_run P (pc+9) ax ay out tmp mod w L stop B s
    x.val y.val 0 q (fun i=>macSite i.val i.isLt) geom regs (cpy left geom.multiply.qBig (fun j h=>(protect j h).1))
    (cpy right geom.multiply.curBig rhs) (NaturalWord.zero (fun j h=>blank j h))
    (cpy div geom.divisorFits.1 (fun j h=>(protect j h).2)) qp fit (ZMod.val_lt _) (ZMod.val_lt _) qp
    hp' (boundedPath_final erased)
  refine ⟨z,boundedPath_trans erased ran,?_,heap,?_⟩
  · simpa only [Nat.zero_add,ZMod.val_mul] using written
  · intro i lo so st
    have weak:Outside i out w:=by rcases so with h|h <;> unfold Outside <;> omega
    exact (fr i lo weak st).trans (frame i lo so)
end ANTLocal.Ch15.SEDLElim
