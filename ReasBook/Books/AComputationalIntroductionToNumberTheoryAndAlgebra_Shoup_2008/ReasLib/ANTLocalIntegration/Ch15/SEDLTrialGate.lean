/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRangeLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRangeGates
import Mathlib.Tactic

/-! The four comparisons following a word draw test the two exponents, the
nonzero flag and the modulus bound. They preserve the sampled bits on both exits. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.IntRAM AKS.IntProgram
attribute [local instance] Classical.propDecidable
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (NaturalWord)

def rangeTests : List Gate := [⟨243,246,249⟩, ⟨244,246,249⟩, ⟨248,245,250⟩, ⟨245,247,250⟩]
def trialGate (pc yes no : ℕ) : Program := gates yes no pc rangeTests

/-- The three constant words are outside the contiguous sampling window. -/
structure LimitWord (m : Memory) (B a len base w value : ℕ) : Prop where
  big : 259 ≤ base
  room : base+w ≤ B
  separate : base+w ≤ a ∨ a+len ≤ base
  bits : NaturalWord m base w value

structure GatePorts (m : Memory) (p q a w v B pq pp pz : ℕ) : Prop where
  big : 259 ≤ a
  room : a+(w+(w+v)) ≤ B
  u : m 243=(a:ℤ)
  exponentV : m 244=((a+w:ℕ):ℤ)
  unit : m 245=((a+w+w:ℕ):ℤ)
  qPtr : m 246=(pq:ℤ)
  pPtr : m 247=(pp:ℤ)
  zeroPtr : m 248=(pz:ℤ)
  shortWidth : m 249=(w:ℤ)
  longWidth : m 250=(v:ℤ)
  qBound : LimitWord m B a (w+(w+v)) pq w q
  pBound : LimitWord m B a (w+(w+v)) pp v p
  zero : LimitWord m B a (w+(w+v)) pz v 0

private theorem limitKeep {m z : Memory} {B a len base w value : ℕ}
    (h : LimitWord m B a len base w value)
    (fr : ∀ j, j≠0 → (j<a ∨ a+len≤j) → z j=m j) :
    NaturalWord z base w value :=
  h.bits.transport (fun i hi => fr _ (by have := h.big; omega) (by have := h.separate; omega))

/-- The deterministic gate segment runs on the actual post-draw state in
triple_law. Failure returns to the caller's retry address. -/
theorem trial_gate_run (P : Program) (pc yes no origin a w v t p q B pq pp pz : ℕ)
    (m : Memory) (x : Words w v) (ports : GatePorts m p q a w v B pq pp pz)
    (site : Placed P pc (trialGate pc yes no))
    (safe : StoreBound B (draw origin a w v t m x).core.memory) :
    ∃ out, BoundedPath P ⟨pc,(draw origin a w v t m x).core.memory⟩
      ⟨if InRange p q x then yes else no,out⟩ (9+14*w+14*v) B ∧
      NaturalWord out a w x.1.val ∧ NaturalWord out (a+w) w x.2.1.val ∧
      NaturalWord out (a+w+w) v x.2.2.val ∧ Frame (draw origin a w v t m x).core.memory out := by
  classical
  let z := (draw origin a w v t m x).core.memory
  obtain ⟨uWord,vWord,hWord,frame⟩ := draw_words origin a w v t m x (by have := ports.big; omega)
  have reg (i : ℕ) (lo : 0< i) (hi : i≤250) : z i=m i :=
    frame i (by omega) (Or.inl (by have := ports.big; omega))
  let ds : List (Gate × Values) := [
    (⟨243,246,249⟩,⟨a,pq,w,x.1.val,q⟩), (⟨244,246,249⟩,⟨a+w,pq,w,x.2.1.val,q⟩),
    (⟨248,245,250⟩,⟨pz,a+w+w,v,0,x.2.2.val⟩), (⟨245,247,250⟩,⟨a+w+w,pp,v,x.2.2.val,p⟩)]
  have ready : ∀ d∈ds, Operands d.1 d.2 B z := by
    intro d hd
    simp only [ds,List.mem_cons,List.not_mem_nil,or_false] at hd
    have lo := ports.big
    have hi := ports.room
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨by dsimp; decide,by dsimp; decide,lo,ports.qBound.big,by change a+w≤B; omega,ports.qBound.room,
        (reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.u,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.qPtr,
        (reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.shortWidth,by dsimp; decide,uWord,limitKeep ports.qBound frame⟩
    · exact ⟨by dsimp; decide,by dsimp; decide,by change 259≤a+w; omega,ports.qBound.big,by change a+w+w≤B; omega,
        ports.qBound.room,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.exponentV,
        (reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.qPtr,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.shortWidth,
        by dsimp; decide,vWord,limitKeep ports.qBound frame⟩
    · exact ⟨by dsimp; decide,by dsimp; decide,ports.zero.big,by change 259≤a+w+w; omega,ports.zero.room,
        by change a+w+w+v≤B; omega,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.zeroPtr,
        (reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.unit,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.longWidth,
        by dsimp; decide,limitKeep ports.zero frame,hWord⟩
    · exact ⟨by dsimp; decide,by dsimp; decide,by change 259≤a+w+w; omega,ports.pBound.big,
        by change a+w+w+v≤B; omega,ports.pBound.room,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.unit,
        (reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.pPtr,(reg _ (by dsimp; decide) (by dsimp; decide)).trans ports.longWidth,
        by dsimp; decide,hWord,limitKeep ports.pBound frame⟩
  obtain ⟨out,path,fr⟩ := gates_run P yes no B ds pc z site ready safe
  have matchRange : (∀ pair∈ds, pair.2.x<pair.2.y) ↔ InRange p q x := by
    simp [ds,InRange]
  have cost : ticks ds=9+14*w+14*v := by simp [ticks,ds]; omega
  have dest : (if ∀ pair∈ds, pair.2.x<pair.2.y then yes else no) =
      (if InRange p q x then yes else no) := by
    by_cases ok : InRange p q x
    · exact (if_pos (matchRange.mpr ok)).trans (if_pos ok).symm
    · exact (if_neg (fun h => ok (matchRange.mp h))).trans (if_neg ok).symm
  rw [dest, cost] at path
  exact ⟨out,path,uWord.transport (fun i _ => fr _ (by have := ports.big; omega)),
    vWord.transport (fun i _ => fr _ (by have := ports.big; omega)),
    hWord.transport (fun i _ => fr _ (by have := ports.big; omega)),fr⟩
end ANTLocal.Ch15.SEDLSampler
