/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLQuotientSetup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Compute the field inverse of a nonzero denominator using its binary word. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLQuotient
open ANTLocal.IntRAM AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM hiding bank
open CRT.BinaryMerge
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine

def exponentWord := stagedCombine ⟨216,221,225,231⟩ true
def fermatPower : Block := seq (paddedCopy 220 223 231 231)
  (seq (setOne 221 231) (seq exponentWord (powerTo 211 232 225 231 222)))

theorem inverse_eq_power {q : ℕ} [Fact q.Prime] (a : ZMod q) (h : a≠0) :
    a^(q-2)=a⁻¹ := by
  apply (mul_right_inj' h).mp
  have q2 := (Fact.out : Nat.Prime q).two_le
  rw [← pow_succ',show q-2+1=q-1 by omega,mul_inv_cancel₀ h]
  exact ZMod.pow_card_sub_one_eq_one h

private theorem preserve_sources {q w va i k x : ℕ} [Fact q.Prime] {U V : ZMod q} {m z : Memory}
    (s : Sources m w va U V) (big : stopAt w≤va) (kind : i=0 ∨ i=8 ∨ i=6)
    (len : k≤2*w) (out : NaturalWord z (bank w i) k x) (fr : Stable m z (bank w i) k) :
    Sources z w va U V := by
  have saved {b l a : ℕ} (hb : 259≤b) (h : NaturalWord m b l a)
      (apart : b+l≤bank w i ∨ bank w i+k≤b) : NaturalWord z b l a :=
    h.transport (fun j hj => fr _ (by omega) (by rcases apart with h|h <;> omega))
  refine ⟨s.ptr.frame (fun j lo hi => fr j (by omega) (.inl (by unfold bank; omega))),
    heap_after_naturalWord s.hp out fr,?_,?_,?_,?_⟩
  · apply saved (by unfold bank; omega) s.modQ
    rcases kind with rfl|rfl|rfl <;> unfold bank <;> omega
  · apply saved (by unfold bank; omega) s.minusOne
    rcases kind with rfl|rfl|rfl <;> unfold bank <;> omega
  · apply saved (by unfold bank; omega) s.numerator
    rcases kind with rfl|rfl|rfl <;> unfold bank <;> omega
  · apply saved (by unfold stopAt at big; omega) s.denom
    rcases kind with rfl|rfl|rfl <;> unfold bank stopAt at * <;> omega

structure Inverted {q : ℕ} [Fact q.Prime] (z : Memory) (w va : ℕ) (U V : ZMod q) : Prop where
  regs : ScalarPorts z w va
  heap : BinaryHeap (stopAt w) z
  modulus : NaturalWord z 260 w q
  numerator : NaturalWord z (bank w 12) (2*w) (-U).val
  inverse : NaturalWord z (bank w 30) (2*w) (V⁻¹).val

def inverseTicks (w : ℕ) : ℕ := (8+6*(w+w)) + (5+6*w) + (7+15*w) + powerCost w (2*w) w

set_option maxRecDepth 8000 in
theorem inverse_run {P : Program} {pc q w B va : ℕ} [Fact q.Prime] (U V : ZMod q) (nz : V≠0) (m : Memory)
    (site : Occurs P pc fermatPower) (hw : 1≤w) (top : stopAt w≤B) (fit : 2*q≤2^w)
    (big : stopAt w≤va) (cap : va+2*w≤B) (s : Sources m w va U V) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+450,z⟩ (inverseTicks w) B ∧ Inverted z w va U V := by
  have spl := occurs_seq (a:=paddedCopy 220 223 231 231) site rfl
  have nxt := occurs_seq (a:=setOne 221 231) spl.2 rfl
  have tail := occurs_seq (a:=exponentWord) nxt.2 rfl
  have q2 := (Fact.out : Nat.Prime q).two_le
  have vHigh : 259≤va := by unfold stopAt at big; omega
  have room (i : ℕ) (h : i≤30) : bank w i+2*w≤B := by
    have mul := Nat.mul_le_mul_right w h
    unfold bank stopAt at *; omega
  have r4 := room 4 (by decide)
  have r0 := room 0 (by decide)
  have nzp (i : ℕ) : 259≤bank w i := by unfold bank; omega
  obtain ⟨a,copy,qword,cf⟩ := padded_copy_run P pc B (bank w 4) (bank w 0) w w q 220 223 231 231 m spl.1
    (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> decide)
    (s.ptr (220,bank w 4) (by simp [scalars])) (by simpa [bank] using s.ptr (223,260) (by simp [scalars]))
    (s.ptr (231,w) (by simp [scalars])) (s.ptr (231,w) (by simp [scalars])) (nzp _) (nzp _)
    (by omega) (by omega) le_rfl (.inr (by unfold bank; omega)) s.modQ safe
  have sa := preserve_sources s big (Or.inl rfl) (by omega) qword cf
  have r8 := room 8 (by decide)
  obtain ⟨b,fill,one,ff⟩ := set_one_run P (pc+18) B (bank w 8) w 221 231 a nxt.1 (by decide) (by decide)
    (sa.ptr (221,bank w 8) (by simp [scalars])) (sa.ptr (231,w) (by simp [scalars]))
    (nzp _) (by omega) hw (boundedPath_final copy)
  have sb := preserve_sources sa big (Or.inr (Or.inl rfl)) (by omega) one ff
  have rq : NaturalWord b (bank w 0) w q := qword.transport (fun j hj => ff (bank w 0+j) (by unfold bank; omega) (.inl (by unfold bank; omega)))
  have r6 := room 6 (by decide)
  have r10 := room 10 (by decide)
  obtain ⟨c,sub,expo,ef⟩ := stagedCombine_run P (pc+28) (bank w 10) (bank w 8) (bank w 6) w (q-1) 1 B
    ⟨216,221,225,231⟩ b true tail.1 (by decide) (by decide) (by decide) (by decide)
    (sb.ptr (216,bank w 10) (by simp [scalars])) (sb.ptr (221,bank w 8) (by simp [scalars]))
    (sb.ptr (225,bank w 6) (by simp [scalars])) (sb.ptr (231,w) (by simp [scalars]))
    (nzp _) (nzp _) (nzp _) (by unfold compatibleWords bank; omega) (by unfold compatibleWords bank; omega)
    sb.minusOne one (by simp; omega) (boundedPath_final fill) (by omega) (by omega) (by omega)
  change NaturalWord c (bank w 6) w (q-2) at expo
  have sc := preserve_sources sb big (Or.inr (Or.inr rfl)) (by omega) expo ef
  have modulus : NaturalWord c 260 w q :=
    by
      have h := rq.transport (fun j hj => ef (bank w 0+j) (by unfold bank; omega) (.inl (by unfold bank; omega)))
      simpa [bank] using h
  have powerCfg : PowerPorts c q w :=
    ⟨sc.ptr (227,bank w 20) (by simp [scalars]),sc.ptr (228,bank w 22) (by simp [scalars]),
      sc.ptr (229,bank w 24) (by simp [scalars]),sc.ptr (230,bank w 26) (by simp [scalars]),
      sc.ptr (223,260) (by simp [scalars]),sc.ptr (231,w) (by simp [scalars]),sc.ptr (232,2*w) (by simp [scalars]),
      sc.ptr (240,0) (by simp [scalars]),sc.ptr (241,1) (by simp [scalars]),sc.ptr (242,260) (by simp [scalars]),modulus⟩
  have inp : AddressWord c 211 232 w B va (2*w) V.val :=
    ⟨by decide,by decide,sc.ptr (211,va) (by simp [scalars]),sc.ptr (232,2*w) (by simp [scalars]),
      vHigh,cap,Or.inr (by unfold stopAt square at *; omega),sc.denom⟩
  have exp : AddressWord c 225 231 w B (bank w 6) w (q-2) :=
    ⟨by decide,by decide,sc.ptr (225,bank w 6) (by simp [scalars]),sc.ptr (231,w) (by simp [scalars]),
      nzp _,by omega,Or.inl (by unfold bank work; omega),expo⟩
  obtain ⟨z,rpow,inv,heap,frame⟩ := power_to_run V 211 232 225 231 222 tail.2 powerCfg inp exp (by decide)
    (sc.ptr (222,bank w 30) (by simp [scalars])) (by unfold square bank; omega) (room _ (by decide))
    le_rfl le_rfl hw top fit sc.hp (boundedPath_final sub)
  rw [inverse_eq_power V nz] at inv
  have joined := boundedPath_trans copy (boundedPath_trans fill (boundedPath_trans sub rpow))
  refine ⟨z,boundedPath_mono joined (by unfold inverseTicks; omega),sc.ptr.frame ?_,heap,?_,?_,inv⟩
  · exact fun j lo hi => frame j lo (.inl (by unfold work; omega)) (.inl (by unfold bank; omega))
  · exact modulus.transport (fun j hj => frame _ (by omega) (.inl (by unfold work; omega)) (.inl (by unfold bank; omega)))
  · exact sc.numerator.transport (fun j hj => frame _ (by unfold bank; omega)
      (.inl (by unfold bank work; omega)) (.inl (by unfold bank; omega)))

end ANTLocal.Ch15.SEDLQuotient
