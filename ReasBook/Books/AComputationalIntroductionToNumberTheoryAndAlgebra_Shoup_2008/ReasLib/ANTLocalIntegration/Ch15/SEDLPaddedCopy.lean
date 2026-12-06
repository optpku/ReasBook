/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicGeometry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLModPower
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM
abbrev Stable (m z:Memory) (d n:ℕ):Prop:=∀ i : ℕ, 128 ≤ i → (i < d ∨ d+n ≤ i) → z i=m i

def paddedCopy (src dst size full:ℕ):Block:=
  seq (stagedTransfer ⟨dst,dst,full⟩ true) (stagedTransfer ⟨src,dst,size⟩ false)

theorem padded_copy_run (P:Program) (pc B s d l n a:ℕ) (src dst size full:Fin 259) (m:Memory)
    (site:Occurs P pc (paddedCopy src dst size full))
    (lo:∀ i ∈ [src,dst,size,full],128 ≤ i.val)
    (ps:m src=(s:ℤ)) (pd:m dst=(d:ℤ)) (pl:m size=(l:ℤ)) (pn:m full=(n:ℤ))
    (sBig:259 ≤ s) (dBig:259 ≤ d) (sRoom:s+l ≤ B) (dRoom:d+n ≤ B) (scale:l ≤ n)
    (disj:separate s l d n) (word:NaturalWord m s l a) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+18,z⟩ (8+6*(l+n)) B ∧ NaturalWord z d n a ∧ Stable m z d n:=by
  obtain ⟨c1,c2⟩:=occurs_seq (a:=stagedTransfer ⟨dst,dst,full⟩ true) site rfl
  have hs:=lo src (by simp)
  have hd:=lo dst (by simp)
  have hl:=lo size (by simp)
  have hn:=lo full (by simp)
  obtain ⟨u,r1,zeros,fr1⟩:=stagedTransfer_run P pc d d n B ⟨dst,dst,full⟩ m true c1 hd hd hn pd pd pn dBig dBig dRoom dRoom (.inl le_rfl) safe
  have reg (i:Fin 259) (low:128 ≤ i.val):u i=m i:=fr1 _ low (.inl (by have:=i.isLt;omega))
  obtain ⟨z,r2,copy,fr2⟩:=stagedTransfer_run P (pc+9) s d l B ⟨src,dst,size⟩ u false c2 hs hd hl
    ((reg _ hs).trans ps) ((reg _ hd).trans pd) ((reg _ hl).trans pl) sBig dBig sRoom (by omega)
    (by rcases disj with h|h  <;> omega) (boundedPath_final r1)
  have wr:NaturalWord z d n a:=by
    refine ⟨word.fits.trans_le (Nat.pow_le_pow_right (by decide) scale),?_⟩
    intro i hi
    by_cases low:i < l
    · rw [copy _ low,fr1 _ (by omega) (by rcases disj with h|h  <;> omega)]
      exact word.digits i low
    · rw [fr2 _ (by omega) (.inr (by omega)),zeros _ hi]
      have small:a < 2^i:=word.fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [bit,Nat.div_eq_of_lt small]
  exact ⟨z,boundedPath_mono (boundedPath_trans r1 r2) (by omega),wr,
    fun i lo far=>(fr2 i lo (by omega)).trans (fr1 i lo far)⟩

def setOne (dst size:ℕ):Block:=seq (stagedTransfer ⟨dst,dst,size⟩ true)
  (op (.arithmetic .add (.constant 1) (.constant 0) (.indirect dst)))

theorem set_one_run (P:Program) (pc B d n:ℕ) (dst size:Fin 259) (m:Memory)
    (site:Occurs P pc (setOne dst size)) (hd:128 ≤ dst.val) (hs:128 ≤ size.val)
    (pd:m dst=(d:ℤ)) (pn:m size=(n:ℤ)) (big:259 ≤ d) (room:d+n ≤ B) (wide:0 < n) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (5+6*n) B ∧ NaturalWord z d n 1 ∧ Stable m z d n:=by
  obtain ⟨cle,head⟩:=occurs_seq (a:=stagedTransfer ⟨dst,dst,size⟩ true) site rfl
  obtain ⟨u,r1,zero,fr⟩:=stagedTransfer_run P pc d d n B ⟨dst,dst,size⟩ m true cle hd hd hs pd pd pn big big room room (.inl le_rfl) safe
  let z:=Function.update u d (1:ℤ)
  have uq:u dst=(d:ℤ):=(fr _ hd (.inl (by have:=dst.isLt;omega))).trans pd
  have hit:P.getD (pc+9) .halt=.arithmetic .add (.constant 1) (.constant 0) (.indirect dst):=head ⟨0,by change 0 < 1;decide⟩
  have r2:BoundedPath P ⟨pc+9,u⟩ ⟨pc+10,z⟩ 1 B:=registerWrite_path hit (x:=1) rfl (y:=0) rfl
    (by simp [arithmetic]) (by simp [address,uq]) (boundedPath_final r1) (by change 1 ≤ B;omega)
  have wr:NaturalWord z d n 1:=by
    refine ⟨Nat.one_lt_pow (by omega) (by decide),?_⟩
    intro j hj
    cases j with
    | zero=>simp [z,bit]
    | succ j=>
      rw [show z (d+(j+1))=u (d+(j+1)) from Function.update_of_ne (by omega) _ _,zero _ hj]
      have one:(1:ℕ) < 2^(j+1):=Nat.one_lt_pow (by omega) (by decide)
      simp [bit,Nat.div_eq_of_lt one]
  exact ⟨z,boundedPath_mono (boundedPath_trans r1 r2) (by omega),wr,
    fun i lo far=>(Function.update_of_ne (by omega :i≠d) _ _).trans (fr i lo far)⟩

end ANTLocal.Ch15.SEDLTrialMachine
