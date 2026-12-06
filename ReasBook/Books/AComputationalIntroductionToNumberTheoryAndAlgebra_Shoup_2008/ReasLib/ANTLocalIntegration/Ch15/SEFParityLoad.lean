/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSourceParitySolver
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
import Mathlib.Tactic

/-! Form the parity part of an augmented matrix row directly from the
stored nonnegative exponents, without overwriting the exponents used to
reconstruct the two final products. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine

def parityCopy (pc : ℕ) : Program := [
  .branch .eq (reg 32) (imm 0) (pc+8),
  .arithmetic .div (ind 30) (imm 2) (dst 33),
  .arithmetic .mul (reg 33) (imm 2) (dst 33),
  .arithmetic .sub (ind 30) (reg 33) (.indirect 31),
  .arithmetic .add (reg 30) (imm 1) (dst 30),
  .arithmetic .add (reg 31) (imm 1) (dst 31),
  .arithmetic .sub (reg 32) (imm 1) (dst 32),
  jump pc]

theorem parity_number (a : ℕ) : ((a%2:ℕ):ℤ)=encodeBit (entryBit (a:ℤ)) := by
  have v : (((a:ℤ):ZMod 2)).val=a%2 := by simp [ZMod.val_natCast]
  have one : a%2=0 ∨ a%2=1 := by omega
  rcases one with h|h
  · have zero : ((a:ℤ):ZMod 2)=0 := ZMod.val_injective 2 (by simpa [h] using v)
    unfold entryBit;rw [zero,h];rfl
  · have nzero : ((a:ℤ):ZMod 2)≠0 := fun ex=>by rw [ex] at v;simp [h] at v
    unfold entryBit;rw [decide_eq_true nzero,h];rfl

theorem parityCopy_run (P : Program) (pc B : ℕ) (loc : Placed P pc (parityCopy pc))
    (k a b : ℕ) (m : Memory) (src : m 30=(a:ℤ)) (dest : m 31=(b:ℤ)) (len : m 32=(k:ℤ))
    (lo : 259 ≤ a) (apart : a+k ≤ b) (room : b+k ≤ B) (safe : StoreBound B m)
    (pos : ∀ i<k, 0≤m (a+i)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+8,z⟩ (1+8*k) B ∧ z 31=((b+k:ℕ):ℤ) ∧
      (∀ i<k, z (b+i)=encodeBit (entryBit (m (a+i)))) ∧
      ∀ i, 34 ≤ i → (i<b ∨ b+k ≤ i) → z i=m i := by
  have f0 : P.getD pc .halt=.branch .eq (reg 32) (imm 0) (pc+8) := loc 0 (by change 0<8;decide)
  have f1 : P.getD (pc+1) .halt=.arithmetic .div (ind 30) (imm 2) (dst 33) := loc 1 (by change 1<8;decide)
  have f2 : P.getD (pc+2) .halt=.arithmetic .mul (reg 33) (imm 2) (dst 33) := loc 2 (by change 2<8;decide)
  have f3 : P.getD (pc+3) .halt=.arithmetic .sub (ind 30) (reg 33) (.indirect 31) := loc 3 (by change 3<8;decide)
  have f4 : P.getD (pc+4) .halt=.arithmetic .add (reg 30) (imm 1) (dst 30) := loc 4 (by change 4<8;decide)
  have f5 : P.getD (pc+5) .halt=.arithmetic .add (reg 31) (imm 1) (dst 31) := loc 5 (by change 5<8;decide)
  have f6 : P.getD (pc+6) .halt=.arithmetic .sub (reg 32) (imm 1) (dst 32) := loc 6 (by change 6<8;decide)
  have f7 : P.getD (pc+7) .halt=jump pc := loc 7 (by change 7<8;decide)
  induction k generalizing a b m with
  | zero =>
    exact ⟨m,by simpa [comparison] using branch_path f0 (congrArg some len) (y:=0) rfl safe,
      by simpa using dest,fun _ h=>by omega,fun _ _ _=>rfl⟩
  | succ k ih =>
    have start : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by simpa [comparison,show (k:ℤ)+1≠0 by omega] using branch_path f0 (congrArg some len) (y:=0) rfl safe
    let v:=(m a).toNat
    have val : m a=(v:ℤ) := (Int.toNat_of_nonneg (by simpa using pos 0 (by omega))).symm
    have vb : v ≤ B := by simpa [val] using safe a
    let mq:=Function.update m 33 ((v/2:ℕ):ℤ)
    let mu:=Function.update mq 33 ((v/2*2:ℕ):ℤ)
    let mb:=Function.update mu b ((v%2:ℕ):ℤ)
    let ma:=Function.update mb 30 ((a+1:ℕ):ℤ)
    let mt:=Function.update ma 31 ((b+1:ℕ):ℤ)
    let mn:=Function.update mt 32 (k:ℤ)
    have q : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,mq⟩ 1 B := registerWrite_path f1 ((indirect_read src).trans (congrArg some val)) (y:=2) rfl
      (by simp [arithmetic,Int.fdiv_eq_ediv_of_nonneg _ (by decide : (0:ℤ)≤2)]) rfl safe (by change v/2≤B;omega)
    have double : BoundedPath P ⟨pc+2,mq⟩ ⟨pc+3,mu⟩ 1 B := registerWrite_path f2 (congrArg some (show mq 33=((v/2:ℕ):ℤ) from Function.update_self ..)) (y:=2) rfl
      (by simp [arithmetic]) rfl (boundedPath_final q) (by change v/2*2≤B;omega)
    have a30 : mu 30=(a:ℤ) := by simpa [mu,mq] using src
    have b31 : mu 31=(b:ℤ) := by simpa [mu,mq] using dest
    have av : mu a=(v:ℤ) := by simpa [mu,mq,Function.update_of_ne (show a≠33 by omega)] using val
    have push : BoundedPath P ⟨pc+3,mu⟩ ⟨pc+4,mb⟩ 1 B := registerWrite_path f3 ((indirect_read a30).trans (congrArg some av))
      (congrArg some (show mu 33=((v/2*2:ℕ):ℤ) from Function.update_self ..))
      (by simp only [arithmetic,Option.some.injEq];omega) (indirect_address b31) (boundedPath_final double) (by change v%2≤B;omega)
    have aa : mb 30=(a:ℤ) := (Function.update_of_ne (by omega : 30≠b) _ _).trans a30
    have bb : ma 31=(b:ℤ) := (Function.update_of_ne (by decide : 31≠30) _ _).trans ((Function.update_of_ne (by omega : 31≠b) _ _).trans b31)
    have ss : mt 32=((k+1:ℕ):ℤ) := by simpa [mt,ma,mb,mu,mq,Function.update_of_ne (show 32≠b by omega)] using len
    have nx1 : BoundedPath P ⟨pc+4,mb⟩ ⟨pc+5,ma⟩ 1 B := registerWrite_path f4 (congrArg some aa) (y:=1) rfl
      (by simp [arithmetic]) rfl (boundedPath_final push) (by change a+1≤B;omega)
    have nx2 : BoundedPath P ⟨pc+5,ma⟩ ⟨pc+6,mt⟩ 1 B := registerWrite_path f5 (congrArg some bb) (y:=1) rfl
      (by simp [arithmetic]) rfl (boundedPath_final nx1) (by change b+1≤B;omega)
    have nx3 : BoundedPath P ⟨pc+6,mt⟩ ⟨pc+7,mn⟩ 1 B := registerWrite_path f6 (congrArg some ss) (y:=1) rfl
      (by simp [arithmetic]) rfl (boundedPath_final nx2) (by change k≤B;omega)
    have back := jump_path f7 (boundedPath_final nx3)
    have head : BoundedPath P ⟨pc,m⟩ ⟨pc,mn⟩ 8 B :=
      boundedPath_trans start (boundedPath_trans q (boundedPath_trans double (boundedPath_trans push (boundedPath_trans nx1 (boundedPath_trans nx2 (boundedPath_trans nx3 back))))))
    have frame (i : ℕ) (lo : 34 ≤ i) (ne : i≠b) : mn i=m i := by
      simp [mn,mt,ma,mb,mu,mq,Function.update_of_ne (by omega : i≠30),Function.update_of_ne (by omega : i≠31),
        Function.update_of_ne (by omega : i≠32),Function.update_of_ne (by omega : i≠33),Function.update_of_ne ne]
    obtain ⟨z,p,endPtr,rows,out⟩ := ih (a+1) (b+1) mn (by simp [mn,mt,ma]) (by simp [mn,mt]) (Function.update_self ..)
      (by omega) (by omega) (by omega) (boundedPath_final head)
      (fun i hi=>by rw [frame _ (by omega) (by omega),show a+1+i=a+(i+1) by omega];exact pos _ (by omega))
    refine ⟨z,boundedPath_mono (boundedPath_trans head p) (by omega),by simpa only [Nat.add_assoc,Nat.add_comm 1 k] using endPtr,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        have atB : mn b=((v%2:ℕ):ℤ) := by simp [mn,mt,ma,mb,Function.update_of_ne (by omega : b≠30),Function.update_of_ne (by omega : b≠31),Function.update_of_ne (by omega : b≠32)]
        simpa [val] using (out b (by omega) (.inl (by omega))).trans (atB.trans (parity_number v))
      | succ i =>
        have parts:=rows i (by omega)
        rw [frame _ (by omega) (by omega)] at parts
        simpa only [show b+1+i=b+(i+1) by omega,show a+1+i=a+(i+1) by omega] using parts
    · intro i hi far;exact (out i hi (by omega)).trans (frame i hi (by omega))
end AntStatements.Ch15.SEFParityRows
