/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputMultiply
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (bit NaturalWord)
def digitsTape (pc:ℕ) : Program := [
  .branch .eq (.direct 1) (.direct 2) (pc+7),
  .arithmetic .div (.direct 0) (.constant 2) (.direct 3),
  .arithmetic .mul (.direct 3) (.constant 2) (.direct 4),
  .arithmetic .sub (.direct 0) (.direct 4) (.indirect 1),
  .arithmetic .add (.direct 3) (.constant 0) (.direct 0),
  .arithmetic .add (.direct 1) (.constant 1) (.direct 1),
  jump pc]

theorem digits_run (P:Program) (pc B:ℕ) (loc:Placed P pc (digitsTape pc)) :
    ∀ (w a off : ℕ) (m:Memory), 5≤off → off+w≤B→StoreBound B m→m 0=(a:ℤ)→m 1=(off:ℤ)→m 2=((off+w:ℕ):ℤ)→
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+7,z⟩ (7*w+1) B ∧ (∀j<w, z (off+j)=bit a j) ∧
      ∀ j,5≤j→(j<off ∨off+w≤j)→z j=m j := by
  have b : P.getD pc .halt=.branch .eq (.direct 1) (.direct 2) (pc+7):=loc 0 (by simp [digitsTape])
  have q : P.getD (pc+1) .halt=.arithmetic .div (.direct 0) (.constant 2) (.direct 3):=loc 1 (by simp [digitsTape])
  have t : P.getD (pc+2) .halt=.arithmetic .mul (.direct 3) (.constant 2) (.direct 4):=loc 2 (by simp [digitsTape])
  have d : P.getD (pc+3) .halt=.arithmetic .sub (.direct 0) (.direct 4) (.indirect 1):=loc 3 (by simp [digitsTape])
  have cp : P.getD (pc+4) .halt=.arithmetic .add (.direct 3) (.constant 0) (.direct 0):=loc 4 (by simp [digitsTape])
  have inc : P.getD (pc+5) .halt=.arithmetic .add (.direct 1) (.constant 1) (.direct 1):=loc 5 (by simp [digitsTape])
  have go : P.getD (pc+6) .halt=jump pc:=loc 6 (by simp [digitsTape])
  intro w
  induction w with
  | zero =>
    intro a off m lo cap safe input rp ep
    have eq : m 2=(off:ℤ):=by simpa using ep
    exact ⟨m,by simpa [comparison] using branch_path b (congrArg some rp) (congrArg some eq) safe,by simp,fun _ _ _=>rfl⟩
  | succ w ih =>
    intro a off m lo cap safe input rp ep
    have bound : a≤B:=by have h:=safe 0;rw [input] at h;exact h
    have different : (off:ℤ)≠((off+(w+1):ℕ):ℤ):=by exact_mod_cast (show off≠off+(w+1) by omega)
    have lead : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by
      simpa only [comparison,decide_eq_true_eq,if_neg different] using branch_path b (congrArg some rp) (congrArg some ep) safe
    let v1:=Function.update m 3 ((a/2:ℕ):ℤ)
    let v2:=Function.update v1 4 ((a/2*2:ℕ):ℤ)
    let v3:=Function.update v2 off ((a%2:ℕ):ℤ)
    let v4:=Function.update v3 0 ((a/2:ℕ):ℤ)
    let v5:=Function.update v4 1 ((off+1:ℕ):ℤ)
    have p1 : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,v1⟩ 1 B:=registerWrite_path q (congrArg some input) (y:=2) rfl
      (by simp [arithmetic,Int.fdiv_eq_ediv_of_nonneg _ (show (0:ℤ)≤2 by decide)]) rfl safe (by change a/2≤B;omega)
    have p2 : BoundedPath P ⟨pc+2,v1⟩ ⟨pc+3,v2⟩ 1 B:=registerWrite_path t (congrArg some (show v1 3=((a/2:ℕ):ℤ) from Function.update_self ..))
      (y:=2) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change a/2*2≤B;omega)
    have r0 : v2 0=(a:ℤ):=by simpa [v2,v1] using input
    have r1 : v2 1=(off:ℤ):=by simpa [v2,v1] using rp
    have p3 : BoundedPath P ⟨pc+3,v2⟩ ⟨pc+4,v3⟩ 1 B:=registerWrite_path d (congrArg some r0)
      (congrArg some (show v2 4=((a/2*2:ℕ):ℤ) from Function.update_self ..))
      (by simp only [arithmetic,Option.some.injEq];omega) (by simp [address,r1]) (boundedPath_final p2) (by change a%2≤B;omega)
    have r3 : v3 3=((a/2:ℕ):ℤ):=by simp [v3,v2,v1,Function.update_of_ne (show 3≠off by omega)]
    have p4 : BoundedPath P ⟨pc+4,v3⟩ ⟨pc+5,v4⟩ 1 B:=registerWrite_path cp (congrArg some r3)
      (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p3) (by change a/2≤B;omega)
    have r1' : v4 1=(off:ℤ):=by simpa [v4,v3,Function.update_of_ne (show 1≠off by omega)] using r1
    have p5 : BoundedPath P ⟨pc+5,v4⟩ ⟨pc+6,v5⟩ 1 B:=registerWrite_path inc (congrArg some r1')
      (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p4) (by change off+1≤B;omega)
    have same (j:ℕ) (lj:5≤j) (skip:j≠off):v5 j=m j:=by
      simp only [v5,v4,v3,v2,v1,Function.update_of_ne (show j≠1 by omega),Function.update_of_ne (show j≠0 by omega),
        Function.update_of_ne skip,Function.update_of_ne (show j≠4 by omega),Function.update_of_ne (show j≠3 by omega)]
    have endp:v5 2=((off+1+w:ℕ):ℤ):=by
      rw [show off+1+w=off+(w+1) by omega];simpa [v5,v4,v3,v2,v1,Function.update_of_ne (show 2≠off by omega)] using ep
    obtain ⟨z,rep,bits,frame⟩:=ih (a/2) (off+1) v5 (by omega) (by omega) (boundedPath_final p5)
      (by simp [v5,v4]) (Function.update_self ..) endp
    refine ⟨z,boundedPath_mono (boundedPath_trans lead (boundedPath_trans p1 (boundedPath_trans p2
      (boundedPath_trans p3 (boundedPath_trans p4 (boundedPath_trans p5 (boundedPath_trans (jump_path go (boundedPath_final p5)) rep))))))) (by omega),?_,?_⟩
    · intro j hj;cases j with
      | zero => rw [Nat.add_zero,frame _ lo (.inl (by omega))]
                simp [v5,v4,v3,Function.update_of_ne (show off≠1 by omega),Function.update_of_ne (show off≠0 by omega),bit]
      | succ j => rw [show off+(j+1)=off+1+j by omega,bits j (by omega)];simp [bit,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]
    · intro j lj far;exact (frame _ lj (by omega)).trans (same _ lj (by omega))
end ANTLocal.Ch15.SEFProduct
