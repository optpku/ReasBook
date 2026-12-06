/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectedKernel
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine

def sumTape (pc:ℕ) : Program := [
  .branch .eq (.direct 32) (.constant 0) (pc+7),
  .branch .ne (.indirect 30) (.constant 1) (pc+3),
  .arithmetic .add (.direct 34) (.indirect 31) (.direct 34),
  .arithmetic .add (.direct 30) (.constant 1) (.direct 30),
  .arithmetic .add (.direct 31) (.direct 33) (.direct 31),
  .arithmetic .sub (.direct 32) (.constant 1) (.direct 32),
  jump pc]

def weighted (xs : List (Bool×ℕ)) := (xs.map (fun p=>if p.1 then p.2 else 0)).sum
theorem weighted_cons (b : Bool) (x:ℕ) (xs : List (Bool×ℕ)) : weighted ((b,x)::xs)=(if b then x else 0)+weighted xs := rfl

theorem selected_sum_run (P : Program) (pc B delta : ℕ) (loc : Placed P pc (sumTape pc)) :
    ∀ (xs : List (Bool×ℕ)) (mask src total : ℕ) (m : Memory),
      35≤mask → 35≤src → mask+xs.length≤B → src+xs.length*delta≤B → total+weighted xs≤B → StoreBound B m →
      m 30=(mask:ℤ) → m 31=(src:ℤ) → m 32=(xs.length:ℤ) → m 33=(delta:ℤ) → m 34=(total:ℤ) →
      (∀ i (h:i<xs.length), (m (mask+i)=1 ↔ xs[i].1=true) ∧ m (src+i*delta)=(xs[i].2:ℤ)) →
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+7,z⟩ (7*xs.length+1) B ∧ z 34=((total+weighted xs:ℕ):ℤ) ∧
        ∀ j,35≤j→z j=m j := by
  have stop : P.getD pc .halt=.branch .eq (.direct 32) (.constant 0) (pc+7):=loc 0 (by simp [sumTape])
  have test : P.getD (pc+1) .halt=.branch .ne (.indirect 30) (.constant 1) (pc+3):=loc 1 (by simp [sumTape])
  have add : P.getD (pc+2) .halt=.arithmetic .add (.direct 34) (.indirect 31) (.direct 34):=loc 2 (by simp [sumTape])
  have msk : P.getD (pc+3) .halt=.arithmetic .add (.direct 30) (.constant 1) (.direct 30):=loc 3 (by simp [sumTape])
  have row : P.getD (pc+4) .halt=.arithmetic .add (.direct 31) (.direct 33) (.direct 31):=loc 4 (by simp [sumTape])
  have dec : P.getD (pc+5) .halt=.arithmetic .sub (.direct 32) (.constant 1) (.direct 32):=loc 5 (by simp [sumTape])
  have loop : P.getD (pc+6) .halt=jump pc:=loc 6 (by simp [sumTape])
  intro xs;induction xs with
  | nil =>
    intro mask src tot m lm ls cm cs ct safe p q cnt st v data
    exact ⟨m,by simpa [comparison] using branch_path stop (congrArg some cnt) (y:=0) rfl safe,by simpa [weighted] using v,fun _ _=>rfl⟩
  | cons h tl ih =>
    obtain ⟨tag,val⟩:=h
    intro mask src tot m lm ls cm cs ct safe p q cnt st v data
    simp only [List.length_cons,Nat.add_mul,one_mul] at cm cs cnt
    rw [weighted_cons] at ct
    have head:=data 0 (by simp)
    simp only [Nat.add_zero,zero_mul,List.getElem_cons_zero] at head
    have start : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,show (tl.length:ℤ)+1≠0 by omega] using branch_path stop (congrArg some cnt) (y:=0) rfl safe
    let s:=tot+(if tag then val else 0)
    let u:=if tag then Function.update m 34 (s:ℤ) else m
    have choice : BoundedPath P ⟨pc+1,m⟩ ⟨pc+3,u⟩ 2 B := by
      have bit : ANTLocal.IntRAM.read m (.indirect 30)=some (m mask) := by simp [ANTLocal.IntRAM.read,p]
      have br:=branch_path test bit (y:=1) rfl safe
      cases tag with
      | false =>
        have off:m mask≠1:=by simp_all
        exact boundedPath_mono (by simpa [comparison,off,u] using br) (by decide)
      | true =>
        have on:m mask=1:=head.1.mpr rfl
        have toAdd : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,m⟩ 1 B := by simpa [comparison,on] using br
        have rval : ANTLocal.IntRAM.read m (.indirect 31)=some (val:ℤ):=by simp [ANTLocal.IntRAM.read,q,head.2]
        have write : BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,Function.update m 34 (s:ℤ)⟩ 1 B :=
          registerWrite_path add (congrArg some v) rval (by simp [arithmetic,s]) rfl safe (by change s≤B;dsimp [s];simp only [if_true] at ct;omega)
        simpa [u] using boundedPath_trans toAdd write
    have fr (j:ℕ) (ne:j≠34) : u j=m j := by cases tag <;> simp [u,Function.update_of_ne ne]
    have totalU : u 34=(s:ℤ) := by cases tag <;> simp [u,s,v]
    let v1:=Function.update u 30 ((mask+1:ℕ):ℤ)
    let v2:=Function.update v1 31 ((src+delta:ℕ):ℤ)
    let v3:=Function.update v2 32 (tl.length:ℤ)
    have p1 : BoundedPath P ⟨pc+3,u⟩ ⟨pc+4,v1⟩ 1 B:=registerWrite_path msk (congrArg some ((fr 30 (by decide)).trans p))
      (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final choice) (by change mask+1≤B;omega)
    have rowptr : v1 31=(src:ℤ):=by simpa [v1] using (fr 31 (by decide)).trans q
    have strideV : v1 33=(delta:ℤ):=by simpa [v1] using (fr 33 (by decide)).trans st
    have p2 : BoundedPath P ⟨pc+4,v1⟩ ⟨pc+5,v2⟩ 1 B:=registerWrite_path row (congrArg some rowptr) (congrArg some strideV)
      (by simp [arithmetic]) rfl (boundedPath_final p1) (by change src+delta≤B;omega)
    have count : v2 32=((tl.length+1:ℕ):ℤ):=by simpa [v2,v1] using (fr 32 (by decide)).trans cnt
    have p3 : BoundedPath P ⟨pc+5,v2⟩ ⟨pc+6,v3⟩ 1 B:=registerWrite_path dec (congrArg some count) (y:=1) rfl
      (by simp [arithmetic]) rfl (boundedPath_final p2) (by change tl.length≤B;omega)
    have same (j:ℕ) (lo:35≤j):v3 j=m j:=by
      simp only [v3,v2,v1,Function.update_of_ne (show j≠32 by omega),Function.update_of_ne (show j≠31 by omega),
        Function.update_of_ne (show j≠30 by omega),fr j (by omega)]
    have more (i : ℕ) (hi:i<tl.length) :
        (v3 (mask+1+i)=1 ↔ tl[i].1=true) ∧ v3 (src+delta+i*delta)=(tl[i].2:ℤ) := by
      have hh:=data (i+1) (by simp;omega)
      rw [same (mask+1+i) (by omega),same (src+delta+i*delta) (by omega)]
      rw [show mask+1+i=mask+(i+1) by omega,show src+delta+i*delta=src+(i+1)*delta by rw [Nat.add_mul,one_mul];omega]
      exact hh
    obtain ⟨z,path,answer,keep⟩:=ih (mask+1) (src+delta) s v3 (by omega) (by omega) (by omega) (by omega)
      (by dsimp [s];omega) (boundedPath_final p3) (by simp [v3,v2,v1]) (by simp [v3,v2]) (Function.update_self ..)
      (by simpa [v3,v2] using strideV) (by simpa [v3,v2,v1] using totalU) more
    refine ⟨z,boundedPath_mono (boundedPath_trans start (boundedPath_trans choice (boundedPath_trans p1 (boundedPath_trans p2
      (boundedPath_trans p3 (boundedPath_trans (jump_path loop (boundedPath_final p3)) path)))))) (by simp;omega),?_,fun j lo=>(keep j lo).trans (same j lo)⟩
    simpa only [weighted_cons,s,Nat.add_assoc] using answer

end ANTLocal.Ch15.SEFCollection
