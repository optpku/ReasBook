/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRootAtom
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)

def rootTape (pc:ℕ):Program :=
  [.branch .eq (.direct 222) (.constant 0) (pc+178),
   .branch .ne (.indirect 220) (.constant 1) (pc+174)] ++
  (ANTLocal.RandomIntRAM.deterministicCode (rootAtom.emit (pc+2)) ++
   [.arithmetic .add (.direct 223) (.constant 1) (.direct 223),
    .arithmetic .add (.direct 220) (.constant 1) (.direct 220),
    .arithmetic .add (.direct 221) (.direct 196) (.direct 221),
    .arithmetic .sub (.direct 222) (.constant 1) (.direct 222),AKS.IntProgram.jump pc])

def rootValue (n:ℕ) (x:ℕ):List (Bool×ℕ)  →  ℕ
  | [] => x
  | (b,a)::tl => rootValue n (if b then x*a%n else x) tl
def selectedCount (l:List (Bool×ℕ)):ℕ := (l.filter (·.1)).length

theorem root_fold_run (P:Program) (pc n w B:ℕ) (loc:Placed P pc (rootTape pc)) (hw:0 < w) (space:2*n ≤ 2^w) :
     ∀  (xs:List (Bool×ℕ)) (ptr mask c x:ℕ) (m:Memory), x < n  →  ArithmeticReady n w B m  →
      binaryStop w ≤ ptr  →  binaryStop w ≤ mask  →  ptr+xs.length*w ≤ B  →  mask+xs.length ≤ B  →  c+selectedCount xs ≤ B  →
      m 220=(mask:ℤ)  →  m 221=(ptr:ℤ)  →  m 222=(xs.length:ℤ)  →  m 223=(c:ℤ)  →
      NaturalWord m (bank w 2) (2*w) x  →  ( ∀ i,w ≤ i → i < 2*w → m (bank w 1+i)=0)  →
      ( ∀ i (h:i < xs.length), (m (mask+i)=1 ↔ xs[i].1=true)  ∧  NaturalWord m (ptr+i*w) w xs[i].2  ∧  xs[i].2 < n)  →
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+178,z⟩ (xs.length*(rootAtomCost w+7)+1) B  ∧  ArithmeticReady n w B z  ∧
        NaturalWord z (bank w 2) (2*w) (rootValue n x xs)  ∧  z 223=((c+selectedCount xs:ℕ):ℤ)  ∧
        ( ∀ i,w ≤ i → i < 2*w → z (bank w 1+i)=0)  ∧
         ∀ i,188 ≤ i  →  (i < 220  ∨ 223 < i)  →  (i < bank w 1  ∨ bank w 5 ≤ i)  →  z i=m i := by
  obtain ⟨brs,rest⟩:=placed_append (xs:=[Instruction.branch .eq (.direct 222) (.constant 0) (pc+178),
    .branch .ne (.indirect 220) (.constant 1) (pc+174)]) loc
  change Placed P (pc+2) _ at rest
  obtain ⟨op,tail⟩:=placed_append rest
  have len : (ANTLocal.RandomIntRAM.deterministicCode (rootAtom.emit (pc+2))).length=171:=rootAtomLength _
  rw [len] at tail
  have atom : Occurs P (pc+2) rootAtom := fun i=>op i.val (by rw [len];exact i.isLt)
  have done : P.getD pc .halt=.branch .eq (.direct 222) (.constant 0) (pc+178):=brs 0 (by simp)
  have select : P.getD (pc+1) .halt=.branch .ne (.indirect 220) (.constant 1) (pc+174):=brs 1 (by simp)
  have plus : P.getD (pc+173) .halt=.arithmetic .add (.direct 223) (.constant 1) (.direct 223):=tail 0 (by simp)
  have maskStep : P.getD (pc+174) .halt=.arithmetic .add (.direct 220) (.constant 1) (.direct 220):=tail 1 (by simp)
  have rootStep : P.getD (pc+175) .halt=.arithmetic .add (.direct 221) (.direct 196) (.direct 221):=tail 2 (by simp)
  have fewer : P.getD (pc+176) .halt=.arithmetic .sub (.direct 222) (.constant 1) (.direct 222):=tail 3 (by simp)
  have go : P.getD (pc+177) .halt=AKS.IntProgram.jump pc:=tail 4 (by simp)
  intro xs;induction xs with
  | nil =>
    intro ptr mask c x m xn s tp tm rp rm cc mp src count selected acc pad data
    exact ⟨m,by simpa [comparison] using branch_path done (congrArg some (by simpa using count : m 222=0)) (y:=0) rfl s.safe,
      s,acc,by simpa [selectedCount] using selected,pad,fun _ _ _ _=>rfl⟩
  | cons h tl ih =>
    obtain ⟨tag,a⟩:=h
    intro ptr mask c x m xn s tp tm rp rm cc mp src count selected acc pad data
    have h0:=data 0 (by simp);simp only [Nat.add_zero,zero_mul,List.getElem_cons_zero] at h0
    have cNext : c+(if tag then 1 else 0)+selectedCount tl ≤ B := by cases tag  <;> simpa [selectedCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cc
    simp only [List.length_cons,Nat.add_mul,one_mul] at rp rm count
    have check : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by
      simpa [comparison,show (tl.length:ℤ)+1≠0 by omega] using branch_path done (congrArg some count) (y:=0) rfl s.safe
    have bit : ANTLocal.IntRAM.read m (.indirect 220)=some (m mask):=by simp [ANTLocal.IntRAM.read,mp]
    have br:=branch_path select bit (y:=1) rfl s.safe
    let c' := c+(if tag then 1 else 0)
    let x' := if tag then x*a%n else x
    have choice : ∃u,BoundedPath P ⟨pc+1,m⟩ ⟨pc+174,u⟩ (rootAtomCost w+2) B  ∧  ArithmeticReady n w B u  ∧
        NaturalWord u (bank w 2) (2*w) x'  ∧  u 223=(c':ℤ)  ∧  ( ∀ i,w ≤ i → i < 2*w → u (bank w 1+i)=0)  ∧
         ∀ i,188 ≤ i → i≠223 → (i < bank w 1  ∨ bank w 5 ≤ i) → u i=m i := by
      cases tag with
      | false =>
        have off:m mask≠1:=by simp_all
        exact ⟨m,boundedPath_mono (by simpa [comparison,off] using br) (by omega),s,acc,by simpa [c'] using selected,pad,fun _ _ _ _=>rfl⟩
      | true =>
        have on:m mask=1:=h0.1.mpr rfl
        have hbr:BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,m⟩ 1 B:=by simpa [comparison,on] using br
        obtain ⟨v,pv,ev,av,padV,fr⟩:=root_atom_run P (pc+2) n w B x a ptr m atom s hw space xn h0.2.2 acc h0.2.1 tp (by omega) src pad
        have vc:v 223=(c:ℤ):=(fr _ (by decide) (.inl (by dsimp [bank];omega))).trans selected
        let u:=Function.update v 223 ((c+1:ℕ):ℤ)
        have inc : BoundedPath P ⟨pc+173,v⟩ ⟨pc+174,u⟩ 1 B:=registerWrite_path plus
          (congrArg some vc) (y:=1) rfl (by simp [arithmetic]) rfl ev.safe (by change c+1 ≤ B;simp only [if_true] at cNext;omega)
        have keep (i:ℕ) (neq:i≠223):u i=v i:=Function.update_of_ne neq _ _
        exact ⟨u,boundedPath_mono (boundedPath_trans hbr (boundedPath_trans pv inc)) (by omega),
          ev.controls_frame (boundedPath_final inc) (fun _ l h=>keep _ (by omega)) (fun _ h=>keep _ (by omega)),
          av.transport (fun i _=>keep _ (by dsimp [bank];omega)),by simp [u,c'],
          fun i wi hi=>(keep _ (by dsimp [bank];omega)).trans (padV i wi hi),fun i lo ne away=>(keep i ne).trans (fr i lo away)⟩
    obtain ⟨u,body,env,val,countU,padU,fr⟩:=choice
    have reg (i:ℕ) (lo:188 ≤ i) (hi:i < 223):u i=m i:=fr i lo (by omega) (.inl (by dsimp [bank];omega))
    let v:=Function.update u 220 ((mask+1:ℕ):ℤ)
    let q:=Function.update v 221 ((ptr+w:ℕ):ℤ)
    let z:=Function.update q 222 (tl.length:ℤ)
    have maskUp:BoundedPath P ⟨pc+174,u⟩ ⟨pc+175,v⟩ 1 B:=registerWrite_path maskStep
      (congrArg some ((reg 220 (by decide) (by decide)).trans mp)) (y:=1) rfl (by simp [arithmetic]) rfl env.safe (by change mask+1 ≤ B;omega)
    have rVal:v 221=(ptr:ℤ):=(Function.update_of_ne (by decide : 221≠220) _ _).trans ((reg _ (by decide) (by decide)).trans src)
    have width:v 196=(w:ℤ):=(Function.update_of_ne (by decide : 196≠220) _ _).trans env.ctrl.width
    have rootUp:BoundedPath P ⟨pc+175,v⟩ ⟨pc+176,q⟩ 1 B:=registerWrite_path rootStep
      (congrArg some rVal) (congrArg some width) (by simp [arithmetic]) rfl (boundedPath_final maskUp) (by change ptr+w ≤ B;omega)
    have nVal:q 222=((tl.length+1:ℕ):ℤ):=by simpa [q,v] using (reg _ (by decide) (by decide)).trans count
    have bound:tl.length ≤ B:=by have b:=s.safe 222;rw [count] at b;change tl.length+1 ≤ B at b;omega
    have decr:BoundedPath P ⟨pc+176,q⟩ ⟨pc+177,z⟩ 1 B:=registerWrite_path fewer
      (congrArg some nVal) (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final rootUp) bound
    have same (i:ℕ) (away:i < 220 ∨ 222 < i):z i=u i:=(Function.update_of_ne (by omega : i≠222) _ _).trans
      ((Function.update_of_ne (by omega : i≠221) _ _).trans (Function.update_of_ne (by omega : i≠220) _ _))
    have stable (i:ℕ) (hi:binaryStop w ≤ i):z i=m i:=(same i (.inr (by dsimp [binaryStop] at hi;omega))).trans
      (fr i (by dsimp [binaryStop] at hi;omega) (by dsimp [binaryStop] at hi;omega) (.inr (by dsimp [bank,binaryStop] at hi ⊢;omega)))
    have restData (i:ℕ) (hi:i < tl.length): (z (mask+1+i)=1 ↔ tl[i].1=true)  ∧  NaturalWord z (ptr+w+i*w) w tl[i].2  ∧  tl[i].2 < n:=by
      have d:=data (i+1) (by simpa)
      simp only [List.getElem_cons_succ,Nat.add_mul,one_mul] at d
      have eq1:mask+1+i=mask+(i+1):=by omega
      have eq2:ptr+w+i*w=ptr+(i*w+w):=by omega
      exact ⟨by rw [stable _ (by omega),eq1];exact d.1,eq2 ▸ d.2.1.transport (fun j _=>stable _ (by omega)),d.2.2⟩
    have zenv:=env.controls_frame (boundedPath_final decr) (fun i l h=>same i (.inl (by omega))) (fun i h=>same i (.inr (by omega)))
    have xlt:x' < n:=by dsimp [x'];split  <;> first|exact xn|exact Nat.mod_lt _ (by omega)
    obtain ⟨out,again,outEnv,outVal,outCount,outPad,keep⟩:=ih (ptr+w) (mask+1) c' x' z xlt zenv (by omega) (by omega) (by omega) (by omega) cNext
      (by simp [z,q,v]) (by simp [z,q]) (Function.update_self ..) ((same 223 (.inr (by decide))).trans countU)
      (val.transport (fun i _=>same _ (.inr (by dsimp [bank];omega)))) (fun i lo hi=>(same _ (.inr (by dsimp [bank];omega))).trans (padU i lo hi)) restData
    refine ⟨out,boundedPath_mono (boundedPath_trans check (boundedPath_trans body (boundedPath_trans maskUp (boundedPath_trans rootUp
      (boundedPath_trans decr (boundedPath_trans (jump_path go zenv.safe) again)))))) (by rw [List.length_cons,Nat.succ_mul];omega),outEnv,outVal,?_,outPad,?_⟩
    · cases tag  <;> simpa [c',selectedCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using outCount
    · intro i lo exclude away;exact (keep i lo exclude away).trans ((same i (by omega)).trans (fr i lo (by omega) away))
end ANTLocal.Ch15.SEFProduct
