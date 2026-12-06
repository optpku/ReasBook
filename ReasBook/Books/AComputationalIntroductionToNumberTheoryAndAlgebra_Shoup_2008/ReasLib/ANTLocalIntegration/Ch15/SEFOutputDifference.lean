/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputMultiply
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFResidueGuard
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram AKS.PowerRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM hiding bank

def compareBanks (pc i j lt eq gt:ℕ):Program:=
  [assign (reg 197) cmpRemaining]++compareCode (pc+1) (190+i) (190+j) lt eq gt

theorem compareBanks_run (P:Program) (pc i j lt eq gt n w B x y:ℕ) (m:Memory)
    (loc:Placed P pc (compareBanks pc i j lt eq gt)) (il:i<6) (jl:j<6)
    (ready:ArithmeticReady n w B m)
    (xw:NaturalWord m (bank w i) (2*w) x) (yw:NaturalWord m (bank w j) (2*w) y):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨if x<y then lt else if x=y then eq else gt,z⟩ (2+14*w) B ∧
      ArithmeticReady n w B z ∧ (∀k,187 ≤ k→z k=m k):=by
  obtain ⟨head,tail⟩:=placed_append (xs:=[assign (reg 197) cmpRemaining]) loc
  let u:=Function.update m cmpRemaining ((2*w:ℕ):ℤ)
  have room:=ready.cap
  have ib:2*i*w ≤ 10*w:=Nat.mul_le_mul_right w (by omega)
  have jb:2*j*w ≤ 10*w:=Nat.mul_le_mul_right w (by omega)
  have first:BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B:=assign_path (head 0 (by decide))
    (congrArg some ready.ctrl.wide) ready.safe (by change 2*w ≤ B;dsimp [binaryStop]at room;omega)
  have keeps (k:ℕ) (h:187 ≤ k):u k=m k:=Function.update_of_ne (by dsimp [cmpRemaining];omega) _ _
  obtain ⟨z,last,zf⟩:=compare_words_run P (pc+1) (190+i) (190+j) (bank w i) (bank w j) (2*w) x y B lt eq gt u tail
    (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by dsimp [bank,binaryStop]at room ⊢;omega) (by dsimp [bank,binaryStop]at room ⊢;omega)
    (by dsimp [cmpRemaining,cmpA,cmpB];omega) (by dsimp [cmpRemaining,cmpA,cmpB];omega)
    ((keeps _ (by omega)).trans (ready.ctrl.bankPtr i il)) ((keeps _ (by omega)).trans (ready.ctrl.bankPtr j jl))
    (Function.update_self ..) (xw.transport (fun k hk=>keeps _ (by dsimp [bank];omega)))
    (yw.transport (fun k hk=>keeps _ (by dsimp [bank];omega))) (boundedPath_final first)
  have frame (k:ℕ) (hk:187 ≤ k):z k=m k:=(zf k (by dsimp [cmpRemaining];omega)
    (by dsimp [cmpA];omega) (by dsimp [cmpB];omega)).trans (keeps k hk)
  have ctrl:Ports z w:=⟨fun k hk=>(frame _ (by omega)).trans (ready.ctrl.bankPtr k hk),
    (frame _ (by decide)).trans ready.ctrl.width,(frame _ (by decide)).trans ready.ctrl.wide,
    (frame _ (by decide)).trans ready.ctrl.zero,(frame _ (by decide)).trans ready.ctrl.one,
    (frame _ (by decide)).trans ready.ctrl.seed⟩
  refine ⟨z,?_,⟨ctrl,ready.modulus.transport (fun k hk=>frame _ (by dsimp [bank];omega)),?_,boundedPath_final last,room⟩,frame⟩
  · exact boundedPath_mono (boundedPath_trans first last) (by omega)
  · intro k hk hi;rw [frame k (by omega)];exact ready.heap k hk hi

def subtractBanks (i j:ℕ):Block:=stagedCombine ⟨190+i,190+j,193,197⟩ true

theorem subtractBanks_run (P:Program) (pc i j n w B x y:ℕ) (m:Memory)
    (loc:Occurs P pc (subtractBanks i j)) (il:i<3) (jl:j<3)
    (ready:ArithmeticReady n w B m)
    (xw:NaturalWord m (bank w i) (2*w) x) (yw:NaturalWord m (bank w j) (2*w) y) (order:y ≤ x):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+21,z⟩ (7+30*w) B ∧
      ArithmeticReady n w B z ∧ NaturalWord z (bank w 3) (2*w) (x-y) ∧
      ∀k,188 ≤ k→(k<bank w 3 ∨ bank w 3+2*w ≤ k)→z k=m k:=by
  have room:=ready.cap
  have ib:2*i*w ≤ 4*w:=Nat.mul_le_mul_right w (by omega)
  have jb:2*j*w ≤ 4*w:=Nat.mul_le_mul_right w (by omega)
  obtain ⟨z,path,word,keep⟩:=stagedCombine_run P pc (bank w i) (bank w j) (bank w 3) (2*w) x y B
    ⟨190+i,190+j,193,197⟩ m true loc (by change 128 ≤ 190+i;omega) (by change 128 ≤ 190+j;omega) (by change 128 ≤ 193;decide) (by change 128 ≤ 197;decide)
    (ready.ctrl.bankPtr i (by omega)) (ready.ctrl.bankPtr j (by omega)) (ready.ctrl.bankPtr 3 (by decide)) ready.ctrl.wide
    (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by right;left;dsimp [bank];omega) (by right;left;dsimp [bank];omega) xw yw order ready.safe
    (by dsimp [bank,binaryStop]at room ⊢;omega) (by dsimp [bank,binaryStop]at room ⊢;omega)
    (by dsimp [bank,binaryStop]at room ⊢;omega)
  simp only [if_true]at word
  have frame (k:ℕ) (lo:188 ≤ k) (hi:k<259):z k=m k:=keep k (by omega) (.inl (by dsimp [bank];omega))
  have ctrl:Ports z w:=⟨fun k hk=>(frame _ (by omega) (by omega)).trans (ready.ctrl.bankPtr k hk),
    (frame _ (by decide) (by decide)).trans ready.ctrl.width,(frame _ (by decide) (by decide)).trans ready.ctrl.wide,
    (frame _ (by decide) (by decide)).trans ready.ctrl.zero,(frame _ (by decide) (by decide)).trans ready.ctrl.one,
    (frame _ (by decide) (by decide)).trans ready.ctrl.seed⟩
  refine ⟨z,by simpa only [←Nat.mul_assoc,Nat.reduceMul]using path,⟨ctrl,?_,?_,boundedPath_final path,room⟩,word,fun k lo hi=>keep k (by omega) hi⟩
  · exact ready.modulus.transport (fun k hk=>keep _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega)))
  · intro k lo hi
    by_cases hit:bank w 3 ≤ k ∧ k<bank w 3+2*w
    · have bits:=word.binary (k-bank w 3) (by omega)
      rw [Nat.add_sub_of_le hit.1]at bits
      rcases bits with h|h <;>rw [h] <;>decide
    · rw [keep k (by omega) (by omega)];exact ready.heap k lo hi

def differenceCode (pc:ℕ):Program:=compareBanks pc 0 2 (pc+8) (pc+30) (pc+30)++
  (RandomIntRAM.deterministicCode ((subtractBanks 2 0).emit (pc+8))++
  ([jump (pc+51)]++RandomIntRAM.deterministicCode ((subtractBanks 0 2).emit (pc+30))))

theorem difference_run (P:Program) (pc n w B x y:ℕ) (m:Memory)
    (loc:Placed P pc (differenceCode pc)) (ready:ArithmeticReady n w B m)
    (xw:NaturalWord m (bank w 0) (2*w) x) (yw:NaturalWord m (bank w 2) (2*w) y):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+51,z⟩ (10+44*w) B ∧
      ArithmeticReady n w B z ∧ NaturalWord z (bank w 3) (2*w) (x-y+(y-x)):=by
  obtain ⟨cmp,rest⟩:=placed_append (xs:=compareBanks pc 0 2 (pc+8) (pc+30) (pc+30)) loc
  obtain ⟨subL,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((subtractBanks 2 0).emit (pc+8))) rest
  obtain ⟨jmp,subG⟩:=placed_append (xs:=[jump (pc+51)]) rest
  have left:Occurs P (pc+8) (subtractBanks 2 0):=fun i=>subL i.val i.isLt
  have right:Occurs P (pc+30) (subtractBanks 0 2):=by
    intro i;convert subG i.val i.isLt using 1 <;>congr 2 <;>omega
  obtain ⟨u,p,uReady,uf⟩:=compareBanks_run P pc 0 2 (pc+8) (pc+30) (pc+30) n w B x y m cmp
    (by decide) (by decide) ready xw yw
  have xu:NaturalWord u (bank w 0) (2*w) x:=xw.transport (fun i hi=>uf _ (by dsimp [bank];omega))
  have yu:NaturalWord u (bank w 2) (2*w) y:=yw.transport (fun i hi=>uf _ (by dsimp [bank];omega))
  by_cases lt:x<y
  · simp only [if_pos lt]at p
    obtain ⟨z,q,zr,zw,zf⟩:=subtractBanks_run P (pc+8) 2 0 n w B y x u left (by decide) (by decide) uReady yu xu (by omega)
    have jumpAt:P.getD (pc+29) .halt=jump (pc+51):=by
      change Placed P (pc+8+21) [jump (pc+51)] at jmp
      simpa only [Nat.add_zero,Nat.add_assoc,List.getD_cons_zero]using jmp 0 (by change 0<1;decide)
    have finish:BoundedPath P ⟨pc+29,z⟩ ⟨pc+51,z⟩ 1 B:=jump_path jumpAt (boundedPath_final q)
    refine ⟨z,?_,zr,?_⟩
    · apply boundedPath_mono (boundedPath_trans p (boundedPath_trans q finish));omega
    · simpa only [Nat.sub_eq_zero_of_le lt.le,Nat.zero_add]using zw
  · simp only [if_neg lt,ite_self]at p
    obtain ⟨z,q,zr,zw,zf⟩:=subtractBanks_run P (pc+30) 0 2 n w B x y u right (by decide) (by decide) uReady xu yu (by omega)
    refine ⟨z,?_,zr,?_⟩
    · apply boundedPath_mono (boundedPath_trans p q);omega
    · simpa only [Nat.sub_eq_zero_of_le (by omega: y≤x),Nat.add_zero]using zw
end ANTLocal.Ch15.SEFProduct
end
