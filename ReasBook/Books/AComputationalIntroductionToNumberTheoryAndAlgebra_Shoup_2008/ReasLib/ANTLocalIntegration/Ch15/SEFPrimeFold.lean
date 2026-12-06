/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPrimeAtom
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (NaturalWord)
open SEFCollection (weighted)
abbrev PrimeColumn := ℕ × List (Bool×ℕ)
def primeFoldTape (pc:ℕ):Program:=
  [Instruction.branch .eq (.direct 225) (.constant 0) (pc+193)] ++
  (primeTape (pc+1) ++ [.arithmetic .add (.direct 217) (.constant 1) (.direct 217),
    .arithmetic .add (.direct 224) (.constant 1) (.direct 224),.arithmetic .sub (.direct 225) (.constant 1) (.direct 225),jump pc])

def factorValue (n x:ℕ):List PrimeColumn  →  ℕ
  | []=>x
  | (a,rows)::xs=>factorValue n (x*a^(weighted rows/2)%n) xs
def factorTicks (w N:ℕ):List PrimeColumn → ℕ
  | []=>1
  | (_,rows)::xs=>5+primeCost w N (weighted rows/2)+factorTicks w N xs

theorem pow_size (x:ℕ) : (powTape x).length=165 := by
  unfold powTape
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [show (ANTLocal.RandomIntRAM.deterministicCode (accumulate.emit (x+1))).length=162 from accumLength _]
theorem prime_size (x:ℕ) : (primeTape x).length=188 := by
  unfold primeTape
  simp only [List.length_append,pow_size,List.length_cons,List.length_nil]
  rfl

set_option maxHeartbeats 900000 in
theorem primeFold_run (P:Program) (pc n w B N delta mask:ℕ) (loc:Placed P pc (primeFoldTape pc))
    (hw:0 < w) (space:2*n ≤ 2^w) (tm:binaryStop w ≤ mask) (mb:mask+N ≤ B):
     ∀  (xs:List PrimeColumn) (base tab x:ℕ) (m:Memory), x < n  →
      ArithmeticReady n w B m  →  NaturalWord m (bank w 2) (2*w) x  →
      binaryStop w ≤ base  →  binaryStop w ≤ tab  →  base+xs.length+N*delta ≤ B  →  tab+xs.length ≤ B  →
      m 205=(delta:ℤ)  →  m 207=(N:ℤ)  →  m 216=(mask:ℤ)  →  m 217=(base:ℤ)  →  m 224=(tab:ℤ)  →  m 225=(xs.length:ℤ)  →
      ( ∀  j (h:j < xs.length),m (tab+j)=(xs[j].1:ℤ)  ∧  xs[j].1 < n  ∧  xs[j].2.length=N  ∧  weighted xs[j].2 ≤ B  ∧
         ∀ i (hi:i < xs[j].2.length), (m (mask+i)=1 ↔ xs[j].2[i].1=true)  ∧  m (base+j+i*delta)=(xs[j].2[i].2:ℤ))  →
      ∃ z,BoundedPath P ⟨pc,m⟩ ⟨pc+193,z⟩ (factorTicks w N xs) B  ∧  ArithmeticReady n w B z  ∧
        NaturalWord z (bank w 2) (2*w) (factorValue n x xs)  ∧
         ∀  i,188 ≤ i  →  i≠217  →  i≠218  →  i≠224  →  i≠225  →  (i < bank w 1  ∨ bank w 5 ≤ i)  →  z i=m i := by
  obtain ⟨br,rest⟩:=placed_append (xs:=[Instruction.branch .eq (.direct 225) (.constant 0) (pc+193)]) loc
  change Placed P (pc+1) _ at rest
  obtain ⟨atom,tail⟩:=placed_append rest
  rw [prime_size] at tail
  have done:P.getD pc .halt=.branch .eq (.direct 225) (.constant 0) (pc+193):=br 0 (by simp)
  have row:P.getD (pc+189) .halt=.arithmetic .add (.direct 217) (.constant 1) (.direct 217):=tail 0 (by simp)
  have tab:P.getD (pc+190) .halt=.arithmetic .add (.direct 224) (.constant 1) (.direct 224):=tail 1 (by simp)
  have dec:P.getD (pc+191) .halt=.arithmetic .sub (.direct 225) (.constant 1) (.direct 225):=tail 2 (by simp)
  have back:P.getD (pc+192) .halt=jump pc:=tail 3 (by simp)
  intro xs
  induction xs with
  | nil =>
    intro base t x m xn env acc hb ht cb ct st cnt ms sp ap remaining data
    exact ⟨m,by simpa [factorTicks,comparison] using branch_path done (congrArg some (by simpa using remaining : m 225=0)) (y:=0) rfl env.safe,
      env,acc,fun _ _ _ _ _ _ _=>rfl⟩
  | cons c xs ih =>
    obtain ⟨a,r⟩:=c
    intro base t x m xn env acc hb ht cb ct st cnt ms sp ap remaining data
    have head:=data 0 (by simp);simp only [List.getElem_cons_zero,Nat.add_zero] at head
    obtain ⟨av,an,len,sum,digits⟩:=head
    simp only [List.length_cons] at remaining cb ct
    have check:BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B:=by simpa [comparison,show (xs.length:ℤ)+1≠0 by omega] using branch_path done (congrArg some remaining) (y:=0) rfl env.safe
    obtain ⟨u,run,out,res,save⟩:=prime_atom_run P (pc+1) n w B x a t base mask delta m atom r env xn an hw space ht hb tm
      (by rw [len];omega) (by rw [len];exact mb) sum acc ms sp (by simpa [len] using cnt) st ap av digits
    have reg (j:ℕ) (lo:188 ≤ j) (hi:j < 259) (ne:j≠218) := save j lo ne (.inl (by dsimp [bank];omega))
    let v:=Function.update u 217 ((base+1:ℕ):ℤ)
    let q:=Function.update v 224 ((t+1:ℕ):ℤ)
    let z:=Function.update q 225 (xs.length:ℤ)
    have p1:BoundedPath P ⟨pc+189,u⟩ ⟨pc+190,v⟩ 1 B:=registerWrite_path row (congrArg some ((reg 217 (by decide) (by decide) (by decide)).trans sp))
      (y:=1) rfl (by simp [arithmetic]) rfl out.safe (by change base+1 ≤ B;omega)
    have tval:v 224=(t:ℤ):=(Function.update_of_ne (by decide : 224≠217) _ _).trans ((reg 224 (by decide) (by decide) (by decide)).trans ap)
    have p2:BoundedPath P ⟨pc+190,v⟩ ⟨pc+191,q⟩ 1 B:=registerWrite_path tab (congrArg some tval)
      (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change t+1 ≤ B;omega)
    have rem:q 225=((xs.length+1:ℕ):ℤ):=by simpa [q,v] using (reg 225 (by decide) (by decide) (by decide)).trans remaining
    have cbound:xs.length ≤ B:=by have k:=env.safe 225;rw [remaining] at k;change xs.length+1 ≤ B at k;omega
    have p3:BoundedPath P ⟨pc+191,q⟩ ⟨pc+192,z⟩ 1 B:=registerWrite_path dec (congrArg some rem)
      (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p2) cbound
    have unchanged (j:ℕ) (a:j≠217) (b:j≠224) (c:j≠225):z j=u j:=(Function.update_of_ne c _ _).trans
      ((Function.update_of_ne b _ _).trans (Function.update_of_ne a _ _))
    have high (j:ℕ) (lo:binaryStop w ≤ j):z j=m j:=by
      have big:bank w 5 ≤ j:=by dsimp [bank,binaryStop] at lo ⊢;omega
      have large:259 ≤ j:=by dsimp [binaryStop] at lo;omega
      exact (unchanged j (by omega) (by omega) (by omega)).trans (save j (by omega) (by omega) (.inr big))
    have zEnv:=out.controls_frame (boundedPath_final p3) (fun _ l h=>unchanged _ (by omega) (by omega) (by omega))
      (fun _ h=>unchanged _ (by omega) (by omega) (by omega))
    have zsmall (j:ℕ) (lo:188 ≤ j) (hi:j < 217):z j=m j:=(unchanged j (by omega) (by omega) (by omega)).trans (reg j lo (by omega) (by omega))
    obtain ⟨endmem,restPath,final,word,fr⟩:=ih (base+1) (t+1) (x*a^(weighted r/2)%n) z (Nat.mod_lt _ (by omega)) zEnv
      (res.transport (fun k _=>unchanged _ (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)))
      (by omega) (by omega) (by omega) (by omega) ((zsmall _ (by decide) (by decide)).trans st)
      ((zsmall _ (by decide) (by decide)).trans cnt) ((zsmall _ (by decide) (by decide)).trans ms)
      (by simp [z,q,v]) (by simp [z,q]) (Function.update_self ..) (fun j hj=>by
        have d:=data (j+1) (by simpa)
        simp only [List.getElem_cons_succ] at d
        have be:base+1+j=base+(j+1):=by omega
        have te:t+1+j=t+(j+1):=by omega
        rw [high _ (by omega),te];refine ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,?_⟩
        intro i hi;rw [high _ (by omega),high _ (by omega),be];exact d.2.2.2.2 i hi)
    exact ⟨endmem,boundedPath_mono (boundedPath_trans check (boundedPath_trans run (boundedPath_trans p1 (boundedPath_trans p2
      (boundedPath_trans p3 (boundedPath_trans (jump_path back zEnv.safe) restPath)))))) (by rw [factorTicks,len];omega),
      final,word,fun i lo n1 n2 n3 n4 away=>(fr i lo n1 n2 n3 n4 away).trans ((unchanged i n1 n3 n4).trans (save i lo n2 away))⟩
end ANTLocal.Ch15.SEFProduct
