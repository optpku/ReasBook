/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTransferBank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProductValues
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)

def bankTape (i j pc:ℕ):Program:=ANTLocal.RandomIntRAM.deterministicCode ((copyBank i j).emit pc)
theorem bank_occurs {P:Program} {i j pc:ℕ} (p:Placed P pc (bankTape i j pc)):Occurs P pc (copyBank i j):=fun k=>p k.val k.isLt
def leftTape (pc:ℕ):Program:=bankTape 1 0 pc ++ (scalarTape (pc+9) 2 (.constant 1) ++ (rootTape (pc+19) ++
  (bankTape 0 1 (pc+197) ++ ([Instruction.arithmetic .div (.direct 223) (.constant 2) (.direct 218)] ++
  (powTape (pc+207) ++ bankTape 2 0 (pc+372))))))
def leftTicks (w N selected:ℕ):=3*(4+6*(2*w))+(7*(2*w)+4)+(N*(rootAtomCost w+7)+1)+1+(selected/2*(accumCost w+3)+1)
theorem root_size (pc:ℕ):(rootTape pc).length=178:=by
  unfold rootTape;simp only [List.length_append,List.length_cons,List.length_nil]
  rw [show (ANTLocal.RandomIntRAM.deterministicCode (rootAtom.emit (pc+2))).length=171 from rootAtomLength _]

/-- Preserve the shift, multiply all selected archived roots, restore the
shift and raise it to half their count, then save the complete left residue. -/
theorem left_run (P:Program) (pc n w B d ptr mask:ℕ) (m:Memory) (xs:List (Bool×ℕ))
    (code:Placed P pc (leftTape pc)) (s:ArithmeticReady n w B m) (hn:1 < n) (hw:0 < w) (space:2*n ≤ 2^w) (dn:d < n)
    (dword:NaturalWord m (bank w 1) (2*w) d) (pad: ∀ i,w ≤ i → i < 2*w → m (bank w 1+i)=0)
    (tp:binaryStop w ≤ ptr) (tm:binaryStop w ≤ mask) (rp:ptr+xs.length*w ≤ B) (mb:mask+xs.length ≤ B) (sc:selectedCount xs ≤ B)
    (ms:m 220=(mask:ℤ)) (sp:m 221=(ptr:ℤ)) (ct:m 222=(xs.length:ℤ)) (zero:m 223=0)
    (data: ∀ i(h:i < xs.length),(m (mask+i)=1 ↔ xs[i].1=true)  ∧  NaturalWord m (ptr+i*w) w xs[i].2  ∧  xs[i].2 < n):
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+381,z⟩ (leftTicks w xs.length (selectedCount xs)) B  ∧
      ArithmeticReady n w B z  ∧  NaturalWord z (bank w 0) (2*w) (rootValue n 1 xs*d^(selectedCount xs/2)%n)  ∧
       ∀ i,188 ≤ i → i≠218 → (i < 220  ∨ 223 < i) → (i < 259  ∨ binaryStop w ≤ i) → z i=m i:=by
  obtain ⟨dBackup,rest⟩:=placed_append (xs:=bankTape 1 0 pc) code
  change Placed P (pc+9) _ at rest
  obtain ⟨init,rest⟩:=placed_append rest
  change Placed P (pc+19) _ at rest
  obtain ⟨fold,rest⟩:=placed_append rest
  rw [root_size] at rest
  change Placed P (pc+197) _ at rest
  obtain ⟨dLoad,rest⟩:=placed_append rest
  change Placed P (pc+206) _ at rest
  obtain ⟨halve,rest⟩:=placed_append rest
  change Placed P (pc+207) _ at rest
  obtain ⟨power,lSave⟩:=placed_append rest
  rw [pow_size] at lSave
  have div:P.getD (pc+206) .halt=.arithmetic .div (.direct 223) (.constant 2) (.direct 218):=halve 0 (by simp)
  obtain ⟨u,p0,e0,shift0,f0⟩:=copy_bank_run P pc n w B 1 0 d m (bank_occurs dBackup) s (by decide) (by decide) (by decide) dword
  have room:=s.cap
  have exp:1 < 2^(2*w):=lt_of_lt_of_le (by omega : 1 < 2^w) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨v,p1,e1,acc,fr1⟩:=scalar_run P (pc+9) n w B 2 1 (.constant 1) u init e0 (by decide) rfl (by dsimp [binaryStop] at room;omega) exp
  have before (j:ℕ) (lo:188 ≤ j) (a:j < 259  ∨  binaryStop w ≤ j  ∨  bank w 1 ≤ j  ∧  j < bank w 2):v j=m j:=(fr1 j lo
    (by dsimp [bank,binaryStop] at a ⊢;omega)).trans (f0 j lo (by dsimp [bank,binaryStop] at a ⊢;omega))
  have mask0 (j:ℕ) (lo:binaryStop w ≤ j):v j=m j:=before j (by dsimp [binaryStop] at lo;omega) (.inr (.inl lo))
  have reg0 (j:ℕ) (lo:188 ≤ j) (hi:j < 259):=before j lo (.inl hi)
  obtain ⟨r,p2,e2,root,c,padR,fr2⟩:=root_fold_run P (pc+19) n w B fold hw space xs ptr mask 0 1 v hn e1 tp tm rp mb (by simpa)
    ((reg0 _ (by decide) (by decide)).trans ms) ((reg0 _ (by decide) (by decide)).trans sp)
    ((reg0 _ (by decide) (by decide)).trans ct) ((reg0 _ (by decide) (by decide)).trans zero) acc
    (fun i wi hi=>(before _ (by dsimp [bank];omega) (.inr (.inr (by dsimp [bank];omega)))).trans (pad i wi hi))
    (fun i hi=>by rw [mask0 _ (by omega)];exact ⟨(data i hi).1,(data i hi).2.1.transport (fun j _=>mask0 _ (by omega)),(data i hi).2.2⟩)
  have shiftR:NaturalWord r (bank w 0) (2*w) d:=shift0.transport (fun i hi=>(fr2 _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))
    (.inl (by dsimp [bank];omega))).trans (fr1 _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))))
  obtain ⟨k,p3,e3,shiftK,fr3⟩:=copy_bank_run P (pc+197) n w B 0 1 d r (bank_occurs dLoad) e2 (by decide) (by decide) (by decide) shiftR
  let q:=Function.update k 218 ((selectedCount xs/2:ℕ):ℤ)
  have countK:k 223=(selectedCount xs:ℤ):=(fr3 _ (by decide) (.inl (by dsimp [bank];omega))).trans (by simpa using c)
  have half:BoundedPath P ⟨pc+206,k⟩ ⟨pc+207,q⟩ 1 B:=registerWrite_path div (congrArg some countK) (y:=2) rfl
    (by simp [arithmetic,Int.fdiv_eq_ediv_of_nonneg _ (show (0:ℤ) ≤ 2 by decide)]) rfl e3.safe (by change selectedCount xs/2 ≤ B;omega)
  have same (i:ℕ) (ne:i≠218):q i=k i:=Function.update_of_ne ne _ _
  have eqEnv:=e3.controls_frame (boundedPath_final half) (fun _ l h=>same _ (by omega)) (fun _ h=>same _ (by omega))
  obtain ⟨p,p4,e4,lv,_,_,fr4⟩:=power_run P (pc+207) n w B d power dn hw space (selectedCount xs/2) (rootValue n 1 xs) q (rootValue_lt hn _) eqEnv
    (root.transport (fun i _=>(same _ (by dsimp [bank];omega)).trans (fr3 _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega)))))
    (shiftK.transport (fun i _=>same _ (by dsimp [bank];omega))) (Function.update_self ..)
  obtain ⟨z,p5,out,left,fr5⟩:=copy_bank_run P (pc+372) n w B 2 0 _ p (bank_occurs lSave) e4 (by decide) (by decide) (by decide) lv
  refine ⟨z,boundedPath_mono (boundedPath_trans p0 (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3
    (boundedPath_trans half (boundedPath_trans p4 p5)))))) (by dsimp [leftTicks];omega),out,left,?_⟩
  intro i lo ne skip away
  exact (fr5 i lo (by dsimp [bank,binaryStop] at away ⊢;omega)).trans ((fr4 i lo ne (by dsimp [bank,binaryStop] at away ⊢;omega)).trans
    ((same i ne).trans ((fr3 i lo (by dsimp [bank,binaryStop] at away ⊢;omega)).trans ((fr2 i lo skip
      (by dsimp [bank,binaryStop] at away ⊢;omega)).trans (before i lo (by tauto))))))
end ANTLocal.Ch15.SEFProduct
