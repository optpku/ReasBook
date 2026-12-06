/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRootAtom
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFScalarDigits
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BitRAM (NaturalWord)
def scalarTape (pc b : ℕ) (src : Operand) : Program :=
  [.arithmetic .add src (.constant 0) (.direct 0),
   .arithmetic .add (.direct (190+b)) (.constant 0) (.direct 1),
   .arithmetic .add (.direct (190+b)) (.direct 197) (.direct 2)] ++ digitsTape (pc+3)

/-- Insert any machine-readable small natural number as a full two-width
binary word. The source may be the prime table, a port, or a literal. -/
theorem scalar_run (P:Program) (pc n w B b a:ℕ) (src:Operand) (m:Memory) (code:Placed P pc (scalarTape pc b src))
    (env:ArithmeticReady n w B m) (index:b < 5) (val:ANTLocal.IntRAM.read m src=some (a:ℤ))
    (bound:a ≤ B) (fit:a < 2^(2*w)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+10,z⟩ (7*(2*w)+4) B  ∧  ArithmeticReady n w B z  ∧
      NaturalWord z (bank w b) (2*w) a  ∧   ∀ i,188 ≤ i → (i < bank w b  ∨ bank w b+2*w ≤ i) → z i=m i := by
  obtain ⟨setup,body⟩:=placed_append (xs:=[Instruction.arithmetic .add src (.constant 0) (.direct 0),
    .arithmetic .add (.direct (190+b)) (.constant 0) (.direct 1),.arithmetic .add (.direct (190+b)) (.direct 197) (.direct 2)]) code
  change Placed P (pc+3) _ at body
  have load:P.getD pc .halt=.arithmetic .add src (.constant 0) (.direct 0):=setup 0 (by simp)
  have pos:P.getD (pc+1) .halt=.arithmetic .add (.direct (190+b)) (.constant 0) (.direct 1):=setup 1 (by simp)
  have endp:P.getD (pc+2) .halt=.arithmetic .add (.direct (190+b)) (.direct 197) (.direct 2):=setup 2 (by simp)
  let u:=Function.update m 0 (a:ℤ)
  let v:=Function.update u 1 (bank w b:ℤ)
  let q:=Function.update v 2 ((bank w b+2*w:ℕ):ℤ)
  have room:=env.cap
  have limit:bank w b+2*w ≤ bank w 5 := by
    have h:=Nat.mul_le_mul_right w (show 2*b+2≤2*5 by omega)
    rw [Nat.add_mul] at h;dsimp [bank];omega
  have stop:bank w 5 ≤ binaryStop w:=by dsimp [bank,binaryStop];omega
  have off:188 ≤ bank w b:=by dsimp [bank];omega
  have w0:BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B:=registerWrite_path load val (y:=0) rfl (by simp [arithmetic]) rfl env.safe bound
  have hptr:u (190+b)=(bank w b:ℤ):=(Function.update_of_ne (by omega : 190+b≠0) _ _).trans (env.ctrl.bankPtr b (by omega))
  have w1:BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B:=registerWrite_path pos (congrArg some hptr) (y:=0) rfl
    (by simp [arithmetic]) rfl (boundedPath_final w0) (by change bank w b ≤ B;omega)
  have hptr' : v (190+b)=(bank w b:ℤ):=(Function.update_of_ne (by omega : 190+b≠1) _ _).trans hptr
  have wide:v 197=((2*w:ℕ):ℤ):=by simpa [v,u] using env.ctrl.wide
  have w2:BoundedPath P ⟨pc+2,v⟩ ⟨pc+3,q⟩ 1 B:=registerWrite_path endp (congrArg some hptr') (congrArg some wide)
    (by simp [arithmetic]) rfl (boundedPath_final w1) (by change bank w b+2*w ≤ B;omega)
  have keep (i:ℕ) (lo:188 ≤ i):q i=m i:=by
    simp [q,v,u,Function.update_of_ne (by omega : i≠2),Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠0)]
  obtain ⟨z,write,bits,frame⟩:=digits_run P (pc+3) B body (2*w) a (bank w b) q (by omega) (by omega) (boundedPath_final w2)
    (by simp [q,v,u]) (by simp [q,v]) (Function.update_self ..)
  have word:NaturalWord z (bank w b) (2*w) a:=⟨fit,bits⟩
  have stable (i:ℕ) (lo:188 ≤ i) (away:i < bank w b  ∨ bank w b+2*w ≤ i):z i=m i:=(frame i (by omega) away).trans (keep i lo)
  exact ⟨z,boundedPath_mono (boundedPath_trans w0 (boundedPath_trans w1 (boundedPath_trans w2 write))) (by omega),
    env.word_frame (by dsimp [bank];omega) limit (boundedPath_final write) stable word.binary,word,stable⟩
end ANTLocal.Ch15.SEFProduct
