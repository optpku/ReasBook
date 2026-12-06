/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFLeftProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProductSetup
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)
open SEFCollection (weighted)

def bothTape (pc:ℕ):Program:=ANTLocal.RandomIntRAM.deterministicCode (productSetup.emit pc) ++
  (leftTape (pc+8) ++ (scalarTape (pc+389) 2 (.constant 1) ++ primeFoldTape (pc+399)))
theorem bank_size (i j pc:ℕ):(bankTape i j pc).length=9:=rfl
theorem scalar_size (pc i:ℕ) (a:Operand):(scalarTape pc i a).length=10:=rfl
theorem left_size (pc:ℕ):(leftTape pc).length=381:=by
  unfold leftTape;simp only [List.length_append,pow_size,root_size,bank_size,scalar_size,List.length_cons,List.length_nil]

structure ProductData (n w B ptr mask ex tab:ℕ) (rs:List (Bool×ℕ)) (cs:List PrimeColumn) (m:Memory) : Prop where
  ptrTop:binaryStop w ≤ ptr
  maskTop:binaryStop w ≤ mask
  expTop:binaryStop w ≤ ex
  tabTop:binaryStop w ≤ tab
  rootCap:ptr+rs.length*w ≤ B
  maskCap:mask+rs.length ≤ B
  expCap:ex+cs.length+rs.length*(cs.length+1) ≤ B
  tabCap:tab+cs.length ≤ B
  countCap:selectedCount rs ≤ B
  roots: ∀  i (hi:i < rs.length),(m (mask+i)=1 ↔ rs[i].1=true)  ∧  NaturalWord m (ptr+i*w) w rs[i].2  ∧  rs[i].2 < n
  cols: ∀  j (hj:j < cs.length),m (tab+j)=(cs[j].1:ℤ)  ∧  cs[j].1 < n  ∧  cs[j].2.length=rs.length  ∧  weighted cs[j].2 ≤ B  ∧
     ∀  i (hi:i < cs[j].2.length),(m (mask+i)=1 ↔ cs[j].2[i].1=true)  ∧  m (ex+j+i*(cs.length+1))=(cs[j].2[i].2:ℤ)

/-- The complete extraction from the solver's output pointer uses the
same archive for both products. Its two residues coexist at exit. -/
theorem both_run (P:Program) (pc n w B d ptr mask ex tab:ℕ) (m:Memory) (rs:List (Bool×ℕ)) (cs:List PrimeColumn)
    (code:Placed P pc (bothTape pc)) (s:ArithmeticReady n w B m) (hn:1 < n) (hw:0 < w) (space:2*n ≤ 2^w) (dn:d < n)
    (dword:NaturalWord m (bank w 1) (2*w) d) (pad: ∀ i,w ≤ i → i < 2*w → m (bank w 1+i)=0)
    (src:m 3=(mask:ℤ)) (buf:m 215=(ptr:ℤ)) (exp:m 214=(ex:ℤ)) (table:m 198=(tab:ℤ))
    (width:m 205=((cs.length+1:ℕ):ℤ)) (count:m 207=(rs.length:ℤ)) (data:ProductData n w B ptr mask ex tab rs cs m):
    ∃ z,BoundedPath P ⟨pc,m⟩ ⟨pc+592,z⟩ (8+leftTicks w rs.length (selectedCount rs)+(7*(2*w)+4)+factorTicks w rs.length cs) B  ∧
      ArithmeticReady n w B z  ∧  NaturalWord z (bank w 0) (2*w) (rootValue n 1 rs*d^(selectedCount rs/2)%n)  ∧
      NaturalWord z (bank w 2) (2*w) (factorValue n 1 cs) :=by
  obtain ⟨prep,rest⟩:=placed_append (xs:=ANTLocal.RandomIntRAM.deterministicCode (productSetup.emit pc)) code
  change Placed P (pc+8) _ at rest
  obtain ⟨lhs,rest⟩:=placed_append rest
  rw [left_size] at rest
  change Placed P (pc+389) _ at rest
  obtain ⟨init,rhs⟩:=placed_append rest
  change Placed P (pc+399) _ at rhs
  have loc:Occurs P pc productSetup:=fun i=>prep i.val i.isLt
  obtain ⟨u,p0,eu,maskU,mu,ru,nu,zu,exU,tu,ku,saveU⟩:=setup_run P pc n w B rs.length cs.length mask ptr ex tab m loc s src buf exp table width count
  have highU (i:ℕ) (lo:binaryStop w ≤ i):u i=m i:=saveU i (.inr (by dsimp [binaryStop] at lo;omega))
  obtain ⟨v,p1,ev,left,saveL⟩:=left_run P (pc+8) n w B d ptr mask u rs lhs eu hn hw space dn
    (dword.transport (fun j _=>saveU _ (.inr (by dsimp [bank];omega)))) (fun i wi hi=>(saveU _ (.inr (by dsimp [bank];omega))).trans (pad i wi hi))
    data.ptrTop data.maskTop data.rootCap data.maskCap data.countCap mu ru nu zu (fun i hi=>by
      rw [highU _ (by have h:=data.maskTop;omega)]
      exact ⟨(data.roots i hi).1,(data.roots i hi).2.1.transport (fun j _=>highU _ (by have h:=data.ptrTop;omega)),(data.roots i hi).2.2⟩)
  have room:=s.cap
  have fit:1 < 2^(2*w):=lt_of_lt_of_le (by omega : 1 < 2^w) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨q,p2,eqEnv,one,fr⟩:=scalar_run P (pc+389) n w B 2 1 (.constant 1) v init ev (by decide) rfl (by dsimp [binaryStop] at room;omega) fit
  have reg (j:ℕ) (lo:188 ≤ j) (hi:j < 259) (ne:j≠218) (away:j < 220  ∨ 223 < j):q j=u j:=
    (fr j lo (.inl (by dsimp [bank];omega))).trans (saveL j lo ne away (.inl hi))
  have high (j:ℕ) (lo:binaryStop w ≤ j):q j=m j:=by
    have large:259 ≤ j:=by dsimp [binaryStop] at lo;omega
    exact (fr j (by omega) (.inr (by dsimp [binaryStop,bank] at lo ⊢;omega))).trans
      ((saveL j (by omega) (by omega) (.inr (by omega)) (.inr lo)).trans (highU j lo))
  obtain ⟨z,p3,out,right,last⟩:=primeFold_run P (pc+399) n w B rs.length (cs.length+1) mask rhs hw space data.maskTop data.maskCap cs ex tab 1 q hn eqEnv one
    data.expTop data.tabTop data.expCap data.tabCap
    ((reg _ (by decide) (by decide) (by decide) (.inl (by decide))).trans ((saveU _ (.inl (by decide))).trans width))
    ((reg _ (by decide) (by decide) (by decide) (.inl (by decide))).trans ((saveU _ (.inl (by decide))).trans count))
    ((reg _ (by decide) (by decide) (by decide) (.inl (by decide))).trans maskU)
    ((reg _ (by decide) (by decide) (by decide) (.inl (by decide))).trans exU)
    ((reg _ (by decide) (by decide) (by decide) (.inr (by decide))).trans tu)
    ((reg _ (by decide) (by decide) (by decide) (.inr (by decide))).trans ku) (fun j hj=>by
      have h:=data.cols j hj;rw [high _ (by have hh:=data.tabTop;omega)];refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
      intro i hi;rw [high _ (by have hh:=data.maskTop;omega),high _ (by have hh:=data.expTop;omega)];exact h.2.2.2.2 i hi)
  refine ⟨z,boundedPath_mono (boundedPath_trans p0 (boundedPath_trans p1 (boundedPath_trans p2 p3))) (by omega),out,?_,right⟩
  exact left.transport (fun i hi=>(last _ (by dsimp [bank];omega) (by dsimp [bank];omega) (by dsimp [bank];omega)
    (by dsimp [bank];omega) (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))).trans (fr _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))))
end ANTLocal.Ch15.SEFProduct
