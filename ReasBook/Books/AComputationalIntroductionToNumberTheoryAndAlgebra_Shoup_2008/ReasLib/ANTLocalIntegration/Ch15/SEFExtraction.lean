/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFBookProductData
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputGCD
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM AKS.IntProgram SEFProduct
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows

def exitTape (pc:ℕ):Program:=ANTLocal.RandomIntRAM.deterministicCode (extractSupport.emit pc) ++ bothTape (pc+45)
def gaussTicks (y:ℕ):=6+((10+7*rowCount y+(10+6*rowWidth y)*rowCount y)*columns y+4*rowCount y+4)
def exitTicks {n y:ℕ} [NeZero n] (w:ℕ) (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ):=
  gaussTicks y+(8+leftTicks w (rowCount y) (selectedCount (rootsData d r))+(7*(2*w)+4)+factorTicks w (rowCount y) (primeData d r))

/-- Solve the matrix in the completed collector heap and use that very
row of support bits to compute both source residues before the GCD. -/
theorem extraction_run {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (P:Program) (pc t w B:ℕ)
    (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) (H:List ℕ) (m:Memory) (loc:Placed P pc (exitTape pc))
    (full:H.length=rowCount y) (interp: ∀ i:Fin (rowCount y),H[i.val]'(full.symm ▸ i.isLt)=(r (i.cast (rowCount_eq y))).val.val)
    (hist:History t n y w d.val.val H m) (ready:Ready n y w t (eAddr t y H.length) B m) (ct:Counters t y w H.length m)
    (base:m 212=(matrix t y w:ℤ)) (flag:m 213=(flags t y w:ℤ)) (ex:m 214=(exponents t y:ℤ)) (rt:m 215=(roots t y:ℤ))
    (blank: ∀ i < rowCount y,m (flags t y w+i)=0) (cap:flags t y w+rowCount y ≤ B) (hw:0 < w) (space:2*n ≤ 2^w)
    (shift:NaturalWord m (bank w 1) (2*w) d.val.val):
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+637,z⟩ (exitTicks w d r) B  ∧  ArithmeticReady n w B z  ∧
      NaturalWord z (bank w 0) (2*w) (leftProduct d r (rowSet d r)).val.val  ∧
      NaturalWord z (bank w 2) (2*w) (rightProduct valid d r (rowSet d r)).val.val :=by
  obtain ⟨solver,prod⟩:=placed_append (xs:=ANTLocal.RandomIntRAM.deterministicCode (extractSupport.emit pc)) loc
  change Placed P (pc+45) _ at prod
  have ins:Occurs P pc extractSupport:=fun i=>solver i.val i.isLt
  obtain ⟨u,mask,p0,maskTop,maskBound,ptr,selected,frame⟩:=kernel_run P pc t n y w d.val.val B H m ins full hist ready ct base flag blank cap
  have top:=ready.tab.aboveT
  have times:w ≤ rowCount y*w:=Nat.le_mul_of_pos_left _ (by dsimp [rowCount];omega)
  have mat:binaryStop w < matrix t y w:=by dsimp [matrix,roots,exponents];omega
  have low (a:ℕ) (lo:128 ≤ a) (hi:a < matrix t y w):u a=m a:=frame a lo (.inl hi)
  have reg (i:ℕ) (lo:128 ≤ i) (hi:i < 259):=low i lo (by dsimp [binaryStop] at mat;omega)
  have ports:Ports u w:=by
    constructor
    · intro i hi;exact (reg _ (by omega) (by omega)).trans (ready.ctrl.bankPtr i hi)
    all_goals apply (reg _ (by decide) (by decide)).trans
    all_goals first|exact ready.ctrl.width|exact ready.ctrl.wide|exact ready.ctrl.zero|exact ready.ctrl.one|exact ready.ctrl.seed
  have env:ArithmeticReady n w B u:=⟨ports,ready.nw.transport (fun i hi=>low _ (by dsimp [bank];omega)
      (by dsimp [bank,binaryStop] at mat ⊢;omega)),fun i lo hi=>by rw [low i (by omega) (by omega)];exact ready.heap i lo hi,boundedPath_final p0,ready.room⟩
  have arc:BookArchive w t mask d r u:=by
    constructor
    · intro i
      let idx:=i.cast (rowCount_eq y).symm
      exact (selected idx).symm.trans (source_mask d r H full interp idx)
    · intro i
      let idx:=i.cast (rowCount_eq y).symm
      have stored:=hist.root idx.val (full.symm ▸ idx.isLt)
      rw [interp idx] at stored
      have endR:=a_before_matrix idx.isLt t w
      exact stored.transport (fun j hj=>low _ (by dsimp [aAddr,roots,exponents,binaryStop] at top ⊢;omega)
        (by dsimp [aAddr,idx] at endR ⊢;omega))
    · intro i j
      let idx:=i.cast (rowCount_eq y).symm
      have dj:j.val < columns y:=by rw [columns_eq];omega
      have find:=hist.value idx.val (full.symm ▸ idx.isLt) j.val dj
      rw [interp idx] at find
      have bound:=e_before_root idx.isLt t
      have after:roots t y ≤ matrix t y w:=by unfold matrix;omega
      have pos:exponents t y+j.val+i.val*columns y=eAddr t y idx.val+j.val:=by dsimp [eAddr,idx];omega
      rw [pos,low _ (by dsimp [eAddr,exponents,binaryStop] at top ⊢;omega) (by omega),find]
      exact congrArg Nat.cast (rowVal_coef d r i j)
    · intro j
      have jt:j.val < (primeList y).length:=by simpa [primeList] using j.isLt
      have entry:=ready.tab.contents j.val jt
      have tabEnd:t+j.val < exponents t y:=by dsimp [exponents,primeCount];omega
      have next:exponents t y ≤ matrix t y w:=by dsimp [matrix,roots];omega
      rw [low _ (by dsimp [binaryStop] at top;omega) (by omega),entry]
      simp [primeList]
  have data:=bookData valid w t mask B d r u (by omega) top maskTop maskBound (by omega) arc
  obtain ⟨z,p1,out,left,right⟩:=both_run P (pc+45) n w B d.val.val (roots t y) mask (exponents t y) t u (rootsData d r) (primeData d r)
    prod env valid.1 hw space d.val.val_lt (shift.transport (fun i hi=>low _ (by dsimp [bank];omega) (by dsimp [binaryStop,bank] at mat ⊢;omega)))
    (fun i wi hi=>(low _ (by dsimp [bank];omega) (by dsimp [binaryStop,bank] at mat ⊢;omega)).trans (ready.pad 1 (by decide) i wi hi))
    ptr ((reg _ (by decide) (by decide)).trans rt) ((reg _ (by decide) (by decide)).trans ex)
    ((reg _ (by decide) (by decide)).trans ready.tab.tablePtr) (by rw [card_primes];exact (reg _ (by decide) (by decide)).trans ct.d)
    (by rw [card_roots];exact (reg _ (by decide) (by decide)).trans ct.count) data
  have ll:=left_value d r (rowSet d r)
  have rr:=right_value valid d r (rowSet d r)
  exact ⟨z,by simpa only [card_roots,exitTicks,gaussTicks] using boundedPath_trans p0 p1,out,ll ▸ left,rr ▸ right⟩
end ANTLocal.Ch15.SEFCollection
