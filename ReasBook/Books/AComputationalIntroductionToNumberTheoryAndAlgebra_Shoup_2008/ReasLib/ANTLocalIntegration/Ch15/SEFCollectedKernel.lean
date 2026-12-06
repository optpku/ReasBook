/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectorStep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFComputedKernel
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge SEFProduct
open AntStatements.Ch15.SEFParityRows

def loadMoves : List (ℕ×ℕ) := [(4,213),(6,240),(10,212),(11,213),(12,205)]
def loadWidth := op (.arithmetic .add (.direct 205) (.direct 207) (.direct 8))
def loadSolver := seq (controlTape (copyWrites loadMoves)) loadWidth
def extractSupport := seq loadSolver solver

def entries (n y d : ℕ) (H : List ℕ) (full : H.length=rowCount y) (i : Fin (rowCount y)) (j : Fin (columns y)) : ℤ :=
  (coefficient n y (H[i.val]'(full.symm ▸ i.isLt)) d j.val:ℤ)

theorem completed_data {t n y w d : ℕ} {H : List ℕ} {m : Memory} (full : H.length=rowCount y)
    (hist : History t n y w d H m) (blank : ∀ i<rowCount y, m (flags t y w+i)=0) :
    MatrixData m (matrix t y w) (flags t y w) (rowWidth y) (rowCount y) (augmented (entries n y d H full)) (fun _=>false) := by
  refine ⟨?_,fun i hi=>blank i hi⟩
  intro i hi j hj
  have old : i<H.length := full.symm ▸ hi
  have pos : matrix t y w+rowWidth y*i=mAddr t y w i := by simp [mAddr,Nat.mul_comm]
  rw [pos];unfold augmented
  rw [dif_pos hi]
  by_cases before : j<columns y
  · rw [dif_pos before];exact hist.parity i old j before
  · rw [dif_neg before]
    have jr : j-columns y<rowCount y := by dsimp [rowWidth] at hj;omega
    have test: (i=j-columns y) ↔ j=columns y+i := by omega
    simpa only [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt before),test] using hist.diag i old (j-columns y) jr

theorem kernel_run (P : Program) (pc t n y w d B : ℕ) (H : List ℕ) (m : Memory)
    (loc : Occurs P pc extractSupport) (full : H.length=rowCount y) (hist : History t n y w d H m)
    (ready : Ready n y w t (eAddr t y H.length) B m) (ct : Counters t y w H.length m)
    (base : m 212=(matrix t y w:ℤ)) (flag : m 213=(flags t y w:ℤ))
    (blank : ∀ i<rowCount y,m (flags t y w+i)=0) (cap : flags t y w+rowCount y≤B) :
    ∃ (z : Memory) (addr : ℕ), BoundedPath P ⟨pc,m⟩ ⟨pc+45,z⟩
      (6+((10+7*rowCount y+(10+6*rowWidth y)*rowCount y)*columns y+4*rowCount y+4)) B ∧
      matrix t y w≤addr ∧ addr+rowCount y≤flags t y w ∧ z 3=(addr:ℤ) ∧
      (∀ k:Fin (rowCount y), k∈selectedSupport (show columns y<rowCount y by dsimp [columns,rowCount];omega)
        (entries n y d H full) ↔ z (addr+k.val)=1) ∧
      ∀ i, 128 ≤ i → (i<matrix t y w ∨ flags t y w+rowCount y ≤ i) → z i=m i := by
  obtain ⟨setup,gauss⟩:=occurs_seq (a:=loadSolver) loc rfl
  obtain ⟨copies,addW⟩:=occurs_seq (a:=controlTape (copyWrites loadMoves)) setup rfl
  change Occurs P (pc+6) solver at gauss
  have add : P.getD (pc+5) .halt=.arithmetic .add (.direct 205) (.direct 207) (.direct 8) := addW ⟨0,by decide⟩
  have shape (q : ℕ×ℕ) (h : q∈loadMoves) : q.1<128 ∧ 128≤q.2 := by
    simp only [loadMoves,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl <;>decide
  let p:=snapshotMemory m loadMoves m
  obtain ⟨first,fr⟩:=snapshotCopies_run P pc 128 B loadMoves m copies shape ready.safe
  have pKeep (i : ℕ) (lo : 128 ≤ i) : p i=m i := by apply fr;simp [loadMoves];omega
  let u:=Function.update p 8 (rowWidth y:ℤ)
  have top:=ready.tab.aboveT
  have baseCap : binaryStop w≤matrix t y w:=by dsimp [matrix,roots,exponents];omega
  have tableSize : columns y ≤ matrix t y w:=by dsimp [matrix,roots,exponents,columns];dsimp [binaryStop] at top;omega
  have flagEq : flags t y w=matrix t y w+rowWidth y*rowCount y:=by simp [flags,Nat.mul_comm]
  have room : rowWidth y≤B := by dsimp [rowWidth];rw [flagEq] at cap;omega
  have second : BoundedPath P ⟨pc+5,p⟩ ⟨pc+6,u⟩ 1 B := registerWrite_path add
    (congrArg some ((pKeep 205 (by decide)).trans ct.d)) (congrArg some ((pKeep 207 (by decide)).trans ct.count))
    (by simp [arithmetic,rowWidth]) rfl (boundedPath_final first) room
  have uKeep (i : ℕ) (lo :128 ≤ i) : u i=m i := (Function.update_of_ne (by omega : i≠8) _ _).trans (pKeep i lo)
  have cfg : SolverConfig u (matrix t y w) (flags t y w) (columns y) 0 (rowWidth y) (rowCount y) := by
    constructor
    · simpa [u,p,snapshotMemory,loadMoves,←flagEq] using flag
    · simpa [u,p,snapshotMemory,loadMoves] using ready.ctrl.zero
    · exact Function.update_self ..
    · simpa [u,p,snapshotMemory,loadMoves] using base
    · simpa [u,p,snapshotMemory,loadMoves] using flag
    · simpa [u,p,snapshotMemory,loadMoves] using ct.d
  have data:=completed_data full hist blank
  have ud : MatrixData u (matrix t y w) (flags t y w) (rowWidth y) (rowCount y) (augmented (entries n y d H full)) (fun _=>false) := by
    constructor
    · intro i hi j hj;exact (uKeep _ (by dsimp [binaryStop] at baseCap;omega)).trans (data.rows i hi j hj)
    · intro i hi;exact (uKeep _ (by dsimp [binaryStop] at baseCap;omega)).trans (data.flags i hi)
  have dim:columns y<rowCount y:=by dsimp [columns,rowCount];omega
  obtain ⟨z,addr,path,⟨i,hi,pos⟩,result,chosen,frame⟩:=computed_solver_run_range P (pc+6) B (matrix t y w) (flags t y w) (columns y) (rowWidth y)
    (rowCount y) u _ gauss (boundedPath_final second) cfg ud (by dsimp [binaryStop] at baseCap;omega)
    (by dsimp [binaryStop] at baseCap;omega) dim le_rfl (by omega) cap (by omega) (.inl (by omega))
  rw [computed_eq_selected dim] at chosen
  have fits : addr+rowCount y≤flags t y w := by
    have last:=Nat.mul_le_mul_left (rowWidth y) (show i+1≤rowCount y from hi)
    rw [Nat.mul_succ] at last
    have sum : columns y+rowCount y=rowWidth y:=rfl
    omega
  exact ⟨z,addr,boundedPath_trans (boundedPath_trans first second) path,by omega,fits,result,chosen,fun j lo away=>(frame j (by omega)
    (by omega) (by omega)).trans (uKeep j lo)⟩

end ANTLocal.Ch15.SEFCollection
