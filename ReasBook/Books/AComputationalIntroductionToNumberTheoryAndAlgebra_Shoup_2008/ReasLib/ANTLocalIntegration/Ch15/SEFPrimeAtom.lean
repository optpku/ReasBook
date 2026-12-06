/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFLoadScalar
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSelectedSum
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)
open CRT.BinaryMerge SEFCollection

def primeMoves : List (ℕ×ℕ) := [(30,216),(31,217),(32,207),(33,205),(34,240)]
def primeSetup := controlTape (copyWrites primeMoves)
def primeTape (pc:ℕ):Program :=
  ANTLocal.RandomIntRAM.deterministicCode (primeSetup.emit pc) ++
  (sumTape (pc+5) ++ ([Instruction.arithmetic .div (.direct 34) (.constant 2) (.direct 218)] ++
  (scalarTape (pc+13) 1 (.indirect 224) ++ powTape (pc+23))))

def primeCost (w N e:ℕ):=5+(7*N+1)+1+(7*(2*w)+4)+(e*(accumCost w+3)+1)

/-- Read an exponent column and its selected rows, halve its sum, and
multiply the running residue by this factor-base prime to that power. -/
theorem prime_atom_run (P:Program) (pc n w B x a aPtr ptr mask delta:ℕ) (m:Memory)
    (loc:Placed P pc (primeTape pc)) (rows:List (Bool×ℕ)) (ready:ArithmeticReady n w B m)
    (xn:x < n) (an:a < n) (hw:0 < w) (space:2*n ≤ 2^w) (ap:binaryStop w ≤ aPtr)
    (minPtr:binaryStop w ≤ ptr) (minMask:binaryStop w ≤ mask) (cb:ptr+rows.length*delta ≤ B)
    (mb:mask+rows.length ≤ B) (sb:weighted rows ≤ B) (acc:NaturalWord m (bank w 2) (2*w) x)
    (ms:m 216=(mask:ℤ)) (sp:m 217=(ptr:ℤ)) (cnt:m 207=(rows.length:ℤ)) (st:m 205=(delta:ℤ))
    (aptr:m 224=(aPtr:ℤ)) (factor:m aPtr=(a:ℤ))
    (data: ∀ i(h:i < rows.length),(m (mask+i)=1 ↔ rows[i].1=true)  ∧  m (ptr+i*delta)=(rows[i].2:ℤ)) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+188,z⟩ (primeCost w rows.length (weighted rows/2)) B  ∧
      ArithmeticReady n w B z  ∧  NaturalWord z (bank w 2) (2*w) (x*a^(weighted rows/2)%n)  ∧
       ∀  i,188 ≤ i → i≠218 → (i < bank w 1  ∨ bank w 5 ≤ i) → z i=m i := by
  obtain ⟨copies,rest⟩:=placed_append (xs:=ANTLocal.RandomIntRAM.deterministicCode (primeSetup.emit pc)) loc
  change Placed P (pc+5) _ at rest
  obtain ⟨sum,rest⟩:=placed_append rest
  change Placed P (pc+12) _ at rest
  obtain ⟨half,rest⟩:=placed_append rest
  change Placed P (pc+13) _ at rest
  obtain ⟨scalar,pow⟩:=placed_append rest
  change Placed P (pc+23) _ at pow
  have halfIns:P.getD (pc+12) .halt=.arithmetic .div (.direct 34) (.constant 2) (.direct 218):=half 0 (by simp)
  have locCp:Occurs P pc primeSetup:=fun i=>copies i.val i.isLt
  have shape (q:ℕ×ℕ) (h:q∈primeMoves):q.1 < 188  ∧  188 ≤ q.2:=by
    simp only [primeMoves,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl  <;> decide
  let u:=snapshotMemory m primeMoves m
  obtain ⟨ld,frame⟩:=snapshotCopies_run P pc 188 B primeMoves m locCp shape ready.safe
  have same (j:ℕ) (lo:35 ≤ j):u j=m j:=by apply frame;simp [primeMoves];omega
  obtain ⟨v,col,total,fr⟩:=selected_sum_run P (pc+5) B delta sum rows mask ptr 0 u
    (by dsimp [binaryStop] at minMask;omega) (by dsimp [binaryStop] at minPtr;omega) mb cb (by simpa) (boundedPath_final ld)
    (by simpa [u,snapshotMemory,primeMoves] using ms) (by simpa [u,snapshotMemory,primeMoves] using sp)
    (by simpa [u,snapshotMemory,primeMoves] using cnt) (by simpa [u,snapshotMemory,primeMoves] using st)
    (by simpa [u,snapshotMemory,primeMoves] using ready.ctrl.zero) (fun i hi=>by
      rw [same _ (by dsimp [binaryStop] at minMask;omega),same _ (by dsimp [binaryStop] at minPtr;omega)];exact data i hi)
  let q:=Function.update v 218 ((weighted rows/2:ℕ):ℤ)
  have div:BoundedPath P ⟨pc+12,v⟩ ⟨pc+13,q⟩ 1 B:=registerWrite_path halfIns
    (congrArg some (by simpa using total : v 34=(weighted rows:ℤ))) (y:=2) rfl
    (by simp [arithmetic,Int.fdiv_eq_ediv_of_nonneg _ (show (0:ℤ) ≤ 2 by decide)]) rfl (boundedPath_final col) (by change weighted rows/2 ≤ B;omega)
  have keep (j:ℕ) (lo:188 ≤ j) (ne:j≠218):q j=m j:=(Function.update_of_ne ne _ _).trans ((fr j (by omega)).trans (same j (by omega)))
  have env := ready.controls_frame (boundedPath_final div) (fun j lo hi=>keep j lo (by omega)) (fun j hi=>keep j (by omega) (by omega))
  have dataA:q aPtr=(a:ℤ):=(keep _ (by dsimp [binaryStop] at ap;omega) (by dsimp [binaryStop] at ap;omega)).trans factor
  have pv:ANTLocal.IntRAM.read q (.indirect 224)=some (a:ℤ):=by simp [ANTLocal.IntRAM.read,(keep 224 (by decide) (by decide)).trans aptr,dataA]
  have lim:a ≤ B:=by have h:=ready.safe aPtr;rw [factor] at h;exact h
  have fit:a < 2^(2*w):=lt_of_lt_of_le (show a < 2^w by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s,install,envS,factorS,stable⟩:=scalar_run P (pc+13) n w B 1 a (.indirect 224) q scalar env (by decide) pv lim fit
  have accS:=acc.transport (fun i _=>(stable _ (by dsimp [bank];omega) (.inr (by dsimp [bank];omega))).trans
    (keep _ (by dsimp [bank];omega) (by dsimp [bank];omega)))
  have ctrS:s 218=((weighted rows/2:ℕ):ℤ):=(stable 218 (by decide) (.inl (by dsimp [bank];omega))).trans (Function.update_self ..)
  obtain ⟨z,steps,out,res,_factor,_zero,save⟩:=power_run P (pc+23) n w B a pow an hw space (weighted rows/2) x s xn envS accS factorS ctrS
  refine ⟨z,?_,out,res,?_⟩
  · exact boundedPath_mono (boundedPath_trans ld (boundedPath_trans col (boundedPath_trans div (boundedPath_trans install steps)))) (by simp [primeCost,primeMoves];omega)
  · intro i lo ne away;exact (save i lo ne (by dsimp [bank] at away ⊢;omega)).trans
      ((stable i lo (by dsimp [bank] at away ⊢;omega)).trans (keep i lo ne))
end ANTLocal.Ch15.SEFProduct
