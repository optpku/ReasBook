/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPowerKernel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFShiftedProduct
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM CRT.BinaryMerge

def bank (w i:ℕ):ℕ:=260+(30+2*i)*w
def left (second:Bool):ℕ:=if second then 3 else 0
def right (second:Bool):ℕ:=if second then 2 else 1
def dest (second:Bool):ℕ:=if second then 4 else 3
def mulMoves (b:Bool):List (ℕ×ℕ):=[(180,235+left b),(181,235+right b),(182,235+dest b),(183,227),(184,223),(185,231),(186,232)]
def mulBlock (b:Bool):Block:=seq (controlTape (copyWrites (mulMoves b))) SEFProduct.multiplyMod

structure ProductBuffers (m:Memory) (w:ℕ):Prop where
  addr : ∀i < 5,m (235+i)=(bank w i:ℤ)

theorem mul_run (P:Program) (pc n w B x y:ℕ) (m:Memory) (b:Bool)
    (site:Occurs P pc (mulBlock b)) (ctrl:PowerPorts m n w) (buf:ProductBuffers m w)
    (a:NaturalWord m (bank w (left b)) (2*w) x) (v:NaturalWord m (bank w (right b)) (2*w) y)
    (xn:x<n) (yn:y<n) (npos:0<n) (hp:0<w) (fit:2*n ≤ 2^w)
    (room:stop w ≤ B) (heap:BinaryHeap (stop w) m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+153,z⟩ (7+SEFProduct.productTicks w) B ∧
      NaturalWord z (bank w (dest b)) (2*w) (x*y%n) ∧ BinaryHeap (stop w) z ∧
      ∀ i,205 ≤ i → (i<work w ∨ work w+2*w ≤ i) →
        (i<bank w (dest b) ∨ bank w (dest b)+2*w ≤ i) → z i=m i:=by
  obtain ⟨head,tail⟩:=occurs_seq (a:=controlTape (copyWrites (mulMoves b))) site rfl
  have form (t:ℕ×ℕ) (ht:t∈mulMoves b):t.1 < 205 ∧ 205 ≤ t.2:=by
    cases b <;> simp only [mulMoves,left,right,dest,ite_false,ite_true,Bool.false_eq_true,List.mem_cons,List.not_mem_nil,or_false] at ht <;>
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨prep,fr⟩:=snapshotCopies_run P pc 205 B (mulMoves b) m head form safe
  let u:=snapshotMemory m (mulMoves b) m
  have high (i:ℕ) (hi:205 ≤ i):u i=m i:=fr _ (by simp [mulMoves];omega)
  have na:NaturalWord u 260 w n:=ctrl.modulus.transport (fun i _=>high _ (by omega))
  have reg:CoefficientControls u (bank w (left b)) (bank w (right b)) (bank w (dest b)) (work w) 260 w:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,(high _ (by decide)).trans ctrl.zero,(high _ (by decide)).trans ctrl.one,(high _ (by decide)).trans ctrl.seed⟩
    · simpa [u,snapshotMemory,mulMoves] using buf.addr (left b) (by cases b <;> decide)
    · simpa [u,snapshotMemory,mulMoves] using buf.addr (right b) (by cases b <;> decide)
    · simpa [u,snapshotMemory,mulMoves] using buf.addr (dest b) (by cases b <;> decide)
    all_goals first
      | simpa [u,snapshotMemory,mulMoves] using ctrl.tmp
      | simpa [u,snapshotMemory,mulMoves] using ctrl.modPtr
      | simpa [u,snapshotMemory,mulMoves] using ctrl.width
      | simpa [u,snapshotMemory,mulMoves] using ctrl.wide
  have la:CyclicMultiplyLayout 1 (bank w (left b)) (bank w (right b)) (bank w (dest b)) (work w) 260 w (env w) (stop w) B (by decide):=by
    cases b <;> apply layout_from_banks <;> simp [bank,left,right,dest,vectorCells,separate,work,env,stop] at * <;> omega
  have geo:CoefficientLayout (bank w (left b)) (bank w (right b)) (bank w (dest b)) (work w) 260 w (env w) (stop w) B:=by
    simpa [coefficientAddress,shift] using la.fits (0:Fin 1) (0:Fin 1)
  have xx:x < 2^w:=by omega
  have a':NaturalWord u (bank w (left b)) w x:=(a.fit_narrow (by omega) xx).transport (fun i _=>high _ (by dsimp [bank];omega))
  have v':NaturalWord u (bank w (right b)) (2*w) y:=v.transport (fun i _=>high _ (by dsimp [bank];omega))
  have hu:BinaryHeap (stop w) u:=fun i lo hi=>by rw [high _ (by omega)];exact heap i lo hi
  obtain ⟨z,last,val,hz,fr2⟩:=SEFProduct.multiplyMod_run P (pc+7) _ _ _ _ _ w (env w) (stop w) B x y n u tail
    geo reg (by cases b <;> simp [bank,left,dest] <;> omega) (by cases b <;> simp [bank,right,dest] <;> omega)
    (Or.inl (by cases b <;> simp [bank,dest] <;> omega)) a' v' na npos fit xn yn hu (boundedPath_final prep)
  exact ⟨z,boundedPath_trans prep last,val,hz,fun i hi st so=>(fr2 i (by omega) so st).trans (high i hi)⟩

end ANTLocal.Ch15.SEDLTrialMachine
