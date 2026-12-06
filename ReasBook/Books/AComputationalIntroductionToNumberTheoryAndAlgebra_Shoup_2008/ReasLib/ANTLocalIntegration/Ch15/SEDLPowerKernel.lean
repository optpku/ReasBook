/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPaddedCopy
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLTrialMachine
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine ANT.Ch4.ExtendedEuclid
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open AKS.IntProgram.Cyclic CRT.BitRAM CRT.BinaryMerge
open ANTLocal.Ch15.SEDLElim

def work (w:ℕ):ℕ:=260+20*w
def acc (w:ℕ):ℕ:=260+22*w
def fixed (w:ℕ):ℕ:=260+24*w
def square (w:ℕ):ℕ:=260+26*w
def env (w:ℕ):ℕ:=1000+200*w
def stop (w:ℕ):ℕ:=5265+1000*w
def outside (i w:ℕ):Prop:=i < work w ∨ square w+2*w ≤ i
def keep (m z:Memory) (w:ℕ):Prop:=∀ i,205 ≤ i → outside i w → z i=m i

structure PowerPorts (m:Memory) (n w:ℕ):Prop where
  tmp : m 227=(work w:ℤ)
  ac : m 228=(acc w:ℤ)
  base : m 229=(fixed w:ℤ)
  sq : m 230=(square w:ℤ)
  modPtr : m 223=260
  width : m 231=(w:ℤ)
  wide : m 232=((2*w:ℕ):ℤ)
  zero : m regZero=0
  one : m regOne=1
  seed : m regSeed=260
  modulus : NaturalWord m 260 w n

theorem PowerPorts.keep {m z n w} (h:PowerPorts m n w) (fr:keep m z w):PowerPorts z n w:=by
  have low (i:ℕ) (lo:205 ≤ i) (hi:i < 259):z i=m i:=fr _ lo (.inl (by dsimp [work];omega))
  refine ⟨(low _ (by decide) (by decide)).trans h.tmp,(low _ (by decide) (by decide)).trans h.ac,
    (low _ (by decide) (by decide)).trans h.base,(low _ (by decide) (by decide)).trans h.sq,
    (low _ (by decide) (by decide)).trans h.modPtr,(low _ (by decide) (by decide)).trans h.width,
    (low _ (by decide) (by decide)).trans h.wide,(low _ (by decide) (by decide)).trans h.zero,
    (low _ (by decide) (by decide)).trans h.one,(low _ (by decide) (by decide)).trans h.seed,?_⟩
  exact h.modulus.transport (fun i hi=>fr _ (by omega) (.inl (by dsimp [work];omega)))

theorem geometry (w L B:ℕ) (hl:L ≤ w) (hw:0 < w) (hB:stop w ≤ B):
    PowerGeometry 1 (acc w) (fixed w) (square w) (work w) 260 w L (env w) (stop w) B (by decide):=by
  have a:accumulatorBase (work w) w=acc w:=by simp [accumulatorBase,work,acc];omega
  have b:fixedBase (work w) 1 w=fixed w:=by simp [fixedBase,accumulatorBase,work,fixed,vectorCells];omega
  have c:squareBase (work w) 1 w=square w:=by simp [squareBase,fixedBase,accumulatorBase,work,square,vectorCells];omega
  rw [←a,←b,←c]
  apply power_workspace
  all_goals simp [accumulatorBase,fixedBase,squareBase,work,vectorCells,env,stop] at *
  all_goals omega

def ports (ex len:ℕ):List (ℕ×ℕ):=
  [(189,241),(183,227),(184,223),(185,231),(186,232),(194,232),(195,ex),(196,len),(200,228),(201,229),(202,230)]
def kernel (ex len:ℕ):Block:=seq (controlTape (copyWrites (ports ex len))) exponentCore

theorem power_run {P:Program} {pc n w B eb L e:ℕ} [Fact n.Prime] {m:Memory} (x:ZMod n)
    (ex len:Fin 259) (site:Occurs P pc (kernel ex len)) (re:205 ≤ ex.val) (rl:205 ≤ len.val)
    (h:PowerPorts m n w) (xb:m ex=(eb:ℤ)) (xl:m len=(L:ℤ)) (word:NaturalWord m eb L e)
    (ebBig:259 ≤ eb) (ebRoom:eb+L ≤ B) (away:eb+L ≤ work w ∨ square w+2*w ≤ eb)
    (digits:L ≤ w) (width:0 < w) (room:stop w ≤ B) (fit:2*n ≤ 2^w)
    (one:NaturalWord m (acc w) (2*w) 1) (base:NaturalWord m (fixed w) (2*w) x.val)
    (heap:BinaryHeap (stop w) m) (safe:StoreBound B m):
    ∃z,BoundedPath P ⟨pc,m⟩ ⟨pc+364,z⟩ (11+exponentCoreTicks 1 w L) B ∧
      NaturalWord z (acc w) (2*w) (x^e).val ∧ BinaryHeap (stop w) z ∧ keep m z w:=by
  obtain ⟨setup,body⟩:=occurs_seq (a:=controlTape (copyWrites (ports ex len))) site rfl
  have shape (a:ℕ×ℕ) (ha:a∈ports ex len):a.1 < 205 ∧ 205 ≤ a.2:=by
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
  let u:=snapshotMemory m (ports ex len) m
  obtain ⟨head,fr⟩:=snapshotCopies_run P pc 205 B (ports ex len) m setup shape safe
  have unchanged (i:ℕ) (lo:205 ≤ i):u i=m i:=fr _ (by simp [ports];omega)
  have words {a k v:ℕ} (big:259 ≤ a) (val:NaturalWord m a k v):NaturalWord u a k v:=val.transport (fun i _=>unchanged _ (by omega))
  have ctrl:IndependentPowerControls u n 1 (acc w) (fixed w) (square w) (work w) 260 w L eb e:=by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,words (by decide) h.modulus,?_,?_,?_⟩,?_,?_,?_,?_,?_,words ebBig word⟩
    all_goals first
      | exact (unchanged _ (by decide)).trans h.zero
      | exact (unchanged _ (by decide)).trans h.one
      | exact (unchanged _ (by decide)).trans h.seed
      | simpa [u,snapshotMemory,ports,regOne,vectorCells] using h.one
      | simpa [u,snapshotMemory,ports,vectorCells] using h.tmp
      | simpa [u,snapshotMemory,ports,vectorCells] using h.ac
      | simpa [u,snapshotMemory,ports,vectorCells] using h.base
      | simpa [u,snapshotMemory,ports,vectorCells] using h.sq
      | simpa [u,snapshotMemory,ports,vectorCells] using h.modPtr
      | simpa [u,snapshotMemory,ports,vectorCells] using h.width
      | simpa [u,snapshotMemory,ports,vectorCells] using h.wide
      | simpa [u,snapshotMemory,ports,vectorCells] using xb
      | simpa [u,snapshotMemory,ports,vectorCells] using xl
  have ext:ExternalExponent eb (acc w) (square w) 1 w (work w) L B:=by
    refine ⟨ebBig,ebRoom,?_,?_,?_⟩ <;> simp [separate,vectorCells,work,acc,square] at * <;> omega
  have hu:BinaryHeap (stop w) u:=fun i low hi=>by rw [unchanged _ (by omega)];exact heap i low hi
  obtain ⟨z,path,found,hz,saved⟩:=mod_power_run (pc:=pc+11) x body (geometry _ _ _ digits width room) ext ctrl
    (words (by dsimp [acc];omega) one) (words (by dsimp [fixed];omega) base) fit hu (boundedPath_final head)
  refine ⟨z,boundedPath_trans head path,found,hz,?_⟩
  intro i hi far
  apply (saved i (by omega) (by simp [powerChanges,productChanges,multiplyChanges,addressReg];omega) ?_ ?_ ?_).trans (unchanged _ hi)
  all_goals simp [outside,work,acc,square,vectorCells] at *;omega

end ANTLocal.Ch15.SEDLTrialMachine
