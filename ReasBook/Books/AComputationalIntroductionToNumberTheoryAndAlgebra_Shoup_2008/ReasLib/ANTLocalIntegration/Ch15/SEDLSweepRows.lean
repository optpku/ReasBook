/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLIndexedElimination
import Mathlib.Tactic

/-! The bounded-RAM loop that clears all active nonpivot rows in one column. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)

/-- The pivot and all inactive rows are skipped. Register 209 is the temporary
pointer to the free marker for the current physical row. -/
def sweepHeader (pc exit : ℕ) : Program :=
  [.branch .eq (reg 226) (reg 220) exit,
   .branch .eq (reg 226) (reg 203) (pc+465),
   .arithmetic .add (reg 238) (reg 226) (dst 209),
   .branch .eq (ind 209) (imm 0) (pc+465)]

def sweepTail (pc : ℕ) : Program :=
  [.arithmetic .add (reg 226) (imm 1) (dst 226), jump pc]

def sweepCode (pc exit : ℕ) : Program :=
  sweepHeader pc exit ++ (indexedElim (pc+4) ++ sweepTail pc)

/-- All state needed across iterations of the row loop. -/
structure SweepState {q : ℕ} [Fact q.Prime] (m : Memory) (w n cols tab flags i c : ℕ)
    (p : Fin n) (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n)) : Prop where
  table : Stored m w n cols tab flags A free
  constants : Constants (q := q) m w
  ports : ProgramPorts m w n cols tab flags
  index : m 226 = (i : ℤ)
  pivot : m 203 = (p.val : ℤ)
  col : m 228 = (c : ℤ)

private theorem SweepState.frame {q w n cols tab flags i i' c B : ℕ} [Fact q.Prime]
    {p : Fin n} {A : Fin n → ℕ → ZMod q} {free : Finset (Fin n)} {m z : Memory}
    (L : TableLayout w n cols tab flags B) (s : SweepState m w n cols tab flags i c p A free)
    (idx : z 226 = (i' : ℤ)) (keep : ∀ j, j ≠ 209 → j ≠ 226 → z j = m j) :
    SweepState z w n cols tab flags i' c p A free := by
  have high (j : ℕ) (h : 259 ≤ j) : z j = m j := keep j (by omega) (by omega)
  have word {b k v : ℕ} (h : 259 ≤ b) (d : NaturalWord m b k v) : NaturalWord z b k v :=
    d.transport (fun j _ => high _ (by omega))
  have above := start_above L p
  have room := start_room L p.isLt
  unfold stopAt at above
  constructor
  · constructor
    · exact fun x j hj => word (by have e := entry_high L x j; unfold stopAt at e; omega) (s.table.row x j hj)
    · exact fun x => (high _ (by omega)).trans (s.table.flag x)
  · refine ⟨fun j hj top => (high j hj) ▸ s.constants.heap j hj top, ?_, ?_, ?_⟩
    · exact word (by unfold bank; omega) s.constants.modulus
    · exact word (by unfold bank; omega) s.constants.negOne
    · exact word (by unfold bank; omega) s.constants.zeroWord
  · exact ports_transport s.ports (fun j h _ => keep j h.2.1 h.2.2.2.2)
  · exact idx
  · exact (keep _ (by decide) (by decide)).trans s.pivot
  · exact (keep _ (by decide) (by decide)).trans s.col

private theorem indexed_length (pc : ℕ) : (indexedElim pc).length = 461 := by
  rw [indexedElim,List.length_append,elimRow_length]
  rfl

private def cleared {q n : ℕ} (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n))
    (p : Fin n) (c k : ℕ) (i : Fin n) (j : ℕ) : ZMod q :=
  if i.val < k ∧ i ∈ free.erase p then A p c * A i j - A i c * A p j else A i j

private theorem cleared_next {q n : ℕ} (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n))
    (p i : Fin n) (c : ℕ) :
    cleared A free p c (i.val+1) = if i ∈ free.erase p then
      Function.update (cleared A free p c i.val) i (fun j =>
        cleared A free p c i.val p c * cleared A free p c i.val i j -
          cleared A free p c i.val i c * cleared A free p c i.val p j)
      else cleared A free p c i.val := by
  classical
  funext x j
  by_cases live : i ∈ free.erase p <;> simp only [live, if_true, if_false]
  · by_cases e : x = i
    · subst x
      simp [cleared, live]
    · rw [Function.update_of_ne e]
      have ne : x.val ≠ i.val := fun h => e (Fin.ext h)
      have eq : x.val < i.val + 1 ↔ x.val < i.val := by omega
      simp [cleared, eq]
  · by_cases e : x = i
    · subst x
      simp [cleared,live]
    · have ne : x.val ≠ i.val := fun h => e (Fin.ext h)
      have eq : x.val < i.val + 1 ↔ x.val < i.val := by omega
      simp [cleared,eq]

private theorem guarded_row {P : Program} {pc exit q w B n cols tab flags c : ℕ} [Fact q.Prime]
    (i p : Fin n) (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n)) {m : Memory}
    (head : Placed P pc (sweepHeader pc exit)) (body : Placed P (pc+4) (indexedElim (pc+4)))
    (L : TableLayout w n cols tab flags B) (hc : c < cols) (fit : 2*q ≤ 2^w)
    (s : SweepState m w n cols tab flags i c p (cleared A free p c i) free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc+1,m⟩ ⟨pc+465,z⟩ (11+elimRowTicks cols w) B ∧
      SweepState z w n cols tab flags i c p (cleared A free p c (i.val+1)) free := by
  have branch := branch_path (head 1 (by change 1<4; decide)) (congrArg some s.index) (congrArg some s.pivot) safe
  rw [cleared_next A free p i c]
  by_cases same : i = p
  · subst i
    simp only [Finset.notMem_erase,if_false]
    have skip : BoundedPath P ⟨pc+1,m⟩ ⟨pc+465,m⟩ 1 B := by simpa [comparison] using branch
    exact ⟨m,boundedPath_mono skip (by omega),s⟩
  have neq : (i.val : ℤ) ≠ (p.val : ℤ) := fun e => same (Fin.ext (by exact_mod_cast e))
  have go : BoundedPath P ⟨pc+1,m⟩ ⟨pc+2,m⟩ 1 B := by simpa [comparison, neq, Nat.add_assoc] using branch
  let mid := Function.update m 209 ((flags+i.val : ℕ) : ℤ)
  have space := L.endFlags
  have addr : BoundedPath P ⟨pc+2,m⟩ ⟨pc+3,mid⟩ 1 B :=
    registerWrite_path (head 2 (by change 2<4; decide)) (congrArg some s.ports.mask) (congrArg some s.index)
      (by simp [arithmetic]) rfl safe (by simpa only [← Nat.cast_add, Int.natAbs_natCast] using show flags+i.val≤B by have := i.isLt; omega)
  have midS := s.frame L (show mid 226 = (i.val : ℤ) from
    (Function.update_of_ne (by decide : (226 : ℕ) ≠ 209) _ _).trans s.index)
    (fun _ a _ => Function.update_of_ne a _ _)
  have flag := branch_path (head 3 (by change 3<4; decide)) (indirect_read (show mid 209 = ((flags+i.val : ℕ) : ℤ) by simp [mid]))
    (rfl : ANTLocal.IntRAM.read mid (imm 0) = some 0) (boundedPath_final addr)
  rw [midS.table.flag i] at flag
  by_cases live : i ∈ free
  · have member : i ∈ free.erase p := Finset.mem_erase.mpr ⟨same,live⟩
    simp only [member,if_true]
    have enter : BoundedPath P ⟨pc+3,mid⟩ ⟨pc+4,mid⟩ 1 B := by
      simpa [comparison,live,Nat.add_assoc] using flag
    obtain ⟨z,ran,newTable,cnst,ports,idx,piv,col⟩ := indexed_row_stored i p same body L
      midS.ports midS.index midS.pivot midS.col hc fit midS.constants midS.table (boundedPath_final enter)
    have compose := boundedPath_trans go (boundedPath_trans addr (boundedPath_trans enter ran))
    refine ⟨z, ?_, newTable,cnst,ports,idx.trans midS.index,piv.trans midS.pivot,col.trans midS.col⟩
    exact boundedPath_mono compose (by omega)
  · have dead : i ∉ free.erase p := fun e => live (Finset.mem_of_mem_erase e)
    simp only [dead,if_false]
    have skip : BoundedPath P ⟨pc+3,mid⟩ ⟨pc+465,mid⟩ 1 B := by simpa [comparison,live] using flag
    exact ⟨mid,boundedPath_mono (boundedPath_trans go (boundedPath_trans addr skip)) (by omega),midS⟩

private theorem sweep_from {P : Program} {pc exit q w B n cols tab flags c : ℕ} [Fact q.Prime]
    (p : Fin n) (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n))
    (head : Placed P pc (sweepHeader pc exit)) (body : Placed P (pc+4) (indexedElim (pc+4)))
    (tail : Placed P (pc+465) (sweepTail pc)) (L : TableLayout w n cols tab flags B)
    (hc : c < cols) (fit : 2*q ≤ 2^w) (k rest : ℕ) (span : k+rest=n) (m : Memory)
    (s : SweepState m w n cols tab flags k c p (cleared A free p c k) free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨exit,z⟩ (1+rest*(14+elimRowTicks cols w)) B ∧
      SweepState z w n cols tab flags n c p (cleared A free p c n) free := by
  induction rest generalizing k m with
  | zero =>
    have e : k=n := by omega
    subst k
    have done_ := branch_path (head 0 (by change 0<4; decide)) (congrArg some s.index) (congrArg some s.ports.height) safe
    exact ⟨m,by simpa [comparison] using done_,s⟩
  | succ r ih =>
    have lt : k<n := by omega
    let i : Fin n := ⟨k,lt⟩
    have notEnd : (k:ℤ) ≠ (n:ℤ) := by omega
    have begin_ : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
      simpa [comparison,notEnd] using
        branch_path (head 0 (by change 0<4; decide)) (congrArg some s.index) (congrArg some s.ports.height) safe
    obtain ⟨z,ran,next⟩ := guarded_row i p A free head body L hc fit s (boundedPath_final begin_)
    let z' := Function.update z 226 ((k+1 : ℕ) : ℤ)
    have room := L.endFlags
    have bump : BoundedPath P ⟨pc+465,z⟩ ⟨pc+466,z'⟩ 1 B :=
      registerWrite_path (tail 0 (by change 0<2; decide)) (congrArg some next.index)
        (rfl : ANTLocal.IntRAM.read z (imm 1)=some 1) (by simp [arithmetic,i]) rfl
        (boundedPath_final ran) (by change k+1≤B; omega)
    have again : BoundedPath P ⟨pc+466,z'⟩ ⟨pc,z'⟩ 1 B := jump_path (tail 1 (by change 1<2; decide)) (boundedPath_final bump)
    have next' := next.frame L (show z' 226 = ((k+1 : ℕ) : ℤ) by simp [z'])
      (fun _ _ avoid => Function.update_of_ne avoid _ _)
    obtain ⟨last,restPath,finalState⟩ := ih (k+1) (by omega) z' next' (boundedPath_final again)
    have joined := boundedPath_trans begin_ (boundedPath_trans ran
      (boundedPath_trans bump (boundedPath_trans again restPath)))
    refine ⟨last,?_,finalState⟩
    exact boundedPath_mono joined (by rw [Nat.succ_mul]; omega)

/-- A full scan with index initially zero performs exactly the augmented
fraction-free row transformation on every active nonpivot row. It returns
at the caller's chosen address with the cursor equal to the row count. -/
theorem sweep_rows_run {P : Program} {pc exit q w B n cols tab flags c : ℕ} [Fact q.Prime]
    (p : Fin n) (A : Fin n → ℕ → ZMod q) (free : Finset (Fin n))
    (loc : Placed P pc (sweepCode pc exit)) (L : TableLayout w n cols tab flags B)
    (hc : c < cols) (fit : 2*q ≤ 2^w) (m : Memory)
    (s : SweepState m w n cols tab flags 0 c p A free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨exit,z⟩ (1+n*(14+elimRowTicks cols w)) B ∧
      SweepState z w n cols tab flags n c p
        (fun i j => if i ∈ free.erase p then A p c * A i j - A i c * A p j else A i j) free := by
  have split := placed_append (xs := sweepHeader pc exit) loc
  have tail := split.2
  rw [show (sweepHeader pc exit).length = 4 by rfl] at tail
  have sites := placed_append (xs := indexedElim (pc+4)) tail
  have finish := sites.2
  rw [indexed_length, Nat.add_assoc] at finish
  have zero : cleared A free p c 0 = A := by funext x j; simp [cleared]
  have allRows : cleared A free p c n = (fun i j => if i ∈ free.erase p then
      A p c * A i j - A i c * A p j else A i j) := by
    funext x j
    simp [cleared,x.isLt]
  obtain ⟨z,ran,st⟩ := sweep_from p A free split.1 sites.1 finish L hc fit 0 n (by simp) m
    (zero.symm ▸ s) safe
  exact ⟨z,ran,allRows ▸ st⟩

def markPivot : Program :=
  [.arithmetic .add (reg 238) (reg 203) (dst 209),
   .arithmetic .add (imm 0) (imm 0) (.indirect 209)]

private theorem mark_run {P : Program} {pc q w n cols tab flags i c B : ℕ} [Fact q.Prime]
    {p : Fin n} {A : Fin n → ℕ → ZMod q} {free : Finset (Fin n)} {m : Memory}
    (loc : Placed P pc markPivot) (L : TableLayout w n cols tab flags B)
    (s : SweepState m w n cols tab flags i c p A free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+2,z⟩ 2 B ∧ SweepState z w n cols tab flags i c p A (free.erase p) := by
  let t := Function.update m 209 ((flags+p.val : ℕ) : ℤ)
  let z := Function.update t (flags+p.val) (0 : ℤ)
  have cap := L.endFlags
  have room : flags+p.val≤B := by have := p.isLt; omega
  have setup : BoundedPath P ⟨pc,m⟩ ⟨pc+1,t⟩ 1 B :=
    registerWrite_path (loc 0 (by decide)) (congrArg some s.ports.mask) (congrArg some s.pivot)
      (by simp [arithmetic]) rfl safe (by simpa only [← Nat.cast_add,Int.natAbs_natCast] using room)
  have write : BoundedPath P ⟨pc+1,t⟩ ⟨pc+2,z⟩ 1 B :=
    registerWrite_path (loc 1 (by decide)) (x:=0) (y:=0) rfl rfl rfl
      (indirect_address (show t 209 = ((flags+p.val : ℕ) : ℤ) from Function.update_self ..))
      (boundedPath_final setup) (Nat.zero_le B)
  have ts := s.frame L (show t 226 = (i : ℤ) from
    (Function.update_of_ne (by decide : (226 : ℕ) ≠ 209) _ _).trans s.index)
    (fun _ a _ => Function.update_of_ne a _ _)
  have start := start_above L p
  have capR := start_room L p.isLt
  have under : stopAt w ≤ flags := by omega
  have keep (j : ℕ) (hj : j < flags+p.val) : z j=t j := Function.update_of_ne (by omega) _ _
  have low (j : ℕ) (hj : j < 259) : z j=t j := keep _ (by unfold stopAt at under; omega)
  have word {b k v : ℕ} (end_ : b+k≤flags) (h : NaturalWord t b k v) : NaturalWord z b k v :=
    h.transport (fun _ hj => keep _ (by omega))
  have constants : Constants (q:=q) z w := by
    constructor
    · intro j hj hstop
      rw [keep _ (by omega)]
      exact ts.constants.heap j hj hstop
    · exact word (by unfold bank stopAt at *; omega) ts.constants.modulus
    · exact word (by unfold bank stopAt at *; omega) ts.constants.negOne
    · exact word (by unfold bank stopAt at *; omega) ts.constants.zeroWord
  refine ⟨z,boundedPath_trans setup write,⟨?_,?_⟩,constants,
    ports_transport ts.ports (fun j _ hj => low j hj),
    (low _ (by decide)).trans ts.index,(low _ (by decide)).trans ts.pivot,
    (low _ (by decide)).trans ts.col⟩
  · exact fun x j hj => word (entry_room L x.isLt hj) (ts.table.row x j hj)
  · intro x
    by_cases e : x=p
    · subst x
      simp [z]
    · have ne : flags+x.val ≠ flags+p.val := fun h => e (Fin.ext (by omega))
      simpa [z, Function.update_of_ne ne, Finset.mem_erase, e] using ts.table.flag x

/-- Sweep, then retire this pivot by setting its free marker to zero. -/
def clearPivotCode (pc : ℕ) : Program :=
  [assign (imm 0) 226] ++ (sweepCode (pc+1) (pc+468) ++ markPivot)

private theorem sweep_length (pc exit : ℕ) : (sweepCode pc exit).length=467 := by
  simp only [sweepCode,List.length_append,indexed_length]
  rfl

/-- Implement one complete augmented matrix clearance, including resetting the
RAM row cursor and updating the pivot marker. All stored coefficients and both
sampled exponent columns agree with the mathematical `clear` operation. -/
theorem clear_pivot_run {P : Program} {pc q w n d tab flags k B : ℕ} [Fact q.Prime]
    (s : Rows (ZMod q) n d) (u v : Fin n → ZMod q) (p : Fin n) (c : Fin d) (m : Memory)
    (loc : Placed P pc (clearPivotCode pc)) (L : TableLayout w n (d+2) tab flags B) (fit : 2*q≤2^w)
    (state : SweepState m w n (d+2) tab flags k c p (payload s u v) s.free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+470,z⟩ (4+n*(14+elimRowTicks (d+2) w)) B ∧
      SweepState z w n (d+2) tab flags n c p (payload (clear s c p) u v) (clear s c p).free := by
  have top := placed_append (xs:=[assign (imm 0) 226]) loc
  have tail := top.2
  rw [show ([assign (imm 0) 226] : Program).length=1 by rfl] at tail
  have sites := placed_append (xs:=sweepCode (pc+1) (pc+468)) tail
  have last := sites.2
  rw [sweep_length,Nat.add_assoc] at last
  let a := Function.update m 226 (0 : ℤ)
  have reset : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B := assign_path
    (top.1 0 (by decide)) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe (Nat.zero_le B)
  have cfg := state.frame L (show a 226 = ((0 : ℕ) : ℤ) from Function.update_self ..)
    (fun _ _ h => Function.update_of_ne h _ _)
  obtain ⟨z,ran,out⟩ := sweep_rows_run p (payload s u v) s.free sites.1 L (by have := c.isLt; omega) fit a cfg
    (boundedPath_final reset)
  obtain ⟨end_,marked,newcfg⟩ := mark_run last L out (boundedPath_final ran)
  have same : (fun i j => if i ∈ s.free.erase p then
      payload s u v p c * payload s u v i j - payload s u v i c * payload s u v p j else
      payload s u v i j) = payload (clear s c p) u v := by
    funext i j
    rw [clear_payload]
    simp [payload,c.isLt]
  rw [same] at newcfg
  refine ⟨end_,?_,newcfg⟩
  have path := boundedPath_trans reset (boundedPath_trans ran marked)
  exact boundedPath_mono path (by omega)

end ANTLocal.Ch15.SEDLElim
