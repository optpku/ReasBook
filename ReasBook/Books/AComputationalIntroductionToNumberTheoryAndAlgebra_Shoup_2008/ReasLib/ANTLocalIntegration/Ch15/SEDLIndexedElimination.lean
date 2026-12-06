/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowAddress
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLEliminateRow
import Mathlib.Tactic

/-! In-place elimination of the two rows designated by the live row and pivot
registers. The addresses need not be supplied to the RAM by its caller. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BitRAM
open ANT.Ch4.InverseMachine (boundedPath_final)

def indexedElim (pc : ℕ) : Program := rowAndPivotAddresses ++ elimRow (pc+8)

theorem indexed_row_run {P : Program} {pc q w B n cols tab flags c : ℕ} [Fact q.Prime]
    (i p : Fin n) (hne : i ≠ p) {m : Memory} {A : Fin n → ℕ → ZMod q} {free : Finset (Fin n)}
    (loc : Placed P pc (indexedElim pc)) (L : TableLayout w n cols tab flags B)
    (ports : ProgramPorts m w n cols tab flags)
    (rowIdx : m 226 = (i.val : ℤ)) (pivotIdx : m 203 = (p.val : ℤ)) (colIdx : m 228 = (c : ℤ))
    (hc : c < cols) (fit : 2*q ≤ 2^w) (cnst : Constants (q := q) m w)
    (table : Stored m w n cols tab flags A free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+461,z⟩ (8+elimRowTicks cols w) B ∧
      (∀ j < cols, NaturalWord z (entry tab w cols i j) (2*w)
        (A p c * A i j - A i c * A p j).val) ∧ BinaryHeap (stopAt w) z ∧
      ∀ h, RowKeep h → h ≠ 232 → h ≠ 215 → h ≠ 233 → h ≠ 230 →
        Remains h (rowBase tab w cols i) cols (bank w 14) (bank w 16) w →
        Outside h (bank w 12) (2*w) → z h = m h := by
  have split : Placed P pc rowAndPivotAddresses ∧
      Placed P (pc + rowAndPivotAddresses.length) (elimRow (pc+8)) :=
    placed_append (xs := rowAndPivotAddresses) loc
  have tail := split.2
  rw [show rowAndPivotAddresses.length = 8 by rfl] at tail
  obtain ⟨mid, a, regs, arg, frame⟩ := address_both_rows split.1 L ports rowIdx pivotIdx colIdx
    i.isLt p.isLt hc safe
  have high (j : ℕ) (hj : 259 ≤ j) : mid j = m j := frame j (by omega) (by omega) (by omega) (by omega)
  have word {b k v : ℕ} (hb : 259 ≤ b) (h : NaturalWord m b k v) : NaturalWord mid b k v :=
    h.transport (fun j _ => high (b+j) (by omega))
  have heap : BinaryHeap (stopAt w) mid := by
    intro j hj hstop
    rw [high j hj]
    exact cnst.heap j hj hstop
  have cap := L.endFlags
  have lim := L.endRows
  have roomI := start_room L i.isLt
  have roomP := start_room L p.isLt
  have stopRoom : stopAt w ≤ B := (start_above L i).trans (by omega)
  have width := L.width
  have oneStride : cols ≤ cols*(2*w) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have colsRoom : cols ≤ B := by omega
  have allRows (x : Fin n) (j : ℕ) (hj : j < cols) :
      NaturalWord mid (entry tab w cols x j) (2*w) (A x j).val :=
    word (by have b := entry_high L x j; unfold stopAt at b; omega) (table.row x j hj)
  obtain ⟨z, path, update, bits, keep⟩ := elim_row_run (pc := pc+8) (x := A i) (y := A p) tail
    L.width stopRoom hc ⟨start_above L i,start_above L p⟩
    ⟨by omega, by omega, colsRoom⟩ (rows_apart L (fun h => hne (Fin.ext h))) regs
    ((frame _ (by decide) (by decide) (by decide) (by decide)).trans ports.negIn) arg
    ((frame _ (by decide) (by decide) (by decide) (by decide)).trans ports.negOut)
    ((frame _ (by decide) (by decide) (by decide) (by decide)).trans ports.outBackup)
    (word (by unfold bank; omega) cnst.negOne) (word (by unfold bank; omega) cnst.modulus)
    (allRows i) (allRows p) fit heap (boundedPath_final a)
  refine ⟨z, ?_, update, bits, ?_⟩
  · simpa only [Nat.add_assoc] using boundedPath_trans a path
  · intro h hk h₁ h₂ h₃ h₄ outside neg
    exact (keep h hk outside neg).trans (frame h h₁ h₂ h₃ h₄)

/-- One row update preserves the full physical table and all the other row
flags. This is the table invariant needed when iterating over target rows. -/
theorem indexed_row_stored {P : Program} {pc q w B n cols tab flags c : ℕ} [Fact q.Prime]
    (i p : Fin n) (hne : i ≠ p) {m : Memory} {A : Fin n → ℕ → ZMod q} {free : Finset (Fin n)}
    (loc : Placed P pc (indexedElim pc)) (L : TableLayout w n cols tab flags B)
    (ports : ProgramPorts m w n cols tab flags)
    (rowIdx : m 226 = (i.val : ℤ)) (pivotIdx : m 203 = (p.val : ℤ)) (colIdx : m 228 = (c : ℤ))
    (hc : c < cols) (fit : 2*q ≤ 2^w) (cnst : Constants (q := q) m w)
    (table : Stored m w n cols tab flags A free) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+461,z⟩ (8+elimRowTicks cols w) B ∧
      Stored z w n cols tab flags
        (Function.update A i (fun j => A p c * A i j - A i c * A p j)) free ∧
      Constants (q := q) z w ∧ ProgramPorts z w n cols tab flags ∧
      z 226 = m 226 ∧ z 203 = m 203 ∧ z 228 = m 228 := by
  obtain ⟨z,path,update,heap,frame⟩ := indexed_row_run i p hne loc L ports rowIdx pivotIdx colIdx
    hc fit cnst table safe
  have keepLow (j : ℕ) (ok : RowKeep j) (a : j ≠ 232) (b : j ≠ 215)
      (c₁ : j ≠ 233) (d : j ≠ 230) (lo : j < 259) : z j = m j := by
    have big := start_above L i
    unfold stopAt at big
    apply frame j ok a b c₁ d
    · exact ⟨Or.inl (by omega), Or.inl (by unfold bank; omega), Or.inl (by unfold bank; omega)⟩
    · exact Or.inl (by unfold bank; omega)
  have saved (j : ℕ) (above : stopAt w ≤ j) (apart : Outside j (rowBase tab w cols i) (cols*(2*w))) :
      z j = m j := by
    unfold stopAt at above
    apply frame j (by unfold RowKeep; omega) (by omega) (by omega) (by omega) (by omega)
    · exact ⟨apart, Or.inr (by unfold bank; omega), Or.inr (by unfold bank; omega)⟩
    · exact Or.inr (by unfold bank; omega)
  have portZ : ProgramPorts z w n cols tab flags := by
    constructor
    all_goals apply (keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    all_goals first | exact ports.table | exact ports.mask | exact ports.height | exact ports.length_
                    | exact ports.step | exact ports.negOut | exact ports.negIn | exact ports.outBackup
                    | exact ports.neg | exact ports.out | exact ports.tmp | exact ports.modulus
                    | exact ports.width | exact ports.stride | exact ports.z | exact ports.one | exact ports.seed
  have lowWords (b k : ℕ) (hb : 259 ≤ b) (before : b+k ≤ bank w 12) :
      ∀ j < k, z (b+j) = m (b+j) := by
    intro j hj
    have high := start_above L i
    unfold stopAt at high
    unfold bank at before
    apply frame (b+j) (by unfold RowKeep; omega) (by omega) (by omega) (by omega) (by omega)
    · exact ⟨Or.inl (by omega), Or.inl (by unfold bank; omega), Or.inl (by unfold bank; omega)⟩
    · exact Or.inl (by unfold bank; omega)
  have constZ : Constants (q := q) z w :=
    ⟨heap,cnst.modulus.transport (lowWords _ _ (by unfold bank; omega) (by unfold bank; omega)),
      cnst.negOne.transport (lowWords _ _ (by unfold bank; omega) (by unfold bank; omega)),
      cnst.zeroWord.transport (lowWords _ _ (by unfold bank; omega) (by unfold bank; omega))⟩
  refine ⟨z,path,⟨?_,?_⟩,constZ,portZ,keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · intro e j hj
    by_cases same : e = i
    · subst e
      simpa only [Function.update_self] using update j hj
    · rw [Function.update_of_ne same]
      apply (table.row e j hj).transport
      intro b hb
      exact saved _ ((entry_high L e j).trans (Nat.le_add_right ..))
        (other_row L (fun eq => same (Fin.ext eq)) hj hb)
  · intro e
    have room := start_room L i.isLt
    have base := start_above L i
    rw [saved _ (by omega) (Or.inr (by omega))]
    exact table.flag e

end ANTLocal.Ch15.SEDLElim
