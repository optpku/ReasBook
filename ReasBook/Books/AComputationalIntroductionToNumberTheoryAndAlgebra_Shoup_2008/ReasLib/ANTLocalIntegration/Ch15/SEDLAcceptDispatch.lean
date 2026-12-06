/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowCursor
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRelationTrial
import Mathlib.Tactic

/-! The actual post-trial branch. A rejected relation returns immediately
to its draw. An accepted relation reloads its ports, extends the table
prefix, updates the heap descriptor, and selects the next draw or readout. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANTLocal.Ch15.SEDLElim
open ANTLocal.SmoothRelations
open SEDLUnits (exponentMatrix)

def nextCode (pc retry more done_ : ℕ) : Program :=
  ([.branch .eq (reg 4) (imm 0) retry] : Program) ++
     (reload 0 rowPorts ++ (rowCode (pc+23) ++ cursorCode more done_))

theorem reject_retry {P : Program} {pc B retry more done_ : ℕ} (m : Memory)
    (loc : Placed P pc (nextCode pc retry more done_)) (failed : m 4=0) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨retry,m⟩ 1 B := by
  have op := loc 0 (by change 0<111; decide)
  simpa [comparison] using branch_path op (congrArg some failed) (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe

abbrev tableValue {p q : ℕ} [Fact q.Prime] (y : ℕ) (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) :=
  payload (initial (exponentMatrix q y (fun j=>candidate γ α (t j)))) (fun j=>(t j).1) (fun j=>(t j).2.1)

theorem accept_next {P : Program} {pc B w p q y r tab flags base a b l h H retry more done_ : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) (i : SEDLUnits.Rows y)
    (m : Memory) (loc : Placed P pc (nextCode pc retry more done_)) (accepted : m 4=1)
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) base a b l h)
    (anchor : m 258=(H:ℤ)) (heapHigh : 259≤H) (heapRoom : H+255≤B) (outside : H+256≤tab)
    (endFlag : m (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ))
    (input : RowInputs (fromHeap m H) B (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i)
      (flags+i.val) base a b l h (t i).1.val (t i).2.1.val
      (fun j=>(candidate γ α (t i)).val.val.factorization ((orderedPrimes y).getD j 0)))
    (pref : Prefix m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags i.val (tableValue y γ α t))
    (fit : p≤2^w) (safe : StoreBound B m) :
    let k := (primeBase y).card
    let target := if i.val+1=k+1 then done_ else more
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨target,z⟩ (43+80*(k+1)*(w+1)) B ∧
      Prefix z w (k+1) (k+2) tab flags (i.val+1) (tableValue y γ α t) ∧ z 258=(H:ℤ) ∧
      z (H+234)=(rowBase tab w (k+2) (i.val+1):ℤ) ∧ z (H+239)=((flags+(i.val+1):ℕ):ℤ) ∧
      ∀ j,259≤j → j≠H+234 → j≠H+239 → j≠flags+i.val →
        (j<rowBase tab w (k+2) i ∨ rowBase tab w (k+2) (i.val+1)≤j) → z j=m j := by
  dsimp only
  have one := placed_append (xs:=([.branch .eq (reg 4) (imm 0) retry] : Program)) loc
  have two := placed_append (xs:=reload 0 rowPorts) one.2
  have three := placed_append (xs:=rowCode (pc+23)) two.2
  have go : BoundedPath P ⟨pc,m⟩ ⟨pc+1,m⟩ 1 B := by
    simpa [comparison] using branch_path (one.1 0 (by change 0<1; decide)) (congrArg some accepted)
      (rfl : ANTLocal.IntRAM.read m (imm 0)=some 0) safe
  obtain ⟨u,p1,ready,ha,fu⟩ := reload_row_run m two.1 heapHigh (by omega) anchor L input (boundedPath_final go)
  have tableHigh := layout.low
  have limRows := layout.endRows
  have limFlags := layout.endFlags
  have span : (rowBase tab w ((primeBase y).card+2) i)+((primeBase y).card+2)*(2*w)≤flags := start_room layout i.isLt
  have top : tab≤(rowBase tab w ((primeBase y).card+2) i) := Nat.le_add_right ..
  have step : rowBase tab w ((primeBase y).card+2) (i.val+1)=(rowBase tab w ((primeBase y).card+2) i)+((primeBase y).card+2)*(2*w) := by
    simp only [rowBase,Nat.succ_mul i.val,Nat.add_assoc]
  have bankLow : 259≤tab := by unfold stopAt at tableHigh; omega
  have prefixU : Prefix u w ((primeBase y).card+1) ((primeBase y).card+2) tab flags i.val (tableValue y γ α t) := by
    refine ⟨fun s hs j hj=>(pref.row s hs j hj).transport (fun c _=>fu _ (by
      have e := entry_high layout s j; unfold stopAt at e; omega)),fun s hs=>(fu _ (by omega)).trans (pref.flag s hs)⟩
  obtain ⟨v,p2,prefixV,fv⟩ := accepted_row_run γ α t i u three.1 layout L ready prefixU fit (boundedPath_final p1)
  have saved (j : ℕ) (le : j≤255) : v (H+j)=m (H+j) :=
    (fv (H+j) (by omega) (by omega) (.inl (by omega))).trans (fu _ (by omega))
  have owner : v 258=(H:ℤ) := (fv 258 (by decide) (by omega) (.inl (by omega))).trans ha
  have rK : m (H+232)=((primeBase y).card:ℤ) := input.length_
  have rD : m (H+234)=((rowBase tab w ((primeBase y).card+2) i):ℤ) := input.rowPtr
  have rn : m (H+243)=((2*w:ℕ):ℤ) := input.stride
  have rF : m (H+239)=((flags+i.val:ℕ):ℤ) := input.flagPtr
  have near : i.val<(primeBase y).card+1 := i.isLt
  obtain ⟨z,p3,az,dz,fz,fzmem⟩ := cursor_run v three.2 owner heapHigh heapRoom
    ((saved _ (by decide)).trans rK) ((saved _ (by decide)).trans rn) ((saved _ (by decide)).trans rD)
    ((saved _ (by decide)).trans rF) ((saved _ (by decide)).trans endFlag)
    (by change flags+((primeBase y).card+1)≤B at limFlags; omega)
    (by have := layout.width; change flags+((primeBase y).card+1)≤B at limFlags; omega)
    (by omega) (boundedPath_final p2)
  have endEq : (flags+i.val+1=flags+((primeBase y).card+1)) ↔ i.val+1=(primeBase y).card+1 := by omega
  simp only [endEq] at p3
  have join := boundedPath_trans go (boundedPath_trans p1 (boundedPath_trans p2 p3))
  refine ⟨z,boundedPath_mono join (by omega),⟨?_,?_⟩,az,?_,?_,?_⟩
  · intro s hs j hj
    apply (prefixV.row s hs j hj).transport
    intro c hc
    have hi : tab≤entry tab w ((primeBase y).card+2) s j := by unfold entry colAddr rowBase; omega
    exact fzmem _ (by omega) (by omega) (by omega)
  · intro s hs
    exact (fzmem _ (by omega) (by omega) (by omega)).trans (prefixV.flag s hs)
  · simpa only [step] using dz
  · simpa [Nat.add_assoc] using fz
  · intro j hi r1 r2 nf far
    exact (fzmem j hi r1 r2).trans ((fv j (by omega) nf (by rw [←step]; exact far)).trans (fu j hi))

end ANTLocal.Ch15.SEDLRowPack
