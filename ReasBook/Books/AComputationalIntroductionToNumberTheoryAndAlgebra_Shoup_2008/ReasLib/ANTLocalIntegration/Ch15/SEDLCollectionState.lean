/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLColdTrial
import Mathlib.Tactic

/-! A collector state carries its whole accepted prefix, the two mutable
descriptor cursors, and the persistent inputs shared by all later draws. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.Ch15.SEDLElim (TableLayout rowBase Stored)
open ANTLocal.Ch15.SEDLTrialMachine (PowerInput stop)
open Classical

def FixedAddress (w H S len r j : ℕ) : Prop :=
  stop w≤j ∧ j<r ∧ j≠H+234 ∧ j≠H+239 ∧ (j<S ∨ S+len≤j)

structure Collecting {p q : ℕ} [Fact q.Prime] (w y H S len r tab flags count : ℕ)
    (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) (template m : Memory) : Prop where
  anchor : m 258=(H:ℤ)
  row : m (H+234)=(rowBase tab w ((primeBase y).card+2) count:ℤ)
  flag : m (H+239)=((flags+count:ℕ):ℤ)
  fixed : ∀j, FixedAddress w H S len r j → m j=template j
  rows : Prefix m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags count (tableValue y γ α t)

theorem Collecting.relabel {p q w y H S len r tab flags count : ℕ} [Fact q.Prime] {γ α : (ZMod p)ˣ}
    {t t' : SEDLUnits.Rows y → Trial p q} {template m : Memory}
    (s : Collecting w y H S len r tab flags count γ α t template m)
    (same : ∀ i : SEDLUnits.Rows y,i.val<count → t' i=t i) :
    Collecting w y H S len r tab flags count γ α t' template m :=
  {s with rows := table_prefix_relabel s.rows same}

theorem Collecting.full {p q w y H S len r tab flags : ℕ} [Fact q.Prime] {γ α : (ZMod p)ˣ}
    {t : SEDLUnits.Rows y → Trial p q} {template m : Memory}
    (s : Collecting w y H S len r tab flags ((primeBase y).card+1) γ α t template m) :
    Stored m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags (tableValue y γ α t) Finset.univ :=
  prefix_full s.rows

set_option maxRecDepth 8192 in
theorem collect_step {P : Program} {pc B w p q y pp T r tab flags base a b l h H S len retry more done_ la lb lc eu ev eqLen : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q) (i : SEDLUnits.Rows y)
    (ja jb jc : PowerInput) (m template : Memory) (loc : Placed P pc (coldStage pc retry more done_ ja jb jc))
    (cold : ColdInput m H w B pp T r y la lb lc eu ev eqLen ja jb jc γ α (t i))
    (fit : 2*p≤2^w) (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) base a b l h)
    (E : External w H (primeBase y).card r tab base a b l h)
    (archive : Archived m B H (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i)
      (flags+i.val) base a b l h (t i).1.val (t i).2.1.val) (heapRoom : H+513≤B) (before : H+514≤r)
    (sample : S+len≤H) (endFlag : template (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ))
    (current : Collecting w y H S len r tab flags i.val γ α t template m) (safe : StoreBound B m) :
    let k := (primeBase y).card
    let cost := trialSteps w k la lb lc eu ev eqLen
    let warm := 30144+6006*w
    if Smooth y (candidate γ α (t i)).val.val then
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨if i.val+1=k+1 then done_ else more,z⟩ (warm+(cost+(43+80*(k+1)*(w+1)))) B ∧
        Collecting w y H S len r tab flags (i.val+1) γ α t template z
    else
      ∃ z, BoundedPath P ⟨pc,m⟩ ⟨retry,z⟩ (warm+(cost+1)) B ∧ Collecting w y H S len r tab flags i.val γ α t template z := by
  dsimp only
  have hi := E.desc
  have rawBefore := E.rowRaw
  have top : tab≤rowBase tab w ((primeBase y).card+2) i := Nat.le_add_right ..
  have rows := SEDLElim.start_room layout i.isLt
  have last := (current.fixed _ (by unfold FixedAddress; omega : FixedAddress w H S len r (H+255))).trans endFlag
  have result := cold_trial_then_row γ α t i ja jb jc m loc cold fit layout L E archive current.anchor heapRoom
    (by omega) last current.rows safe
  dsimp only at result
  split <;> rename_i cond
  · rw [if_pos cond] at result
    obtain ⟨z,path,rows',anc,dst,flag,keep⟩ := result
    refine ⟨z,path,anc,dst,flag,?_,rows'⟩
    intro j fixed
    have old := current.fixed j fixed
    obtain ⟨up,lt,nd,nf,_⟩ := fixed
    exact (keep j up (.inl lt) nd nf (by omega) (.inl (by omega))).trans old
  · rw [if_neg cond] at result
    obtain ⟨z,path,anc,rows',keep⟩ := result
    exact ⟨z,path,anc,(keep _ (by omega) (.inl (by omega))).trans current.row,
      (keep _ (by omega) (.inl (by omega))).trans current.flag,fun j fixed=>
      (keep j fixed.1 (.inl fixed.2.1)).trans (current.fixed j fixed),rows'⟩

end ANTLocal.Ch15.SEDLRowPack
