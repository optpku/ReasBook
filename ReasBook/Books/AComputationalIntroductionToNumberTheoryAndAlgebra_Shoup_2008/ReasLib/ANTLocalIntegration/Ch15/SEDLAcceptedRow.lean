/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedRow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLSourceRows
import Mathlib.Tactic

/-! Each packed relation extends by one the initial table consumed by the
source-coefficient elimination theorem. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.Ch15.SEDLElim
open ANTLocal.SmoothRelations
open CRT.BitRAM (NaturalWord)
open SEDLUnits (primeAt exponentMatrix)

structure Prefix {q : ℕ} (m : Memory) (w n cols tab flags count : ℕ) (A : Fin n → ℕ → ZMod q) : Prop where
  row : ∀ i : Fin n, i.val<count → ∀ j, j<cols → NaturalWord m (entry tab w cols i j) (2*w) (A i j).val
  flag : ∀ i : Fin n, i.val<count → m (flags+i.val)=1

theorem prefix_empty {q w n cols tab flags : ℕ} (m : Memory) (A : Fin n → ℕ → ZMod q) :
    Prefix m w n cols tab flags 0 A := ⟨fun _ e=>by omega, fun _ e=>by omega⟩

theorem prefix_full {q w n cols tab flags : ℕ} {m : Memory} {A : Fin n → ℕ → ZMod q}
    (pref : Prefix m w n cols tab flags n A) : Stored m w n cols tab flags A Finset.univ :=
  ⟨fun i=>pref.row i i.isLt,fun i=>by simpa using pref.flag i i.isLt⟩

def orderedPrimes (y : ℕ) := List.ofFn (primeAt y)

theorem ordered_get (y : ℕ) (i : SEDLUnits.Cols y) : (orderedPrimes y).getD i.val 0=primeAt y i := by
  simp [orderedPrimes,List.getD_eq_getElem?_getD,i.isLt]

theorem accepted_row_run {P : Program} {pc B w p q y r tab flags base a b l h : ℕ}
    [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ) (t : SEDLUnits.Rows y → Trial p q)
    (i : SEDLUnits.Rows y) (m : Memory) (loc : Placed P pc (rowCode pc))
    (layout : TableLayout w ((primeBase y).card+1) ((primeBase y).card+2) tab flags B)
    (L : RowLayout B (primeBase y).card w r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) base a b l h)
    (input : RowInputs m B (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i)
      (flags+i.val) base a b l h (t i).1.val (t i).2.1.val
      (fun j=>(candidate γ α (t i)).val.val.factorization ((orderedPrimes y).getD j 0)))
    (pref : Prefix m w ((primeBase y).card+1) ((primeBase y).card+2) tab flags i.val
      (payload (initial (exponentMatrix q y (fun j=>candidate γ α (t j)))) (fun j=>(t j).1) (fun j=>(t j).2.1)))
    (fit : p≤2^w) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+68,z⟩ (80*((primeBase y).card+1)*(w+1)) B ∧
      Prefix z w ((primeBase y).card+1) ((primeBase y).card+2) tab flags (i.val+1)
        (payload (initial (exponentMatrix q y (fun j=>candidate γ α (t j)))) (fun j=>(t j).1) (fun j=>(t j).2.1)) ∧
      ∀ j, 251≤j → j≠flags+i.val →
        (j<rowBase tab w ((primeBase y).card+2) i ∨ rowBase tab w ((primeBase y).card+2) i+((primeBase y).card+2)*(2*w)≤j) →
        z j=m j := by
  let k := (primeBase y).card
  let start := rowBase tab w (k+2) i
  let x := (candidate γ α (t i)).val.val
  have pos : 0<x := by
    by_contra! le
    apply (candidate γ α (t i)).ne_zero
    rw [← ZMod.natCast_zmod_val (candidate γ α (t i)).val,show (candidate γ α (t i)).val.val=0 by change x=0; omega,Nat.cast_zero]
  have small (j : ℕ) (hj : j<k) : x.factorization ((orderedPrimes y).getD j 0)≤w := by
    let c : SEDLUnits.Cols y := ⟨j,hj⟩
    rw [show (orderedPrimes y).getD j 0=primeAt y c from ordered_get y c]
    exact valuation_fits pos ((candidate γ α (t i)).val.val_lt.trans_le fit) (Finset.mem_filter.mp (SEDLUnits.primeAt_mem y c)).2
  obtain ⟨z,path,bits,one,two,mark,keep⟩ := row_run m loc L input (Fact.out : q.Prime).pos small safe
  have sizeEq : (k+2)*(2*w)=k*(2*w)+2*w+2*w := by ring
  have frame (j : ℕ) (lo : 251≤j) (nf : j≠flags+i.val) (far : j<start ∨ start+(k+2)*(2*w)≤j) : z j=m j := by
    apply keep j lo nf
    change j<start ∨ start+k*(2*w)+2*w+2*w≤j
    omega
  refine ⟨z,boundedPath_mono path (ticks_bound input.one.fits input.two.fits),⟨?_,?_⟩,frame⟩
  · intro f below j hj
    by_cases same : f=i
    · subst f
      rw [initial_payload]
      by_cases c : j<k
      · rw [dif_pos c]
        simpa only [entry,SEDLElim.colAddr,exponentMatrix,ZMod.val_natCast,ordered_get y ⟨j,c⟩] using bits j c
      · rw [dif_neg c]
        by_cases endU : j=k
        · subst j
          simpa only [k,if_pos,entry,colAddr] using one
        · have endV : j=k+1 := by change j<k+2 at hj; omega
          rw [if_neg endU]
          simpa only [endV,entry,SEDLElim.colAddr,Nat.succ_mul k,Nat.add_assoc] using two
    · have below' : f.val < i.val := by have ne : f.val≠i.val := fun eq=>same (Fin.ext eq); omega
      apply (pref.row f below' j hj).transport
      intro c hc
      have apart := other_row layout (i:=f.val) (p:=i.val) (j:=j) (b:=c) (fun eq=>same (Fin.ext eq)) hj hc
      have hi := entry_high layout f j
      have endbound := entry_room layout f.isLt hj
      apply frame
      · unfold stopAt at hi; omega
      · omega
      · exact apart
  · intro f below
    by_cases same : f=i
    · subst f
      exact mark
    · have ne : f.val≠i.val := fun eq=>same (Fin.ext eq)
      have top := start_above layout i
      have room := start_room layout i.isLt
      exact (frame _ (by unfold stopAt at top; omega) (by omega) (.inr (by exact room.trans (Nat.le_add_right ..)))).trans
        (pref.flag _ (by omega))

end ANTLocal.Ch15.SEDLRowPack
