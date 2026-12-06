/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptDispatch
import Mathlib.Tactic

/-! The row descriptor, the modulus, the sampled exponent words, and the
completed table prefix survive a relation trial in the same physical store. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram ANTLocal.SmoothRelations
open ANTLocal.Ch15.SEDLElim
open ANTLocal.Ch15.SEDLTrialMachine (stop)
open CRT.BitRAM (NaturalWord)

structure Archived (m : Memory) (B H k w q r d f base a b l h u v : ℕ) : Prop where
  count : m (H+232)=(k:ℤ)
  rawPtr : m (H+233)=(r:ℤ)
  rowPtr : m (H+234)=(d:ℤ)
  stride : m (H+243)=((2*w:ℕ):ℤ)
  qPtr : m (H+244)=(base:ℤ)
  width : m (H+245)=(w:ℤ)
  qWord : NaturalWord m base w q
  flagPtr : m (H+239)=(f:ℤ)
  one : Sample (fromHeap m H) 235 236 a l (2*w) u B
  two : Sample (fromHeap m H) 237 238 b h (2*w) v B

structure External (w H k r tab base a b l h : ℕ) : Prop where
  desc : stop w≤H
  descRaw : H+256≤r ∨ r+k≤H
  rowRaw : r+k≤tab
  modulus : stop w≤base ∧ (base+w≤r ∨ r+k≤base)
  first : stop w≤a ∧ (a+l≤r ∨ r+k≤a)
  second : stop w≤b ∧ (b+h≤r ∨ r+k≤b)

def TrialFrame (m z : Memory) (w r k : ℕ) : Prop := ∀ j, stop w≤j → (j<r ∨ r+k≤j) → z j=m j

theorem Archived.after_trial {m z : Memory} {B H k w q r d f tab base a b l h u v : ℕ}
    (st : Archived m B H k w q r d f base a b l h u v) (L : External w H k r tab base a b l h)
    (frame : TrialFrame m z w r k) (vals : ℕ → ℕ) (raw : ∀ j,j<k → z (r+j)=(vals j:ℤ))
    (big : 259≤r) :
    RowInputs (fromHeap z H) B k w q r d f base a b l h u v vals := by
  have lower := L.desc
  have sep := L.descRaw
  have image (j : ℕ) (lo : j<256) : z (H+j)=m (H+j) := frame _ (by omega) (by omega)
  have port (j : ℕ) (lo : j<256) : fromHeap z H j=fromHeap m H j := by simp [fromHeap,show j<259 by omega,image j lo]
  have bits (x n : ℕ) (bounds : stop w≤x ∧ (x+n≤r ∨ r+k≤x)) : ∀ j,j<n → fromHeap z H (x+j)=fromHeap m H (x+j) := by
    intro j hj
    have hi := bounds.1
    have ob := bounds.2
    have th : ¬ x+j<259 := by dsimp [stop] at hi; omega
    simpa [fromHeap,th] using frame (x+j) (by omega) (by omega)
  refine ⟨(image 232 (by decide)).trans st.count,(image 233 (by decide)).trans st.rawPtr,
    (image 234 (by decide)).trans st.rowPtr,(image 243 (by decide)).trans st.stride,(image 244 (by decide)).trans st.qPtr,
    (image 245 (by decide)).trans st.width,?_,(image 239 (by decide)).trans st.flagPtr,?_,?_,?_⟩
  · apply st.qWord.transport
    intro j hj
    have atBase := L.modulus
    simpa [fromHeap,show ¬base+j<259 by have := atBase.1; dsimp [stop] at this; omega] using frame (base+j) (by omega) (by omega)
  · exact fun j hj=>by simpa [fromHeap,show ¬ r+j<259 by omega] using raw j hj
  · exact st.one.keep (port _ (by decide)) (port _ (by decide)) (bits _ _ L.first)
  · exact st.two.keep (port _ (by decide)) (port _ (by decide)) (bits _ _ L.second)

theorem Prefix.after_trial {q w n cols tab flags count B r k : ℕ} {m z : Memory} {A : Fin n → ℕ → ZMod q}
    (st : Prefix m w n cols tab flags count A) (layout : TableLayout w n cols tab flags B)
    (rawBefore : r+k≤tab) (frame : TrialFrame m z w r k) : Prefix z w n cols tab flags count A := by
  have hi : stop w≤tab := layout.low
  have bound : tab≤flags := (Nat.le_add_right tab _).trans layout.endRows
  refine ⟨?_,fun i h=>(frame _ (by omega) (.inr (by omega))).trans (st.flag i h)⟩
  intro i hi' j hj
  apply (st.row i hi' j hj).transport
  intro c _
  have gt : tab≤entry tab w cols i j := by unfold entry colAddr rowBase; omega
  exact frame _ (by omega) (.inr (by omega))

end ANTLocal.Ch15.SEDLRowPack
