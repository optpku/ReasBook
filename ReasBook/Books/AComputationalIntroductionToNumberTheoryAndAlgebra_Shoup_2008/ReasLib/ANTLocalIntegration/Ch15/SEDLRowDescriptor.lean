/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptedRow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPortReload
import Mathlib.Tactic

/-! Restore the precise control ports of the packed-row writer from an
external descriptor, leaving the smoothness tester's scalar output intact. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM (NaturalWord)

def rowPorts : List ℕ := [232,233,234,243,244,245,239,235,236,237,238]
def fromHeap (m : Memory) (H : ℕ) : Memory := fun j=>if j<259 then m (H+j) else m j

theorem reload_row_run {P : Program} {pc B H k w q r d f base a b l h u v : ℕ} {value : ℕ → ℕ}
    (m : Memory) (loc : Placed P pc (reload 0 rowPorts)) (high : 259≤H) (room : H+245≤B)
    (anchor : m 258=(H:ℤ)) (L : RowLayout B k w r d f base a b l h)
    (input : RowInputs (fromHeap m H) B k w q r d f base a b l h u v value) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+22,z⟩ 22 B ∧ RowInputs z B k w q r d f base a b l h u v value ∧
      z 258=(H:ℤ) ∧ ∀ j,259≤j → z j=m j := by
  have small (i : ℕ) (mem : i∈rowPorts) : i≤245 := by simp [rowPorts] at mem; omega
  obtain ⟨z,path,vals,frame⟩ := reload_run rowPorts pc m loc anchor high
    (fun j hj=>by have := small j hj; omega) (fun j hj=>by have := small j hj; omega) safe
  have low (j : ℕ) (mem : j∈rowPorts) : z j=fromHeap m H j := by
    simpa [fromHeap,show j<259 by have := small j mem; omega] using vals j mem
  have live (j : ℕ) (hi : 259≤j) : z j=m j := frame j (by omega) (fun h=>by have := small j h; omega)
  have heap (j : ℕ) (hi : 259≤j) : z j=fromHeap m H j := by simpa [fromHeap,show ¬j<259 by omega] using live j hi
  have bound := L.high
  refine ⟨z,path,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,(frame _ (by decide) (by decide)).trans anchor,live⟩
  · exact (low _ (by decide)).trans input.length_
  · exact (low _ (by decide)).trans input.rawPtr
  · exact (low _ (by decide)).trans input.rowPtr
  · exact (low _ (by decide)).trans input.stride
  · exact (low _ (by decide)).trans input.qPtr
  · exact (low _ (by decide)).trans input.width
  · exact input.qWord.transport (fun t _=>heap _ (by omega))
  · exact (low _ (by decide)).trans input.flagPtr
  · exact fun j hj=>(heap _ (by omega)).trans (input.raw j hj)
  · exact input.one.keep (low _ (by decide)) (low _ (by decide)) (fun j _=>heap _ (by have := input.one.high; omega))
  · exact input.two.keep (low _ (by decide)) (low _ (by decide)) (fun j _=>heap _ (by have := input.two.high; omega))

end ANTLocal.Ch15.SEDLRowPack
