/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Select
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation EDFMachine
variable {F : Type*} [Field F] [Fintype F]

def protectedRegs : List ℕ := [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
  slotAdr,stopAdr,leafCount,binaryWidthReg]

theorem transport_stored {s z : State F} {k : ℕ} {f : F[X]} {done todo : List F[X]} {point point' : ℕ}
    {extra : ℕ} (h : Active f k s done todo point extra) (pc : z.pc=point') (live : z.status=.running)
    (regs : ∀ i∈protectedRegs,z.naturals i=s.naturals i)
    (tags : ∀ j,z.naturals (tagAddress j)=s.naturals (tagAddress j))
    (fields : ∀ i, (64*(f.natDegree+1) ≤ i ∧ i < 80*(f.natDegree+1)) ∨ (B f ≤ i ∧ i < B f+extent (done++todo)) → z.fields i=s.fields i)
    (finite : FiniteMemory z) (space : z.fieldSpace ≤ cap f+extra) :
    Active f k z done todo point' extra := by
  refine ⟨pc,live,?_,(regs _ (by decide)).trans h.cursor,(regs _ (by decide)).trans h.limit,
    (regs _ (by decide)).trans h.count,(regs _ (by decide)).trans h.width,h.agenda,?_,?_,finite,space⟩
  · apply h.controls.transport
    intro r hr
    apply regs
    exact List.mem_append_left _ hr
  · exact records_frame s z _ _ h.pool (fun g hg => (h.agenda.positive g hg).2)
      (fun i lo hi => fields _ (.inr ⟨lo,hi⟩)) (fun j _ _ => tags j)
  · intro j lo hi
    exact (fields _ (.inl ⟨lo,hi⟩)).trans (h.zeroGap j lo hi)

theorem transport {s z : State F} {k : ℕ} {f : F[X]} {done todo : List F[X]} {point point' : ℕ}
    {extra : ℕ} (h : Active f k s done todo point extra) (pc : z.pc=point') (live : z.status=.running)
    (regs : ∀ i∈protectedRegs,z.naturals i=s.naturals i)
    (tags : ∀ j,z.naturals (tagAddress j)=s.naturals (tagAddress j))
    (fields : ∀ i, (64*(f.natDegree+1) ≤ i ∧ i < 80*(f.natDegree+1)) ∨ B f ≤ i → z.fields i=s.fields i)
    (finite : FiniteMemory z) (space : z.fieldSpace ≤ cap f+extra) :
    Active f k z done todo point' extra :=
  transport_stored h pc live regs tags (fun i hi => fields i (hi.imp id And.left)) finite space

theorem low_scratch {f p : F[X]} {k : ℕ} {done tail : List F[X]}
    (h : FactorAgenda f k done (p::tail)) :
    12*p.natDegree+4 ≤ 64*(f.natDegree+1) ∧ 80*(f.natDegree+1) ≤ B f := by
  have fits := h.width (p:=p) (by simp)
  dsimp [B,poolStart];omega

end ANTLocal.Ch20.CompactFactor
end
