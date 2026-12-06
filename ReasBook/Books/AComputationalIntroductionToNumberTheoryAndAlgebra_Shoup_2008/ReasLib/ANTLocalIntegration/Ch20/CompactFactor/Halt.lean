/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.OutputRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Finish
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

abbrev poolStart (W : ℕ) := 160*W

def haltSetup : List NatCommand := [.constant moveSrc 160,.mul moveSrc moveSrc strideReg,.constant moveDst 0,
  .copy doneReg leafCount,.copy totalReg leafCount]
def haltCode (e : ℕ) : Program := controlCode haltSetup ++
  (rowsCode (e+5) ++ naturalFinishCode (e+16))

/-- End-to-end public output for an equal-degree agenda, including field
coefficients, multiplicity-one width headers and the final HALT. -/
theorem halt_run {F : Type*} [Field F] (P : Program) (s : State F) (e k q : ℕ) (f : F[X])
    (ps : List F[X]) (loc : Placed P e (haltCode e)) (pc : s.pc=e) (live : s.status=.running)
    (controls : AgendaControls s (f.natDegree+1) k q 0 1)
    (records : Records s (poolStart (f.natDegree+1)) ps)
    (stop : s.naturals stopAdr=poolStart (f.natDegree+1)+f.natDegree) (leaves : s.naturals leafCount=ps.length)
    (complete : FactorAgenda f k ps []) (sf : Squarefree f) (hd : 0 < f.natDegree) (hk : 0 < k) :
    ∃ ticks z, DetPath P s z ticks ∧ z.status=.done ∧ factorSpec f k (FieldRAM.readOutput z) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (poolStart (f.natDegree+1)+f.natDegree) := by
  obtain ⟨prep,rest⟩ := placed_append loc
  obtain ⟨rows,last⟩ := placed_append rest
  let W := f.natDegree+1
  let A := poolStart W
  have width (g) (mem : g∈ps) := (complete.leaves g mem).2
  have mono (g) (mem : g∈ps) := (complete.positive g (List.mem_append_left _ mem)).1
  have sum : ps.length*k=f.natDegree := by
    have each : ps.map natDegree=ps.map (fun _ => k) := List.map_congr_left (fun g hg => width g hg)
    have out := complete.totalDegree
    simpa [List.append_nil,each,List.sum_replicate,Nat.mul_comm] using out
  have nonempty : 0 < ps.length := by nlinarith
  have fits : ps.length*(k+1) ≤ A := by
    have comp := complete.outputBelowPool
    change ps.length*(k+1) ≤ 160*(f.natDegree+1);omega
  let t := controlState haltSetup s
  have work := control_run P e haltSetup s prep pc live
  have cfg : AgendaControls t W k q ps.length ps.length := by
    rcases controls with ⟨a,b,c,d,h,j,g,l,r⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [t,haltSetup,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        a,b,c,d,g,l,r,leaves,W]
  have head : RowPorts t (e+5) k A 0 (A+ps.length*k) := by
    refine ⟨?_,live,?_,?_,?_,cfg.common,cfg.zero,cfg.one⟩ <;>
      simp [t,haltSetup,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,controls.stride,
        A,W,poolStart,pc,stop,sum]
  have source : Records t A ps := records_frame _ _ _ _ records
    (fun g hg => (complete.positive g (List.mem_append_left _ hg)).2)
    (fun _ _ _ => rfl) (by
      intro i _ _
      simp [t,haltSetup,NatCommand.copy,controlState,NatCommand.apply,NatCommand.effect,
        tagAddress,Function.update_of_ne,show ∀ n,20000+n ≠ moveSrc by intro n;dsimp [moveSrc];omega,
        show ∀ n,20000+n ≠ moveDst by intro n;dsimp [moveDst];omega,
        show ∀ n,20000+n ≠ doneReg by intro n;dsimp [doneReg];omega,
        show ∀ n,20000+n ≠ totalReg by intro n;dsimp [totalReg];omega])
  obtain ⟨n,m,path,finish,keep,ops,cap,cells,_⟩ := copy_rows P _ k ps A 0 t rows head (by simpa using fits)
    source (fun g h => ⟨mono g h,width g h⟩) hk
  have mcfg : AgendaControls m W k q ps.length ps.length := by
    apply cfg.transport
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide) (by decide) (by decide)
  obtain ⟨z,endStep,h,fields,cost,space⟩ :=
    natural_finish_run P (e+16) W k q ps.length m last finish.pc finish.live nonempty mcfg
  have out : FieldRAM.readOutput z=denseOutput ps k := by
    apply output_of_read_rectangular _ _ _ width
    · simpa [Nat.mul_comm] using h.naturalLength
    · exact h.fieldLength
    · intro i hi
      simpa [Nat.mul_comm] using And.intro (h.width i hi) (h.multiplicity i hi)
    · intro i hi j hj
      rw [fields];simpa using cells i hi j hj
  refine ⟨_,z,work.trans (path.trans endStep),h.status,out ▸ complete.final_spec sf,cost.trans ops,?_⟩
  rw [space]
  change m.fieldSpace ≤ max s.fieldSpace (A+ps.length*k) at cap
  rw [sum] at cap
  exact max_le cap (fits.trans ((Nat.le_add_right A f.natDegree).trans (le_max_right _ _)))

end ANTLocal.Ch20.CompactFactor
end
