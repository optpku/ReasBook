/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableGuard
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
import Mathlib.Tactic

/-! Exiting the table loop returns the canonical, compact DDF factor list. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open EdFComplexity Polynomial ANTLocal.Computation.FieldRAM EDFMachine DdfMachine FrobeniusMachine.IPTInput DistinctDegree

def tableFinishSetup : List NatCommand := [.add 74 86 62,.add 75 87 62]
def tableFinishCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  (tableFinishSetup.map NatCommand.emit) ++ (finishFactorHead (e+2) (e+6) (e+33) ++
  (appendFactorCode (e+6) (e+33) ++ (outputFieldCode (e+33) (e+54) ++ serializationTape (e+54))))

attribute [local irreducible] run

theorem table_finish_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : ANTLocal.Computation.FieldRAM.Program) (x : Input F) (t e : ℕ) (f : F[X])
    (fn : f ≠ 0) (S : DdfState F) (valid : SweepLaw f S) (stop : ¬sweepGuard S)
    (stored : TableStored (run P x t) f.natDegree S.L)
    (site : ∀ i < 86, P[e+i]?=(tableFinishCode e)[i]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (rd : (run P x t).naturals 60=f.natDegree) (rg : (run P x t).naturals 61=S.f.natDegree)
    (rz : (run P x t).naturals 62=0) (ro : (run P x t).naturals 63=1)
    (low : ∀ j ≤ S.f.natDegree, (run P x t).fields j=S.f.coeff j) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             z.status=.done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
             distinctDegreeDecomposition f (sweepOutput S) ∧ z.fieldOps=s.fieldOps ∧
             z.fieldSpace ≤ max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  obtain ⟨pre,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableFinishCode e).length,_ from site)
  obtain ⟨head,tail⟩ := table_placed_parts tail
  obtain ⟨append,tail⟩ := table_placed_parts tail
  obtain ⟨out,nats⟩ := table_placed_parts tail
  change ∀ j < (outputFieldCode (e+33) (e+54)).length, P[(e+33)+j]?=(outputFieldCode (e+33) (e+54))[j]? at out
  obtain ⟨fH,fTail⟩ := @table_placed_parts _ P outputFieldHead _ (e+33)
    (show ∀ j < (outputFieldHead++(copyBankCode ((e+33)+6)++outputFieldHeaders (e+54))).length,_ by
      simpa only [outputFieldCode,List.append_assoc] using out)
  obtain ⟨fCopy,fHeaders⟩ := table_placed_parts fTail
  have ran := table_controls_run P x tableFinishSetup t e pre pc live
  change run P x (t+2)=_ at ran
  have regs (i : ℕ) (h74 : i ≠ 74) (h75 : i ≠ 75) : (run P x (t+2)).naturals i=(run P x t).naturals i := by
    rw [ran];simp [controlState,tableFinishSetup,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h74,h75]
  have fl : (run P x (t+2)).fields=(run P x t).fields := by rw [ran];rfl
  have rows : StoredFactors (run P x (t+2)) f.natDegree S.L := by
    constructor
    · rw [ran];simp [controlState,tableFinishSetup,NatCommand.apply,NatCommand.effect,rz,stored.fieldCount]
    · rw [ran];simp [controlState,tableFinishSetup,NatCommand.apply,NatCommand.effect,rz,stored.naturalCount]
    · simpa only [fl] using stored.fieldValues
    · intro j hj;rw [regs _ (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)];exact stored.naturalValues j hj
  obtain ⟨v,done,encoded,ops,space⟩ := StoredFactors.finish_sweep P x (t+2) (e+2) (e+6) (e+33) (e+54) f fn S valid stop
    rows head append fH fCopy fHeaders nats (by rw [ran];change (run P x t).pc+1+1=e+2;rw [pc])
    (by rw [ran];exact live) ((regs 60 (by decide) (by decide)).trans rd) ((regs 61 (by decide) (by decide)).trans rg)
    ((regs 62 (by decide) (by decide)).trans rz) ((regs 63 (by decide) (by decide)).trans ro)
    (by simpa only [fl] using low)
  refine ⟨2+v,?_⟩
  dsimp only;rw [←Nat.add_assoc t]
  refine ⟨done,encoded,(sweep_finish valid stop).2.1,?_,?_⟩
  · rw [ops,ran];rfl
  · rw [ran] at space;exact space

end ANTLocal.Ch20.FastFactor
