/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Halt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.TrialLoad
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Checkpoint
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.EDFAccounting
open scoped ENNReal
variable {F : Type*} [Field F]

theorem records_unique (s : State F) (ps qs : List F[X]) (atCell : ℕ)
    (pRows : Records s atCell ps) (qRows : Records s atCell qs)
    (extentEq : extent ps=extent qs)
    (pGood : ∀ p∈ps,p.Monic ∧ 0 < p.natDegree) (qGood : ∀ q∈qs,q.Monic ∧ 0 < q.natDegree) :
    ps=qs := by
  induction ps generalizing qs atCell with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      have hp := (qGood q (by simp)).2
      change 0=q.natDegree+extent qs at extentEq
      omega
  | cons p ps ih =>
    have ph := pGood p (by simp)
    cases qs with
    | nil =>
      change p.natDegree+extent ps=0 at extentEq
      omega
    | cons q qs =>
      have qh := qGood q (by simp)
      obtain ⟨hp,fp,tailP⟩ := pRows
      obtain ⟨hq,fq,tailQ⟩ := qRows
      have degree := hp.symm.trans hq
      have equal : p=q := by
        ext j
        by_cases small : j < p.natDegree
        · exact (fp j small).symm.trans (fq j (degree ▸ small))
        by_cases top : j=p.natDegree
        · rw [top,coeff_natDegree,ph.1,degree,coeff_natDegree,qh.1]
        · have jp : p.natDegree < j := by omega
          have jq : q.natDegree < j := by omega
          rw [coeff_eq_zero_of_natDegree_lt jp,coeff_eq_zero_of_natDegree_lt jq]
      subst q
      congr 1
      apply ih _ _ tailP tailQ
      · change p.natDegree+extent ps=p.natDegree+extent qs at extentEq
        omega
      · intro u hu;exact pGood u (by simp [hu])
      · intro u hu;exact qGood u (by simp [hu])

abbrev B (f : F[X]) := poolStart (f.natDegree+1)
abbrev cap (f : F[X]) := B f+f.natDegree
abbrev headPC := 60

variable [Fintype F]

/-- Physical cursor and exclusive limit delimit the pending suffix. Neither
the number of queued factors nor their individual degrees enter the space cap. -/
structure Active (f : F[X]) (k : ℕ) (s : State F) (done todo : List F[X]) (point : ℕ := headPC) (extra : ℕ := 0) : Prop where
  pc : s.pc=point
  live : s.status=.running
  controls : AgendaControls s (f.natDegree+1) k (Fintype.card F) 0 1
  cursor : s.naturals slotAdr=B f+extent done
  limit : s.naturals stopAdr=B f+f.natDegree
  count : s.naturals leafCount=done.length
  width : s.naturals binaryWidthReg=fieldWidth F
  agenda : FactorAgenda f k done todo
  pool : Records s (B f) (done++todo)
  zeroGap : GapZero s (f.natDegree+1)
  memory : FiniteMemory s
  space : s.fieldSpace ≤ cap f+extra

theorem Active.suffix_eq {f : F[X]} {k : ℕ} {s : State F}
    {done todo done' todo' : List F[X]} {extra extra' : ℕ} (h : Active f k s done todo headPC extra) (v : Active f k s done' todo' headPC extra') : todo=todo' := by
  have first := (records_append s done todo (B f)).mp h.pool
  have second := (records_append s done' todo' (B f)).mp v.pool
  have baseEq := h.cursor.symm.trans v.cursor
  have eq0 : extent done=extent done' := by omega
  have total0 : extent done+extent todo=f.natDegree := by simpa [extent] using h.agenda.totalDegree
  have total1 : extent done'+extent todo'=f.natDegree := by simpa [extent] using v.agenda.totalDegree
  exact records_unique s todo todo' _ first.2 (baseEq.symm ▸ second.2) (by omega)
    (fun g hg => h.agenda.positive _ (List.mem_append_right _ hg))
    (fun g hg => v.agenda.positive _ (List.mem_append_right _ hg))

def Pending (f : F[X]) (k : ℕ) (s : State F) := ∃ done todo, Active f k s done todo

def Ready (f : F[X]) (k : ℕ) (v : State F × ℕ) : Prop :=
  (v.1.status=.done ∧ v.1.fieldSpace ≤ cap f ∧ factorSpec f k (FieldRAM.readOutput v.1)) ∨ Pending f k v.1

noncomputable def weight (f : F[X]) (k : ℕ) (s : State F) : ℕ := by
  classical
  exact if h : Pending f k s then potential (Classical.choose (Classical.choose_spec h)) else 0

theorem active_weight {f : F[X]} {k : ℕ} {s : State F} {done todo : List F[X]} (h : Active f k s done todo) :
    weight f k s=potential todo := by
  classical
  have pending : Pending f k s := ⟨done,todo,h⟩
  rw [weight,dif_pos pending]
  have other := Classical.choose_spec (Classical.choose_spec pending)
  rw [other.suffix_eq h]

noncomputable def progress (z : State F × ℕ) : ℝ≥0∞ :=
  if z.1.status=.done then 0 else countedCost z + (z.1.naturals leafCount : ℝ≥0∞)

end ANTLocal.Ch20.CompactFactor
end
