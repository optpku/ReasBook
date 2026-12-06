/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableReload
import Mathlib.Tactic

/-! Append the nonconstant degree block without using the table pointer
registers as persistent output counters. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM EDFMachine DdfMachine

structure TableStored {F : Type*} [Semiring F] (s : ANTLocal.Computation.FieldRAM.State F)
    (N : ℕ) (L : List (F[X] × ℕ)) : Prop where
  fieldCount : s.naturals 86=(factorFields L).length
  naturalCount : s.naturals 87=(factorNaturals L).length
  fieldValues : ∀ j < (factorFields L).length, (factorFields L)[j]?=some (s.fields (factorFieldBase N+j))
  naturalValues : ∀ j < (factorNaturals L).length, (factorNaturals L)[j]?=some (s.naturals (factorNatBase N+j))

def tableAppendSetup : List NatCommand := [.add 74 86 62,.add 75 87 62,.add 76 8 63,.add 77 79 62]
def tableAppendSave : List NatCommand := [.add 86 74 62,.add 87 75 62]
def tableAppendCode (e : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  [.branchNatEq 8 62 (e+34) (e+1)] ++ ((tableAppendSetup.map NatCommand.emit) ++
  (appendFactorCode (e+5) (e+32) ++ tableAppendSave.map NatCommand.emit))

attribute [local irreducible] run

/-- The zero-degree branch skips a unit, while the other branch appends the
actual coefficients, width, and tested degree. Existing buffers are framed. -/
theorem table_append_run {F : Type*} [Field F] [DecidableEq F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e N k : ℕ) (h : F[X]) (L : List (F[X] × ℕ)) (hm : h.Monic)
    (fits : h.natDegree ≤ N) (site : ∀ j < 34, P[e+j]?=(tableAppendCode e)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (dreg : (run P x t).naturals 60=N) (zreg : (run P x t).naturals 62=0)
    (oreg : (run P x t).naturals 63=1) (deg : (run P x t).naturals 8=h.natDegree)
    (tag : (run P x t).naturals 79=k) (stored : TableStored (run P x t) N L)
    (coeff : ∀ j ≤ h.natDegree, (run P x t).fields j=h.coeff j) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             let ll := L++(if h=1 then [] else [(h,k)])
             z.pc=e+34 ∧ z.status=.running ∧ TableStored z N ll ∧ z.fieldOps=s.fieldOps ∧
             z.fieldSpace ≤ max s.fieldSpace (factorFieldBase N+(factorFields ll).length) ∧
             (∀ j, j < factorFieldBase N ∨ factorFieldBase N+(factorFields ll).length ≤ j → z.fields j=s.fields j) ∧
             (∀ r, r ≤ 73 → r ≠ 49 → r ≠ 50 → r ≠ 51 → r ≠ 54 → r ≠ 55 → z.naturals r=s.naturals r) ∧
             (∀ r, 80 ≤ r → r ≤ 85 → z.naturals r=s.naturals r) := by
  obtain ⟨first,tail⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableAppendCode e).length,_ from site)
  obtain ⟨pre,tail⟩ := table_placed_parts tail
  obtain ⟨append,post⟩ := table_placed_parts tail
  have pick : P[e]?=some (.branchNatEq 8 62 (e+34) (e+1)) := first 0 (by simp)
  by_cases unit : h=1
  · have a : run P x (t+1)={(run P x t) with pc:=e+34} := by
      rw [run];simp [step,live,pc,pick,deg,zreg,unit]
    refine ⟨1,?_⟩
    dsimp only; rw [a,if_pos unit,List.append_nil]
    exact ⟨rfl,live,⟨stored.fieldCount,stored.naturalCount,stored.fieldValues,stored.naturalValues⟩,
      rfl,le_max_left _ _,fun _ _ => rfl,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  · have nz : h.natDegree ≠ 0 := fun eq => unit (hm.natDegree_eq_zero.mp eq)
    have a : run P x (t+1)={(run P x t) with pc:=e+1} := by
      rw [run];simp [step,live,pc,pick,deg,zreg,nz]
    have rau := table_controls_run P x tableAppendSetup (t+1) (e+1) pre (by rw [a]) (by rw [a];exact live)
    change run P x (t+5)=_ at rau
    rw [a] at rau
    have values : (run P x (t+5)).naturals 74=(factorFields L).length ∧
        (run P x (t+5)).naturals 75=(factorNaturals L).length ∧
        (run P x (t+5)).naturals 76=h.natDegree+1 ∧ (run P x (t+5)).naturals 77=k := by
      rw [rau];simp [controlState,tableAppendSetup,NatCommand.apply,NatCommand.effect,deg,zreg,oreg,tag,
        stored.fieldCount,stored.naturalCount]
    obtain ⟨rv,rn,rw',rk⟩ := values
    have pres (j : ℕ) (q74 : j ≠ 74) (q75 : j ≠ 75) (q76 : j ≠ 76) (q77 : j ≠ 77) :
        (run P x (t+5)).naturals j=(run P x t).naturals j := by
      rw [rau];simp [controlState,tableAppendSetup,NatCommand.apply,NatCommand.effect,Function.update_of_ne,q74,q75,q76,q77]
    have fr : (run P x (t+5)).fields=(run P x t).fields := by rw [rau];rfl
    have ori : StoredFactors (run P x (t+5)) N L := ⟨rv,rn,by simpa only [fr] using stored.fieldValues,
      fun j hj => by rw [pres _ (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)
        (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)];exact stored.naturalValues j hj⟩
    have ap := appendFactor_correct P x (t+5) (e+5) (e+32) N _ _ (h.natDegree+1) k (by omega) append
      (by rw [rau];rfl) (by rw [rau];exact live)
      ((pres _ (by decide) (by decide) (by decide) (by decide)).trans dreg)
      ((pres _ (by decide) (by decide) (by decide) (by decide)).trans zreg)
      ((pres _ (by decide) (by decide) (by decide) (by decide)).trans oreg) rv rn rw' rk
    have stored' := AppendFactorResult.stores ori ap (fun j hj => (congrFun fr j).trans (coeff j (by omega)))
    let u := t+5+22+6*(h.natDegree+1)
    have z0 : (run P x u).naturals 62=0 := (ap.outerRegisters 62 (by decide) (by decide)).trans
      ((pres _ (by decide) (by decide) (by decide) (by decide)).trans zreg)
    have endRun := table_controls_run P x tableAppendSave u (e+32) post ap.pc ap.live
    change run P x (u+2)=_ at endRun
    have keep (j : ℕ) (j86 : j ≠ 86) (j87 : j ≠ 87) : (run P x (u+2)).naturals j=(run P x u).naturals j := by
      rw [endRun];simp [controlState,tableAppendSave,NatCommand.apply,NatCommand.effect,Function.update_of_ne,j86,j87]
    have fl : (run P x (u+2)).fields=(run P x u).fields := by rw [endRun];rfl
    have fCount : (factorFields (L++[(h,k)])).length=(factorFields L).length+(h.natDegree+1) := by
      simp [factorFields,List.map_append,List.flatten_append,ANTLocal.Computation.polynomialCoefficients]
    have tt : t+((u+2)-t)=u+2 := by dsimp [u];omega
    refine ⟨u+2-t,?_⟩
    dsimp only;rw [tt,if_neg unit]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [endRun];change (run P x u).pc+1+1=e+34;rw [show (run P x u).pc=e+32 from ap.pc]
    · rw [endRun];exact ap.live
    · constructor
      · rw [endRun];simp [controlState,tableAppendSave,NatCommand.apply,NatCommand.effect,z0];exact stored'.fieldCount
      · rw [endRun];simp [controlState,tableAppendSave,NatCommand.apply,NatCommand.effect,z0];exact stored'.naturalCount
      · simpa only [fl] using stored'.fieldValues
      · intro j hj;rw [keep _ (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)];exact stored'.naturalValues j hj
    · have op := ap.charge
      rw [endRun];change (run P x u).fieldOps=_;rw [op,rau];rfl
    · rw [endRun];change (run P x u).fieldSpace ≤ _
      have sp := ap.space
      rw [rau] at sp
      rw [fCount,←Nat.add_assoc];exact sp
    · intro j hj
      rw [fl];apply Eq.trans (ap.fieldFrame j (hj.imp (fun h => by omega) (fun h => by rw [fCount] at h;omega)))
      exact congrFun fr j
    · intro r hr h49 h50 h51 h54 h55
      rw [keep r (by omega) (by omega),ap.naturalFrame r h49 h50 h51 h54 h55 (by omega) (by omega)
        (by omega) (by omega) (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)]
      exact pres r (by omega) (by omega) (by omega) (by omega)
    · intro r lo hi
      rw [keep r (by omega) (by omega),ap.naturalFrame r (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by unfold factorNatBase;omega) (by unfold factorNatBase;omega)]
      exact pres r (by omega) (by omega) (by omega) (by omega)

end ANTLocal.Ch20.FastFactor
