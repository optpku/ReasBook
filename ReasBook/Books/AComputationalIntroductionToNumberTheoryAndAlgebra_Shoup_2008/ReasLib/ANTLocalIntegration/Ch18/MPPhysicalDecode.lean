/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPRoundFront
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPExpectedPotential
import Mathlib.Tactic
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

noncomputable def decode (ell M : ℕ) (z : State F × ℕ) : MPProcess.State F := by
  classical
  exact ⟨Polynomial.ofFn (z.1.naturals 159+1) (fun i ↦ z.1.fields (polyAddr ell M+2*i.val)),
    decide (z.1.status=.done)⟩

theorem decode_polynomial (ell M : ℕ) (seq : ℕ → Fin ell → F) (g : F[X])
    (s : State F) (draws : ℕ) (ctx : roundData s ell M seq g) :
    (decode ell M (s,draws)).polynomial=g := by
  classical
  change ofFn _ _=_
  ext i
  by_cases hi : i<g.natDegree+1
  · rw [ofFn_coeff_eq_val_of_lt _ (by rw [ctx.degree]; exact hi)]
    exact ctx.poly i (Nat.le_of_lt_succ hi)
  · rw [coeff_eq_zero_of_natDegree_lt (p:=g) (by omega)]
    exact Polynomial.ofFn_coeff_eq_zero_of_ge _ (by rw [ctx.degree]; omega)

def outputSpec (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  out.naturals=[] ∧ out.fields=polynomialCoefficients f

def reachable (ell M : ℕ) (seq : ℕ → Fin ell → F) (z : State F × ℕ) : Prop :=
  ∃ g : F[X], roundData z.1 ell M seq g ∧ g.Monic ∧ g∣sequenceMinpoly (F:=F) seq ∧
      ((z.1.pc=64 ∧ z.1.status=.running) ∨
       (z.1.status=.done ∧ g=sequenceMinpoly (F:=F) seq ∧
        outputSpec (sequenceMinpoly (F:=F) seq) (FieldRAM.readOutput z.1)))

open scoped Classical in
noncomputable def successor (ell : ℕ) (seq : ℕ → Fin ell → F) (g : F[X]) (v : Fin ell → F) : MPProcess.State F :=
  let h:=normalizedLCM g (sequenceMinpoly (F:=F) (filteredSeq v seq))
  ⟨h,decide (MPProcess.firstCombination seq h=0)⟩

open scoped Classical in
theorem decoded_law (ell M : ℕ) (seq : ℕ → Fin ell → F) (g : F[X]) (s : State F) (draws : ℕ)
    (live : s.status=.running) (ctx : roundData s ell M seq g) :
    MPProcess.step seq (decode ell M (s,draws)) = (PMF.uniformOfFintype (Fin ell → F)).map (successor ell seq g) := by
  classical
  have stopped : (decode ell M (s,draws)).stopped=false:=by simp [decode,live]
  unfold MPProcess.step
  rw [stopped,if_neg (by decide),decode_polynomial ell M seq g s draws ctx]
  rfl
end ANTLocal.Ch18.MPReal
