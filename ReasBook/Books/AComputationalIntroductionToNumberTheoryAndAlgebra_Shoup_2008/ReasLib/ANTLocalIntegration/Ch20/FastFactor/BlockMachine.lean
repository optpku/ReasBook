/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.DotSweep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockedComposition
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine

/-- The machine reads one coefficient block of g and a stored array of baby
powers and emits the corresponding polynomial digit in dense representation. -/
theorem emit_block {F : Type*} [Field F] (P : Program) (e src coef dst temp d h row : ℕ)
    (g : F[X]) (powers : ℕ → F[X]) (s : State F) (loc : Placed P e (dotCode e))
    (st : DotAt s e src coef dst temp d h)
    (rows : ∀ i < h, ∀ j < d, s.fields (src + i*d + j) = (powers i).coeff j)
    (weights : ∀ i < h, s.fields (coef + i) = g.coeff (row*h + i))
    (clear : ∀ j < d, s.fields (dst + j) = 0)
    (md : src + h*d ≤ dst ∨ dst + d ≤ src) (cd : coef + h ≤ dst ∨ dst + d ≤ coef)
    (td : temp < dst ∨ dst + d ≤ temp) (tm : temp < src ∨ src + h*d ≤ temp)
    (tc : temp < coef ∨ coef + h ≤ temp) :
    ∃ ticks z, DetPath P s z ticks ∧ DotAt z (e + 15) (src + h*d) (coef + h) dst temp d 0 ∧
      (∀ i, ¬dotTouched i → z.naturals i = s.naturals i) ∧
      (∀ j < d, z.fields (dst + j) = (blockPolynomial g powers h row).coeff j) ∧
      (∀ j, (j < dst ∨ dst + d ≤ j) → j ≠ temp → z.fields j = s.fields j) ∧
      z.fieldOps = s.fieldOps + 2*d*h ∧
      z.fieldSpace ≤ max s.fieldSpace (max (src + h*d) (max (dst+d) (max (coef+h) (temp+1)))) := by
  obtain ⟨ticks, z, path, done_, nats, vals, frame, charge, space⟩ :=
    dot_sweep P e src coef dst temp d h (fun i j => (powers i).coeff j)
      (fun i => g.coeff (row*h+i)) s loc st rows weights md cd td tm tc
  refine ⟨ticks, z, path, done_, nats, ?_, frame, charge, space⟩
  intro j hj
  simpa [clear j hj, blockPolynomial, Polynomial.coeff_C_mul] using vals j hj

end ANTLocal.Ch20.FastFactor
end
