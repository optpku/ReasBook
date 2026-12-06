/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_Spec

@[expose] public section
namespace ANTLocal.Ch20.DdfFullSweepLower
open Polynomial ANTLocal.Computation FieldRAM

private theorem step_ops_mono {F : Type*} [Ring F] (P : Program) (s : State F) :
    s.fieldOps ≤ (step P s).fieldOps := by
  classical
  unfold step
  split
  · rfl
  · split <;> first | rfl | (solve | simp [nextField,touch]) | (split <;> simp [nextField,touch])

/-- Each distinct multiplication time embeds into the register of already
charged field operations. This avoids treating elapsed steps as field costs. -/
theorem dense_square_actual_charge {F : Type*} [Field F] (P : Program) (input : Input F)
    (ell fuel : ℕ) (squares : List F[X]) (cert : DenseSquareInstructions P input ell fuel squares) :
    squares.length * ell * ell ≤ (run P input fuel).fieldOps := by
  let cost := fun t => (run P input t).fieldOps
  have mono : Monotone cost := monotone_nat_of_le_succ fun t => step_ops_mono P (run P input t)
  obtain ⟨time,inject,ran⟩ := cert
  have up (z : Fin squares.length × Fin ell × Fin ell) :
      cost (time z).val + 1 = cost ((time z).val+1) := by
    obtain ⟨active,d,a,b,mul,_,_⟩ := ran z
    change (run P input (time z).val).fieldOps+1=(step P (run P input (time z).val)).fieldOps
    simp [step,active,mul,nextField,touch]
  have strict (z : Fin squares.length × Fin ell × Fin ell) (u : ℕ) (hu : (time z).val<u) :
      cost (time z).val < cost u := by
    change cost (time z).val + 1 ≤ cost u
    rw [up z]
    exact mono hu
  let charged := fun z : Fin squares.length × Fin ell × Fin ell =>
    (⟨cost (time z).val,strict z fuel (time z).isLt⟩ : Fin (cost fuel))
  have distinct : Function.Injective charged := by
    intro z w hw
    have h : cost (time z).val=cost (time w).val := congrArg Fin.val hw
    apply inject
    apply Fin.ext
    rcases lt_trichotomy (time z).val (time w).val with l|e|l
    · exact ((strict z _ l).ne h).elim
    · exact e
    · exact ((strict w _ l).ne h.symm).elim
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using Fintype.card_le_of_injective charged distinct

end ANTLocal.Ch20.DdfFullSweepLower
