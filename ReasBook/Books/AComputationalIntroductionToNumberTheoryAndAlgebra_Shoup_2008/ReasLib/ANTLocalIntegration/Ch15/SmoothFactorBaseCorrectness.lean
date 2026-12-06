/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothFactorBaseScan
import Mathlib.Tactic

/-! Relate the actual quotient scan to precisely the smoothness test and
prime-exponent rows used in the SEDL/SEF relation samplers. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.SmoothRelations

theorem powers_eq_factorization (a : ℕ) (ps : List ℕ) (nodup : ps.Nodup) :
    powers a ps=ps.map (fun p => a.factorization p) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨unused,others⟩ := List.nodup_cons.mp nodup
    simp only [powers,List.map_cons,List.cons.injEq,true_and]
    rw [ih _ others]
    apply List.map_congr_left
    intro q hq
    have ne : q ≠ p := fun h => unused (h ▸ hq)
    exact (congrArg (fun v : ℕ →₀ ℕ => v q) (Nat.factorization_ordCompl a p)).trans (Finsupp.erase_ne ne)

theorem residual_factorization (a : ℕ) (ps : List ℕ) (q : ℕ) :
    (residual a ps).factorization q=if q∈ps then 0 else a.factorization q := by
  classical
  induction ps generalizing a with
  | nil => simp [residual]
  | cons p ps ih =>
    rw [residual,ih]
    by_cases existsLater : q∈ps
    · simp [existsLater]
    by_cases same : q=p
    · subst p
      simpa [existsLater,cofactor] using congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_ordCompl a q)
    · simpa [existsLater,same,cofactor,Finsupp.erase_ne same] using congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_ordCompl a p)

theorem residual_positive (ps : List ℕ) {a : ℕ} (ha : 0<a) : 0<residual a ps := by
  induction ps generalizing a with
  | nil => exact ha
  | cons p ps ih => exact ih (Nat.ordCompl_pos p ha.ne')

/-- At the end of the prime table the residual is one exactly when
the candidate's positive representative is smooth in the book's sense. -/
theorem residual_one_iff_smooth (a y : ℕ) (ha : 0<a) (ps : List ℕ)
    (base : ∀ p, p∈ps ↔ p.Prime ∧ p≤y) :
    residual a ps=1 ↔ Smooth y a := by
  constructor
  · intro done
    refine ⟨ha,fun p prime dvd => ?_⟩
    by_contra tooLarge
    have missing : p∉ps := fun h => tooLarge ((base p).mp h).2
    have eq := residual_factorization a ps p
    rw [done,if_neg missing] at eq
    simp at eq
    exact ((prime.factorization_pos_of_dvd ha.ne' dvd).ne' eq.symm).elim
  · intro smooth
    apply Nat.eq_of_factorization_eq (residual_positive ps ha).ne' one_ne_zero
    intro p
    rw [residual_factorization]
    by_cases h : p∈ps
    · simp [h]
    · have zero : a.factorization p=0 := by
        by_contra nz
        have mem : p ∈ a.primeFactors := by
          rw [← Nat.support_factorization];exact Finsupp.mem_support_iff.mpr nz
        have pr := Nat.prime_of_mem_primeFactors mem
        have dvd := Nat.dvd_of_mem_primeFactors mem
        exact h ((base p).mpr ⟨pr,smooth.2 p pr dvd⟩)
      simp [h,zero]

end ANTLocal.Ch15.SmoothTrialDivision
