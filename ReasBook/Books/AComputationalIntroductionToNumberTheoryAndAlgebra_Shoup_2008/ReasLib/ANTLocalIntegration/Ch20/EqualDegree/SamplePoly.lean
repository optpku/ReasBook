/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Definition_18_3_4

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F]

theorem coeff_sample (d : ℕ) (x : Fin d → F) (i : ℕ) (hi : i<d) :
    (ANTLocal.Ch18.boundedPolynomial x).coeff i=x ⟨i,hi⟩ := by
  classical
  rw [ANTLocal.Ch18.boundedPolynomial,Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin d)]
  · simp [Polynomial.coeff_monomial]
  · intro j _ ne
    have different : j.val≠i := fun equal => ne (Fin.ext equal)
    simp [Polynomial.coeff_monomial,different]
  · simp

theorem degree_sample (d : ℕ) (x : Fin d → F) (pos : 0<d) :
    (ANTLocal.Ch18.boundedPolynomial x).natDegree<d := by
  classical
  by_contra h
  have large : d≤(ANTLocal.Ch18.boundedPolynomial x).natDegree := by omega
  let p := ANTLocal.Ch18.boundedPolynomial x
  change d≤p.natDegree at large
  have zero : p.coeff p.natDegree=0 := by
    change (ANTLocal.Ch18.boundedPolynomial x).coeff p.natDegree=0
    rw [ANTLocal.Ch18.boundedPolynomial,Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [Polynomial.coeff_monomial]
    split
    next eq =>
      have small := i.isLt
      omega
    next => rfl
  have vanished : p=0 := Polynomial.leadingCoeff_eq_zero.mp zero
  have deg : p.natDegree=0 := by simp [vanished]
  change d≤p.natDegree at large
  omega

end ANTLocal.Ch20.EDFMachine
end
