/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.MPProcessModel
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

open Polynomial

namespace ANTLocal.Ch18.MPProcess

/-- In Algorithm MP it suffices to use the first twice the smaller of the
given bound and the coordinate dimension. Full rank bounds the true degree. -/
theorem usable_degree_bound {F : Type*} [Field F] {ell M : ℕ}
    (s : ℕ → Fin ell → F) (hM : (sequenceMinpoly (F := F) s).natDegree ≤ M)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    (sequenceMinpoly (F := F) s).natDegree ≤ min M ell ∧
      min M ell * min M ell ≤ M * ell := by
  have hdim : (sequenceMinpoly (F := F) s).natDegree ≤ ell := by
    simpa using hfull.fintype_card_le_finrank
  exact ⟨le_min hM hdim, Nat.mul_le_mul (min_le_left ..) (min_le_right ..)⟩

/-- The machine's coordinate-wise stop test on a monic divisor succeeds only
at the minimal polynomial. A smaller-degree monic divisor would give a
nontrivial linear relation on the independent prefix, with last coefficient one. -/
theorem firstCombination_stop_correct {F : Type*} [Field F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (g : F[X])
    (hphi : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (hg : g.Monic) (hd : g ∣ sequenceMinpoly (F := F) s)
    (hstop : firstCombination s g = 0) : g = sequenceMinpoly (F := F) s := by
  classical
  let φ := sequenceMinpoly (F := F) s
  have hm : φ.Monic := by
    let a := Submodule.IsPrincipal.generator (vectorAnnihilator (shift (F := F)) s)
    change (a * C a.leadingCoeff⁻¹).Monic
    apply monic_mul_leadingCoeff_inv
    intro ha
    apply hphi
    change a * C a.leadingCoeff⁻¹ = 0
    simp [ha]
  apply (eq_of_monic_of_dvd_of_natDegree_le hg hm hd _).symm
  by_contra! hl
  have hsum : (∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i • s i) = 0 := by
    ext j
    simpa [firstCombination, Finset.sum_apply] using congrFun hstop j
  have hs : (∑ i : Fin φ.natDegree, g.coeff i.val • s i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ g.coeff i • s i), ← hsum]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hsmall
    simp only [Finset.mem_range, not_lt] at hsmall
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
  have hc := Fintype.linearIndependent_iff.mp hfull (fun i ↦ g.coeff i.val) hs ⟨g.natDegree, hl⟩
  change g.coeff g.natDegree = 0 at hc
  rw [coeff_natDegree, hg.leadingCoeff] at hc
  exact one_ne_zero hc

end ANTLocal.Ch18.MPProcess
