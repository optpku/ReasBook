/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarReconstruction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPReachable
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

private theorem eval_shift (p : F[X]) (z : ℕ → F) :
    (aeval (GeneratingPolynomial.sequenceShift (F := F) (V := F)) p) z = recurrence p z := by
  let S := GeneratingPolynomial.sequenceShift (F := F) (V := F)
  have power (i n : ℕ) : (S^i) z n=z (n+i) := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ']
      change (S^i) z (n+1)=z (n+(i+1))
      rw [ih]
      congr 1
      omega
  funext n
  change (aeval S p) z n = _
  rw [aeval_eq_sum_range]
  simp [LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply,
    Module.algebraMap_end_apply,power,recurrence]

private theorem generated_by (z : ℕ → F) (p : F[X]) :
    generates p z ↔ sequenceMinpoly (F := F) z ∣ p :=
  (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials z p).trans
    (GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly z p)

/-- Applying q to the filtered scalar sequence is exactly applying g*q
to the original projected samples. -/
theorem residual_dvd (z : ℕ → F) (g q : F[X]) :
    sequenceMinpoly (F := F) (recurrence g z) ∣ q ↔ sequenceMinpoly (F := F) z ∣ g*q := by
  have comp : recurrence (g*q) z=recurrence q (recurrence g z) := by
    rw [mul_comm,← eval_shift,map_mul,Module.End.mul_apply,eval_shift,eval_shift]
  rw [← generated_by,← generated_by]
  change (∀ n, recurrence q (recurrence g z) n=0) ↔ (∀ n, recurrence (g*q) z n=0)
  rw [comp]

/-- The scalar residual supplies precisely the missing part of the textbook's
monic least common multiple, including multiplicities of shared factors.
No gcd or exact-quotient machine is required for this equivalent update. -/
theorem residual_lcm [DecidableEq F] (z : ℕ → F) (g : F[X]) (hg : g.Monic)
    (hn : sequenceMinpoly (F := F) z ≠ 0) :
    g * sequenceMinpoly (F := F) (recurrence g z) =
      normalizedLCM g (sequenceMinpoly (F := F) z) := by
  let ψ := sequenceMinpoly (F := F) z
  let u := sequenceMinpoly (F := F) (recurrence g z)
  let L := normalizedLCM g ψ
  have du : u ∣ ψ := (residual_dvd z g ψ).2 (dvd_mul_left _ _)
  have un : u≠0 := fun hz ↦ hn (by simpa [hz] using du)
  have umon : u.Monic :=
    (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero (recurrence g z)).resolve_right un
  have gdiv : g ∣ g*u := dvd_mul_right _ _
  have ψdiv : ψ ∣ g*u := (residual_dvd z g u).1 (dvd_refl _)
  have guMon : (g*u).Monic := hg.mul umon
  obtain ⟨lm,forward⟩ := MPProcess.normalizedLCM_invariant guMon.ne_zero gdiv ψdiv
  let l := EuclideanDomain.lcm g ψ
  have dg : g ∣ L := (EuclideanDomain.dvd_lcm_left g ψ).trans
    (show l ∣ l*C l.leadingCoeff⁻¹ from dvd_mul_right _ _)
  have dψ : ψ ∣ L := (EuclideanDomain.dvd_lcm_right g ψ).trans
    (show l ∣ l*C l.leadingCoeff⁻¹ from dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := dg
  have uv : u ∣ v := (residual_dvd z g v).2 (hv ▸ dψ)
  have backward : g*u ∣ L := hv ▸ mul_dvd_mul_left g uv
  exact eq_of_monic_of_dvd_of_natDegree_le lm guMon forward (natDegree_le_of_dvd backward lm.ne_zero)

/-- The reduced scalar degree fits M-deg(g), and computing its first twice
that many samples only reads indices below 2M of the original projection. -/
theorem residual_extent (z : ℕ → F) (g φ : F[X]) (hφ : φ≠0) (M : ℕ) (bound : φ.natDegree≤M)
    (gm : g.Monic) (gd : g∣φ) (pd : sequenceMinpoly (F := F) z∣φ) :
    sequenceMinpoly (F := F) (recurrence g z) ≠ 0 ∧
    (sequenceMinpoly (F := F) (recurrence g z)).natDegree ≤ M-g.natDegree ∧
    ∀ n < 2*(M-g.natDegree), ∀ j ≤ g.natDegree, n+j<2*M := by
  let u:=sequenceMinpoly (F := F) (recurrence g z)
  obtain ⟨k,hk⟩ := gd
  have kn : k≠0 := fun h ↦ hφ (by rw [hk,h,mul_zero])
  have ud : u∣k := (residual_dvd z g k).2 (hk ▸ pd)
  have un : u≠0 := fun h ↦ kn (by simpa [h] using ud)
  have sum : φ.natDegree=g.natDegree+k.natDegree := by rw [hk,natDegree_mul gm.ne_zero kn]
  refine ⟨un,?_,?_⟩
  · change u.natDegree≤M-g.natDegree
    have := natDegree_le_of_dvd ud kn
    omega
  · intro n hn j hj; omega

end ANTLocal.Ch18.MPScalar
