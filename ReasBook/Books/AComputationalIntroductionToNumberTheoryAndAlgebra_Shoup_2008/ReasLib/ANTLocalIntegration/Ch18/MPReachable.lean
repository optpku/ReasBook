/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPFullRank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Theorem_18_1_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial
namespace ANTLocal.Ch18.MPProcess

private theorem generates_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : ℕ → V) (p : F[X]) :
    generates p s ↔ sequenceMinpoly (F := F) s ∣ p :=
  (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials s p).trans
    (GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly s p)

/-- Projection of a recurrence preserves its annihilating polynomial. -/
theorem projection_minpoly_dvd {F : Type*} [Field F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (π : Fin ell → F) :
    sequenceMinpoly (F := F) (fun n ↦ ∑ j, π j * s n j) ∣ sequenceMinpoly (F := F) s := by
  classical
  let L : (Fin ell → F) →ₗ[F] F :=
    ∑ j, π j • LinearMap.proj (R := F) (φ := fun _ : Fin ell ↦ F) j
  have hL (v : Fin ell → F) : L v = ∑ j, π j * v j := by
    simp [L, LinearMap.sum_apply]
  let p := sequenceMinpoly (F := F) s
  have hs := (generates_iff s p).mpr (dvd_refl p)
  apply (generates_iff _ _).mp
  intro n
  calc
    (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • ∑ j, π j * s (n+i) j) =
        ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • L (s (n+i)) := by simp only [hL]
    _ = L (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i • s (n+i)) := by
      simp only [map_sum, map_smul]
    _ = 0 := by rw [hs n, map_zero]

/-- The normalized lcm of two divisors of a nonzero polynomial is a monic divisor. -/
theorem normalizedLCM_invariant {F : Type*} [Field F] [DecidableEq F] {a b p : F[X]}
    (hp : p ≠ 0) (ha : a ∣ p) (hb : b ∣ p) :
    (normalizedLCM a b).Monic ∧ normalizedLCM a b ∣ p := by
  let l := EuclideanDomain.lcm a b
  have hl : l ∣ p := EuclideanDomain.lcm_dvd ha hb
  have hn : l ≠ 0 := fun h ↦ hp (zero_dvd_iff.mp (h ▸ hl))
  change (l * C l.leadingCoeff⁻¹).Monic ∧ l * C l.leadingCoeff⁻¹ ∣ p
  exact ⟨monic_mul_leadingCoeff_inv hn,
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr <| inv_ne_zero <| leadingCoeff_ne_zero.mpr hn)).mul_right_dvd.mpr hl⟩

/-- Induction on actual PMF support: the iterate is always a monic divisor and,
once stopped, has passed the coordinate pairing test. -/
theorem reachable_state_invariant {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (n : ℕ) (t : State F) (ht : t ∈ (run s n).support) :
    t.polynomial.Monic ∧ t.polynomial ∣ sequenceMinpoly (F := F) s ∧
      (t.stopped = true → firstCombination s t.polynomial = 0) := by
  classical
  induction n generalizing t with
  | zero =>
    simp only [run, PMF.mem_support_pure_iff] at ht
    subst t
    simp
  | succ n ih =>
    simp only [run, PMF.mem_support_bind_iff] at ht
    obtain ⟨t₀, hold, hstep⟩ := ht
    have inv := ih t₀ hold
    by_cases hstop : t₀.stopped = true
    · simp only [step, hstop, ↓reduceIte, PMF.mem_support_pure_iff] at hstep
      simpa only [hstep] using inv
    · simp only [step, if_neg hstop, PMF.mem_support_map_iff] at hstep
      obtain ⟨π, _, rfl⟩ := hstep
      have hnew := normalizedLCM_invariant hφ inv.2.1 (projection_minpoly_dvd s π)
      exact ⟨hnew.1, hnew.2, fun h ↦ of_decide_eq_true h⟩

/-- Algorithm MP can only halt at the actual minimal polynomial. -/
theorem reachable_halt_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F)
    (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (n : ℕ) (t : State F) (ht : t ∈ (run s n).support) (hstop : t.stopped = true) :
    t.polynomial = sequenceMinpoly (F := F) s := by
  obtain ⟨hm, hd, hz⟩ := reachable_state_invariant s hφ n t ht
  exact firstCombination_stop_correct s _ hφ hfull hm hd (hz hstop)

end ANTLocal.Ch18.MPProcess
