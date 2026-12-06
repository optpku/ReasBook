/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPSamplingLaw
public import Mathlib.Algebra.BigOperators.Fin
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18.MPProcess

private theorem transport_uniform {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) : (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext y
  rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply, show ∀ x, (y = e x) ↔ e.symm y = x from fun x ↦ e.symm_apply_eq.symm]
  rw [tsum_ite_eq', Fintype.card_congr e]

private theorem independent_uniform {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (PMF.uniformOfFintype A).bind (fun a ↦ (PMF.uniformOfFintype B).map fun b ↦ (a,b)) =
      PMF.uniformOfFintype (A × B) := by
  classical
  ext ⟨u,v⟩
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply,tsum_eq_single u]
  · simp only [PMF.map_apply, PMF.uniformOfFintype_apply,Prod.mk.injEq,true_and,tsum_ite_eq']
    rw [Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv]
    · exact Or.inl (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0))
    · exact Or.inl (ENNReal.natCast_ne_top _)
  · intro b hb
    simp [PMF.map_apply,Ne.symm hb]

private theorem snoc_uniform {A B : Type*} [Fintype A] [Nonempty A] (n : ℕ) (f : (Fin (n+1) → A) → B) :
    (PMF.uniformOfFintype (Fin n → A)).bind
      (fun u ↦ (PMF.uniformOfFintype A).map (fun b ↦ f (Fin.snoc u b))) =
      (PMF.uniformOfFintype (Fin (n+1) → A)).map f := by
  let e := (Equiv.prodComm (Fin n → A) A).trans (Fin.snocEquiv (fun _ : Fin (n+1) ↦ A))
  rw [← transport_uniform e, ← independent_uniform, PMF.map_comp, PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp]
  rfl

noncomputable def accumulated {F : Type*} [Field F] [DecidableEq F] (φ : F[X])
    {n : ℕ} (v : Fin n → Fin φ.natDegree → F) : F[X] :=
  (List.ofFn fun i ↦ projectedFactor φ (boundedPolynomial (v i))).foldl normalizedLCM 1

private theorem accumulated_snoc {F : Type*} [Field F] [DecidableEq F] (φ : F[X])
    {n : ℕ} (v : Fin n → Fin φ.natDegree → F) (x : Fin φ.natDegree → F) :
    accumulated φ (Fin.snoc v x) = normalizedLCM (accumulated φ v) (projectedFactor φ (boundedPolynomial x)) := by
  unfold accumulated
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp

private theorem full_combination_zero {F : Type*} [Field F] {ell : ℕ} (s : ℕ → Fin ell → F) :
    firstCombination s (sequenceMinpoly (F := F) s) = 0 := by
  let φ := sequenceMinpoly (F := F) s
  have hs : generates φ s :=
    (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials s φ).mpr
      ((GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly s φ).mpr (dvd_refl φ))
  funext j
  simpa [firstCombination,Finset.sum_apply] using congrFun (hs 0) j

private theorem factor_divides {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (a : Fin (sequenceMinpoly (F := F) s).natDegree → F) :
    projectedFactor (sequenceMinpoly (F := F) s) (boundedPolynomial a) ∣ sequenceMinpoly (F := F) s := by
  obtain ⟨T, hs, _, hpoly⟩ := numerator_sampler s hφ hfull
  obtain ⟨π, rfl⟩ := hs a
  rw [← hpoly]
  exact projection_minpoly_dvd s π

private theorem total_lcm {F : Type*} [Field F] [DecidableEq F] {φ b : F[X]}
    (hm : φ.Monic) (hb : b ∣ φ) : normalizedLCM φ b = φ := by
  have h := normalizedLCM_invariant hm.ne_zero (dvd_refl _) hb
  have hd : φ ∣ normalizedLCM φ b := dvd_mul_of_dvd_left (EuclideanDomain.dvd_lcm_left φ b) _
  exact Polynomial.eq_of_monic_of_associated h.1 hm (associated_of_dvd_dvd h.2 hd)

private theorem accumulated_monic_dvd {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (n : ℕ) (v : Fin n → Fin (sequenceMinpoly (F := F) s).natDegree → F) :
    (accumulated (sequenceMinpoly (F := F) s) v).Monic ∧
      accumulated (sequenceMinpoly (F := F) s) v ∣ sequenceMinpoly (F := F) s := by
  induction n with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [← Fin.snoc_init_self v, accumulated_snoc]
    exact normalizedLCM_invariant hφ (ih _).2 (factor_divides s hφ hfull _)

noncomputable def historyState {F : Type*} [Field F] [DecidableEq F] (φ : F[X]) {n : ℕ}
    (v : Fin n → Fin φ.natDegree → F) : State F :=
  ⟨accumulated φ v, decide (0<n ∧ accumulated φ v = φ)⟩

/-- The full distribution after a prescribed number of iterations is obtained
from an independent uniform numerator history. After the first iteration,
stopping is equivalent to equality of its cumulative LCM with the true polynomial. -/
theorem run_from_numerator_history {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (n : ℕ) :
    run s n = (PMF.uniformOfFintype (Fin n → Fin (sequenceMinpoly (F := F) s).natDegree → F)).map
      (historyState (sequenceMinpoly (F := F) s)) := by
  classical
  let φ := sequenceMinpoly (F := F) s
  have hm : φ.Monic := (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero s).resolve_right hφ
  induction n with
  | zero =>
    have hconst : @historyState F _ _ φ 0 = fun _ ↦ (⟨1,false⟩ : State F) := by
      funext v
      simp [historyState,accumulated]
    change PMF.pure _ = PMF.map (@historyState F _ _ φ 0) _
    rw [hconst]
    exact (PMF.map_const _ _).symm
  | succ n ih =>
    rw [run, ih, PMF.bind_map, ← snoc_uniform]
    congr 1
    funext v
    let g := accumulated φ v
    have inv := accumulated_monic_dvd s hφ hfull n v
    have update (a : Fin φ.natDegree → F) :
        historyState φ (Fin.snoc v a) =
        let g' := normalizedLCM g (projectedFactor φ (boundedPolynomial a))
        ⟨g',decide (firstCombination s g'=0)⟩ := by
      have hnew := normalizedLCM_invariant hφ inv.2 (factor_divides s hφ hfull a)
      have hz : firstCombination s (normalizedLCM g (projectedFactor φ (boundedPolynomial a))) = 0 ↔
          normalizedLCM g (projectedFactor φ (boundedPolynomial a)) = φ :=
        ⟨firstCombination_stop_correct s _ hφ hfull hnew.1 hnew.2,
          fun he ↦ by rw [he]; exact full_combination_zero s⟩
      simp [historyState, accumulated_snoc, g, hz]
    by_cases stop : 0<n ∧ g=φ
    · have cur : historyState φ v = ⟨φ,true⟩ := by
        change (⟨g,decide (0<n ∧ g=φ)⟩ : State F) = _
        rw [decide_eq_true stop, stop.2]
      have next (a : Fin φ.natDegree → F) : historyState φ (Fin.snoc v a) = ⟨φ,true⟩ := by
        have hnext : normalizedLCM φ (projectedFactor φ (boundedPolynomial a)) = φ :=
          total_lcm hm (factor_divides s hφ hfull a)
        rw [update,stop.2]
        dsimp only
        rw [hnext, show firstCombination s φ = 0 from full_combination_zero s, decide_eq_true rfl]
      change step s (historyState φ v) = _
      rw [cur]
      change PMF.pure _ = PMF.map (fun a ↦ historyState φ (Fin.snoc v a)) _
      simp_rw [next]
      exact (PMF.map_const _ _).symm
    · have cur : historyState φ v = ⟨g,false⟩ := by
        change (⟨g,decide (0<n ∧ g=φ)⟩ : State F) = _
        rw [decide_eq_false stop]
      change step s (historyState φ v) = _
      rw [cur,active_numerator_law s hφ hfull]
      congr 1
      funext a
      exact (update a).symm

end ANTLocal.Ch18.MPProcess
