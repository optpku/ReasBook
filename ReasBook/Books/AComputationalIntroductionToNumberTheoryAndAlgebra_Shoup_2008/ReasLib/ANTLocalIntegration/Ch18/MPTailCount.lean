/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPDrawHistory
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18.MPProcess

private theorem sum_map_uniform {A B : Type*} [Fintype A] [Nonempty A] (f : A → B)
    (P : B → Prop) [DecidablePred P] :
    (∑' b, if P b then (PMF.uniformOfFintype A).map f b else 0) =
      (Finset.univ.filter (fun a ↦ P (f a))).card / (Fintype.card A : ℝ≥0∞) := by
  classical
  have hm (b : B) :
      (if P b then ((PMF.uniformOfFintype A).map f) b else 0) =
      ∑' a, if b = f a then (if P (f a) then ((Fintype.card A : ℝ≥0∞)⁻¹) else 0) else 0 := by
    rw [PMF.map_apply]
    by_cases hb : P b
    · simp only [hb,if_true]
      apply tsum_congr
      intro a
      split_ifs with h h'
      · exact PMF.uniformOfFintype_apply a
      · exact (h' (h ▸ hb)).elim
      · rfl
    · rw [if_neg hb]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro a
      by_cases h : b=f a
      · subst b
        simp [hb]
      · simp [h]
  simp_rw [hm]
  rw [ENNReal.tsum_comm]
  simp only [tsum_ite_eq]
  rw [tsum_fintype, ← Finset.sum_filter]
  simp [div_eq_mul_inv, nsmul_eq_mul]

private theorem gcd_preserves_divisor {F : Type*} [Field F] [DecidableEq F]
    (xs : List F[X]) (a : F[X]) : gcdFamily a xs ∣ a := by
  induction xs generalizing a with
  | nil => exact dvd_refl _
  | cons b xs ih => exact (ih (EuclideanDomain.gcd a b)).trans (EuclideanDomain.gcd_dvd_left _ _)

private theorem failure_fraction {F : Type*} [Field F] [Fintype F] [DecidableEq F] (φ : F[X])
    (hm : φ.Monic) (n : ℕ) (hn : 0<n) :
    let A := Fin n → Fin φ.natDegree → F
    let fail := fun v : A ↦ accumulated φ v ≠ φ
    ((Finset.univ.filter fail).card : ℚ) / (Fintype.card A : ℚ) ≤
      1 / (Fintype.card F : ℚ)^(n-1) := by
  classical
  let A := Fin n → Fin φ.natDegree → F
  let good := fun v : A ↦ IsUnit (gcdFamily φ (List.ofFn fun i ↦ boundedPolynomial (v i)))
  let B := (Finset.univ.filter fun v : A ↦ ¬good v).card
  let G := (Finset.univ.filter good).card
  let N := Fintype.card A
  have hf (v : A) : accumulated φ v = φ ↔ good v := accumulated_projections_criterion φ hm n v
  change ((Finset.univ.filter fun v : A ↦ accumulated φ v ≠ φ).card : ℚ) / (N : ℚ) ≤ _
  simp_rw [ne_eq,hf]
  change (B : ℚ) / N ≤ _
  have hcount : G+B=N := by
    simpa [G,B,N] using (Finset.univ : Finset A).card_filter_add_card_filter_not good
  have npos : (0:ℚ) < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have nq : N = (Fintype.card F)^(φ.natDegree*n) := by
    simp [N,A,pow_mul]
  by_cases hm0 : φ.natDegree=0
  · have hone : φ = 1 := eq_one_of_monic_natDegree_zero hm hm0
    have allGood (v : A) : good v := by
      apply isUnit_of_dvd_unit (gcd_preserves_divisor _ _)
      rw [hone]
      exact isUnit_one
    have hz : B=0 := by simp [B,allGood]
    simp [hz]
  · have low := ANTLocal.Ch18.Theorem_18_3_2.comparison φ n
    have eq := ANTLocal.Ch18.Theorem_18_3_2.exact_coprimality_probability (F:=F) φ.natDegree n
      (Nat.pos_of_ne_zero hm0) hn
    rw [eq] at low
    have expr : lambdaPhi φ n = (G:ℚ)/N := by
      unfold lambdaPhi
      rw [nq,Nat.cast_pow]
    rw [expr] at low
    have qone : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card F)
    have pos : 0 ≤ ((Fintype.card F : ℚ)-1) / (Fintype.card F : ℚ)^(n*φ.natDegree) := by positivity
    have tot : (G:ℚ)/N + (B:ℚ)/N = 1 := by
      rw [← add_div, ← Nat.cast_add,hcount,div_self npos.ne']
    linarith

/-- The finite-history probability that Algorithm MP still has not stopped
after n positive rounds is at most q to the power -(n-1). -/
theorem tail_bound_actual {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val))
    (n : ℕ) (hn : 0<n) :
    tailProbability s n ≤ 1/(Fintype.card F : ℝ≥0∞)^(n-1) := by
  classical
  let φ := sequenceMinpoly (F := F) s
  let A := Fin n → Fin φ.natDegree → F
  have hm : φ.Monic := (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero s).resolve_right hφ
  have evt : tailProbability s n =
      ((Finset.univ.filter (fun v : A ↦ accumulated φ v ≠ φ)).card : ℝ≥0∞) / Fintype.card A := by
    unfold tailProbability
    rw [run_from_numerator_history s hφ hfull]
    have mass := sum_map_uniform (A:=A) (historyState φ) (fun t ↦ t.stopped=false)
    have mask : (fun a : A ↦ (historyState φ a).stopped = false) = fun a ↦ accumulated φ a ≠ φ := by
      funext a
      simp [historyState,hn]
    change (∑' t, if t.stopped then 0 else ((PMF.uniformOfFintype A).map (historyState φ)) t) = _
    change (∑' t, if t.stopped = false then ((PMF.uniformOfFintype A).map (historyState φ)) t else 0) =
      ((Finset.univ.filter (fun a : A ↦ (historyState φ a).stopped=false)).card : ℝ≥0∞) / _ at mass
    have he : (Finset.univ.filter fun a : A ↦ (historyState φ a).stopped=false) =
        (Finset.univ.filter fun a : A ↦ accumulated φ a ≠ φ) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (congrFun mask a).to_iff
    rw [he] at mass
    apply Eq.trans _ mass
    apply tsum_congr
    intro t
    cases t.stopped <;> simp
  rw [evt]
  have hdiv : ∀ k : ℕ, ((k : ℝ≥0∞) / Fintype.card A) ≠ ⊤ := fun k ↦
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card A ≠ 0))
  have hrhs : (1/(Fintype.card F : ℝ≥0∞)^(n-1)) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (pow_ne_zero _ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)))
  apply (ENNReal.toReal_le_toReal (hdiv _) hrhs).mp
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_one,ENNReal.toReal_pow]
  have hh := failure_fraction φ hm n hn
  dsimp only at hh
  have lift := (Rat.cast_le (K := ℝ)).mpr hh
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_pow] using lift

/-- Sum the geometric tail of the actual process, including the initial active
state. The expected number of rounds is at most 1 + q/(q-1), hence at most 3. -/
theorem expectation_bounds_actual {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ell : ℕ}
    (s : ℕ → Fin ell → F) (hφ : sequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    expectedIterations s ≤ 1+(Fintype.card F:ℝ≥0∞)/((Fintype.card F:ℝ≥0∞)-1) ∧
    expectedIterations s ≤ 3 := by
  classical
  let q : ℝ≥0∞ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ≥0∞)
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq2 : (2:ℝ) ≤ (Fintype.card F:ℝ) := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hfin : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have hd : q-1 ≠ 0 := (tsub_pos_iff_lt.mpr hq).ne'
  have hdiv : q / (q-1) ≠ ⊤ := ENNReal.div_ne_top hfin hd
  have hi : q⁻¹ < 1 := ENNReal.inv_lt_one.mpr hq
  have geom : (∑' i : ℕ, (q⁻¹)^i) = q / (q-1) := by
    rw [ENNReal.tsum_geometric]
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hi).ne') hdiv).mp
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hi.le (by simp),ENNReal.toReal_inv,
      ENNReal.toReal_div,ENNReal.toReal_sub_of_le hq.le hfin, ENNReal.toReal_one]
    change (1-(Fintype.card F:ℝ)⁻¹)⁻¹ = (Fintype.card F:ℝ)/((Fintype.card F:ℝ)-1)
    field_simp
  have start : tailProbability s 0 = 1 := by
    classical
    simp only [tailProbability,run,PMF.pure_apply]
    rw [tsum_eq_single (⟨1,false⟩ : State F)]
    · simp
    · intro t ht
      simp [ht]
  have stepBound (i : ℕ) : tailProbability s (i+1) ≤ (q⁻¹)^i := by
    simpa only [q,Nat.add_sub_cancel,one_div, ENNReal.inv_pow] using tail_bound_actual s hφ hfull (i+1) (by omega)
  have hbound : expectedIterations s ≤ 1+q/(q-1) := by
    unfold expectedIterations
    rw [tsum_eq_zero_add' ENNReal.summable,start, ← geom]
    exact add_le_add le_rfl (ENNReal.tsum_le_tsum stepBound)
  refine ⟨hbound,hbound.trans ?_⟩
  have hle : q/(q-1) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal hdiv (by simp)).mp
    rw [ENNReal.toReal_div,ENNReal.toReal_sub_of_le hq.le hfin,ENNReal.toReal_one]
    change (Fintype.card F:ℝ)/((Fintype.card F:ℝ)-1) ≤ 2
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  calc 1+q/(q-1) ≤ 1+2 := add_le_add le_rfl hle
       _ = 3 := by norm_num

end ANTLocal.Ch18.MPProcess
