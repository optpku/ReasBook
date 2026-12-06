/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Theorem_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_6_1
public import Mathlib.Algebra.Polynomial.OfFn
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

/-- The polynomial formed from the first twice the degree bound, most recent sample first. -/
noncomputable def reversedSamples (M : ℕ) (z : ℕ → F) : F[X] := by
  classical
  exact ofFn (2*M) (fun i ↦ z (2*M-1-i.val))

private theorem samples_coeff {M k : ℕ} (z : ℕ → F) (hk : k < 2*M) :
    (reversedSamples M z).coeff k = z (2*M-1-k) := by
  classical
  exact ofFn_coeff_eq_val_of_lt _ hk

def recurrence (p : F[X]) (z : ℕ → F) (n : ℕ) : F :=
  ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j * z (n+j)

private theorem canonical (z : ℕ → F) (p : F[X]) :
    generates p z ↔ sequenceMinpoly (F := F) z ∣ p :=
  (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials z p).trans
    (GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly z p)

private theorem commute (p q : F[X]) (z : ℕ → F) (n : ℕ) :
    recurrence p (recurrence q z) n = recurrence q (recurrence p z) n := by
  unfold recurrence
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [show n+i+j=n+j+i by omega, mul_left_comm]

/-- For a linearly generated scalar sequence, testing a polynomial recurrence
at the first M shifts tests it at every shift. -/
theorem prefix_criterion (z : ℕ → F) (p : F[X]) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0) (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M) :
    generates p z ↔ ∀ n < M, recurrence p z n = 0 := by
  let φ := sequenceMinpoly (F := F) z
  have mon : φ.Monic := (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero z).resolve_right hn
  have gh := (canonical z φ).2 (dvd_refl φ)
  change (∀ n, recurrence p z n = 0) ↔ _
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<M
    · exact h n hsmall
    have cut : φ.natDegree ≤ n := by change φ.natDegree ≤ M at hb; omega
    let k := n-φ.natDegree
    have ksum : k+φ.natDegree=n := Nat.sub_add_cancel cut
    have ht : recurrence φ (recurrence p z) k = 0 := by
      rw [commute]
      apply Finset.sum_eq_zero
      intro j _
      have eqj : recurrence φ z (k+j) = 0 := gh (k+j)
      rw [eqj, mul_zero]
    unfold recurrence at ht
    rw [Finset.sum_range_succ] at ht
    have zeroInit : ∑ j ∈ Finset.range φ.natDegree, φ.coeff j *
        (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * z (k+j+i)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      change φ.coeff j * recurrence p z (k+j) = 0
      rw [ih _ (by have := Finset.mem_range.mp hj; omega), mul_zero]
    simpa only [recurrence,zeroInit,zero_add,coeff_natDegree,mon.leadingCoeff,one_mul,ksum] using ht

/-- The high coefficients of H*p below X^(2M) are precisely the first M
recurrence tests. The reversal is what makes the shifts point forward. -/
theorem product_coeff (z : ℕ → F) (p : F[X]) {M n : ℕ}
    (hp : p.natDegree ≤ M) (hn : n<M) :
    (reversedSamples M z * p).coeff (2*M-1-n) = recurrence p z n := by
  classical
  conv_lhs => arg 1; arg 2; rw [p.as_sum_range]
  rw [Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hj' := Finset.mem_range.mp hj
  let k := 2*M-1-n-j
  have hw : k+j=2*M-1-n := by dsimp [k]; omega
  rw [← hw, coeff_mul_monomial, samples_coeff _ (by dsimp [k]; omega)]
  rw [show 2*M-1-k = n+j by dsimp [k]; omega, mul_comm]

private theorem bezout_low_coeff {M k : ℕ} {H r s t : F[X]}
    (eqn : r = X^(2*M)*s+H*t) (hk : k<2*M) : r.coeff k = (H*t).coeff k := by
  rw [eqn, coeff_add, coeff_X_pow_mul', if_neg (by omega), zero_add]


private theorem minpoly_witness (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0)
    (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M) :
    ∃ r s : F[X], r=X^(2*M)*s+reversedSamples M z * sequenceMinpoly (F := F) z ∧
      r.degree < (M : WithBot ℕ) := by
  classical
  let φ := sequenceMinpoly (F := F) z
  let H := reversedSamples M z
  let f : F[X] := X^(2*M)
  let a := H*φ
  let r := a%f
  have rel : r=f*(-(a/f))+H*φ := by
    have eqn := EuclideanDomain.mod_add_div a f
    change a%f = _
    linear_combination eqn
  have low (k : ℕ) (hk : k<2*M) : r.coeff k = (H*φ).coeff k :=
    bezout_low_coeff rel hk
  have zeroTests := (prefix_criterion z φ hn hb).1 ((canonical z φ).2 (dvd_refl φ))
  have small : r.degree < (M : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).2
    intro k hk
    by_cases hk' : k<2*M
    · rw [low k hk']
      let n:=2*M-1-k
      have b : n<M := by dsimp [n]; omega
      have i : 2*M-1-n=k := by dsimp [n]; omega
      exact i ▸ (product_coeff z φ hb b).trans (zeroTests n b)
    · have lim : r.degree < ((2*M : ℕ) : WithBot ℕ) := by
        simpa [r,f] using Polynomial.degree_mod_lt a (q := f) (by dsimp [f]; exact pow_ne_zero _ X_ne_zero)
      exact (degree_lt_iff_coeff_zero _ _).1 lim k (by omega)
  exact ⟨r,-(a/f),rel,small⟩

private theorem normalize_candidate (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0) (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M)
    {r s t : F[X]} (rel : r = X^(2*M)*s + reversedSamples M z*t)
    (small : r.degree < (M : WithBot ℕ)) (d₁ : t ∣ sequenceMinpoly (F := F) z) :
    t * C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z := by
  let φ := sequenceMinpoly (F := F) z
  have pmon : φ.Monic := (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero z).resolve_right hn
  have htn : t ≠ 0 := fun h ↦ hn (by simpa [h] using d₁)
  have hdb : t.natDegree ≤ M := (natDegree_le_of_dvd d₁ hn).trans hb
  have gen : generates t z := by
    apply (prefix_criterion z _ hn hb).2
    intro n hnm
    have b₁ : 2*M-1-n<2*M := by omega
    have b₂ : M≤2*M-1-n := by omega
    rw [← product_coeff z t hdb hnm, ← bezout_low_coeff rel b₁]
    exact (degree_lt_iff_coeff_zero _ _).1 small _ b₂
  have d₂ : φ ∣ t := (canonical z _).1 gen
  let g := t * C t.leadingCoeff⁻¹
  have hg : g.Monic := monic_mul_leadingCoeff_inv htn
  have hu : IsUnit (C t.leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr htn)).isUnit
  have dz : g ∣ φ := hu.mul_right_dvd.mpr d₁
  have dw : φ ∣ g := d₂.trans (dvd_mul_right _ _)
  exact (eq_of_monic_of_dvd_of_natDegree_le hg pmon dz (natDegree_le_of_dvd dw hg.ne_zero)).symm

/-- The first remainder below M in the EEA for X^(2M) and the reversed
sample polynomial yields the true scalar minimal polynomial, including the
zero-sequence case. Only the right Bézout coefficient is normalized. -/
theorem threshold_recovers_minpoly (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0)
    (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M)
    (R : PolynomialReconstruction.PolynomialEEA F)
    (hf : R.f = X^(2*M)) (hh : R.h = reversedSamples M z)
    {j : ℕ} (hj : PolynomialReconstruction.IsThreshold F R M j) :
    R.t j * C (R.t j).leadingCoeff⁻¹ = sequenceMinpoly (F := F) z := by
  obtain ⟨r,s,rel,small⟩ := minpoly_witness z hn hb
  have sz : M + M ≤ R.f.natDegree := by rw [hf,natDegree_X_pow]; omega
  obtain ⟨q,_,_,_,right⟩ := PolynomialReconstruction.reconstruction R sz hj
    (r := r) (s := s) (t := sequenceMinpoly (F := F) z) (by rw [hf,hh]; exact rel) small
    (by rw [degree_eq_natDegree hn]; exact_mod_cast (Nat.zero_le _))
    (by rw [degree_eq_natDegree hn]; exact_mod_cast hb)
  apply normalize_candidate z hn hb (r := R.r j) (s := R.s j)
  · rw [← hf,← hh]; exact (R.bezout _).symm
  · exact ((PolynomialReconstruction.isThreshold_iff F R M j).1 hj).1
  · exact ⟨q,right⟩

/-- An elementary row-reduction implementation may cancel one leading term
at a time. At the first small remainder a primitive Bézout row suffices:
the machine does not need to construct an entire Euclidean trace. -/
theorem primitive_row_recovers_minpoly (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0) (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M)
    {r s t : F[X]} (rel : r = X^(2*M)*s + reversedSamples M z*t)
    (small : r.degree < (M : WithBot ℕ)) (ht : t.natDegree ≤ M)
    (prim : IsCoprime s t) : t * C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z := by
  let φ := sequenceMinpoly (F := F) z
  obtain ⟨a,b,wit,low⟩ := minpoly_witness z hn hb
  let D : F[X] := a*t-r*φ
  have deq : D = X^(2*M)*(b*t-s*φ) := by
    dsimp only [D,φ]
    rw [wit,rel]
    ring
  have degBound (p q : F[X]) (hp : p.degree < (M : WithBot ℕ)) (hq : q.natDegree ≤ M) :
      (p*q).degree < ((2*M : ℕ) : WithBot ℕ) := by
    by_cases pz : p=0
    · rw [pz,zero_mul,degree_zero]; exact WithBot.bot_lt_coe _
    by_cases qz : q=0
    · rw [qz,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree (mul_ne_zero pz qz),natDegree_mul pz qz]
    have := (natDegree_lt_iff_degree_lt pz).2 hp
    exact_mod_cast (show p.natDegree+q.natDegree<2*M by omega)
  have dl : D.degree < ((2*M : ℕ) : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt (degBound _ _ low ht) (degBound _ _ small hb))
  have d0 : D=0 := by
    by_contra nz
    have hi := natDegree_le_of_dvd (show (X : F[X])^(2*M) ∣ D from ⟨_,deq⟩) nz
    rw [natDegree_X_pow] at hi
    exact (not_lt_of_ge hi) ((natDegree_lt_iff_degree_lt nz).2 dl)
  have cross : b*t=s*φ := sub_eq_zero.mp <|
    (mul_eq_zero.mp (deq.symm.trans d0)).resolve_left (pow_ne_zero _ X_ne_zero)
  obtain ⟨u,v,bez⟩ := prim
  apply normalize_candidate z hn hb rel small
  refine ⟨u*b+v*φ,?_⟩
  linear_combination -(φ*bez)-u*cross

end ANTLocal.Ch18.MPScalar
