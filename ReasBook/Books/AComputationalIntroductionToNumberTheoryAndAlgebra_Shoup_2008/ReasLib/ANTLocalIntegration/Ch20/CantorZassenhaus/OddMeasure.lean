/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddMoment
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open ANTLocal.Ch20.EqualDegreeOutput ANTLocal.Ch20.OddCharacteristicRetry
open scoped BigOperators Classical ENNReal

noncomputable def oddBit {E : Type*} [Field E] [Fintype E] (x : E) : Bool := decide (OddCharacteristicRetry.oddSplitter x=0)

theorem oddBit_fibres {E : Type*} [Field E] [Fintype E] (hc : 2<ringChar E) (b : Bool) :
    3*(∑ x : E, if oddBit x=b then 1 else 0) ≤ 2*Fintype.card E := by
  classical
  have eq := FiniteField.odd_card_of_char_ne_two hc.ne'
  have card := Fintype.one_lt_card (α:=E)
  have hz := oddSplitter_zero_fiber_card (E:=E) hc
  have hn := oddSplitter_nonzero_fiber_card (E:=E) hc
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hz hn
  cases b
  · simp only [oddBit,decide_eq_false_iff_not]
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (by omega :
      3*(Finset.univ.filter (fun x:E ↦ OddCharacteristicRetry.oddSplitter x≠0)).card≤2*Fintype.card E)
  · simp only [oddBit,decide_eq_true_eq]; simpa using (by omega :
      3*(Finset.univ.filter (fun x:E ↦ OddCharacteristicRetry.oddSplitter x=0)).card≤2*Fintype.card E)

theorem odd_residue_moment {n : ℕ} (k : ℕ) (two : 2≤n) (E : Fin n → Type*)
    [∀ i,Field (E i)] [∀ i,Fintype (E i)] (hc : ∀ i,2<ringChar (E i)) :
    (∑ x : ∀ i,E i, PMF.uniformOfFintype (∀ i,E i) x *
      (maskDegreeWeight k (fun i ↦ oddBit (x i)) : ℝ≥0∞)) ≤
        (5/6 : ℝ≥0∞) * ((k*n : ℕ) : ℝ≥0∞)^2 := by
  classical
  let M := ∑ x : ∀ i,E i, maskDegreeWeight k (fun i ↦ oddBit (x i))
  let N := Fintype.card (∀ i,E i)
  have bound : 6*M≤5*(k*n)^2*N :=
    moment_integer k two E (fun _ x ↦ oddBit x) (fun i ↦ oddBit_fibres (hc i))
  have boundE : (6 : ℝ≥0∞)*M≤5*((k*n:ℕ):ℝ≥0∞)^2*N := by exact_mod_cast bound
  have ne : (N:ℝ≥0∞)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [PMF.uniformOfFintype_apply,←Finset.mul_sum]
  change (N:ℝ≥0∞)⁻¹*(∑ x : ∀ i,E i,(maskDegreeWeight k (fun i ↦ oddBit (x i)) : ℝ≥0∞)) ≤ _
  rw [show (∑ x : ∀ i,E i,(maskDegreeWeight k (fun i ↦ oddBit (x i)):ℝ≥0∞)) = (M:ℝ≥0∞) by simp [M]]
  rw [mul_comm,←div_eq_mul_inv, ENNReal.div_le_iff ne (by simp)]
  rw [show (5/6 : ℝ≥0∞) * ((k*n : ℕ) : ℝ≥0∞)^2 * N =
      (5 * ((k*n : ℕ) : ℝ≥0∞)^2 * N) / 6 by rw [div_eq_mul_inv,div_eq_mul_inv]; ac_rfl]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).2
  simpa only [mul_comm (M:ℝ≥0∞) 6] using boundE

end ANTLocal.Ch20.CantorZassenhaus
