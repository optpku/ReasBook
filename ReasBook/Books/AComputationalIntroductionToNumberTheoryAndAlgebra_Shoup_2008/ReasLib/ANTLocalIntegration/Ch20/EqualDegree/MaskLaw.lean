/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EDFOutput
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace ANTLocal.Ch20.EqualDegreeOutput

open scoped ENNReal Classical
open Polynomial

/-- Constant fibers give a uniform pushforward on a finite sample space. -/
theorem uniform_map_of_equal_fibers {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (f : A → B) (r : ℕ)
    (fiber : ∀ b, (Finset.univ.filter (fun a : A => f a = b)).card = r) :
    (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype B := by
  classical
  have sizeA : Fintype.card A = Fintype.card B * r := by
    calc
      _ = Fintype.card (Σ b : B, {a : A // f a = b}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = ∑ b : B, Fintype.card {a : A // f a = b} := Fintype.card_sigma
      _ = ∑ _b : B, r := Finset.sum_congr rfl fun b _ =>
        (Fintype.card_subtype _).trans (fiber b)
      _ = _ := by simp
  have hr : r ≠ 0 := by
    intro zero
    have pos : 0 < Fintype.card A := Fintype.card_pos
    simp [sizeA, zero] at pos
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, eq_comm (a := b)]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, fiber]
  rw [sizeA, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))]
  have noZero : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr
  rw [mul_left_comm, ENNReal.mul_inv_cancel noZero (by simp), mul_one]

noncomputable def absoluteTraceBit {E : Type*} [Field E] (m : ℕ) (x : E) : Bool := by
  classical
  exact decide ((binaryTracePolynomial (F := E) m 1).eval x = 1)

theorem absoluteTraceBit_false_iff
    {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (m : ℕ) (card : Fintype.card E = 2^m) (x : E) :
    absoluteTraceBit m x = false ↔ (binaryTracePolynomial (F := E) m 1).eval x = 0 := by
  classical
  unfold absoluteTraceBit
  rcases binaryTracePolynomial_eval_zero_or_one m card x with h | h <;> simp [h]

theorem absoluteTraceBit_true_iff {E : Type*} [Field E] (m : ℕ) (x : E) :
    absoluteTraceBit m x = true ↔ (binaryTracePolynomial (F := E) m 1).eval x = 1 := by
  classical
  simp [absoluteTraceBit]

theorem absoluteTraceBit_fiber {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (m : ℕ) (positive : 0 < m) (card : Fintype.card E = 2^m) (b : Bool) :
    Fintype.card {x : E // absoluteTraceBit m x = b} = 2^(m-1) := by
  classical
  rw [Fintype.card_subtype]
  obtain ⟨zero, one⟩ := binaryTracePolynomial_eval_balanced positive card
  cases b
  · simp_rw [absoluteTraceBit_false_iff m card]
    exact zero
  · simp_rw [absoluteTraceBit_true_iff]
    exact one

/-- A prescribed mask is the independent choice of each coordinate's fiber. -/
def maskFiberEquiv {I : Type*} {E : I → Type*} (bit : ∀ i, E i → Bool)
    (mask : I → Bool) : {x : ∀ i, E i // (fun i => bit i (x i)) = mask} ≃
      ∀ i, {x : E i // bit i x = mask i} where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun xs := ⟨fun i => (xs i).val, funext fun i => (xs i).property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv xs := by funext i; apply Subtype.ext; rfl

/-- All masks are uniform for independent quotient coordinates in finite
fields of characteristic two. -/
theorem absoluteTraceMask_uniform {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
    [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, CharP (E i) 2]
    (m : I → ℕ) (positive : ∀ i, 0 < m i) (card : ∀ i, Fintype.card (E i) = 2^(m i)) :
    (PMF.uniformOfFintype (∀ i, E i)).map
      (fun x i => absoluteTraceBit (m i) (x i)) =
      PMF.uniformOfFintype (I → Bool) := by
  classical
  apply uniform_map_of_equal_fibers _ (∏ i, 2^(m i-1))
  intro mask
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (maskFiberEquiv (fun i => absoluteTraceBit (m i)) mask),
    Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ =>
    absoluteTraceBit_fiber (m i) (positive i) (card i) (mask i)

end ANTLocal.Ch20.EqualDegreeOutput
end
