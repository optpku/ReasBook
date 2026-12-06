/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockEvaluation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial
open scoped BigOperators

/-- Form one digit using the coefficients of g and the shared table of baby powers. -/
noncomputable def blockPolynomial {F : Type*} [Field F] (g : F[X])
    (powers : ℕ → F[X]) (width row : ℕ) : F[X] :=
  ∑ j ∈ Finset.range width, C (g.coeff (row * width + j)) * powers j

/-- Horner evaluation on consecutive blocks. Each multiplication is reduced
modulo f, so the recursion returns a polynomial of degree below deg f. -/
noncomputable def blockHorner {F : Type*} [Field F] (f giant : F[X])
    (coeff : ℕ → F[X]) (start : ℕ) : ℕ → F[X]
  | 0 => 0
  | n + 1 => (coeff start + giant * blockHorner f giant coeff (start + 1) n) %ₘ f

theorem blockHorner_spec {F : Type*} [Field F] (f giant : F[X]) (hm : f.Monic)
    (coeff : ℕ → F[X]) (start n : ℕ) :
    (blockHorner f giant coeff start n).degree < f.degree ∧
      AdjoinRoot.mk f (blockHorner f giant coeff start n) =
        ∑ i ∈ Finset.range n, AdjoinRoot.mk f (coeff (start + i)) * AdjoinRoot.mk f giant ^ i := by
  induction n generalizing start with
  | zero =>
    refine ⟨?_, by simp [blockHorner]⟩
    simpa [blockHorner] using degree_modByMonic_lt (0 : F[X]) hm
  | succ n ih =>
    refine ⟨degree_modByMonic_lt _ hm, ?_⟩
    rw [blockHorner, AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _), map_add, map_mul,
      (ih (start + 1)).2, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    ring

/-- The polynomial computed by the block-Horner circuit agrees with genuine
modular composition. The precomputed baby array and the giant power have
explicit input contracts. -/
theorem blocked_composition {F : Type*} [Field F] (f g b giant : F[X])
    (hm : f.Monic) (h rows : ℕ) (fit : g.natDegree < rows * h) (powers : ℕ → F[X])
    (baby : ∀ j < h, AdjoinRoot.mk f (powers j) = AdjoinRoot.mk f b ^ j)
    (big : AdjoinRoot.mk f giant = AdjoinRoot.mk f b ^ h) :
    let result := blockHorner f giant (blockPolynomial g powers h) 0 rows
    result.degree < f.degree ∧ AdjoinRoot.mk f result = AdjoinRoot.mk f (g.comp b) := by
  obtain ⟨deg, eval⟩ := blockHorner_spec f giant hm (blockPolynomial g powers h) 0 rows
  refine ⟨deg, ?_⟩
  change AdjoinRoot.mk f (blockHorner f giant _ 0 rows) = _
  have comp : AdjoinRoot.mk f (g.comp b) = aeval (AdjoinRoot.mk f b) g := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, AdjoinRoot.aeval_eq]
  rw [eval, comp, ← blocks_evaluate g (AdjoinRoot.mk f b) h rows fit, big]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [Nat.zero_add, blockPolynomial, map_sum, digit]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul, baby j (Finset.mem_range.mp hj)]
  rfl

end ANTLocal.Ch20.FastFactor
end
