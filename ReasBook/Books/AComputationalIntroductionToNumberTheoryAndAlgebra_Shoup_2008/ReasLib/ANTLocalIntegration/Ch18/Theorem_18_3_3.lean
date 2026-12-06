/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPCertified
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_3_1
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.Ring
@[expose] public section
open ANTLocal.Computation Matrix
namespace ANTLocal.Ch18
noncomputable def rowAction {F : Type*} [Field F] {ell : ℕ}
    (A : Matrix (Fin ell) (Fin ell) F) : Module.End F (Fin ell → F) where
  toFun b j := ∑ i, b i*A i j
  map_add' := by
    intro u v
    funext j
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext j
    simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem coordinate_projection_symmetry {F : Type*} [Field F] {ell : ℕ}
    (A : Matrix (Fin ell) (Fin ell) F) (b w : Fin ell → F) (n : ℕ) :
    ((rowAction A)^n) b=(fun j ↦ ∑ i, b i*(A^n) i j) ∧
      (∑ j, (((rowAction A)^n) b) j*w j)=
        ∑ j, (((rowAction A.transpose)^n) w) j*b j := by
  have aux (M : Matrix (Fin ell) (Fin ell) F) (v : Fin ell → F) (k : ℕ) :
      ((rowAction M)^k) v = v ᵥ* (M^k) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (rowAction M), Module.End.mul_apply, ih]
      change (v ᵥ* (M^n)) ᵥ* M = v ᵥ* (M^(n+1))
      rw [Matrix.vecMul_vecMul, pow_succ]
  refine ⟨aux A b n, ?_⟩
  rw [aux A b n, aux A.transpose w n, ← Matrix.transpose_pow]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring
theorem minpoly_expected_linear_input_cost {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell M : ℕ) (s : ℕ → Fin ell → F), 0 < ell → 0 < M →
        sequenceMinpoly (F := F) s ≠ 0 → (sequenceMinpoly (F := F) s).natDegree ≤ M →
        LinearIndependent F (fun i : Fin (sequenceMinpoly (F := F) s).natDegree ↦ s i.val) →
        RandomFieldRAM.LasVegasWithin code
          ⟨[ell,M,Fintype.card F],
            (List.ofFn fun i : Fin (2*M) ↦ List.ofFn (s i.val)).flatten⟩
          (fun out ↦ out.naturals=[] ∧ out.fields=polynomialCoefficients (sequenceMinpoly (F := F) s))
          (C*M*ell) (C*M*ell) := by
  refine ⟨MPReal.fullTape,4096,by decide,?_⟩
  intro ell M seq he hm hn hb hi
  exact MPReal.fullTape_correct ell M seq he hm hn hb hi
end ANTLocal.Ch18
