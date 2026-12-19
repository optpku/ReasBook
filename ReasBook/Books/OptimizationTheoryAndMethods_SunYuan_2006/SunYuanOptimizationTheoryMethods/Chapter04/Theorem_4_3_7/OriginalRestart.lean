/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7
import Mathlib.Tactic.FinCases

/-! # Why the restart period cannot be arbitrary in Sun–Yuan 4.3.7
An exact two-dimensional example with Hessian diag(1,2) and r = 1. -/

noncomputable section
open Filter Topology

namespace ShortRestart

abbrev V := EuclideanSpace ℝ (Fin 2)
def H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
def f := quadraticObjective H 0 0

lemma symmetric : H.IsSymm := by
  unfold H Matrix.IsSymm
  simp

lemma feq (v : V) : f v = (v 0) ^ 2 / 2 + (v 1) ^ 2 := by
  simp [f, quadraticObjective, dotProduct, Fin.sum_univ_two, H, Matrix.mulVec]
  ring

lemma smooth : ContDiff ℝ 3 f := by
  rw [show f = fun v : V => ((EuclideanSpace.proj 0) v) ^ 2 / 2 +
      ((EuclideanSpace.proj 1) v) ^ 2 from funext feq]
  fun_prop

lemma bounds (x u : V) :
    ‖u‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] ∧
    (iteratedFDeriv ℝ 2 f x) ![u, u] ≤ 2 * ‖u‖ ^ 2 := by
  have h : gradient f = (Matrix.toEuclideanLin H).toContinuousLinearMap := by
    funext v
    simpa [f] using! gradient_quadraticObjective H 0 0 symmetric v
  have h2 : ContDiffAt ℝ 2 f x := (smooth.of_le (by norm_num)).contDiffAt
  rw [← hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt h2]
  rw [hessianQuadraticAt, hessianAt, h, ContinuousLinearMap.fderiv,
    LinearMap.coe_toContinuousLinearMap', EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, H, Matrix.mulVec]
  constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

def X (k : ℕ) : V := !₂[(1 / 3 : ℝ) ^ k, (-1 / 3 : ℝ) ^ k / 2]
def G (k : ℕ) : V := !₂[(1 / 3 : ℝ) ^ k, (-1 / 3 : ℝ) ^ k]

lemma hgrad (k : ℕ) : HasGradientAt f (G k) (X k) := by
  have he : G k = Matrix.toEuclideanLin H (X k) + 0 := by
    ext i
    fin_cases i <;> simp [G, X, H,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    all_goals ring
  rw [he]
  exact hasGradientAt_quadraticObjective H 0 0 symmetric _

lemma update (k : ℕ) : X (k + 1) = X k + (2 / 3 : ℝ) • -G k := by
  ext i
  fin_cases i <;> simp [G, X, pow_succ] <;> ring

lemma line (k : ℕ) : IsExactLineSearchStepOnNonnegativeRay f (X k) (-G k) (2 / 3) := by
  refine ⟨by norm_num, ?_⟩
  intro t _
  change f (X k + (2 / 3 : ℝ) • -G k) ≤ f (X k + t • -G k)
  rw [feq, feq]
  have hs : ((-1 / 3 : ℝ) ^ k) ^ 2 = ((1 / 3 : ℝ) ^ k) ^ 2 := by
    rw [pow_right_comm, pow_right_comm (1 / 3 : ℝ) k]
    norm_num
  have he : f (X k + t • -G k) - f (X k + (2 / 3 : ℝ) • -G k) =
      3 / 2 * ((1 / 3 : ℝ) ^ k) ^ 2 * (t - 2 / 3) ^ 2 := by
    rw [feq, feq]
    simp [G, X] at hs ⊢
    linear_combination (t - 1 / 2) ^ 2 * hs - (1 / 36) * hs
  rw [feq, feq] at he
  apply sub_nonneg.mp
  rw [he]
  positivity

def run : ConjugateGradientRun V f where
  x0 := X 0
  x := X
  g := G
  d := fun k => -G k
  α := fun _ => 2 / 3
  x_zero := rfl
  hasGradientAt := hgrad

lemma nz (k : ℕ) : G k ≠ 0 := by
  intro he
  have h : (1 / 3 : ℝ) ^ k = 0 := congrArg (fun v : V => v 0) he
  exact (by positivity : (0 : ℝ) < (1 / 3 : ℝ) ^ k).ne' h

lemma source (w : ℝ) : run.HasSourceRestartRateAssumptions 1 w := by
  refine ⟨⟨smooth, ⟨1, zero_lt_one, ?_⟩, ⟨2, by norm_num, ?_⟩⟩,
    ⟨zero_lt_one, ?_, fun k _ => line k, fun k _ => update k, fun _ => rfl, ?_, ?_⟩⟩
  · intro x _ u
    simpa using (bounds x u).1
  · intro x _ u
    exact (bounds x u).2
  · exact fun k h => (nz k h).elim
  · exact fun k _ _ h => (h (one_dvd _)).elim
  · exact fun k _ _ h => (h (one_dvd _)).elim

lemma shift (k : ℕ) : X (k + 2) = (1 / 9 : ℝ) • X k := by
  ext i
  fin_cases i <;> simp [X, pow_add] <;> ring

lemma tends : Tendsto X atTop (𝓝 0) := by
  have he : ∀ k, ‖X k‖ ^ 2 = 5 / 4 * ((1 / 3 : ℝ) ^ k) ^ 2 := by
    intro k
    have h : ((-1 / 3 : ℝ) ^ k) ^ 2 = ((1 / 3 : ℝ) ^ k) ^ 2 := by
      rw [pow_right_comm, pow_right_comm (1 / 3 : ℝ) k]
      norm_num
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [X] at h ⊢
    linear_combination (1 / 4) * h
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k => ‖X k‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [he]
    simpa using ((h0.pow 2).const_mul (5 / 4))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using h1.sqrt

open Asymptotics

local notation "Point" => V

/-- Specialization of the three original fields to a two-dimensional window. -/
structure RestartLocalBaseOwnerSiteCoreData
    (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    (xStar : Point)
    (s : Fin r) where
  noSplit :
    (_hStationary : IsStationaryPoint f xStar) →
    (_hTendsto : Tendsto method.x Filter.atTop (nhds xStar)) →
    ∀ {m : ℝ},
      0 < m →
      HasHessianLowerBoundOn Set.univ f m →
      1 ≤ 2 →
      2 ≤ r - s →
        (fun j : ℕ ↦ method.x (j * r + (s + 2)) - xStar) =o[Filter.atTop]
          (fun j : ℕ ↦ (dist (method.x (j * r + s)) xStar ^ (2 : ℕ) : ℝ))
  splitReferenceMem :
    ∀ k : ℕ,
      k % r = s →
        0 < r - s →
          r - s < 2 →
            xStar ∈
              conjugateDirectionSearchSpace
                (method.x (k + (r - s)))
                (fun i ↦ method.d (k + (r - s + i)))
                (2 - (r - s) - 1)
  splitSuffixOrth :
    ∀ k : ℕ,
      k % r = s →
        0 < r - s →
          r - s < 2 →
            ∀ i : Fin (2 - (r - s)),
              inner ℝ (method.g (k + 2)) (method.d (k + (r - s + i))) = 0

/-- The old auxiliary demanded this package for every residue. -/
def RestartClaim : Prop :=
  ∀ (f : Point → ℝ)
    (method : ConjugateGradientRun Point f)
    (r : ℕ)
    {xStar : Point}
    (_hStationary : IsStationaryPoint f xStar)
    (_hTendsto : Tendsto method.x Filter.atTop (nhds xStar))
    (_hNoZero : ∀ t : ℕ, method.g t ≠ 0)
    (_hBaseDirectionEqNegSq :
      ∀ t : ℕ,
        inner ℝ (method.g t) (method.d t) = -‖method.g t‖ ^ (2 : ℕ))
    (_hWindowExactLineSearch :
      ∀ k i : ℕ, i < 2 →
        IsExactLineSearchStepOnNonnegativeRay
          f
          (method.x (k + i))
          (method.d (k + i))
          (method.α (k + i)))
    (_hWindowUpdate :
      ∀ k i : ℕ, i < 2 →
        method.x (k + (i + 1)) =
          method.x (k + i) +
            method.α (k + i) • method.d (k + i))
    (_hWindowCandidateInnerEqNegSq :
      ∀ k i : ℕ, i + 1 < 2 →
        dotProduct
            (restartFRCandidateDirection
              (method.g (k + i))
              (method.g (k + (i + 1)))
              (method.d (k + i)))
            (method.g (k + (i + 1))) =
          -‖method.g (k + (i + 1))‖ ^ (2 : ℕ))
    (_hResidualWindowMem :
      ∀ k : ℕ,
        method.x (k + 2) ∈
          conjugateDirectionSearchSpace
            (method.x k)
            (fun i ↦ method.d (k + i))
            (2 - 1))
    (_hStepsPos : 1 ≤ 2)
    (s : Fin r)
    (_hC2 : ContDiff ℝ 2 f)
    {m : ℝ}
    (_hm : 0 < m)
    (_hLower : HasHessianLowerBoundOn Set.univ f m)
    (_hGpos : (hessianMatrixAt f xStar).PosDef)
    (_hWindowNextOrth :
      ∀ k i : ℕ, i < 2 →
        inner ℝ (method.g (k + (i + 1))) (method.d (k + i)) = 0)
    (_hSplitEndpointMem :
      ∀ k : ℕ,
        k % r = s →
          0 < r - s →
            r - s < 2 →
              method.x (k + 2) ∈
                conjugateDirectionSearchSpace
                  (method.x (k + (r - s)))
                  (fun i ↦ method.d (k + (r - s + i)))
                  (2 - (r - s) - 1)),
    Nonempty (RestartLocalBaseOwnerSiteCoreData f method r xStar s)

lemma orth (k : ℕ) : inner ℝ (G (k+1)) (-G k) = 0 := by
  have hs : ((-1 / 3 : ℝ) ^ k) ^ 2 = ((1 / 3 : ℝ) ^ k) ^ 2 := by
    rw [pow_right_comm, pow_right_comm (1 / 3 : ℝ) k]
    norm_num
  simp [G, PiLp.inner_apply, Fin.sum_univ_two, pow_succ]
  simp at hs
  linear_combination hs / 3

lemma candidate (k : ℕ) :
    dotProduct (restartFRCandidateDirection (G k) (G (k+1)) (-G k)) (G (k+1)) =
      -‖G (k+1)‖ ^ 2 := by
  have ht : inner ℝ (G (k+1))
      (restartFRCandidateDirection (G k) (G (k+1)) (-G k)) = -‖G (k+1)‖ ^ 2 := by
    rw [restartFRCandidateDirection, inner_add_right, inner_smul_right, orth,
      inner_neg_right, real_inner_self_eq_norm_sq, mul_zero, add_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at ht
  simpa only [star_trivial] using ht

open scoped Matrix.Norms.L2Operator in
lemma hess : (hessianMatrixAt f 0).PosDef := by
  have h : gradient f = (Matrix.toEuclideanLin H).toContinuousLinearMap := by
    funext v
    simpa [f] using! gradient_quadraticObjective H 0 0 symmetric v
  rw [hessianMatrixAt, hessianAt, h, ContinuousLinearMap.fderiv]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) H)).PosDef
  rw [StarAlgEquiv.symm_apply_apply]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem not_restartLocalBaseOwnerSiteCoreData : ¬ RestartClaim := by
  intro h
  have hz : IsStationaryPoint f 0 := by
    rw [isStationaryPoint_iff]
    refine ⟨?_, smooth.differentiable (by norm_num) 0⟩
    simpa [f] using! gradient_quadraticObjective H 0 0 symmetric 0
  obtain ⟨hh⟩ := h f run 1 hz tends nz (by
    intro k
    exact (inner_neg_right (𝕜 := ℝ) (G k) (G k)).trans
      (congrArg Neg.neg (real_inner_self_eq_norm_sq _))) (fun k i _ => line (k+i))
    (fun k i _ => by rw [← Nat.add_assoc]; exact update (k+i))
    (fun k i _ => by rw [← Nat.add_assoc]; exact candidate (k+i)) (by
      intro k
      rw [mem_conjugateDirectionSearchSpace_iff]
      refine ⟨fun _ => 2/3, ?_⟩
      change X (k+2) = X k + ∑ j : Fin 2, (2 / 3 : ℝ) • -G (k+j)
      rw [Fin.sum_univ_two, show k+2=k+1+1 by omega, update (k+1), update k, add_assoc]
      rfl) (by decide) 0 (smooth.of_le (by norm_num)) zero_lt_one
    (fun x _ u => by simpa using (bounds x u).1) hess
    (fun k i _ => by rw [← Nat.add_assoc]; exact orth (k+i)) (by
      intro k _ _ _
      rw [mem_conjugateDirectionSearchSpace_iff]
      refine ⟨fun _ => 2/3, ?_⟩
      change X (k+2) = X (k+1) + ∑ j : Fin 1, (2/3 : ℝ) • -G (k+(1+j))
      rw [Fin.sum_univ_one]
      exact update (k+1))
  have hbad := hh.splitReferenceMem 0 rfl (by decide) (by decide)
  rw [mem_conjugateDirectionSearchSpace_iff] at hbad
  obtain ⟨b, he⟩ := hbad
  change (0 : V) = X 1 + ∑ j : Fin 1, b j • -G (1+j) at he
  rw [Fin.sum_univ_one] at he
  have h0 := congrArg (fun z : V => z 0) he
  have h1 := congrArg (fun z : V => z 1) he
  norm_num [X, G] at h0 h1
  linarith

end ShortRestart
