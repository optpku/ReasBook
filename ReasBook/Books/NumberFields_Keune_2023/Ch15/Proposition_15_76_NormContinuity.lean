/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Definition_15_71
public import NumberFields_Keune_2023.Ch14.Lemma_14_13
public import NumberFields_Keune_2023.Ch20.Lemma_20_40
public import Mathlib.Topology.Instances.Matrix

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFLocal
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
/-- This extension need not be Galois. Use the determinant, not a
product over local automorphisms. -/
lemma norm_cont (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)] :
    Continuous (Algebra.norm (p.adicCompletion K) : q.adicCompletion L →* p.adicCompletion K) := by
  letI := HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  letI := HeightOneSpectrum.finiteDimensional_of_dense_global_image (K := K)
    (E := p.adicCompletion K) (q.denseRange_algebraMap L)
  let b := Module.finBasis (p.adicCompletion K) (q.adicCompletion L)
  have h := (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional
  change Continuous (fun x : q.adicCompletion L => Algebra.norm (p.adicCompletion K) x)
  simp_rw [Algebra.norm_eq_matrix_det b]
  exact h.matrix_det

lemma close_in_kernel (p : HeightOneSpectrum (𝓞 K))
    {θ : (p.adicCompletion K)ˣ →* Gal(L/K)} {t : ℕ} (ht : 0 < t)
    (h : localRayUnits p t ≤ θ.ker) (x y : (p.adicCompletion K)ˣ)
    (hy : y.val ∈ closeSet p t x) : θ y = θ x := by
  apply div_eq_one.mp
  rw [← map_div]
  apply h
  rw [mem_localRayUnits_iff_of_pos p ht,Units.val_div_eq_div_val]
  exact hy.2

end NumberField.NFLocal
