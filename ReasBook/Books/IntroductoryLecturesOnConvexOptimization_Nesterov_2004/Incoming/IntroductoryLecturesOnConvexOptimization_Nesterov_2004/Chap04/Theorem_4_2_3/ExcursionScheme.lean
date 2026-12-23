/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionMapping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing the textbook algorithm from its primal and dual equations
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open scoped Gradient RealInnerProductSpace
open CubicComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x S : ℕ → E}

def mix (k : ℕ) (x s : E) : E :=
  ((k:ℝ)/(k+3)) • x + (3/((k:ℝ)+3)) • inverseRadial s

def weight (k : ℕ) : ℝ := ((k:ℝ)+1)*(k+2)/2

structure Orbit (f : E → ℝ) (x S : ℕ → E) : Prop where
  start : x 0=0
  first : force (hessian f 0) (1/2) (0-x 1) = ∇ f 0
  initial : S 1=0
  next : ∀ k : ℕ, 1 ≤ k →
    force (hessian f (mix k (x k) (S k))) 1 (mix k (x k) (S k)-x (k+1)) =
      ∇ f (mix k (x k) (S k))
  update : ∀ k : ℕ, 1 ≤ k → S (k+1) = S k - (weight k/3) • ∇ f (x (k+1))

theorem orbit_exists [FiniteDimensional ℝ E] (hf : f ∈ C22[1]) (hc : ConvexOn ℝ Set.univ f) :
    ∃ x S, Orbit f x S := by
  let T := modelChoice hf hc (show (0:ℝ)<1 by norm_num)
  let D := modelChoice hf hc (show (0:ℝ)<2 by norm_num)
  let aux : ℕ → E × E := Nat.rec (motive := fun _ => E × E) (T 0,0) fun k p =>
    let y := D (mix (k+1) p.1 p.2)
    (y,p.2 - (weight (k+1)/3) • ∇ f y)
  let state : ℕ → E × E := fun k => if k=0 then (0,0) else aux (k-1)
  have hr := hf.contDiff
  refine ⟨fun i => (state i).1,fun i => (state i).2,
    rfl,model_force T hr 0,rfl,?_,?_⟩
  · intro k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hh := model_force D hr (mix (j+1) (state (j+1)).1 (state (j+1)).2)
    rw [show (2:ℝ)/2=1 by norm_num] at hh
    exact hh
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

def affine (f : E → ℝ) (x : ℕ → E) : ℕ → E →ᵃ[ℝ] ℝ
  | 0 => AffineMap.const ℝ E 0
  | 1 => AffineMap.const ℝ E (f (x 1))
  | k+2 => affine f x (k+1) +
      weight (k+1) • sampledAffineMinorant (x (k+2)) (∇ f (x (k+2))) (f (x (k+2)))

theorem Orbit.difference (r : Orbit f x S) (k : ℕ) (hk : 1 ≤ k) (z w : E) :
    affine f x k z - affine f x k w = -3*⟪S k,z-w⟫ := by
  induction k, hk using Nat.le_induction with
  | base => simp [affine,r.initial]
  | succ i hi ih =>
    have he : affine f x (i+1) = affine f x i +
        weight i • sampledAffineMinorant (x (i+1)) (∇ f (x (i+1))) (f (x (i+1))) := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      rfl
    rw [he,r.update i hi,inner_sub_left,real_inner_smul_left]
    have heq (a b : E →ᵃ[ℝ] ℝ) (r : ℝ) (u : E) : (a + r • b) u = a u + r*b u := rfl
    simp only [heq,sampledAffineMinorant_apply,
      inner_sub_right] at ih ⊢
    linarith only [ih]

theorem Orbit.minimum (r : Orbit f x S) (k : ℕ) (hk : 1 ≤ k) :
    IsMinOn (cubicNewtonEstimatingFunction (affine f x) (6*(1*((1:NNReal):ℝ))) 0 k)
      Set.univ (inverseRadial (S k)) := by
  intro z _
  have hi := cube_tangent (inverseRadial (S k)) z
  have he := r.difference k hk z (inverseRadial (S k))
  have hs : ⟪S k,z-inverseRadial (S k)⟫ =
      ‖inverseRadial (S k)‖ * ⟪inverseRadial (S k),z-inverseRadial (S k)⟫ := by
    rw [← real_inner_smul_left,radial_inverseRadial]
  rw [hs] at he
  simp only [cubicNewtonEstimatingFunction_apply,Set.mem_setOf_eq,sub_zero,NNReal.coe_one]
  linarith only [he,hi]

theorem Orbit.realize [FiniteDimensional ℝ E] (r : Orbit f x S)
    (hf : f ∈ C22[1]) (hc : ConvexOn ℝ Set.univ f) :
    ∃ m : AcceleratedCubicNewtonMethod f 1 0, m.x = x := by
  let T := modelChoice hf hc (show (0:ℝ)<1 by norm_num)
  let D := modelChoice hf hc (show (0:ℝ)<2*↑(1:NNReal) by norm_num)
  have hr := hf.contDiff
  have he : (2:ℝ)*↑(1:NNReal)=2 := by norm_num
  refine ⟨⟨T,D,hf,x,affine f x,fun k => inverseRadial (S k),
    fun k => (k:ℝ)*(k+1)*(k+2)/6,r.start,?_,rfl,by norm_num,r.minimum,?_,?_,?_⟩,rfl⟩
  · exact (chosen T hr hc (by norm_num) 0 (x 1) r.first).symm
  · intro i hi
    apply Eq.symm
    refine chosen D hr hc (by norm_num) _ _ ?_
    rw [he,show (2:ℝ)/2=1 by norm_num]
    exact r.next i hi
  · intro i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rfl
  intro i _
  rw [Nat.cast_add,Nat.cast_one,acceleratedCubicNewtonWeight_def]
  ring

end AcceleratedCubic.Excursion
