/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScheme
import ReasLib.Optimization.Algorithms.Newton.CubicPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the full textbook recursion at any fixed positive time
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open CubicComparison Filter
open scoped Topology Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {x s : ℕ → E} {F : ℕ → E → ℝ} {X S : ℕ → ℕ → E}

theorem Orbit.limits (o : Orbit f x s) (h : JetConvergence F atTop f)
    (hd : ∀ n, F n ∈ C22[1]) (hc : ∀ n, ConvexOn ℝ Set.univ (F n))
    (r : ∀ n, Orbit (F n) (X n) (S n)) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => X n k) atTop (𝓝 (x k)) ∧
    Tendsto (fun n => S n k) atTop (𝓝 (s k)) := by
  have hf := fun n => (hd n).contDiff
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨h.step (ρ:=1/2) (by norm_num) hc hf
      (tendsto_const_nhds (x:=(0:E))) (fun n => (r n).first) o.first,?_⟩
    exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n =>
      (r n).initial.trans o.initial.symm)
  | succ i hi ih =>
    obtain ⟨hx,hs⟩ := ih
    have hy : Tendsto (fun n => mix i (X n i) (S n i)) atTop (𝓝 (mix i (x i) (s i))) := by
      have hv := continuous_inverseRadial.continuousAt.tendsto.comp hs
      exact (hx.const_smul ((i:ℝ)/(i+3))).add (hv.const_smul (3/((i:ℝ)+3)))
    have hu : Tendsto (fun n => X n (i+1)) atTop (𝓝 (x (i+1))) :=
      h.step zero_lt_one hc hf hy (fun n => (r n).next i hi) (o.next i hi)
    refine ⟨hu,?_⟩
    rw [o.update i hi]
    apply (hs.sub ((h.grad hu).const_smul (weight i/3))).congr'
    exact Eventually.of_forall fun n => ((r n).update i hi).symm

theorem Orbit.strict [FiniteDimensional ℝ E]
    (o : Orbit f x s) (h : JetConvergence F atTop f)
    (hd : ∀ n, F n ∈ C22[1]) (hc : ∀ n, ConvexOn ℝ Set.univ (F n))
    {z : E} {c : ℝ} {k : ℕ} (hk : 1 ≤ k) (he : c < f (x k)-f z) :
    ∀ᶠ n in atTop, ∃ m : AcceleratedCubicNewtonMethod (F n) 1 0,
      c < F n (m k)-F n z := by
  choose X S hr using fun n => orbit_exists (hd n) (hc n)
  have hx := (o.limits h hd hc hr k hk).1
  have he' := (h.value hx).sub (h.value (tendsto_const_nhds (x:=z)))
  filter_upwards [he'.eventually_const_lt he] with n hn
  obtain ⟨m,hm⟩ := (hr n).realize (hd n) (hc n)
  refine ⟨m,?_⟩
  rw [hm]
  exact hn

end AcceleratedCubic.Excursion
