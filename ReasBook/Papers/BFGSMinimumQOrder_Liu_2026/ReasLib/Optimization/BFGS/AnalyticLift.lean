/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A single analytic inverse on a neighborhood of a compact set of fixed
points with identity derivative. -/
theorem compact_inverse {f : V → V} {K : Set V} (hk : IsCompact K)
    (he : ∀ x ∈ K, f x = x) (ha : ∀ x ∈ K, ContDiffAt ℝ ω f x)
    (hd : ∀ x ∈ K, HasFDerivAt f (ContinuousLinearMap.id ℝ V) x) :
    ∃ P : V → V, ∀ x ∈ K, P x = x ∧ ContDiffAt ℝ ω P x ∧
      (∀ᶠ y in 𝓝 x, f (P y) = y) := by
  let L := ContinuousLinearEquiv.refl ℝ V
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs (x : V) (hx : x ∈ K) : HasStrictFDerivAt f (L : V →L[ℝ] V) x :=
    (ha x hx).hasStrictFDerivAt' (hd x hx) hn
  have inj : Set.InjOn f K := by
    intro x hx y hy eq
    rwa [he x hx, he y hy] at eq
  have loc (x : V) (hx : x ∈ K) : ∃ u ∈ 𝓝 x, Set.InjOn f u := by
    let e := (hs x hx).toOpenPartialHomeomorph f
    exact ⟨e.source, e.open_source.mem_nhds (hs x hx).mem_toOpenPartialHomeomorph_source, e.injOn⟩
  obtain ⟨U, ho, hu, hi⟩ := inj.exists_isOpen_superset hk (fun x hx => (ha x hx).continuousAt) loc
  let P := Function.invFunOn f U
  refine ⟨P, ?_⟩
  intro x hx
  have hleft : ∀ᶠ y in 𝓝 x, P (f y) = y :=
    (ho.eventually_mem (hu hx)).mono (fun _ hy => hi.leftInvOn_invFunOn hy)
  have hp := (hs x hx).localInverse_unique hleft
  have hc : ContDiffAt ℝ ω P (f x) :=
    ((ha x hx).to_localInverse (f' := L) (hd x hx) hn).congr_of_eventuallyEq hp
  have hr : ∀ᶠ y in 𝓝 (f x), f (P y) = y := by
    filter_upwards [hp, (hs x hx).eventually_right_inverse] with y h1 h2
    rwa [h1]
  have heq := hleft.self_of_nhds
  rw [he x hx] at heq hc hr
  exact ⟨heq, hc, hr⟩

def liftMap (F : ℝ × V → V) (x : ℝ × V) : ℝ × V :=
  (x.1, x.2 + x.1 ^ 3 • F x)

omit [CompleteSpace V] in
theorem lift_deriv {F : ℝ × V → V} {y : V} (h : ContDiffAt ℝ ω F (0, y)) :
    HasFDerivAt (liftMap F) (ContinuousLinearMap.id ℝ _) (0, y) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), y))
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), y))
  have hf := (h.differentiableAt (by simp)).hasFDerivAt
  apply (h1.prodMk (h2.add ((h1.pow 3).smul hf))).congr_fderiv
  ext v <;> norm_num

theorem analytic_lift {F : ℝ × V → V} {K : Set V} (hk : IsCompact K)
    (ha : ∀ y ∈ K, ContDiffAt ℝ ω F (0, y)) :
    ∃ P : ℝ × V → V, ∀ y ∈ K, P (0, y) = y ∧ ContDiffAt ℝ ω P (0, y) ∧
      (∀ᶠ x in 𝓝 ((0 : ℝ), y), P x + x.1 ^ 3 • F (x.1, P x) = x.2) := by
  let K' := (fun y : V => ((0 : ℝ), y)) '' K
  have hc : IsCompact K' := hk.image (by fun_prop)
  have h (x : ℝ × V) (hx : x ∈ K') : ContDiffAt ℝ ω (liftMap F) x := by
    obtain ⟨y, hy, rfl⟩ := hx
    have := ha y hy
    unfold liftMap
    fun_prop
  have hd (x : ℝ × V) (hx : x ∈ K') :
      HasFDerivAt (liftMap F) (ContinuousLinearMap.id ℝ _) x := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact lift_deriv (ha y hy)
  have he (x : ℝ × V) (hx : x ∈ K') : liftMap F x = x := by
    obtain ⟨y, hy, rfl⟩ := hx
    simp [liftMap]
  obtain ⟨Q, hq⟩ := compact_inverse hc he h hd
  refine ⟨fun x => (Q x).2, ?_⟩
  intro y hy
  obtain ⟨a, b, c⟩ := hq _ ⟨y, hy, rfl⟩
  refine ⟨congrArg Prod.snd a, b.snd, ?_⟩
  filter_upwards [c] with x hx
  have e : (Q x).1 = x.1 := by have g := congrArg Prod.fst hx; exact g
  have e' : (Q x).2 + (Q x).1 ^ 3 • F (Q x) = x.2 := congrArg Prod.snd hx
  rw [← e]
  exact e'

end BFGS.Sextic
