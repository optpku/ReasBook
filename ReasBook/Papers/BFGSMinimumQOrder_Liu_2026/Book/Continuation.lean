/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.TwoSteps
import Book.GradientInverse

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic

/-- Recover an exact pair of steps from coefficients satisfying the two scaled
equations. All quantities in this predicate are local to one pair. -/
def Reconstruct (P : ℝ → ℝ → Space 2) (C : ℝ) (x u : Triple) : Prop :=
  x.1 ≠ 0 → 0 < u.2.1 → u.1 ≠ 0 ∧
    ∃ q, Link C x.1 u.2.1 u.2.2 u.1 x.2.1 x.2.2 (P x.1 u.2.1) q (P u.1 x.2.1)

/-- Polynomial-specific step before analytic continuation. Here F, G and Z
denote coefficients of a³ in c, the normalized second equation, and z-c. -/
structure Coefficients where
  F : Args → ℝ
  G : Args → ℝ
  Z : Args → ℝ
  P : ℝ → ℝ → Space 2
  C : ℝ
  regF : ∀ b, regular F b
  regG : ∀ b, regular G b
  regZ : ∀ b, regular Z b
  recover : ∀ b, ∀ y ∈ rect, ∀ᶠ w in 𝓝 ((0 : ℝ), graph b y),
    equations F G (w.1, w.2.1) w.2.2 →
    Reconstruct P C (w.1, w.2.1) (evaluate Z (w.1, w.2.1) w.2.2)

theorem Coefficients.curve (D : Coefficients) (b : Bool) :
    ∃ f : Triple → Triple, (∀ y ∈ rect, f (0, y) = (0, root b y.1, 1)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), BranchOK b f ε ∧ ∀ x, Box ε x → Reconstruct D.P D.C x (f x) := by
  obtain ⟨J, hj, hs⟩ := scaled_branch (D.regF b) (D.regG b) (D.regZ b)
  let g := fun x => pack x (ct b J x)
  have he (y : Params) : g (0, y) = (0, graph b y) := by simp [g, pack, ct, graph]
  have hc (y : Params) (hy : y ∈ rect) : ContinuousAt g (0, y) := by
    have h := (ct_reg (b := b) hj y hy).continuousAt
    unfold g pack
    exact continuousAt_fst.prodMk_nhds (continuousAt_snd.prodMk_nhds h)
  have near (y : Params) (hy : y ∈ rect) : ∀ᶠ x in 𝓝 ((0 : ℝ), y),
      equations D.F D.G x (ct b J x) → Reconstruct D.P D.C x (evaluate D.Z x (ct b J x)) := by
    have hv := hc y hy
    unfold ContinuousAt at hv
    rw [he] at hv
    exact hv.eventually (D.recover b y hy)
  refine ⟨fun x => evaluate D.Z x (ct b J x), fun y _ => by simp [evaluate, ct], ?_⟩
  filter_upwards [hs, uniform_box near] with ε hε h
  exact ⟨hε.1, fun x hx => h x hx (hε.2 x hx)⟩

theorem lemma8_of_coefficients (D : Coefficients) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ B : InverseData ε,
      (∀ b, ∀ y ∈ rect, B.f b (0, y) = (0, root b y.1, 1)) ∧
      (∀ b x, Box ε x → AnalyticAt ℝ (B.f b) x) := by
  choose f he h using D.curve
  filter_upwards [h true, h false] with ε hp hn
  have both (b : Bool) : BranchOK b (f b) ε ∧
      ∀ x, Box ε x → Reconstruct D.P D.C x (f b x) := by cases b <;> assumption
  let B : Branches ε := {
    f := f
    into := fun b => (both b).1.1
    large := fun x hx => hp.1.2.1 x hx
    small := fun x hx => hn.1.2.1 x hx
    lip := fun b => (both b).1.2.2.1 }
  have recover : ∀ (b : Bool) (a t' z' : ℝ), Box ε (a, t', z') →
      ∀ a' t z, B.f b (a, t', z') = (a', t, z) → a ≠ 0 → 0 < t →
      a' ≠ 0 ∧ ∃ q, Link D.C a t z a' t' z' (D.P a t) q (D.P a' t') := by
    intro b a t' z' hx a' t z eq
    have ht : Reconstruct D.P D.C (a, t', z') (B.f b (a, t', z')) := (both b).2 _ hx
    rw [eq] at ht
    exact ht
  exact ⟨⟨B, D.C, D.P, recover⟩, he, fun b => (both b).1.2.2.2⟩

theorem local_of_coefficients (D : Coefficients) : LocalBranches := by
  intro R hr
  have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hr' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hr))
  obtain ⟨ε, hb, h0, h1, h2⟩ := ((lemma8_of_coefficients D).and (hi.and (hs.and hr'))).exists
  exact ⟨ε, h0, h1.le, by linarith, ⟨hb.choose⟩⟩

end BFGS.Sextic
