/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.ScaledSystem

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic

def regular0 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Triple → V) := ∀ y ∈ rect, ContDiffAt ℝ ω f (0, y)

theorem root0 (b : Bool) : regular0 (fun x => root b x.2.1) := by
  intro y hy
  exact (root_analytic b hy.1).comp (f := fun x : Triple => x.2.1) ((0 : ℝ), y) (by fun_prop)

theorem ct_reg {b : Bool} {J : Triple → Params} (h : regular0 J) :
    regular0 (ct b J) := by
  intro y hy
  have hj := h y hy
  have hr := root0 b y hy
  unfold ct
  fun_prop

theorem pack_reg {b : Bool} {J : Triple → Params} (h : regular0 J)
    {F : Args → ℝ} (hf : regular F b) : regular0 (fun x => F (pack x (ct b J x))) := by
  intro y hy
  let g := fun x => pack x (ct b J x)
  have hc : ContDiffAt ℝ ω g (0, y) := by
    have ht := ct_reg (b := b) h y hy
    unfold g pack
    fun_prop
  have hg : g (0, y) = (0, graph b y) := by simp [g, pack, ct, graph]
  apply ContDiffAt.comp (f := g) (g := F) _ _ hc
  rw [hg]
  exact hf y hy

def BranchOK (b : Bool) (f : Triple → Triple) (ε : ℝ) : Prop :=
  (∀ x, Box ε x → Box ε (f x)) ∧
  (∀ x, Box ε x → if b then 2 / 3 ≤ (f x).2.1
    else x.2.1 / 8 ≤ (f x).2.1 ∧ (f x).2.1 ≤ x.2.1 / 2) ∧
  (∀ x y, Box ε x → Box ε y →
    dist (f x) (f y) ≤ dist x y / 2 ∧ |ratio (f x) - ratio (f y)| ≤ dist x y / 2) ∧
  ∀ x, Box ε x → AnalyticAt ℝ f x

def triple (b : Bool) (A T Z : Triple → ℝ) (x : Triple) : Triple :=
  (x.1 ^ 3 * A x, root b x.2.1 + x.1 ^ 3 * T x, 1 + x.1 ^ 3 * Z x)

theorem shift {A : Triple → ℝ} {ε : ℝ} (h : SmallLip (fun x => x.1 ^ 3 * A x) ε)
    (x : Triple) (hx : Box ε x) : |x.1 ^ 3 * A x| ≤ ε / 6 := by
  have h0 : Box ε (0, x.2) := ⟨by simpa using (abs_nonneg x.1).trans hx.1, hx.2⟩
  have hd : dist x (0, x.2) ≤ ε := by
    rw [Prod.dist_eq, Real.dist_eq, dist_self]
    simpa using max_le hx.1 ((abs_nonneg _).trans hx.1)
  simpa using (h x (0, x.2) hx h0).trans (div_le_div_of_nonneg_right hd (by norm_num : (0 : ℝ) ≤ 6))

theorem perturbed_lip {b : Bool} {T : Triple → ℝ} {ε : ℝ}
    (h : SmallLip (fun x => x.1 ^ 3 * T x) ε)
    {x y : Triple} (hx : Box ε x) (hy : Box ε y) :
    |(root b x.2.1 + x.1 ^ 3 * T x) - (root b y.2.1 + y.1 ^ 3 * T y)| ≤ dist x y / 2 := by
  have hr := root_lip b hx.2.1 hy.2.1
  have he := (dist_iff.mp (le_refl (dist x y))).2.1
  have hu := h x y hx hy
  rw [abs_le] at hr hu ⊢
  exact ⟨by linarith [hr.1, hu.1], by linarith [hr.2, hu.2]⟩

set_option maxHeartbeats 600000 in
theorem uniform_branch {b : Bool} {A T Z D : Triple → ℝ}
    (ha : regular0 A) (ht : regular0 T) (hz : regular0 Z) (hd : regular0 D)
    (he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, Box ε x →
      x.2.1 = (triple b A T Z x).2.1 * (6 * (1 - (triple b A T Z x).2.1) + x.1 ^ 3 * D x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), BranchOK b (triple b A T Z) ε := by
  let W := fun x : Triple => (T x - root b x.2.1 * Z x) / (1 + x.1 ^ 3 * Z x)
  have hw : regular0 W := by
    intro y hy
    have hh := hz y hy
    refine ((ht y hy).sub ((root0 b y hy).mul hh)).div ?_ ?_
    · fun_prop
    · simp
  have hc : regular0 (triple b A T Z) := by
    intro y hy
    have h1 := ha y hy
    have h2 := ht y hy
    have h3 := hz y hy
    have h4 := root0 b y hy
    unfold triple
    fun_prop
  filter_upwards [small_lip ha, small_lip ht, small_lip hz, small_lip hd, small_lip hw, he,
    uniform_box (fun y hy => (hc y hy).eventually (by simp)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hA hT hZ hD hW eq ac hε
  change ε < 1 / 4 at hε
  have valid (x : Triple) (hx : Box ε x) : Box ε (triple b A T Z x) ∧
      (if b then 2 / 3 ≤ (triple b A T Z x).2.1 else
        x.2.1 / 8 ≤ (triple b A T Z x).2.1 ∧ (triple b A T Z x).2.1 ≤ x.2.1 / 2) := by
    have h0 := hx.2.1.1
    have ep := (abs_nonneg _).trans hx.1
    have aa := shift hA x hx
    have ⟨ta, tb⟩ := abs_le.mp (shift hT x hx)
    have ⟨za, zb⟩ := abs_le.mp (shift hZ x hx)
    have ⟨da, db⟩ := abs_le.mp (shift hD x hx)
    obtain ⟨l, u, p, q⟩ := root_bounds hx.2.1
    have hu := eq x hx
    cases b
    · let t := minus x.2.1 + x.1 ^ 3 * T x
      change x.2.1 = t * (6 * (1 - t) + x.1 ^ 3 * D x) at hu
      have tt : -1 / 8 ≤ t ∧ t ≤ 3 / 8 := by unfold t; constructor <;> linarith
      have hc : 2 ≤ 6 * (1 - t) + x.1 ^ 3 * D x ∧ 6 * (1 - t) + x.1 ^ 3 * D x ≤ 8 :=
        ⟨by linarith [tt.2], by linarith [tt.1]⟩
      have tp : 0 ≤ t := by
        by_contra! hh
        exact (not_lt.mpr h0) (hu.trans_lt (mul_neg_of_neg_of_pos hh (by linarith [hc.1])))
      refine ⟨⟨show |x.1 ^ 3 * A x| ≤ ε by linarith, ⟨tp, show t ≤ 9 / 8 by linarith [tt.2]⟩,
        show 1 + x.1 ^ 3 * Z x ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩⟩, ?_⟩
      change x.2.1 / 8 ≤ t ∧ t ≤ x.2.1 / 2
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hc.2 tp],
        by linarith [mul_le_mul_of_nonneg_left hc.1 tp]⟩
    · change Box ε (_, plus x.2.1 + x.1 ^ 3 * T x, _) ∧ (2 : ℝ) / 3 ≤ plus x.2.1 + x.1 ^ 3 * T x
      simp only [Box, Set.mem_Icc]
      exact ⟨⟨by linarith, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith⟩
  have rat (x : Triple) (hx : Box ε x) :
      ratio (triple b A T Z x) = root b x.2.1 + x.1 ^ 3 * W x := by
    have hn : 1 + x.1 ^ 3 * Z x ≠ 0 := by linarith [(abs_le.mp (shift hZ x hx)).1]
    unfold W ratio triple
    dsimp only
    field_simp
    ring
  refine ⟨fun x hx => (valid x hx).1, fun x hx => (valid x hx).2, ?_, fun x hx => (ac x hx).analyticAt⟩
  intro x y hx hy
  rw [dist_iff, rat x hx, rat y hy]
  have hs : dist x y / 6 ≤ dist x y / 2 := by linarith [dist_nonneg (x := x) (y := y)]
  refine ⟨⟨(hA x y hx hy).trans hs, perturbed_lip hT hx hy, ?_⟩, perturbed_lip hW hx hy⟩
  change |1 + x.1 ^ 3 * Z x - (1 + y.1 ^ 3 * Z y)| ≤ _
  rw [add_sub_add_left_eq_sub]
  exact (hZ x y hx hy).trans hs

def evaluate (Z : Args → ℝ) (x : Triple) (v : Params) : Triple :=
  (v.1 * v.2 * x.1 ^ 6, v.2, v.1 + x.1 ^ 3 * Z (pack x v))

theorem scaled_branch {b : Bool} {F G Z : Args → ℝ}
    (hf : regular F b) (hg : regular G b) (hz : regular Z b) :
    ∃ J : Triple → Params, regular0 J ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), BranchOK b (fun x => evaluate Z x (ct b J x)) ε ∧
        ∀ x, Box ε x → equations F G x (ct b J x) := by
  obtain ⟨J, hj, he⟩ := continuation hf hg
  have hJ : regular0 J := hj
  let A := fun x : Triple => (ct b J x).1 * (ct b J x).2 * x.1 ^ 3
  let T := fun x : Triple => (J x).2
  let L := fun x : Triple => (J x).1 + Z (pack x (ct b J x))
  let D := fun x : Triple => G (pack x (ct b J x))
  have ha : regular0 A := by
    intro y hy
    have h := ct_reg (b := b) hJ y hy
    exact (h.fst.mul h.snd).mul (contDiffAt_fst.pow 3)
  have ht : regular0 T := fun y hy => (hj y hy).snd
  have hl : regular0 L := fun y hy => (hj y hy).fst.add (pack_reg hJ hz y hy)
  have hd : regular0 D := pack_reg hJ hg
  have hoo := uniform_branch (b := b) ha ht hl hd
    (he.mono fun _ h x hx => (h x hx).2)
  have eq : (fun x => evaluate Z x (ct b J x)) = triple b A T L := by
    funext x
    unfold evaluate triple A T L ct
    dsimp only
    apply Prod.ext
    · dsimp only; ring
    · apply Prod.ext
      · rfl
      · dsimp only; ring
  rw [← eq] at hoo
  exact ⟨J, hj, hoo.and he⟩

end BFGS.Sextic
