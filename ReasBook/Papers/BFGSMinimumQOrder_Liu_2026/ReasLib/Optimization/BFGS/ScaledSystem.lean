/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.BranchTube

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic
abbrev Args := ℝ × Params × Params

def graph (b : Bool) (y : Params) : Params × Params := (y, 1, root b y.1)
def seed (b : Bool) (x : Triple) : Args := (x.1, graph b x.2)

theorem graph_analytic (b : Bool) {y : Params} (hy : y ∈ rect) :
    ContDiffAt ℝ ω (graph b) y := by
  exact contDiffAt_id.prodMk (contDiffAt_const.prodMk
    ((root_analytic b hy.1).comp y contDiffAt_fst))

theorem graph_compact (b : Bool) : IsCompact (graph b '' rect) :=
  rect_compact.image_of_continuousOn fun _ hy => (graph_analytic b hy).continuousAt.continuousWithinAt

def regular (F : Args → ℝ) (b : Bool) :=
  ∀ y ∈ rect, ContDiffAt ℝ ω F (0, graph b y)

def correction (b : Bool) (F G : Args → ℝ) (w : Args) : Params :=
  (F w, -(w.2.2.2 * G w) / (6 * (1 - w.2.2.2 - root b w.2.1.1)))

def pack (x : Triple) (v : Params) : Args := (x.1, x.2, v)

def ct (b : Bool) (J : Triple → Params) (x : Triple) : Params :=
  (1 + x.1 ^ 3 * (J x).1, root b x.2.1 + x.1 ^ 3 * (J x).2)

def equations (F G : Args → ℝ) (x : Triple) (v : Params) : Prop :=
  v.1 = 1 + x.1 ^ 3 * F (pack x v) ∧
    x.2.1 = v.2 * (6 * (1 - v.2) + x.1 ^ 3 * G (pack x v))

theorem denom_ne (b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    6 * (1 - root b s - root b s) ≠ 0 := by
  intro h
  have e : 12 * root b s - 6 = 0 := by linarith
  have := jacobian b hs
  rw [e, abs_zero] at this
  norm_num at this

theorem corr_analytic {b : Bool} {F G : Args → ℝ} (hf : regular F b) (hg : regular G b)
    {y : Params} (hy : y ∈ rect) :
    ContDiffAt ℝ ω (correction b F G) (0, graph b y) := by
  have hroot : ContDiffAt ℝ ω (fun w : Args => root b w.2.1.1) (0, graph b y) :=
    (root_analytic b hy.1).comp (f := fun w : Args => w.2.1.1) (0, graph b y) (by fun_prop : ContDiffAt ℝ ω (fun w : Args => w.2.1.1) (0, graph b y))
  have ht : ContDiffAt ℝ ω (fun w : Args => w.2.2.2) (0, graph b y) := by fun_prop
  exact (hf y hy).prodMk (((ht.mul (hg y hy)).neg).div
    (contDiffAt_const.mul ((contDiffAt_const.sub ht).sub hroot)) (denom_ne b hy.1))

private theorem convert_eq (b : Bool) {F G : Args → ℝ} {x : Triple} {v : Params}
    (hx : x.2 ∈ rect)
    (he : v = (1, root b x.2.1) + x.1 ^ 3 • correction b F G (pack x v))
    (hn : 6 * (1 - v.2 - root b x.2.1) ≠ 0) : equations F G x v := by
  have h := congrArg Prod.snd he
  change v.2 = root b x.2.1 + x.1 ^ 3 *
    (-(v.2 * G (pack x v)) / (6 * (1 - v.2 - root b x.2.1))) at h
  rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hn] at h
  refine ⟨congrArg Prod.fst he, ?_⟩
  linear_combination -root_eq b hx.1 - h

theorem continuation {b : Bool} {F G : Args → ℝ} (hf : regular F b) (hg : regular G b) :
    ∃ J : Triple → Params, (∀ y ∈ rect, ContDiffAt ℝ ω J (0, y)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, Box ε x → equations F G x (ct b J x) := by
  let H := correction b F G
  let L := fun w : Args => ((0 : Params), - H w)
  have hl (v : Params × Params) (hv : v ∈ graph b '' rect) :
      ContDiffAt ℝ ω L (0, v) := by
    obtain ⟨y, hy, rfl⟩ := hv
    exact contDiffAt_const.prodMk (corr_analytic hf hg hy).neg
  obtain ⟨P, hP⟩ := analytic_lift (graph_compact b) hl
  let Q := fun x : Triple => (x.1, P (seed b x))
  let J := H ∘ Q
  have base (y : Params) (hy : y ∈ rect) : Q (0, y) = (0, graph b y) := by
    exact Prod.ext rfl (hP _ ⟨y, hy, rfl⟩).1
  have sc (y : Params) (hy : y ∈ rect) : ContDiffAt ℝ ω (seed b) (0, y) :=
    contDiffAt_fst.prodMk ((graph_analytic b hy).comp (f := Prod.snd) ((0 : ℝ), y) contDiffAt_snd)
  have qc (y : Params) (hy : y ∈ rect) : ContDiffAt ℝ ω Q (0, y) :=
    contDiffAt_fst.prodMk ((hP _ ⟨y, hy, rfl⟩).2.1.comp (f := seed b) ((0 : ℝ), y) (sc y hy))
  refine ⟨J, ?_, ?_⟩
  · intro y hy
    apply ContDiffAt.comp _ _ (qc y hy)
    rw [base y hy]
    exact corr_analytic hf hg hy
  have near (y : Params) (hy : y ∈ rect) : ∀ᶠ x in 𝓝 ((0 : ℝ), y),
      x.2 ∈ rect → equations F G x (ct b J x) := by
    have rp : ContinuousAt (fun x : Triple => root b x.2.1) (0, y) :=
      ((root_analytic b hy.1).comp (f := fun x : Triple => x.2.1) ((0 : ℝ), y)
        (by fun_prop : ContDiffAt ℝ ω (fun x : Triple => x.2.1) ((0 : ℝ), y))).continuousAt
    have dn : ContinuousAt (fun x : Triple => 6 * (1 - (Q x).2.2.2 - root b x.2.1)) (0, y) := by
      have hh := (qc y hy).continuousAt
      fun_prop
    have hn : 6 * (1 - (Q (0, y)).2.2.2 - root b y.1) ≠ 0 := by
      rw [base y hy]
      exact denom_ne b hy.1
    have hs := (sc y hy).continuousAt.tendsto.eventually (hP _ ⟨y, hy, rfl⟩).2.2
    filter_upwards [hs, dn.eventually_ne hn] with x hx hn'
    intro hx'
    have h0 := congrArg Prod.fst hx
    change (Q x).2.1 + x.1 ^ 3 • (0 : Params) = x.2 at h0
    rw [smul_zero, add_zero] at h0
    have h1 := congrArg Prod.snd hx
    change (Q x).2.2 + x.1 ^ 3 • -J x = (1, root b x.2.1) at h1
    rw [smul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h1
    have e : (Q x).2.2 = ct b J x := h1
    have eq : Q x = pack x (Q x).2.2 := Prod.ext rfl (Prod.ext h0 rfl)
    rw [← e]
    apply convert_eq b hx' _ hn'
    change (Q x).2.2 = (1, root b x.2.1) + x.1 ^ 3 • H (pack x (Q x).2.2)
    rw [← eq]
    exact h1
  filter_upwards [uniform_box near] with ε hε
  exact fun x hx => hε x hx hx.2

end BFGS.Sextic
