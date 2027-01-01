/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Polynomial

open Filter Topology
noncomputable section
namespace BFGS.Sextic.Poly

variable (P : Inverse) (j : Bool) (y : Params)
theorem An : ContinuousAt (A₀ P) (center j y) :=
  length_continuous.continuousAt.comp (f := pe P) (pe_reg P j y).continuousAt

theorem Bn : ContinuousAt (B₀ P) (center j y) :=
  length_continuous.continuousAt.comp (f := po P) (po_reg P j y).continuousAt

theorem norm_cont {g h k : Args → ℝ} {p : Args → Params} {x : Args}
    (hg : ContinuousAt g x) (hh : ContinuousAt h x) (hk : ContinuousAt k x)
    (hp : ContinuousAt p x) : ContinuousAt (fun w => normCoeff (g w) (h w) (k w) (p w)) x := by
  unfold normCoeff
  have ht := length_continuous.continuousAt.comp (f := p) hp
  exact ((hh.mul (hp.fst.add continuousAt_const)).add (hg.mul (hk.pow 2))).div
    (ht.add continuousAt_const) (by change length (p x) + 1 ≠ 0; unfold length; positivity)

def total (w : Args) := |errA P w| + |errB P w|

theorem total_cont : ContinuousAt (total P) (center j y) := by
  have ca := (a_reg j y).continuousAt
  have cc := (c_reg j y).continuousAt
  have ct' := (t_reg j y).continuousAt
  have cw := (W_reg P j y).continuousAt
  have cu := (u_reg j y).continuousAt
  have hA := An P j y
  have hB := Bn P j y
  have hC : ContinuousAt (C₀ P) (center j y) :=
    length_continuous.continuousAt.comp (f := pn P) (pn_reg P j y).continuousAt
  have hE : ContinuousAt (A₃ P) (center j y) :=
    norm_cont ca (X_reg P j y).continuousAt.neg (Vy_reg P j y).continuousAt
      (pe_reg P j y).continuousAt
  have hO : ContinuousAt (B₃ P) (center j y) :=
    norm_cont ca (M_reg P j y).continuousAt (ca.mul (L_reg P j y).continuousAt)
      ((po_reg P j y).continuousAt.snd.prodMk_nhds (po_reg P j y).continuousAt.fst)
  have hN : ContinuousAt (C₃ P) (center j y) :=
    norm_cont ca ((((cc.pow 3).neg.mul (ct'.pow 3)).mul (ca.pow 15)).mul cw)
      ((((cc.pow 2).mul (ct'.pow 2)).mul (ca.pow 10)).mul cu |>.sub
        ((((cc.pow 3).mul (ct'.pow 3)).mul (ca.pow 16)).mul (B_reg P j y).continuousAt))
      (pn_reg P j y).continuousAt
  have hd := (d₃_reg j y).continuousAt
  have hf := (F_reg P j y).continuousAt
  have ha : ContinuousAt (errA P) (center j y) :=
    ((hd.mul hB |>.add hO).sub (hE.mul (((hA.pow 2).add hA).add continuousAt_const)))
  have hb : ContinuousAt (errB P) (center j y) :=
    (((hf.mul hC |>.add hN).sub (((hd.mul hB).add hO).mul (hA.pow 3))).sub
      (hE.mul (((hA.pow 2).add hA).add continuousAt_const)))
  exact ha.abs.add hb.abs

theorem exists_bound : ∃ K : ℝ, 0 < K ∧ ∀ j y, y ∈ rect → total P (center j y) < K := by
  have aux (s : Bool) : ∃ k : ℝ, ∀ y ∈ rect, total P (center s y) ≤ k := by
    have hc : ContinuousOn (fun y => total P (center s y)) rect := by
      intro w hw
      have h : ContinuousAt (center s) w :=
        continuousAt_const.prodMk_nhds (graph_analytic s hw).continuousAt
      exact ((total_cont P s w).comp (f := center s) h).continuousWithinAt
    exact (rect_compact.image_of_continuousOn hc).bddAbove.imp
      (fun _ hk y hy => hk ⟨y, hy, rfl⟩)
  obtain ⟨p, hp⟩ := aux true
  obtain ⟨q, hq⟩ := aux false
  refine ⟨max 0 (max p q) + 1, by positivity, ?_⟩
  rintro (_|_) w hw
  · exact (hq w hw).trans_lt ((le_max_of_le_right (le_max_right p q)).trans_lt
      (lt_add_one _))
  · exact (hp w hw).trans_lt ((le_max_of_le_right (le_max_left p q)).trans_lt
      (lt_add_one _))
structure Region (K : ℝ) (w : Args) : Prop where
  e : P.GoodAt (argE w)
  o : P.GoodAt (argO w)
  r : P.GoodAt (argN w)
  denom : den w ≠ 0
  cc : 0 < c w
  dd : 0 < d w
  dd' : 0 < D w
  transv : t w * a w ^ 5 * d w * z w ≠ 1
  lower : 3 / 4 ≤ A₀ P w
  upper : A₀ P w ≤ 2
  r1 : 1 ≤ 2 * A₀ P w ^ 3
  r2 : 1 ≤ 2 * d w * B₀ P w * A₀ P w ^ 3
  bounded : total P w < K
  radius : 8 * K * (|a w| *A₀ P w) ^ 3 ≤ 1 / 2

theorem near {K : ℝ} (hk : total P (center j y) < K) :
    ∀ᶠ w in 𝓝 (center j y), Region P K w := by
  have he := (argE_reg j y).continuousAt.tendsto
  have ho := (argO_reg j y).continuousAt.tendsto
  have hr := (argN_reg j y).continuousAt.tendsto
  rw [argE_zero] at he
  rw [argO_zero] at ho
  rw [argN_zero] at hr
  have hA := An P j y
  have hB := Bn P j y
  have ha := (a_reg j y).continuousAt
  have hd := (d_reg j y).continuousAt
  have ht := (((t_reg j y).continuousAt.mul (ha.pow 5)).mul hd).mul (z_reg j y).continuousAt
  have hf : ContinuousAt (fun w => 8 * K * (|a w| * A₀ P w) ^ 3) (center j y) :=
    continuousAt_const.mul ((ha.abs.mul hA).pow 3)
  have h1 : ContinuousAt (fun w => 2 * A₀ P w ^ 3) (center j y) :=
    continuousAt_const.mul (hA.pow 3)
  have h2 : ContinuousAt (fun w => 2 * d w * B₀ P w * A₀ P w ^ 3) (center j y) :=
    ((continuousAt_const.mul hd).mul hB).mul (hA.pow 3)
  filter_upwards [he.eventually (P.good even_axis), ho.eventually (P.good odd_axis),
    hr.eventually (P.good even_axis),
    (den_reg j y).continuousAt.eventually_ne (show den (center j y) ≠ 0 by simp),
    (c_reg j y).continuousAt.eventually_const_lt (show 0 < c (center j y) by simp),
    hd.eventually_const_lt (show 0 < d (center j y) by simp),
    (D_reg j y).continuousAt.eventually_const_lt (show 0 < D (center j y) by simp),
    ht.eventually_ne (show t (center j y) * a (center j y) ^ 5 * d (center j y) * z (center j y) ≠ 1 by simp),
    hA.eventually_const_le (show 3 / 4 < A₀ P (center j y) by rw [A₀_zero]; norm_num),
    hA.eventually_le_const (show A₀ P (center j y) < 2 by rw [A₀_zero]; norm_num),
    h1.eventually_const_le (show 1 < 2 * A₀ P (center j y) ^ 3 by rw [A₀_zero]; norm_num),
    h2.eventually_const_le (show 1 < 2 * d (center j y) * B₀ P (center j y) * A₀ P (center j y) ^ 3 by
      rw [d_zero, B₀_zero, A₀_zero]; norm_num),
    (total_cont P j y).eventually_lt_const hk, hf.eventually_le_const
      (show 8 * K * (|a (center j y)| *A₀ P (center j y)) ^ 3 < 1 / 2 by rw [a_zero]; norm_num)]
      with w e o r den0 c0 d0 D0 trs l u p q b s
  exact ⟨e, o, r, den0, c0, d0, D0, trs, l, u, p, q, b, s⟩
end BFGS.Sextic.Poly
