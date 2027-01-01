/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.PairError
open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic.Poly

/- At w = (a,(u,v),(c,t)), u and v are the next t and z. The symbols
n and b are the next even and current odd gradient coordinates. A subscript
3 denotes a coefficient after removing the cubic power of a. -/

variable (P : Inverse)
def a (w : Args) : ℝ :=
  w.1
def u (w : Args) : ℝ :=
  w.2.1.1
def v (w : Args) : ℝ :=
  w.2.1.2
def c (w : Args) : ℝ :=
  w.2.2.1
def t (w : Args) : ℝ :=
  w.2.2.2
def n (w : Args) : ℝ :=
  (c w) * (t w) * (a w) ^ 6
def den (w : Args) : ℝ :=
  1 - (u w) * (v w) * (n w) ^ 5
def D₃ (w : Args) : ℝ :=
  ((u w) * (v w) * (c w) ^ 5 * (t w) ^ 5 * (a w) ^ 27 - (c w) ^ 2 * (t w) * (u w) * (a w) ^ 7) / (den w)
def D (w : Args) : ℝ :=
  1 + (a w) ^ 3 * (D₃ w)
def d₃ (w : Args) : ℝ :=
  (D₃ w) + (c w) ^ 3 * (t w) ^ 2 * (u w) * (a w) ^ 12
def d (w : Args) : ℝ :=
  1 + (a w) ^ 3 * (d₃ w)
def z₃ (w : Args) : ℝ :=
  (c w) * ((v w) * (t w) * (D w) * (n w) ^ 2 - (d₃ w)) / (d w)
def z (w : Args) : ℝ :=
  (c w) + (a w) ^ 3 * (z₃ w)
def b (w : Args) : ℝ :=
  (t w) * (a w) ^ 3 * (d w)

def argE (w : Args) : Triple :=
  evenArg (a w) (t w)
def argO (w : Args) : Triple :=
  oddArg (a w) (z w) (b w)
def argN (w : Args) : Triple :=
  evenArg (n w) (u w)
def pe (w : Args) : Params :=
  P.f (argE w)
def po (w : Args) : Params :=
  P.f (argO w)
def pn (w : Args) : Params :=
  P.f (argN w)
def re (w : Args) : Params :=
  P.rem (argE w)
def ro (w : Args) : Params :=
  P.rem (argO w)
def rn (w : Args) : Params :=
  P.rem (argN w)
def X (w : Args) : ℝ :=
  (re P w).1
def Y (w : Args) : ℝ :=
  (re P w).2
def U (w : Args) : ℝ :=
  (ro P w).1
def V (w : Args) : ℝ :=
  (ro P w).2
def W (w : Args) : ℝ :=
  (rn P w).1
def B (w : Args) : ℝ :=
  (rn P w).2
def Vy (w : Args) : ℝ :=
  (t w) - (a w) * (Y P w)

def Y₃ (w : Args) : ℝ :=
  -(X P w) * ((pe P w).1 ^ 3 + (pe P w).1 ^ 2 + (pe P w).1 + 1) + 9 * (pe P w).1 ^ 2 * (a w) * (Vy P w) ^ 2 + 10 * (a w) ^ 5 * (Vy P w) ^ 4 - 30 * (a w) ^ 6 * (pe P w).1 * (Vy P w) ^ 4 + 384 * (Vy P w) * ((pe P w).1 ^ 2 + (pe P w).2 ^ 2) ^ 2
def L₃ (w : Args) : ℝ :=
  (z₃ w) - (t w) ^ 3 * (a w) ^ 3 * (d w) ^ 3 * (U P w)
def L (w : Args) : ℝ :=
  (c w) + (a w) ^ 3 * (L₃ P w)
def M (w : Args) : ℝ :=
  -(t w) ^ 3 * (a w) ^ 6 * (d w) ^ 3 * (V P w)
def H (w : Args) : ℝ :=
  4 * (a w) ^ 6 * (L P w) ^ 3 * (po P w).2 + 6 * (L P w) * (po P w).2 ^ 3 - 6 * (t w) * (d w) * (po P w).2 ^ 5 + 384 * (t w) * (d w) * (a w) ^ 3 * (L P w) * ((po P w).1 ^ 2 + (po P w).2 ^ 2) ^ 2
def H₃ (w : Args) : ℝ :=
  4 * (a w) ^ 3 * (L P w) ^ 3 * (po P w).2 + 6 * ((L₃ P w) * (po P w).2 ^ 3 + (c w) * (M P w) * ((po P w).2 ^ 2 + (po P w).2 + 1)) - 6 * (t w) * ((d₃ w) * (po P w).2 ^ 5 + (M P w) * ((po P w).2 ^ 4 + (po P w).2 ^ 3 + (po P w).2 ^ 2 + (po P w).2 + 1)) + 384 * (t w) * (d w) * (L P w) * ((po P w).1 ^ 2 + (po P w).2 ^ 2) ^ 2

def F (w : Args) : ℝ :=
  (Y₃ P w) + (z w) * (X P w) - (t w) ^ 4 * (a w) ^ 5 * (d w) ^ 4 * ((z w) * (a w) ^ 3 * (U P w) + (V P w)) - (z₃ w) - (u w) * (c w) ^ 2 * (t w) ^ 2 * (a w) ^ 6 + (t w) * (a w) ^ 2 * (d w) * (z w) * ((z w) + (u w) * (c w) ^ 2 * (t w) ^ 2 * (a w) ^ 9)
def R (w : Args) : ℝ :=
  (d w) ^ 4 * ((H₃ P w) + (u w) * (c w) ^ 2 * (t w) ^ 2 * (a w) ^ 6 * (V P w)) + (d₃ w) * ((d w) ^ 3 + (d w) ^ 2 + (d w) + 1) * 6 * ((c w) - (t w)) - (c w) ^ 4 * (a w) ^ 6 * ((W P w) + (u w) * (n w) ^ 2 * (B P w)) - (D w) * (c w) ^ 3 * (v w) * (a w) ^ 3
def G (w : Args) : ℝ :=
  (6 * (F P w) + (R P w) - 6 * (1 - (t w)) * ((D₃ w) * (c w) ^ 2 + (F P w) * ((c w) + 1))) / ((D w) * (c w) ^ 2)

def A₀ (w : Args) : ℝ :=
  length (pe P w)
def B₀ (w : Args) : ℝ :=
  length (po P w)
def C₀ (w : Args) : ℝ :=
  length (pn P w)
def A₃ (w : Args) : ℝ :=
  normCoeff (a w) (-(X P w)) (Vy P w) (pe P w)
def B₃ (w : Args) : ℝ :=
  normCoeff (a w) (M P w) ((a w) * (L P w)) (po P w).swap
def C₃ (w : Args) : ℝ :=
  normCoeff (a w) (-(c w) ^ 3 * (t w) ^ 3 * (a w) ^ 15 * (W P w)) ((c w) ^ 2 * (t w) ^ 2 * (a w) ^ 10 * (u w) - (c w) ^ 3 * (t w) ^ 3 * (a w) ^ 16 * (B P w)) (pn P w)
def errA (w : Args) : ℝ :=
  diff₁ (A₀ P w) (B₀ P w) (A₃ P w) (B₃ P w) (d₃ w)
def errB (w : Args) : ℝ :=
  diff₂ (A₀ P w) (B₀ P w) (C₀ P w) (A₃ P w) (B₃ P w) (C₃ P w) (d₃ w) (F P w)

def center (j : Bool) (y : Params) : Args := (0, graph j y)
variable (j : Bool) (y : Params) (hy : y ∈ rect)

@[simp] theorem a_zero : a (center j y) = 0 := rfl
@[simp] theorem c_zero : c (center j y) = 1 := rfl
@[simp] theorem n_zero : n (center j y) = 0 := by simp [n]
@[simp] theorem den_zero : den (center j y) = 1 := by simp [den]
@[simp] theorem D_zero : D (center j y) = 1 := by simp [D]
@[simp] theorem d_zero : d (center j y) = 1 := by simp [d]
@[simp] theorem b_zero : b (center j y) = 0 := by simp [b]
@[simp] theorem argE_zero : argE (center j y) = (0, 1, 0) := by simp [argE, evenArg]
@[simp] theorem argO_zero : argO (center j y) = (0, 0, 1) := by simp [argO, oddArg]
@[simp] theorem argN_zero : argN (center j y) = (0, 1, 0) := by simp [argN, evenArg]

theorem even_axis : ((1, 0) : Params) ∈ axes := by simp [axes]
theorem odd_axis : ((0, 1) : Params) ∈ axes := by simp [axes]
@[simp] theorem pe_zero : pe P (center j y) = (1, 0) := by rw [pe, argE_zero, P.at_zero _ even_axis]
@[simp] theorem po_zero : po P (center j y) = (0, 1) := by rw [po, argO_zero, P.at_zero _ odd_axis]
@[simp] theorem pn_zero : pn P (center j y) = (1, 0) := by rw [pn, argN_zero, P.at_zero _ even_axis]
@[simp] theorem A₀_zero : A₀ P (center j y) = 1 := by simp [A₀, length]
@[simp] theorem B₀_zero : B₀ P (center j y) = 1 := by simp [B₀, length]
@[simp] theorem C₀_zero : C₀ P (center j y) = 1 := by simp [C₀, length]

theorem a_reg : ContDiffAt ℝ ω (a) (center j y) := by
  unfold a
  fun_prop

theorem u_reg : ContDiffAt ℝ ω (u) (center j y) := by
  unfold u
  fun_prop

theorem v_reg : ContDiffAt ℝ ω (v) (center j y) := by
  unfold v
  fun_prop

theorem c_reg : ContDiffAt ℝ ω (c) (center j y) := by
  unfold c
  fun_prop

theorem t_reg : ContDiffAt ℝ ω (t) (center j y) := by
  unfold t
  fun_prop

theorem n_reg : ContDiffAt ℝ ω (n) (center j y) := by
  unfold n
  exact (((c_reg j y).mul (t_reg j y)).mul ((a_reg j y).pow 6))

theorem den_reg : ContDiffAt ℝ ω (den) (center j y) := by
  unfold den
  exact (contDiffAt_const.sub (((u_reg j y).mul (v_reg j y)).mul ((n_reg j y).pow 5)))

theorem D₃_reg : ContDiffAt ℝ ω (D₃) (center j y) := by
  unfold D₃
  exact (((((((u_reg j y).mul (v_reg j y)).mul ((c_reg j y).pow 5)).mul ((t_reg j y).pow 5)).mul ((a_reg j y).pow 27)).sub (((((c_reg j y).pow 2).mul (t_reg j y)).mul (u_reg j y)).mul ((a_reg j y).pow 7))).div (den_reg j y) (by simp))

theorem D_reg : ContDiffAt ℝ ω (D) (center j y) := by
  unfold D
  exact (contDiffAt_const.add (((a_reg j y).pow 3).mul (D₃_reg j y)))

theorem d₃_reg : ContDiffAt ℝ ω (d₃) (center j y) := by
  unfold d₃
  exact ((D₃_reg j y).add (((((c_reg j y).pow 3).mul ((t_reg j y).pow 2)).mul (u_reg j y)).mul ((a_reg j y).pow 12)))

theorem d_reg : ContDiffAt ℝ ω (d) (center j y) := by
  unfold d
  exact (contDiffAt_const.add (((a_reg j y).pow 3).mul (d₃_reg j y)))

theorem z₃_reg : ContDiffAt ℝ ω (z₃) (center j y) := by
  unfold z₃
  exact (((c_reg j y).mul (((((v_reg j y).mul (t_reg j y)).mul (D_reg j y)).mul ((n_reg j y).pow 2)).sub (d₃_reg j y))).div (d_reg j y) (by simp))

theorem z_reg : ContDiffAt ℝ ω (z) (center j y) := by
  unfold z
  exact ((c_reg j y).add (((a_reg j y).pow 3).mul (z₃_reg j y)))

theorem b_reg : ContDiffAt ℝ ω (b) (center j y) := by
  unfold b
  exact (((t_reg j y).mul ((a_reg j y).pow 3)).mul (d_reg j y))

theorem argE_reg : ContDiffAt ℝ ω (argE) (center j y) := by
  exact (a_reg j y).prodMk (contDiffAt_const.prodMk ((t_reg j y).mul ((a_reg j y).pow 2)))

theorem argO_reg : ContDiffAt ℝ ω (argO) (center j y) := by
  exact (b_reg j y).prodMk (((z_reg j y).mul ((a_reg j y).pow 3)).prodMk contDiffAt_const)

theorem argN_reg : ContDiffAt ℝ ω (argN) (center j y) := by
  exact (n_reg j y).prodMk (contDiffAt_const.prodMk ((u_reg j y).mul ((n_reg j y).pow 2)))

theorem pe_reg : ContDiffAt ℝ ω (pe P) (center j y) := by
  apply ContDiffAt.comp (g := P.f) _ _ (argE_reg j y)
  rw [argE_zero]
  exact P.analytic _ even_axis

theorem po_reg : ContDiffAt ℝ ω (po P) (center j y) := by
  apply ContDiffAt.comp (g := P.f) _ _ (argO_reg j y)
  rw [argO_zero]
  exact P.analytic _ odd_axis

theorem pn_reg : ContDiffAt ℝ ω (pn P) (center j y) := by
  apply ContDiffAt.comp (g := P.f) _ _ (argN_reg j y)
  rw [argN_zero]
  exact P.analytic _ even_axis

theorem re_reg : ContDiffAt ℝ ω (re P) (center j y) := by
  apply ContDiffAt.comp (g := P.rem) _ _ (argE_reg j y)
  rw [argE_zero]
  exact P.rem_analytic even_axis

theorem ro_reg : ContDiffAt ℝ ω (ro P) (center j y) := by
  apply ContDiffAt.comp (g := P.rem) _ _ (argO_reg j y)
  rw [argO_zero]
  exact P.rem_analytic odd_axis

theorem rn_reg : ContDiffAt ℝ ω (rn P) (center j y) := by
  apply ContDiffAt.comp (g := P.rem) _ _ (argN_reg j y)
  rw [argN_zero]
  exact P.rem_analytic even_axis

theorem X_reg : ContDiffAt ℝ ω (X P) (center j y) := by
  unfold X
  exact ((re_reg P j y).fst)

theorem Y_reg : ContDiffAt ℝ ω (Y P) (center j y) := by
  unfold Y
  exact ((re_reg P j y).snd)

theorem U_reg : ContDiffAt ℝ ω (U P) (center j y) := by
  unfold U
  exact ((ro_reg P j y).fst)

theorem V_reg : ContDiffAt ℝ ω (V P) (center j y) := by
  unfold V
  exact ((ro_reg P j y).snd)

theorem W_reg : ContDiffAt ℝ ω (W P) (center j y) := by
  unfold W
  exact ((rn_reg P j y).fst)

theorem B_reg : ContDiffAt ℝ ω (B P) (center j y) := by
  unfold B
  exact ((rn_reg P j y).snd)

theorem Vy_reg : ContDiffAt ℝ ω (Vy P) (center j y) := by
  unfold Vy
  exact ((t_reg j y).sub ((a_reg j y).mul (Y_reg P j y)))

theorem Y₃_reg : ContDiffAt ℝ ω (Y₃ P) (center j y) := by
  unfold Y₃
  exact (((((((X_reg P j y).neg).mul ((((((pe_reg P j y).fst).pow 3).add (((pe_reg P j y).fst).pow 2)).add ((pe_reg P j y).fst)).add contDiffAt_const)).add (((contDiffAt_const.mul (((pe_reg P j y).fst).pow 2)).mul (a_reg j y)).mul ((Vy_reg P j y).pow 2))).add ((contDiffAt_const.mul ((a_reg j y).pow 5)).mul ((Vy_reg P j y).pow 4))).sub (((contDiffAt_const.mul ((a_reg j y).pow 6)).mul ((pe_reg P j y).fst)).mul ((Vy_reg P j y).pow 4))).add ((contDiffAt_const.mul (Vy_reg P j y)).mul (((((pe_reg P j y).fst).pow 2).add (((pe_reg P j y).snd).pow 2)).pow 2)))

theorem L₃_reg : ContDiffAt ℝ ω (L₃ P) (center j y) := by
  unfold L₃
  exact ((z₃_reg j y).sub (((((t_reg j y).pow 3).mul ((a_reg j y).pow 3)).mul ((d_reg j y).pow 3)).mul (U_reg P j y)))

theorem L_reg : ContDiffAt ℝ ω (L P) (center j y) := by
  unfold L
  exact ((c_reg j y).add (((a_reg j y).pow 3).mul (L₃_reg P j y)))

theorem M_reg : ContDiffAt ℝ ω (M P) (center j y) := by
  unfold M
  exact ((((((t_reg j y).pow 3).neg).mul ((a_reg j y).pow 6)).mul ((d_reg j y).pow 3)).mul (V_reg P j y))

theorem H_reg : ContDiffAt ℝ ω (H P) (center j y) := by
  unfold H
  exact ((((((contDiffAt_const.mul ((a_reg j y).pow 6)).mul ((L_reg P j y).pow 3)).mul ((po_reg P j y).snd)).add ((contDiffAt_const.mul (L_reg P j y)).mul (((po_reg P j y).snd).pow 3))).sub (((contDiffAt_const.mul (t_reg j y)).mul (d_reg j y)).mul (((po_reg P j y).snd).pow 5))).add (((((contDiffAt_const.mul (t_reg j y)).mul (d_reg j y)).mul ((a_reg j y).pow 3)).mul (L_reg P j y)).mul (((((po_reg P j y).fst).pow 2).add (((po_reg P j y).snd).pow 2)).pow 2)))

theorem H₃_reg : ContDiffAt ℝ ω (H₃ P) (center j y) := by
  unfold H₃
  exact ((((((contDiffAt_const.mul ((a_reg j y).pow 3)).mul ((L_reg P j y).pow 3)).mul ((po_reg P j y).snd)).add (contDiffAt_const.mul (((L₃_reg P j y).mul (((po_reg P j y).snd).pow 3)).add (((c_reg j y).mul (M_reg P j y)).mul (((((po_reg P j y).snd).pow 2).add ((po_reg P j y).snd)).add contDiffAt_const))))).sub ((contDiffAt_const.mul (t_reg j y)).mul (((d₃_reg j y).mul (((po_reg P j y).snd).pow 5)).add ((M_reg P j y).mul (((((((po_reg P j y).snd).pow 4).add (((po_reg P j y).snd).pow 3)).add (((po_reg P j y).snd).pow 2)).add ((po_reg P j y).snd)).add contDiffAt_const))))).add ((((contDiffAt_const.mul (t_reg j y)).mul (d_reg j y)).mul (L_reg P j y)).mul (((((po_reg P j y).fst).pow 2).add (((po_reg P j y).snd).pow 2)).pow 2)))

theorem F_reg : ContDiffAt ℝ ω (F P) (center j y) := by
  unfold F
  exact ((((((Y₃_reg P j y).add ((z_reg j y).mul (X_reg P j y))).sub (((((t_reg j y).pow 4).mul ((a_reg j y).pow 5)).mul ((d_reg j y).pow 4)).mul ((((z_reg j y).mul ((a_reg j y).pow 3)).mul (U_reg P j y)).add (V_reg P j y)))).sub (z₃_reg j y)).sub ((((u_reg j y).mul ((c_reg j y).pow 2)).mul ((t_reg j y).pow 2)).mul ((a_reg j y).pow 6))).add (((((t_reg j y).mul ((a_reg j y).pow 2)).mul (d_reg j y)).mul (z_reg j y)).mul ((z_reg j y).add ((((u_reg j y).mul ((c_reg j y).pow 2)).mul ((t_reg j y).pow 2)).mul ((a_reg j y).pow 9)))))

theorem R_reg : ContDiffAt ℝ ω (R P) (center j y) := by
  unfold R
  exact ((((((d_reg j y).pow 4).mul ((H₃_reg P j y).add (((((u_reg j y).mul ((c_reg j y).pow 2)).mul ((t_reg j y).pow 2)).mul ((a_reg j y).pow 6)).mul (V_reg P j y)))).add ((((d₃_reg j y).mul (((((d_reg j y).pow 3).add ((d_reg j y).pow 2)).add (d_reg j y)).add contDiffAt_const)).mul contDiffAt_const).mul ((c_reg j y).sub (t_reg j y)))).sub ((((c_reg j y).pow 4).mul ((a_reg j y).pow 6)).mul ((W_reg P j y).add (((u_reg j y).mul ((n_reg j y).pow 2)).mul (B_reg P j y))))).sub ((((D_reg j y).mul ((c_reg j y).pow 3)).mul (v_reg j y)).mul ((a_reg j y).pow 3)))

theorem G_reg : ContDiffAt ℝ ω (G P) (center j y) := by
  unfold G
  exact ((((contDiffAt_const.mul (F_reg P j y)).add (R_reg P j y)).sub ((contDiffAt_const.mul (contDiffAt_const.sub (t_reg j y))).mul (((D₃_reg j y).mul ((c_reg j y).pow 2)).add ((F_reg P j y).mul ((c_reg j y).add contDiffAt_const))))).div ((D_reg j y).mul ((c_reg j y).pow 2)) (by simp))

end BFGS.Sextic.Poly
