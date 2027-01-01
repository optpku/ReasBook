/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.GradientInverse
import ReasLib.Optimization.BFGS.ScaledSystem

open Filter Topology
open scoped ContDiff EuclideanSpace
noncomputable section
namespace BFGS.Sextic

def vec (u : Params) : Space 2 := !₂[u.1, u.2]

def perturb (w : Triple) : Params :=
  let s := w.1
  let a := w.2.1
  let b := w.2.2
  (4 * a ^ 3 * b + 6 * a * b ^ 3 - 6 * s * b ^ 5 + 384 * s * a * (a ^ 2 + b ^ 2) ^ 2,
   a ^ 4 + 9 * a ^ 2 * b ^ 2 + 10 * b ^ 4 - 30 * s * a * b ^ 4 + 384 * s * b * (a ^ 2 + b ^ 2) ^ 2)

theorem perturb_analytic : ContDiff ℝ ω perturb := by
  unfold perturb
  dsimp only
  fun_prop

theorem grad_vec (x : Space 2) : gradient sextic x = vec (dx (x 0) (x 1), dy (x 0) (x 1)) := by
  apply ext_inner_right ℝ
  intro v
  rw [first, PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec]
  ring

theorem scaled_gradient (s : ℝ) (y : Params) :
    gradient sextic (s • vec y) = s • vec (y + s ^ 3 • perturb (s, y)) := by
  rw [grad_vec]
  ext i
  fin_cases i <;> simp [vec, dx, dy, perturb] <;> ring

def axes : Set Params := {(1, 0), (0, 1)}

structure Inverse where
  f : Triple → Params
  at_zero : ∀ d ∈ axes, f (0, d) = d
  analytic : ∀ d ∈ axes, ContDiffAt ℝ ω f (0, d)
  eqn : ∀ d ∈ axes, ∀ᶠ x in 𝓝 ((0 : ℝ), d),
    f x + x.1 ^ 3 • perturb (x.1, f x) = x.2

theorem inverse_exists : Nonempty Inverse := by
  have hk : IsCompact axes := (Set.finite_singleton ((0, 1) : Params)).insert (1, 0) |>.isCompact
  obtain ⟨P, h⟩ := analytic_lift (F := perturb) hk (fun _ _ => perturb_analytic.contDiffAt)
  exact ⟨⟨P, fun d hd => (h d hd).1, fun d hd => (h d hd).2.1, fun d hd => (h d hd).2.2⟩⟩

namespace Inverse
variable (P : Inverse)
def pt (x : Triple) := x.1 • vec (P.f x)
def rem (x : Triple) := perturb (x.1, P.f x)
def GoodAt (x : Triple) := P.f x + x.1 ^ 3 • P.rem x = x.2

theorem good {d : Params} (hd : d ∈ axes) : ∀ᶠ x in 𝓝 ((0 : ℝ), d), P.GoodAt x :=
  P.eqn _ hd

theorem rem_analytic {d : Params} (hd : d ∈ axes) :
    ContDiffAt ℝ ω P.rem (0, d) :=
  perturb_analytic.contDiffAt.comp (f := fun x : Triple => (x.1, P.f x)) (0, d) (contDiffAt_fst.prodMk (P.analytic d hd))

theorem grad {x : Triple} (h : P.GoodAt x) :
    gradient sextic (P.pt x) = x.1 • vec x.2 := by
  rw [pt, scaled_gradient]
  unfold GoodAt rem at h
  rw [h]

theorem point_eq {x : Triple} (h : P.GoodAt x) :
    P.pt x = x.1 • vec x.2 - x.1 ^ 4 • vec (P.rem x) := by
  have he : P.f x = x.2 - x.1 ^ 3 • P.rem x := eq_sub_of_add_eq h
  unfold pt
  rw [he]
  ext i
  fin_cases i <;> simp [vec] <;> ring

end Inverse
end BFGS.Sextic
