/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.Realization
noncomputable section
namespace BFGS.Ext
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}
local notation "A" => Matrix.toLpLin 2 2

def Stable (V : Submodule ℝ (Vec n)) (B : Mat n) :=
  B.PosDef ∧ ∀ z ∈ V, A B z ∈ V

variable {V : Submodule ℝ (Vec n)} {B : Mat n} {s y : Vec n}

theorem scalar_stable (V : Submodule ℝ (Vec n)) {a : ℝ} (ha : 0 < a) :
    Stable V (a • (1 : Mat n)) := by
  refine ⟨Matrix.PosDef.one.smul ha, ?_⟩
  intro z hz
  rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
  exact V.smul_mem a hz

theorem rank_action (s y z : Vec n) :
    A (Matrix.vecMulVec s.ofLp y.ofLp) z = (dotProduct y.ofLp z.ofLp) • s := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, WithLp.ofLp_smul, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

theorem dfp (hB : Stable V B) (hs : s ∈ V) (hy : y ∈ V)
    (hc : 0 < dotProduct s.ofLp y.ofLp) :
    Stable V (DFP.update B s y) ∧ A (DFP.update B s y) s = y := by
  refine ⟨⟨DFP.update_posDef hB.1 hc, ?_⟩, ?_⟩
  · intro z hz
    have P (u v w : Vec n) (hu : u ∈ V) (hw : w ∈ V) :
        A (1 - (dotProduct u.ofLp v.ofLp)⁻¹ • Matrix.vecMulVec u.ofLp v.ofLp) w ∈ V := by
      rw [map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, rank_action]
      exact V.sub_mem hw (V.smul_mem _ (V.smul_mem _ hu))
    rw [DFP.update_def, map_add, LinearMap.add_apply, Matrix.toLpLin_mul 2 2 2,
      Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, LinearMap.comp_apply, map_smul,
      LinearMap.smul_apply, rank_action]
    exact V.add_mem (P y s _ hy (hB.2 _ (P s y z hs hz))) (V.smul_mem _ (V.smul_mem _ hy))
  · apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    exact DFP.update_secant B hc

theorem broyden (hB : Stable V B) (hs : s ∈ V) (hy : y ∈ V)
    (hc : 0 < dotProduct s.ofLp y.ofLp) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Stable V (Broyden.update t B s y) ∧ A (Broyden.update t B s y) s = y := by
  obtain ⟨hd, hd'⟩ := dfp hB hs hy hc
  have he : A (BFGS.update B s y) s = y := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply]
    exact BFGS.update_secant hB.1 hc
  refine ⟨⟨Broyden.update_posDef ht hB.1 hc, ?_⟩, ?_⟩
  · intro z hz
    simp only [Broyden.update_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    refine V.add_mem (V.smul_mem _ ?_) (V.smul_mem _ (hd.2 _ hz))
    rw [BFGS.update_toLpLin_apply]
    exact V.add_mem (V.sub_mem (hB.2 _ hz) (V.smul_mem _ (V.smul_mem _ (hB.2 _ hs))))
      (V.smul_mem _ (V.smul_mem _ hy))
  · simp only [Broyden.update_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hd', he, ← add_smul, sub_add_cancel, one_smul]

def S (x : ℕ → Vec n) (k : ℕ) := x (k + 1) - x k
def Y (F : Vec n → ℝ) (x : ℕ → Vec n) (k : ℕ) := gradient F (x (k + 1)) - gradient F (x k)

inductive Rule where
  | convex (θ : ℕ → ℝ) (hθ : ∀ k, θ k ∈ Set.Icc (0 : ℝ) 1)
  | limited (m : ℕ) (hm : 1 ≤ m) (γ : ℕ → ℝ) (hγ : ∀ k, 0 < γ k)

def start (r : Rule) (k : ℕ) := match r with
  | .convex .. => 0
  | .limited m .. => k - m

def seed (r : Rule) (k : ℕ) : ℝ := match r with
  | .convex .. => 1
  | .limited _ _ γ _ => γ k

def update (r : Rule) (k : ℕ) (B : Mat n) (s y : Vec n) := match r with
  | .convex θ _ => Broyden.update (θ k) B s y
  | .limited .. => DFP.update B y s

/-- Recompute from the seed at iteration k, reading the pairs in increasing order. -/
def history (r : Rule) (F : Vec n → ℝ) (x : ℕ → Vec n) (k : ℕ) : ℕ → Mat n
  | 0 => seed r k • (1 : Mat n)
  | j + 1 => if j < start r k then history r F x k j
           else update r j (history r F x k j) (S x j) (Y F x j)

def direction (r : Rule) (F : Vec n → ℝ) (x : ℕ → Vec n) (k : ℕ) : Vec n :=
  let B := history r F x k k
  let g := gradient F (x k)
  match r with
  | .convex .. => BFGS.searchDirection B g
  | .limited .. => -(A B g)

def ExactRun (r : Rule) (F : Vec n → ℝ) (x : ℕ → Vec n) :=
  ∀ k, ∃ a, LineSearch.IsExact F (x k) (direction r F x k) a ∧
    x (k + 1) = x k + a • direction r F x k

theorem causal (r : Rule) (F : Vec n → ℝ) {x z : ℕ → Vec n} {k : ℕ}
    (h : ∀ i ≤ k, x i = z i) : direction r F x k = direction r F z k := by
  have H (j : ℕ) (hj : j ≤ k) : history r F x k j = history r F z k j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [history, history, ih (by omega)]
      simp only [S, Y, h j (by omega), h (j + 1) hj]
  simp only [direction, H k le_rfl, h k le_rfl]

end BFGS.Ext
