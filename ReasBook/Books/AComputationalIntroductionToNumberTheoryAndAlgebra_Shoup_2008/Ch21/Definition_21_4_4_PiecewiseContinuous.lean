/-
Authors: Yankun Wang
-/

module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Piecewise continuous functions on a closed interval

Shoup, Appendix A4 ("Integrating piece-wise continuous functions"): a function `f` is *piecewise
continuous* on the closed interval `[a, b]` when there are real numbers
`a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b` and functions `f₁, …, f_k` such that each `fᵢ` is continuous on the
closed subinterval `[x_{i-1}, x_i]` and agrees with `f` on the open subinterval `(x_{i-1}, x_i)`.

This module owns the resulting predicate `PiecewiseContinuousOn`: it is the existence, over a finite
monotone partition of `[a, b]`, of continuous local pieces matching `f` on the interior of each
piece. The breakpoints and the piece functions are kept explicit as the source states them. The
codomain is a topological space `Y`; the source's `ℝ`-valued case is recovered in the source-facing
file `Ch21/Definition_21_4_4.lean`.

Mathlib has `Set.piecewise` and the two-piece gluing lemmas around `ContinuousOn.piecewise'`, but no
owner for piecewise continuity over a finite partition, so this predicate is not a canonical reuse.
-/

public section

universe u

variable {Y : Type u} [TopologicalSpace Y]

/-- A function `f : ℝ → Y` is piecewise continuous on `[a, b]` when there exist a number `k : ℕ`,
breakpoints `x : Fin (k + 1) → ℝ` with `x 0 = a`, `x (Fin.last k) = b` and `Monotone x`, and, for
each `i : Fin k`, a function `gᵢ : ℝ → Y` that is continuous on the closed subinterval
`[x i.castSucc, x i.succ]` and agrees with `f` on the open subinterval `(x i.castSucc, x i.succ)`.

This is the owner behind Definition 21.4.4. The breakpoints `x` and piece functions `gᵢ` are the
source's `x₀, …, x_k` and `f₁, …, f_k`, and `Monotone x` is the source's chain
`a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b`. -/
def PiecewiseContinuousOn (f : ℝ → Y) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
    x 0 = a ∧ x (Fin.last n) = b ∧ Monotone x ∧
      ∀ i : Fin n, ∃ g : ℝ → Y, ContinuousOn g (Set.Icc (x i.castSucc) (x i.succ)) ∧
        Set.EqOn f g (Set.Ioo (x i.castSucc) (x i.succ))

namespace PiecewiseContinuousOn

/-- Unfolding specification of `PiecewiseContinuousOn`: `f` is piecewise continuous on `[a, b]`
exactly when there is a finite monotone partition `a = x₀ ≤ ⋯ ≤ x_k = b` with continuous local
pieces `gᵢ` on `[x_{i-1}, x_i]` agreeing with `f` on `(x_{i-1}, x_i)`. -/
theorem iff (f : ℝ → Y) (a b : ℝ) :
    PiecewiseContinuousOn f a b ↔
      ∃ (n : ℕ) (x : Fin (n + 1) → ℝ),
        x 0 = a ∧ x (Fin.last n) = b ∧ Monotone x ∧
          ∀ i : Fin n, ∃ g : ℝ → Y, ContinuousOn g (Set.Icc (x i.castSucc) (x i.succ)) ∧
            Set.EqOn f g (Set.Ioo (x i.castSucc) (x i.succ)) := sorry

/-- A function continuous on the whole closed interval `[a, b]` is piecewise continuous on `[a, b]`
(the trivial one-piece partition, the motivating easiest case in A4). -/
theorem continuousOn (f : ℝ → Y) (a b : ℝ) (hab : a ≤ b)
    (h : ContinuousOn f (Set.Icc a b)) :
    PiecewiseContinuousOn f a b := sorry

/-- Restriction to a subinterval: if `f` is piecewise continuous on `[a, b]` and
`a ≤ a' ≤ b' ≤ b`, then `f` is piecewise continuous on `[a', b']`. -/
theorem mono (f : ℝ → Y) {a a' b' b : ℝ} (h : PiecewiseContinuousOn f a b) (ha : a ≤ a')
    (hb : b' ≤ b) (hab : a' ≤ b') : PiecewiseContinuousOn f a' b' := sorry

/-- Transport along agreement on the interval: if `f` is piecewise continuous on `[a, b]` and
`g` agrees with `f` on `[a, b]`, then `g` is piecewise continuous on `[a, b]`. -/
theorem congr (f g : ℝ → Y) {a b : ℝ} (h : PiecewiseContinuousOn f a b)
    (hfg : Set.EqOn f g (Set.Icc a b)) : PiecewiseContinuousOn g a b := sorry

end PiecewiseContinuousOn

end
