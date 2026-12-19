/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.NonmonotoneArmijo

-- Source/core/bridge triage:
-- * source-facing: the bounded recent-index window and the corresponding nonmonotone Armijo
--   reference value formed from the recent objective values;
-- * core/canonical: `Finset.Icc` for the window indices and `Finset.sup'` for the finite
--   maximum;
-- * bridge/view: the membership and unfolding lemmas exposing the explicit bounded-window
--   formula from the source text.

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_5_extra_5.lean -/
#check (@_root_.nonmonotoneArmijoReferenceValue :
  ∀ {E : Type u}, (E → ℝ) → (ℕ → E) → ℕ → ℕ → ℝ)

#check (_root_.nonmonotoneArmijoWindow : ℕ → ℕ → Finset ℕ)

#check (@_root_.mem_nonmonotoneArmijoWindow :
  ∀ {k mk j : ℕ}, j ∈ nonmonotoneArmijoWindow k mk ↔ j ≤ k ∧ j ≤ mk)

#check (_root_.nonmonotoneArmijoWindow_nonempty :
  ∀ (k mk : ℕ), (nonmonotoneArmijoWindow k mk).Nonempty)

#check (@_root_.nonmonotoneArmijoReferenceValue_eq :
  ∀ {E : Type u} (f : E → ℝ) (x : ℕ → E) (k mk : ℕ),
    nonmonotoneArmijoReferenceValue f x k mk =
      (nonmonotoneArmijoWindow k mk).sup'
        (nonmonotoneArmijoWindow_nonempty k mk)
        (fun j ↦ f (x (k - j))))
