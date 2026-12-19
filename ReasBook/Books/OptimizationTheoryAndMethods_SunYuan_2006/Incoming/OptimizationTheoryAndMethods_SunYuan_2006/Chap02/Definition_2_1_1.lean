/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LineSearch.Interval

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Definition_2_1_1.lean
Chapter02 Definition 2.1.1. For the one-dimensional minimization problem
`min_{α ≥ 0} φ α`, a closed interval `Icc a b` is a search interval when
`αStar` is a minimizer of `φ` on `Ici 0`, `αStar ∈ Icc a b`, and
`Icc a b ⊆ Ici 0`. The same interval is also called an interval of
uncertainty. -/
#check (_root_.LineSearch.IsSearchInterval : (ℝ → ℝ) → ℝ → ℝ → ℝ → Prop)

#check (_root_.LineSearch.isSearchInterval_iff :
  ∀ {φ : ℝ → ℝ} {αStar a b : ℝ},
    LineSearch.IsSearchInterval φ αStar a b ↔
      IsMinOn φ (Set.Ici 0) αStar ∧
        αStar ∈ Set.Icc a b ∧
        Set.Icc a b ⊆ Set.Ici (0 : ℝ))

#check (_root_.LineSearch.IsSearchInterval.isMinOn :
  ∀ {φ : ℝ → ℝ} {αStar a b : ℝ},
    (h_search : LineSearch.IsSearchInterval φ αStar a b) → IsMinOn φ (Set.Ici 0) αStar)

#check (_root_.LineSearch.IsSearchInterval.mem_Icc :
  ∀ {φ : ℝ → ℝ} {αStar a b : ℝ},
    (h_search : LineSearch.IsSearchInterval φ αStar a b) → αStar ∈ Set.Icc a b)

#check (_root_.LineSearch.IsSearchInterval.subset_nonneg :
  ∀ {φ : ℝ → ℝ} {αStar a b : ℝ},
    (h_search : LineSearch.IsSearchInterval φ αStar a b) → Set.Icc a b ⊆ Set.Ici (0 : ℝ))
