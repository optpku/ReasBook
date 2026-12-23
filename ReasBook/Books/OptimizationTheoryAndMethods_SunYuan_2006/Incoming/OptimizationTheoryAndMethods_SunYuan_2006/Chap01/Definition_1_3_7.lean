/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Order.Epigraph

-- Semantic recall hits verified for this item:
-- `ConvexOn.convex_epigraph`, `convexOn_iff_convex_epigraph`,
-- `ConcaveOn.convex_hypograph`, `concaveOn_iff_convex_hypograph`.

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_7.lean
Chapter01 Definition 1.3.7 (1): the epigraph of `f` over `s`.
The textbook uses a nonempty set `S ⊆ ℝ^n` and real heights. The defining formula also applies
to the empty base set. -/
#check (@_root_.Function.epigraphOn :
  ∀ {E : Type u} {α : Type v} [LE α], Set E → (E → α) → Set (E × α))

/- Chapter01 Definition 1.3.7 (2): the hypograph of `f` over `s`.
The defining formula also applies to the empty base set in this case. -/
#check (@_root_.Function.hypographOn :
  ∀ {E : Type u} {α : Type v} [LE α], Set E → (E → α) → Set (E × α))
