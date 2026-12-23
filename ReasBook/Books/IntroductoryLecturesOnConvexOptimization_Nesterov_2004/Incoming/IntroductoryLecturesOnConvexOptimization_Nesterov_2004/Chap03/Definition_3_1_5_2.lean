/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/- Definition 3.1.5.2 is the textbook positive-part map `x ↦ (x)_+`. In mathlib this notion is
owned by the notation class `PosPart`, whose canonical map is `posPart`, written `x⁺`.

Primary domain:
- positive-part operations in ordered additive algebra.

Relevant owner-style declarations sampled before refinement:
- `posPart`
- `posPart_def`
- `posPart_eq_ite`

Best owner abstraction:
- `posPart`

Primitive data:
- none in this file; the positive-part operation is supplied upstream by mathlib instances.

Derived API:
- `posPart_def`
- `posPart_eq_ite`

Source/core/bridge triage:
- source-facing: the textbook positive-part map `x ↦ (x)_+`
- core/canonical: `posPart`
- bridge/view: `posPart_def` and `posPart_eq_ite`, giving the lattice and linear-order formulas

The checks below identify the positive-part operation and its canonical lattice and linear-order
formulas. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5_2.lean -/
#check (PosPart.posPart : ∀ {α : Type*} [PosPart α], α → α)

#check (_root_.posPart_def :
    ∀ {α : Type*} [Lattice α] [AddGroup α] (a : α), a⁺ = a ⊔ 0)

#check (_root_.posPart_eq_ite :
    ∀ {α : Type*} [LinearOrder α] [AddGroup α] {a : α}, a⁺ = if 0 ≤ a then a else 0)
