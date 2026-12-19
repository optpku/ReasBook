/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Topology.Order.Real
import ReasLib.Topology.Semicontinuity.WithTop

open Set

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_9.lean
Chapter01 Theorem 1.3.9. For a `WithTop ℝ`-valued function on an arbitrary topological
domain, lower semicontinuity, closedness of the real-height epigraph, and closedness
of all real sublevel sets are equivalent.
-/
#check (_root_.WithTop.lowerSemicontinuous_tfae :
  ∀ {α : Type*} [TopologicalSpace α] (f : α → WithTop ℝ),
    List.TFAE [
      LowerSemicontinuous f,
      IsClosed {p : α × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)},
      ∀ r : ℝ, IsClosed (f ⁻¹' Iic (r : WithTop ℝ))
    ])

/- The real-height epigraph and real sublevel characterizations specialize the
`WithTop` versions of Mathlib's closed-epigraph and closed-preimage criteria. -/
#check (_root_.WithTop.lowerSemicontinuous_iff_isClosed_coe_epigraph :
  ∀ {α : Type*} [TopologicalSpace α] (f : α → WithTop ℝ),
    LowerSemicontinuous f ↔ IsClosed {p : α × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})

#check (_root_.WithTop.lowerSemicontinuous_iff_isClosed_coe_sublevel_sets :
  ∀ {α : Type*} [TopologicalSpace α] (f : α → WithTop ℝ),
    LowerSemicontinuous f ↔ ∀ r : ℝ, IsClosed (f ⁻¹' Iic (r : WithTop ℝ)))

/- Closedness of the real-height epigraph is equivalent to closedness of all
real sublevel sets. -/
#check (_root_.WithTop.isClosed_coe_epigraph_iff_isClosed_coe_sublevel_sets :
  ∀ {α : Type*} [TopologicalSpace α] (f : α → WithTop ℝ),
    IsClosed {p : α × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)} ↔
      ∀ r : ℝ, IsClosed (f ⁻¹' Iic (r : WithTop ℝ)))

section

variable {α : Type*} [TopologicalSpace α] {f : α → WithTop ℝ}
  (hf : LowerSemicontinuous f) (r : ℝ)

/- A lower semicontinuous `WithTop ℝ`-valued function has closed real sublevel sets. -/
#check (_root_.LowerSemicontinuous.isClosed_preimage hf (r : WithTop ℝ) :
  IsClosed (f ⁻¹' Iic (r : WithTop ℝ)))

end
