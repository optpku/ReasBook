/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Topology.Order.Real
import ReasLib.Topology.Semicontinuity.WithTop

-- Domain-style sampling for this item:
-- * core/canonical owner in mathlib: `LowerSemicontinuous`
-- * canonical mathlib characterization APIs in the same domain:
--   `lowerSemicontinuous_iff_isClosed_preimage`,
--   `lowerSemicontinuous_iff_isClosed_epigraph`
-- * project-level characterizations used by the upstream source bridge:
--   `WithTop.lowerSemicontinuous_iff_isClosed_coe_epigraph`,
--   `WithTop.lowerSemicontinuous_iff_isClosed_coe_sublevel_sets`

section Definition1310

variable {α : Type*} [TopologicalSpace α]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_10.lean
Chapter01 Definition 1.3.10 checks the canonical predicate
`LowerSemicontinuous` for `WithTop ℝ`-valued functions. The source's ambient
specialization to `ℝⁿ` is a downstream specialization of this topological-domain
owner. Chapter01 Theorem 1.3.9 is the `bridge/view` layer: it identifies the same
notion with closedness of the real-height epigraph and of all real sublevel sets.
-/
#check (_root_.LowerSemicontinuous : (α → WithTop ℝ) → Prop)
#check (_root_.WithTop.lowerSemicontinuous_iff_isClosed_coe_epigraph :
  ∀ f : α → WithTop ℝ, LowerSemicontinuous f ↔
    IsClosed {p : α × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
#check (_root_.WithTop.lowerSemicontinuous_iff_isClosed_coe_sublevel_sets :
  ∀ f : α → WithTop ℝ, LowerSemicontinuous f ↔
    ∀ r : ℝ, IsClosed (f ⁻¹' Set.Iic (r : WithTop ℝ)))

end Definition1310
