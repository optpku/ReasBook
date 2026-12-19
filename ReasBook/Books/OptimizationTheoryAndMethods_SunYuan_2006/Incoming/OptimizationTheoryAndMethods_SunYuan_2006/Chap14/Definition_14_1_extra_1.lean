/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter14.OneSidedDirectionalDeriv
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Calculus.RightDirectionalDerivative
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative

open Filter

universe u v

section

variable {X : Type u} {Z : Type v}
variable [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

-- Domain sampling for the local-Lipschitz bridge:
-- - mathlib core owners: `LipschitzOnWith`, `LocallyLipschitzOn`
-- - project comparison owner: `LocallyLipschitzAt`
-- - owner abstraction here: `LocallyLipschitzOn Y f`
-- - primitive pointwise clause: `∃ K t, t ∈ nhdsWithin x Y ∧ LipschitzOnWith K f t`
-- - derived API here: the source-facing pointwise bridge name
--   `LocallyLipschitzWithinAt Y f x`
-- The later directional/Clarke layer is genuinely real-valued and starts in the next section.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_1_extra_1.lean
Chapter14 Definition 14.1-extra-1: the global Lipschitz condition `(14.1.1)` on a set
and the canonical local-on-a-set owner are the mathlib notions
`LipschitzOnWith K f Y` and `LocallyLipschitzOn Y f`. -/
#check (_root_.LipschitzOnWith : NNReal → (X → Z) → Set X → Prop)
#check (_root_.LocallyLipschitzOn : Set X → (X → Z) → Prop)

/- Chapter14 Definition 14.1-extra-1 (1): `f` is Lipschitz near `x` within `Y`
when it is Lipschitz on some neighborhood of `x` relative to `Y`. -/
#check (_root_.LocallyLipschitzWithinAt :
  ∀ Y : Set X, (X → Z) → Y → Prop)

#check (_root_.locallyLipschitzWithinAt_iff :
  ∀ {Y : Set X} {f : X → Z} {x : Y},
    LocallyLipschitzWithinAt Y f x ↔
    ∃ K : NNReal, ∃ t ∈ nhdsWithin (x : X) Y, LipschitzOnWith K f t)

#check (_root_.LocallyLipschitzOn.locallyLipschitzWithinAt :
  ∀ {Y : Set X} {f : X → Z},
    LocallyLipschitzOn Y f → ∀ x : Y, LocallyLipschitzWithinAt Y f x)

#check (_root_.locallyLipschitzOn_iff_forall_locallyLipschitzWithinAt :
  ∀ {Y : Set X} {f : X → Z},
    LocallyLipschitzOn Y f ↔ ∀ x : Y, LocallyLipschitzWithinAt Y f x)

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- Chapter14 Definition 14.1-extra-1 (2): the directional derivative is the derivative
at zero along the admissible nonnegative times, with an explicit forward trace in `Y`
for all sufficiently small positive times. -/
#check (_root_.HasDirectionalTraceWithinDomain :
  ∀ Y : Set X, Y → X → Prop)

#check (_root_.hasDirectionalTraceWithinDomain_iff :
  ∀ {Y : Set X} {x : Y} {d : X},
    HasDirectionalTraceWithinDomain Y x d ↔
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (x : X) + t • d ∈ Y)

#check (_root_.directionalDerivWithinDomain :
  ∀ Y : Set X, Y → X → Set ℝ)

#check (_root_.mem_directionalDerivWithinDomain :
  ∀ {Y : Set X} {x : Y} {d : X} {t : ℝ},
    t ∈ directionalDerivWithinDomain Y x d ↔ 0 ≤ t ∧ (x : X) + t • d ∈ Y)

#check (_root_.HasDirectionalDerivWithinAt :
  ∀ Y : Set X, (X → ℝ) → ℝ → Y → X → Prop)

#check (_root_.hasDirectionalDerivWithinAt_iff :
  ∀ {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X},
    HasDirectionalDerivWithinAt Y f f' x d ↔
    HasDirectionalTraceWithinDomain Y x d ∧
      HasDerivWithinAt
        (fun t : ℝ ↦ f ((x : X) + t • d))
        f'
        (directionalDerivWithinDomain Y x d)
        0)

#check (_root_.directionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → ℝ)

#check (_root_.directionalDerivWithin_eq_derivWithin :
  ∀ (Y : Set X) (f : X → ℝ) (x : Y) (d : X),
    directionalDerivWithin Y f x d =
    derivWithin
      (fun t : ℝ ↦ f ((x : X) + t • d))
      (directionalDerivWithinDomain Y x d)
      0)

#check (_root_.directionalDerivWithinDomain_eventuallyEq_Ici :
  ∀ {Y : Set X} {x : Y} {d : X},
    HasDirectionalTraceWithinDomain Y x d →
      directionalDerivWithinDomain Y x d =ᶠ[nhds (0 : ℝ)] Set.Ici 0)

#check (_root_.HasDirectionalDerivWithinAt.directionalDerivWithin_eq :
  ∀ {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X},
    HasDirectionalDerivWithinAt Y f f' x d →
      directionalDerivWithin Y f x d = f')

/- Chapter14 Definition 14.1-extra-1 (3): the upper Dini derivative is the fixed-base
extended-real upper limit along positive admissible times. -/
#check (_root_.upperDiniDirectionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → EReal)

#check (_root_.upperDiniDirectionalDerivWithin_eq_limsup :
  ∀ (Y : Set X) (f : X → ℝ) (x : Y) (d : X),
    upperDiniDirectionalDerivWithin Y f x d =
    Filter.limsup
      (fun t : ℝ ↦ (((f ((x : X) + t • d) - f x) / t : ℝ) : EReal))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y})))

#check (_root_.directionalDerivWithinDomain_sdiff_zero_eq :
  ∀ {Y : Set X} {x : Y} {d : X},
    directionalDerivWithinDomain Y x d \ ({0} : Set ℝ) =
    Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y})

/- Chapter14 Definition 14.1-extra-1 (4): the Clarke generalized directional derivative
is the joint extended-real upper limit as `y → x` and `t → 0` with `t > 0` and
both `y` and `y + t • d` in the domain. Local Lipschitz continuity is a hypothesis
for later theorems. -/
#check (_root_.clarkeDirectionalDerivWithinDomain :
  Set X → X → Set (X × ℝ))

#check (_root_.mem_clarkeDirectionalDerivWithinDomain :
  ∀ {Y : Set X} {d : X} {p : X × ℝ},
    p ∈ clarkeDirectionalDerivWithinDomain Y d ↔ p.1 ∈ Y ∧ 0 < p.2 ∧ p.1 + p.2 • d ∈ Y)

#check (_root_.clarkeDirectionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → EReal)

#check (_root_.clarkeDirectionalDerivWithin_eq_limsup :
  ∀ (Y : Set X) (f : X → ℝ) (x : Y) (d : X),
    clarkeDirectionalDerivWithin Y f x d =
    Filter.limsup
      (fun p : X × ℝ ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal))
      (nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Y d)))

#check (@_root_.constantBasePair_tendsto_clarkeDirectionalDerivWithinDomain :
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Set X} {x : Y} {d : X},
    Tendsto
      (fun t : ℝ ↦ ((x : X), t))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0 ∩ {t : ℝ | (x : X) + t • d ∈ Y}))
      (nhdsWithin ((x : X), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Y d)))

/- Chapter14 Definition 14.1-extra-1 (5): relative local Lipschitz continuity implies
that the upper Dini derivative is at most the Clarke derivative. -/
#check (_root_.upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin :
  ∀ {Y : Set X} {f : X → ℝ} {x : Y} {d : X},
    LocallyLipschitzWithinAt Y f x →
      upperDiniDirectionalDerivWithin Y f x d ≤ clarkeDirectionalDerivWithin Y f x d)

/- Chapter14 Definition 14.1-extra-1 (6): if the directional derivative exists, the
upper Dini derivative equals it. -/
#check (_root_.upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt :
  ∀ {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X},
    HasDirectionalDerivWithinAt Y f f' x d →
      upperDiniDirectionalDerivWithin Y f x d = (f' : EReal))

/- Chapter14 Definition 14.1-extra-1 (7): directional differentiability requires a
directional derivative in every direction. -/
#check (_root_.DirectionallyDifferentiableWithinAt :
  ∀ Y : Set X, (X → ℝ) → Y → Prop)

#check (_root_.directionallyDifferentiableWithinAt_iff :
  ∀ {Y : Set X} {f : X → ℝ} {x : Y},
    DirectionallyDifferentiableWithinAt Y f x ↔
    ∀ d : X, ∃ f' : ℝ, HasDirectionalDerivWithinAt Y f f' x d)

#check (_root_.hasDirectionalDerivWithinAt_univ_iff_hasOneSidedDirectionalDerivAt :
  ∀ {f : X → ℝ} {f' : ℝ} {x d : X},
    HasDirectionalDerivWithinAt Set.univ f f' ⟨x, by simp⟩ d ↔
    HasOneSidedDirectionalDerivAt f f' x d)

#check (_root_.directionalDerivWithin_univ_eq_oneSidedDirectionalDeriv :
  ∀ (f : X → ℝ) (x d : X),
    directionalDerivWithin Set.univ f ⟨x, by simp⟩ d = oneSidedDirectionalDeriv f x d)

#check (_root_.directionallyDifferentiableWithinAt_univ_iff :
  ∀ {f : X → ℝ} {x : X},
    DirectionallyDifferentiableWithinAt Set.univ f ⟨x, by simp⟩ ↔
    ∀ d : X, ∃ f' : ℝ, HasOneSidedDirectionalDerivAt f f' x d)

/- Chapter14 Definition 14.1-extra-1 (8): regularity at a point means relative local
Lipschitz continuity, directional differentiability and agreement of the directional
and Clarke derivatives in every direction. -/
#check (_root_.ClarkeRegularWithinAt :
  ∀ Y : Set X, (X → ℝ) → Y → Prop)

#check (_root_.clarkeRegularWithinAt_iff :
  ∀ {Y : Set X} {f : X → ℝ} {x : Y},
    ClarkeRegularWithinAt Y f x ↔
    LocallyLipschitzWithinAt Y f x ∧
      DirectionallyDifferentiableWithinAt Y f x ∧
        ∀ d : X, (directionalDerivWithin Y f x d : EReal) =
          clarkeDirectionalDerivWithin Y f x d)

/- Chapter14 Definition 14.1-extra-1 (9): regularity on the domain means regularity
at every point of the domain. -/
#check (_root_.ClarkeRegularOn :
  Set X → (X → ℝ) → Prop)

#check (_root_.clarkeRegularOn_iff :
  ∀ {Y : Set X} {f : X → ℝ},
    ClarkeRegularOn Y f ↔ ∀ x : Y, ClarkeRegularWithinAt Y f x)

end
