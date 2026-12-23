/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Convergence.QOrder

open Filter

universe u

variable {E : Type u} [NormedAddCommGroup E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_5_extra_1.lean: A sequence has Q-order α with positive quotient limit β
when α ≥ 1, the sequence tends to its proposed limit, and its adjacent norm-error
quotient of order α tends to β. Eventual nonvanishing follows from the positive limit. -/
#check (_root_.HasQOrderConvergenceTo : (ℕ → E) → E → ℝ → ℝ → Prop)

#check (_root_.qErrorRatio : (ℕ → E) → E → ℝ → ℕ → ℝ)

#check (_root_.qErrorRatio_apply :
    ∀ (x : ℕ → E) (xStar : E) (α : ℝ) (k : ℕ),
      qErrorRatio x xStar α k = ‖x (k + 1) - xStar‖ / Real.rpow ‖x k - xStar‖ α)

#check (_root_.HasQRatioConvergenceTo : (ℕ → E) → E → ℝ → ℝ → Prop)

#check (_root_.hasQRatioConvergenceTo_iff :
    ∀ (x : ℕ → E) (xStar : E) (α β : ℝ), HasQRatioConvergenceTo x xStar α β ↔
      Tendsto x atTop (nhds xStar) ∧
        (∀ᶠ k in atTop, x k ≠ xStar) ∧
        Tendsto (qErrorRatio x xStar α) atTop (nhds β))

#check (_root_.hasQOrderConvergenceTo_iff :
    ∀ (x : ℕ → E) (xStar : E) (α β : ℝ), HasQOrderConvergenceTo x xStar α β ↔
      1 ≤ α ∧ 0 < β ∧ Tendsto x atTop (nhds xStar) ∧
        Tendsto (qErrorRatio x xStar α) atTop (nhds β))

#check (_root_.HasQOrderConvergenceTo.eventually_ne :
    ∀ {x : ℕ → E} {xStar : E} {α β : ℝ},
      HasQOrderConvergenceTo x xStar α β → ∀ᶠ k in atTop, x k ≠ xStar)

#check (_root_.HasQOrderConvergenceTo.toHasQRatioConvergenceTo :
    ∀ {x : ℕ → E} {xStar : E} {α β : ℝ},
      HasQOrderConvergenceTo x xStar α β → HasQRatioConvergenceTo x xStar α β)

#check (_root_.HasQOrderConvergenceTo.hasEventualRpowErrorEstimateTo :
    ∀ {x : ℕ → E} {xStar : E} {α β : ℝ},
    HasQOrderConvergenceTo x xStar α β → ∃ C ∈ Set.Ioi (0 : ℝ),
      ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ C * Real.rpow ‖x k - xStar‖ α)

#check (_root_.HasQLinearConvergenceTo : (ℕ → E) → E → Prop)

#check (_root_.hasQLinearConvergenceTo_iff :
    ∀ (x : ℕ → E) (xStar : E), HasQLinearConvergenceTo x xStar ↔
      ∃ β : ℝ, β < 1 ∧ HasQOrderConvergenceTo x xStar 1 β)

#check (_root_.HasQSuperlinearConvergenceTo : (ℕ → E) → E → Prop)

#check (_root_.hasQSuperlinearConvergenceTo_iff :
    ∀ (x : ℕ → E) (xStar : E), HasQSuperlinearConvergenceTo x xStar ↔
      Tendsto x atTop (nhds xStar) ∧
        Tendsto (qErrorRatio x xStar 1) atTop (nhds 0))

#check (_root_.HasQSuperlinearConvergenceTo.toHasQRatioConvergenceTo :
    ∀ {x : ℕ → E} {xStar : E}, HasQSuperlinearConvergenceTo x xStar →
      (∀ᶠ k in atTop, x k ≠ xStar) → HasQRatioConvergenceTo x xStar 1 0)

#check (_root_.HasQOrderConvergenceTo.hasQSuperlinearConvergenceTo :
    ∀ {x : ℕ → E} {xStar : E} {α β : ℝ},
      HasQOrderConvergenceTo x xStar α β → 1 < α → HasQSuperlinearConvergenceTo x xStar)

#check (_root_.HasQQuadraticConvergenceTo : (ℕ → E) → E → Prop)

#check (_root_.hasQQuadraticConvergenceTo_iff :
    ∀ (x : ℕ → E) (xStar : E), HasQQuadraticConvergenceTo x xStar ↔
      ∃ β : ℝ, HasQOrderConvergenceTo x xStar 2 β)

#check (_root_.hasQSuperlinearConvergenceTo_of_hasQQuadraticConvergenceTo :
    ∀ {x : ℕ → E} {xStar : E},
      HasQQuadraticConvergenceTo x xStar → HasQSuperlinearConvergenceTo x xStar)

section

variable {x : ℕ → E} {xStar : E} {α β : ℝ}

/- Each convergence predicate is proof-irrelevant. -/
#check (@_root_.instSubsingleton (HasQRatioConvergenceTo x xStar α β) :
    Subsingleton (HasQRatioConvergenceTo x xStar α β))
#check (@_root_.instSubsingleton (HasQOrderConvergenceTo x xStar α β) :
    Subsingleton (HasQOrderConvergenceTo x xStar α β))
#check (@_root_.instSubsingleton (HasQSuperlinearConvergenceTo x xStar) :
    Subsingleton (HasQSuperlinearConvergenceTo x xStar))

end
