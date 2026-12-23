/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.ExponentialGap

/-
Primary domain: scalar logarithmic stopping-index bounds coming from one-step exponential
comparisons.

Owner abstractions sampled before refining:
- `Real.stoppingIndex_le_one_add_sqrt_mul_logs` for the split logarithmic bound from a
  one-step exponential gap comparison;
- the accumulated-sum helper later used in `Proposition_2_33.lean`, which consumes the same
  one-step logarithmic bound termwise;
- `Real.log_mul` for the canonical combination of the constant logarithm
  `log (2 * (Qf - 1) / κ)` with the terminal ratio `log (ΔNext / ε)`;
- `Nat.cast_add` together with the standard cast arithmetic reducing the predecessor relation
  `jStar = jPrev + 1` to the owner exponent `((jStar : ℝ) - 1)`.

Best owner abstraction:
- `Real.stoppingIndex_le_one_add_sqrt_mul_logs` specialized to the terminal comparison at `k = 0`.

Source/core/bridge triage:
- source-facing: the textbook terminal stopping-index estimate of Lemma 2.28;
- core/canonical: `Real.stoppingIndex_le_one_add_sqrt_mul_logs`;
- bridge/view: the comparison chain through `previousInternalValue` and `objectiveGap`, which is
  kept only as proof input and not packaged as a parallel owner API.

Primitive data:
- the predecessor index `jPrev`, the terminal gap `ΔNext`, and the target accuracy `ε`;
- the source comparison data `previousInternalValue` and `objectiveGap`.

Derived API:
- the displayed logarithmic bound for `jStar`, obtained by deriving the one-step estimate on `ε`
  and then specializing the sequence theorem to the single step `k = 0`.

The positivity of `ΔNext` needed for the terminal logarithm is derived from `ε > 0` and the
comparison chain `ε ≤ previousInternalValue ≤ ((Qf - 1) / κ) * objectiveGap ≤ ... * ΔNext`, so no
separate terminal-gap positivity hypothesis is kept as primitive data.
-/

/- Lemma 2.28: if `Q_f > 1`, `κ > 0`, `ε > 0`, and if for the predecessor
index `j = j^* - 1` one has
`ε ≤ f^*(t_{N+1}; x_{N+1}, j; L) ≤ ((Q_f - 1) / κ) * (f(t_{N+1}; x_{N+1}, j) - f^*(t_{N+1}))`
and
`((Q_f - 1) / κ) * (f(t_{N+1}; x_{N+1}, j) - f^*(t_{N+1}))`
`≤ (2 * (Q_f - 1) / κ) * e^{-j / √Q_f} * Δ_{N+1}`,
then `j^* ≤ 1 + √Q_f * log (2 (Q_f - 1) Δ_{N+1} / (κ ε))`. -/
-- Proof sketch: the comparison chain gives the exponential estimate on `ε` from `ΔNext`.
-- Specialize `Real.stoppingIndex_le_one_add_sqrt_mul_logs` to `k = 0` with constant index
-- sequence `j` equal to `jStar` and gaps `Δ 0 = ΔNext` and `Δ 1 = ε`.
-- The same chain forces `ΔNext > 0`, and then `Real.log_mul` combines
-- `log (2 * (Qf - 1) / κ)` with `log (ΔNext / ε)`.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_28.lean -/
#check (_root_.Real.accuracyStoppingIndex_le_one_add_sqrt_mul_log :
  ∀ (Qf κ ε ΔNext : ℝ) (jStar jPrev : ℕ)
    {previousInternalValue objectiveGap : ℝ}
    (hQf : 1 < Qf) (hκ : 0 < κ) (hε : 0 < ε)
    (hjStar : jStar = jPrev + 1)
    (hLower : ε ≤ previousInternalValue)
    (hMiddle : previousInternalValue ≤ ((Qf - 1) / κ) * objectiveGap)
    (hUpper :
      ((Qf - 1) / κ) * objectiveGap ≤
        (2 * (Qf - 1) / κ) * Real.exp (-((jPrev : ℝ) / Real.sqrt Qf)) * ΔNext),
    (jStar : ℝ) ≤
      1 + Real.sqrt Qf * Real.log ((2 * (Qf - 1) * ΔNext) / (κ * ε)))
