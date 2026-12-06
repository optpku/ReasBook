/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_6_2

/-!
# Exercise 5.10.1 (Shoup, §5.6 "Notes"): the Riemann hypothesis and the error term `π − li`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.6 "Notes" (item label
"Exercise 5.10.1") records the history of the connection between the Riemann hypothesis and the
error term in the prime number theorem. Riemann (1859) showed that his conjecture about the zeros
of the zeta function — `RiemannHypothesis`, see `Ch5.Conjecture_5_6_2` — is equivalent to

  `π(x) = li(x) + O(x^{1/2 + ε})`   for every fixed `ε > 0`,

and von Koch (1901) strengthened this to

  `π(x) = li(x) + O(x^{1/2} log x)`, with `RiemannHypothesis` holding
  if and only if this holds.

The source finally remarks that Conjecture 5.16 (this repository's sibling item
`Ch5/Conjecture_5_6_1`, not imported here because that file redeclares
`Nat.logarithmicIntegral`), the bound `|π(x) − li(x)| < x^{1/2} log x` for `x ≥ 2.01`) follows
from
`RiemannHypothesis`; that consequence is stated below with the source's threshold `2.01`.

Here `π` is the real-indexed prime count `Nat.primeCountingReal`, `li` is the chapter's
logarithmic integral `Nat.logarithmicIntegral x = ∫ t in (2 : ℝ)..x, 1 / log t`, and
`x^{1/2}` is the real power `x ^ (1 / 2 : ℝ)`.

The conditional assumption is passed as an explicit hypothesis `hRH : RiemannHypothesis`, never as
an axiom or instance. The source's `O` notation is spelled by `Asymptotics.IsBigO` at `atTop`,
with the implied constant left existential; the explicit-constant view is provided by the
`Asymptotics.IsBigOWith` bridge.
The historical attributions and the Crandall–Pomerance reference remain commentary.

The canonical owners used here already exist; the labelled `#check` block records them.

```
#check RiemannHypothesis
#check Nat.primeCountingReal
#check Nat.logarithmicIntegral
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
```
-/

open Filter Asymptotics

namespace Nat

@[expose] public section

/-- Exercise 5.10.1 (1) (Shoup, §5.6, Riemann 1859): the Riemann hypothesis implies, for each
fixed `ε > 0`, the asymptotic estimate `π(x) − li(x) = O(x^{1/2 + ε})`, written here as
`Asymptotics.IsBigO atTop (fun x ↦ (π x : ℝ) − li x) (fun x ↦ x ^ (1 / 2 + ε))`, where
`π = Nat.primeCountingReal` and `li = Nat.logarithmicIntegral`. The implied constant may depend on
`ε`, as recorded by the free `ε` binder. -/
theorem exercises5101_liError_isBigO_rpow_of_riemannHypothesis
    (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
      (fun x : ℝ ↦ x ^ (1 / 2 + ε)) :=
  sorry

/-- Exercise 5.10.1 (2) (Shoup, §5.6, von Koch 1901, forward direction): the Riemann hypothesis
implies the asymptotic estimate `π(x) − li(x) = O(x^{1/2} log x)`, written here as
`Asymptotics.IsBigO atTop (fun x ↦ (π x : ℝ) − li x) (fun x ↦ x ^ (1 / 2 : ℝ) * Real.log x)`. -/
theorem exercises5101_liError_isBigO_mul_log_of_riemannHypothesis
    (hRH : RiemannHypothesis) :
    IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x) :=
  sorry

/-- Exercise 5.10.1 (3) (Shoup, §5.6, von Koch 1901): the Riemann hypothesis holds if and only if
`π(x) − li(x) = O(x^{1/2} log x)`, written here as
`Asymptotics.IsBigO atTop (fun x ↦ (π x : ℝ) − li x) (fun x ↦ x ^ (1 / 2 : ℝ) * Real.log x)`. -/
theorem exercises5101_liError_isBigO_mul_log_iff_riemannHypothesis :
    IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x) ↔
      RiemannHypothesis :=
  sorry

/-- Exercise 5.10.1 (4) (Shoup, §5.6): the Riemann hypothesis implies Conjecture 5.16
(`Ch5.Conjecture_5_6_1`), namely `|π(x) − li(x)| < x^{1/2} · log x` for every real `x ≥ 2.01`. The
source states this bound as Conjecture 5.16, whose repository label is Conjecture 5.6.1. -/
theorem exercises5101_liError_lt_rpow_mul_log_of_riemannHypothesis
    (hRH : RiemannHypothesis) {x : ℝ} (hx : 2.01 ≤ x) :
    |(primeCountingReal x : ℝ) - logarithmicIntegral x| < x ^ (1 / 2 : ℝ) * Real.log x :=
  sorry

/-- Unlabelled bridge: the von Koch estimate of Exercise 5.10.1 (2) in the explicit-constant form
`Asymptotics.IsBigOWith C atTop (fun x ↦ (π x : ℝ) − li x) (fun x ↦ x ^ (1 / 2 : ℝ) * Real.log x)`,
meaning `‖π x − li x‖ ≤ C * ‖x^{1/2} log x‖` eventually along `atTop`. The constant is the witness
produced from (2) by `Asymptotics.IsBigO.isBigOWith`. -/
theorem exercises5101_liError_isBigOWith_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 ≤ C ∧
      IsBigOWith C atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
        (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.log x) :=
  sorry

theorem exercises5101_liError_isBigO_rpow_iff_riemannHypothesis :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ) - logarithmicIntegral x)
        (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  sorry

end

end Nat
