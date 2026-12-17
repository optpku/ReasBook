/-
Authors: Yankun Wang
-/

module
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_2_MultipleSeries
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_2_EulerProduct
public section
open MultiplicativeTuple
/-- The source multiple Dirichlet series, with positive-coordinate summation. -/
@[expose] noncomputable abbrev multipleDirichletSeries {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (s : Fin r → ℂ) : ℂ := MultipleSeries f s
theorem multipleDirichletSeries_eq {r : ℕ} (f : (Fin r → ℕ) → ℂ) (s : Fin r → ℂ) :
    multipleDirichletSeries f s = ∑' n, multipleSeriesTerm f s n := rfl
/-- Literal-PDF reading of the restricted-prime product criterion.
`Multipliable` means that the finite products have a limit; whether the author
intends a nonzero product limit is not specified in the display. This is a
source claim only, not a certified theorem or an assumption used in proofs. -/
def OriginalPDFConvergenceStatement (r : ℕ) : Prop :=
  1 ≤ r → ∀ (f : (Fin r → ℕ) → ℂ), IsMultiplicative f → ∀ s,
    Summable (fun n ↦ ‖multipleSeriesTerm f s n‖) ↔
      Multipliable (fun p : {p : ℕ // p.Prime} ↦ restrictedLocalAbsFactor f s p)
/-- Candidate standard criterion. Local series convergence is explicit because
Mathlib's `tsum` is totalized even for divergent series. This version is not
silently substituted for the literal PDF and has no proof yet. -/
def StandardAbsoluteConvergenceStatement (r : ℕ) : Prop :=
  1 ≤ r → ∀ (f : (Fin r → ℕ) → ℂ), IsMultiplicative f → ∀ s,
    Summable (fun n ↦ ‖multipleSeriesTerm f s n‖) ↔
      (∀ p : {p : ℕ // p.Prime}, Summable (primePowerAbsSummand f s p)) ∧
        Summable (fun p : {p : ℕ // p.Prime} ↦ restrictedLocalAbsFactor f s p)
/-- The source Euler product expansion under absolute convergence.
Proof pending; a Prop definition introduces no axiom. -/
def EulerProductExpansionStatement (r : ℕ) : Prop :=
  1 ≤ r → ∀ (f : (Fin r → ℕ) → ℂ), IsMultiplicative f → ∀ s,
    Summable (fun n ↦ ‖multipleSeriesTerm f s n‖) →
      multipleDirichletSeries f s = eulerProduct f s
end
