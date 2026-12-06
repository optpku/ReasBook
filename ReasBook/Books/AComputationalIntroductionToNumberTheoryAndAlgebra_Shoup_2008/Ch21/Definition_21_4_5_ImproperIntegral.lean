/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_4_PiecewiseContinuous

/-!
# Improper integrals on `[a, ∞)`

Shoup, Definition 21.4.5: a real-valued function is piecewise continuous on `[a, ∞)` when it is
piecewise continuous on every closed interval `[a, b]` with `a ≤ b`. For such a function the
improper integral `∫ₐ^∞ f` is the limit of `∫ₐᵇ f` as `b → ∞`, when that limit exists.

The tail predicate and the limit of the interval-integral map are kept separate. The source's
existence clause is split into the pure convergence predicate `ImproperIntegrableOnIci f a` and the
combined `HasImproperIntegralOnIci f a`, which bundles tail piecewise continuity with the finite
existence of the limit. There is no total fallback-valued improper integral: the value is only
observable from an existence witness through `HasImproperIntegralOnIci.value`, with specification
`tendsto_value` and well-definedness `value_eq`.
-/

public section

/-- A function `f : ℝ → ℝ` is piecewise continuous on the tail `[a, ∞)` when it is piecewise
continuous on every closed interval `[a, b]` with `a ≤ b`. -/
def PiecewiseContinuousOnIci (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, a ≤ b → PiecewiseContinuousOn f a b

namespace PiecewiseContinuousOnIci

/-- Normal form for tail piecewise continuity: `f` is piecewise continuous on `[a, ∞)` exactly when
it is piecewise continuous on `[a, b]` for every `b ≥ a`. -/
theorem iff_forall (f : ℝ → ℝ) (a : ℝ) :
    PiecewiseContinuousOnIci f a ↔ ∀ b : ℝ, a ≤ b → PiecewiseContinuousOn f a b := sorry

/-- Tail piecewise continuity is preserved when the starting point is increased. -/
theorem mono_start {f : ℝ → ℝ} {a a' : ℝ} (h : PiecewiseContinuousOnIci f a) (ha : a ≤ a') :
    PiecewiseContinuousOnIci f a' := sorry

end PiecewiseContinuousOnIci

/-- The map `b ↦ ∫ₐᵇ f(t) dt` whose limit at infinity is the improper integral `∫ₐ^∞ f`. -/
noncomputable def tailIntervalIntegral (f : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun b => ∫ t in a..b, f t

/-- The tail interval integral is the ordinary closed-interval integral. -/
theorem tailIntervalIntegral_apply (f : ℝ → ℝ) (a b : ℝ) :
    tailIntervalIntegral f a b = ∫ t in a..b, f t := sorry

/-- The convergence half of Definition 21.4.5: the interval integrals `∫ₐᵇ f(t) dt` tend to a
real limit as `b → ∞`. This is the source's condition "provided the limit exists", stated without
the tail piecewise-continuity hypothesis so that analytic convergence statements need only the
integrand. -/
def ImproperIntegrableOnIci (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds L)

namespace ImproperIntegrableOnIci

/-- Normal form for improper integrability on `[a, ∞)`: the tail interval integrals tend to some
real limit. -/
theorem iff_exists_tendsto (f : ℝ → ℝ) (a : ℝ) :
    ImproperIntegrableOnIci f a ↔
      ∃ L : ℝ, Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds L) :=
  Iff.rfl

/-- The limit value supplied by convergence of the interval integrals on `[a, ∞)`. -/
noncomputable def limit (h : ImproperIntegrableOnIci f a) : ℝ := Classical.choose h

/-- The chosen `ImproperIntegrableOnIci.limit` is the limit of the tail interval integrals. -/
theorem tendsto_limit (h : ImproperIntegrableOnIci f a) :
    Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds h.limit) :=
  Classical.choose_spec h

end ImproperIntegrableOnIci

/-- The source condition that `f` is piecewise continuous on `[a, ∞)` and that the improper
integral `∫ₐ^∞ f` exists as a finite real limit of the interval integrals. The existence is a
proposition, so the owner stays in `Prop`; the limit value is observed from a witness below. -/
structure HasImproperIntegralOnIci (f : ℝ → ℝ) (a : ℝ) : Prop where
  /-- The integrand is piecewise continuous on every `[a, b]` with `a ≤ b`. -/
  piecewise : PiecewiseContinuousOnIci f a
  /-- The tail interval integrals converge to a real limit. -/
  improperIntegrable : ImproperIntegrableOnIci f a

namespace HasImproperIntegralOnIci

/-- Construct `HasImproperIntegralOnIci f a` from the source's two explicit clauses: tail
piecewise continuity and convergence of the interval integrals. This is the visible constructor for
the `Prop`-valued existence owner; because that owner lives in `Prop`, the constructor is a
theorem rather than a `def`. -/
theorem ofPiecewise (f : ℝ → ℝ) (a : ℝ) (hpiecewise : PiecewiseContinuousOnIci f a)
    (hconverges : ImproperIntegrableOnIci f a) : HasImproperIntegralOnIci f a where
  piecewise := hpiecewise
  improperIntegrable := hconverges

/-- The convergence condition underlying an improper integral on `[a, ∞)`. -/
theorem improperIntegrable_of (h : HasImproperIntegralOnIci f a) : ImproperIntegrableOnIci f a :=
  h.improperIntegrable

/-- Specification of `HasImproperIntegralOnIci`: both the tail piecewise-continuity clause and the
finite existence of the interval-integral limit hold. -/
theorem hasLimit_iff (f : ℝ → ℝ) (a : ℝ) :
    HasImproperIntegralOnIci f a ↔ PiecewiseContinuousOnIci f a ∧ ImproperIntegrableOnIci f a :=
  ⟨fun h ↦ ⟨h.piecewise, h.improperIntegrable⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The value of the improper integral `∫ₐ^∞ f(t) dt` carried by an existence witness. -/
noncomputable def value (h : HasImproperIntegralOnIci f a) : ℝ :=
  h.improperIntegrable.limit

/-- The improper-integral value is the limit of the tail interval integrals. -/
theorem tendsto_value (h : HasImproperIntegralOnIci f a) :
    Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds h.value) :=
  h.improperIntegrable.tendsto_limit

/-- Well-definedness of the improper-integral value: any other limit is the same. -/
theorem value_eq_of_tendsto (h : HasImproperIntegralOnIci f a) {L : ℝ}
    (hL : Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds L)) : h.value = L := sorry

/-- Two existence witnesses for the improper integral on `[a, ∞)` have the same value. -/
theorem value_eq (h h' : HasImproperIntegralOnIci f a) : h.value = h'.value := sorry

/-- The observed improper-integral value of `h` is `L` exactly when the interval integrals
`∫ₐᵇ f(t) dt` tend to `L` as `b → ∞`. -/
theorem value_iff_tendsto (h : HasImproperIntegralOnIci f a) (L : ℝ) :
    h.value = L ↔ Filter.Tendsto (tailIntervalIntegral f a) Filter.atTop (nhds L) := sorry

end HasImproperIntegralOnIci
end
