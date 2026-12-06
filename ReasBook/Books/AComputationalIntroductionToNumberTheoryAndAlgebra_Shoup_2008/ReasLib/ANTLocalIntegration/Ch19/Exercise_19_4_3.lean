/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.Finite.Trace

/-! Exercise 19.4.3 = printed Exercise 19.8, all three parts.
The expansion at infinity uses T = X⁻¹ and ordinary power series in T. This
avoids a Laurent series with infinitely many negative exponents, which is not
an element of the usual Laurent-series field at X = 0. -/
@[expose] public section
namespace ANTLocal.Ch19.TraceSequence
open Polynomial
universe u
variable {F : Type u} [Field F] [Fintype F]

noncomputable def traceSequence (f : F[X]) [Fact (Irreducible f)] (n : ℕ) : F :=
  Algebra.trace F (AdjoinRoot f) (AdjoinRoot.root f ^ n)

/-- X^(-ℓ) f'(X), expressed as a polynomial in T=X⁻¹. -/
noncomputable def derivativeNumerator (f : F[X]) : F[X] :=
  ∑ i ∈ Finset.range f.natDegree,
    Polynomial.monomial (f.natDegree - i) (((i + 1 : ℕ) : F) * f.coeff (i + 1))

noncomputable def logarithmicDerivativeAtInfinity (f : F[X]) : PowerSeries F :=
  (derivativeNumerator f).toPowerSeries * (f.reverse.toPowerSeries)⁻¹

/-- Part (a): the coefficient of X^(-j), j≥1, is Tr(ξ^(j-1)). -/
theorem logarithmicDerivative_expansion (f : F[X]) [Fact (Irreducible f)]
    (hf : f.Monic) :
    logarithmicDerivativeAtInfinity f =
      PowerSeries.mk (fun j => if j = 0 then 0 else traceSequence f (j - 1)) := by
  sorry

/-- A polynomial annihilates a sequence by the forward-shift recurrence. -/
def Annihilates (g : F[X]) (s : ℕ → F) : Prop :=
  ∀ n, ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i * s (n + i) = 0

/-- Part (b), including minimality: the annihilator ideal is exactly (f). -/
theorem traceSequence_annihilator (f : F[X]) [Fact (Irreducible f)]
    (hf : f.Monic) (g : F[X]) :
    Annihilates g (traceSequence f) ↔ f ∣ g := by
  sorry

/-- Part (c): a primitive polynomial gives the full period q^ℓ−1.
Minimal period is required, rather than merely a period dividing q^ℓ−1. -/
theorem exists_full_period (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ (f : F[X]) (h : Irreducible f),
      f.Monic ∧ f.natDegree = ℓ ∧
      letI : Fact (Irreducible f) := ⟨h⟩
      (∀ n, traceSequence f (n + (Fintype.card F ^ ℓ - 1)) = traceSequence f n) ∧
      (∀ t > 0, (∀ n, traceSequence f (n + t) = traceSequence f n) →
        Fintype.card F ^ ℓ - 1 ≤ t) := by
  sorry
end ANTLocal.Ch19.TraceSequence
