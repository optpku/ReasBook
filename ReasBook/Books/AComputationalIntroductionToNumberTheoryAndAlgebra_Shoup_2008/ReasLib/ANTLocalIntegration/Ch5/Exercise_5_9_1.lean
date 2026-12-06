/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Source§5.5.5, Dickson specializations and the singular series.
The old main file asserted Dickson's conjecture from admissibility alone. Here
the density consequences explicitly assume the full conjecture. The positivity
and finite real convergence of D, the local factors, and equality of constants
are separate unconditional mathematical claims, as in the source paragraph.
-/

@[expose] public section

open Filter Asymptotics

namespace ANT.Ch5

noncomputable def omega {k : ℕ} (a b : Fin k → ℤ) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun m : ℕ ↦ (Finset.univ.prod (fun i : Fin k ↦ a i * (m : ℤ) + b i)) % (p : ℤ) = 0)).card

noncomputable def singularPartial {k : ℕ} (a b : Fin k → ℤ) (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (1 - (omega a b p : ℝ) / p) / (1 - (1 : ℝ) / p) ^ k

noncomputable def simultaneousPrimeCount {k : ℕ} (a b : Fin k → ℤ) (x : ℝ) : ℕ :=
  ((Finset.range ((Int.floor x).toNat + 1)).filter
    (fun m : ℕ ↦ 0 < m ∧ ∀ i : Fin k, 0 < a i * (m : ℤ) + b i ∧ (a i * (m : ℤ) + b i).natAbs.Prime)).card

/-- Dickson's conjecture is a fixed, explicit mathematical proposition, not an
arbitrary placeholder; it remains a hypothesis of the specialization theorem. -/
def DicksonConjecture : Prop :=
  ∀ k : ℕ, ∀ a b : Fin k → ℤ, (∀ i, 0 < a i) →
    Function.Injective (fun i ↦ (a i, b i)) →
    (∀ p : ℕ, Nat.Prime p → omega a b p < p) →
    ∀ D : ℝ, Tendsto (singularPartial a b) atTop (nhds D) →
      (fun x : ℝ ↦ (simultaneousPrimeCount a b x : ℝ)) ~[atTop]
        (fun x : ℝ ↦ D * x / Real.log x ^ k)

/-- Finite real limit and strict positivity express 0<D<infinity. -/
theorem singular_series_positive_finite {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ i, 0 < a i) (hdist : Function.Injective (fun i ↦ (a i, b i)))
    (hadm : ∀ p : ℕ, Nat.Prime p → omega a b p < p) :
    ∃ D : ℝ, 0 < D ∧ Tendsto (singularPartial a b) atTop (nhds D) := by sorry

def sophieA : Fin 2 → ℤ := ![1, 2]
def sophieB : Fin 2 → ℤ := ![0, 1]
def twinA : Fin 2 → ℤ := ![1, 1]
def twinB : Fin 2 → ℤ := ![0, 2]

noncomputable def commonConstantPartial (N : ℕ) : ℝ :=
  2 * ∏ p ∈ (Finset.range (N + 1)).filter (fun p ↦ Nat.Prime p ∧ 2 < p),
    (p : ℝ) * (p - 2) / (p - 1) ^ 2

theorem special_local_factors :
    omega sophieA sophieB 2 = 1 ∧ omega twinA twinB 2 = 1 ∧
    (∀ p : ℕ, Nat.Prime p → 2 < p →
      omega sophieA sophieB p = 2 ∧ omega twinA twinB p = 2) := by sorry

theorem identical_singular_partials (N : ℕ) (hN : 2 ≤ N) :
    singularPartial sophieA sophieB N = commonConstantPartial N ∧
      singularPartial twinA twinB N = commonConstantPartial N := by sorry

/-- Both prime-counting density conclusions use the SAME C and both remain
conditional on Dickson's conjecture; no open conjecture is proved unconditionally. -/
theorem dickson_specializations (hDickson : DicksonConjecture) :
    ∃ C : ℝ, 0 < C ∧ Tendsto commonConstantPartial atTop (nhds C) ∧
      (fun x : ℝ ↦ (simultaneousPrimeCount sophieA sophieB x : ℝ)) ~[atTop]
        (fun x : ℝ ↦ C * x / Real.log x ^ 2) ∧
      (fun x : ℝ ↦ (simultaneousPrimeCount twinA twinB x : ℝ)) ~[atTop]
        (fun x : ℝ ↦ C * x / Real.log x ^ 2) := by sorry

end ANT.Ch5

end
