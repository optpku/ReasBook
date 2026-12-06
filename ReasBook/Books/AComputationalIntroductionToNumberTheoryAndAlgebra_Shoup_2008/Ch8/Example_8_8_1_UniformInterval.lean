/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Order.Interval.Finset.Basic

/-!
# Uniform laws on integer intervals `{1, …, m}`

Reusable primitive API for the interval-uniform laws appearing in §8.8 of the book: the uniform
law on the finite value set `{1, …, m}`, together with the value-preserving inclusion of
`{1, …, m - δ}` into `{1, …, m}`, which places two such laws on a common finite carrier so
that a statistical distance can be formed between them.

These are concrete deterministic data (laws and maps), independent of the numeric example that
uses them, so downstream items can import this module without importing the full example.
-/

open MeasureTheory ProbabilityTheory ENNReal

@[expose] public section

namespace ProbabilityTheory

namespace PMF

/-- The uniform law on the finite value set `{1, …, m}` (for `1 ≤ m`): mathlib's
`PMF.uniformOfFinset` applied to the whole finite subtype `Finset.Icc 1 m` (whose `Fintype`
instance is `Finset.fintypeCoeSort`), with the value `1` as the explicit nonemptiness witness.
The carrier is that finite subtype, so that laws for different upper bounds can be compared on
one common finite value type. -/
noncomputable def uniformOnIcc (m : ℕ) (hm : 1 ≤ m) : PMF (Finset.Icc 1 m) :=
  haveI : Fintype (Finset.Icc 1 m) := Finset.fintypeCoeSort (Finset.Icc 1 m)
  PMF.uniformOfFinset (Finset.univ : Finset (Finset.Icc 1 m))
    ⟨⟨(1 : ℕ), Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩, Finset.mem_univ _⟩

/-- Point masses of `PMF.uniformOnIcc`: the equal mass `1 / m` at every value of the interval
`{1, …, m}`. -/
theorem uniformOnIcc_apply (m : ℕ) (hm : 1 ≤ m) (x : Finset.Icc 1 m) :
    uniformOnIcc m hm x = (m : ℝ≥0∞)⁻¹ :=
  sorry

/-- Masses of `PMF.uniformOnIcc` are independent of the value: this is the graph-area reading of
the two nested uniform laws in §8.8. -/
theorem uniformOnIcc_apply_eq (m : ℕ) (hm : 1 ≤ m) (x y : Finset.Icc 1 m) :
    uniformOnIcc m hm x = uniformOnIcc m hm y :=
  sorry

/-- The inclusion of the value set `{1, …, m - δ}` into `{1, …, m}`, sending a value to itself.
It places the smaller uniform law on the common value set `Finset.Icc 1 m` of the larger one. -/
def iccToIcc (m δ : ℕ) : Finset.Icc 1 (m - δ) → Finset.Icc 1 m :=
  fun k ↦ ⟨Subtype.val k, Finset.Icc_subset_Icc_right (Nat.sub_le m δ) k.2⟩

/-- `PMF.iccToIcc` is injective, so pushing a law forward along it does not collapse distinct
values. -/
theorem iccToIcc_injective (m δ : ℕ) : Function.Injective (iccToIcc m δ) :=
  sorry

/-- `1 ≤ m - δ` when `δ < m`, so the smaller interval `{1, …, m - δ}` is nonempty. -/
theorem one_le_sub_of_lt {m δ : ℕ} (hδm : δ < m) : 1 ≤ m - δ :=
  Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hδm)

end PMF

end ProbabilityTheory
