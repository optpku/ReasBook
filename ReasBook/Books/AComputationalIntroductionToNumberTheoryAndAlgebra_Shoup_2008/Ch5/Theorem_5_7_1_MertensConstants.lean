/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_PrimeSums
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Basic

/-!
# The Mertens and Meissel–Mertens constants of Theorem 5.7.1

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.3 ("Explicit
estimates"), Theorem 5.19 (item label "Theorem 5.7.1"), clauses (iv) and (v) bound
`∑_{p ≤ x} 1/p` by `log log x + A` and `∏_{p ≤ x} (1 - 1/p)` by `B₁ / log x`, where the source
prints the decimal expansions `A ≈ 0.261497212847643` and `B₁ ≈ 0.561459483566885`.

Mathlib owns neither constant, so this foundation module names them through their classical
defining limits, using the total construction `Filter.limUnder atTop` (no `Classical.choice`
witness package is exposed and no `axiom` is introduced):

* `Nat.mertensConstantA` is the Meissel–Mertens constant, the limit of
  `∑_{p ≤ x} 1/p - log log x`;
* `Nat.mertensConstantB₁` is the Mertens constant, the limit of `log x · ∏_{p ≤ x} (1 - 1/p)`.

The identifying limiting relations are the companion `*_spec` lemmas, which are the honest
source of the decimal expansions. The main file `Ch5/Theorem_5_7_1.lean` uses these fixed
constants directly in its bound statements and records the printed decimals in its
`_of_decimal_window` companions.
-/

@[expose] public section

open Filter Topology

namespace Nat

/-- Theorem 5.7.1 foundation: the Meissel–Mertens constant `A`, the limit of
`∑_{p ≤ x} 1/p - log log x` as `x → ∞`, defined by the total construction `Filter.limUnder atTop`
and characterized by `Nat.mertensConstantA_spec`. This is the constant appearing in clause (iv) of
the source theorem, there printed as `A ≈ 0.261497212847643`. -/
noncomputable def mertensConstantA : ℝ :=
  limUnder atTop fun x : ℝ ↦ sumPrimeReciprocals x - Real.log (Real.log x)

/-- The defining limit of the Meissel–Mertens constant: `∑_{p ≤ x} 1/p - log log x` tends to
`Nat.mertensConstantA`. This is the characteristic property that the source's printed decimal
`A ≈ 0.261497212847643` describes. -/
theorem mertensConstantA_spec :
    Tendsto (fun x : ℝ ↦ sumPrimeReciprocals x - Real.log (Real.log x)) atTop
      (𝓝 mertensConstantA) :=
  sorry

/-- Definitional unfolding of `Nat.mertensConstantA` as the `atTop` limit of
`∑_{p ≤ x} 1/p - log log x`. -/
theorem mertensConstantA_def :
    mertensConstantA = limUnder atTop fun x : ℝ ↦ sumPrimeReciprocals x - Real.log (Real.log x) :=
  sorry

/-- Theorem 5.7.1 foundation: the Mertens constant `B₁`, the limit of
`log x · ∏_{p ≤ x} (1 - 1/p)` as `x → ∞`, defined by the total construction `Filter.limUnder
atTop` and characterized by `Nat.mertensConstantB₁_spec`. This is the constant appearing in
clause (v) of the source theorem, there printed as `B₁ ≈ 0.561459483566885`. -/
noncomputable def mertensConstantB₁ : ℝ :=
  limUnder atTop fun x : ℝ ↦ Real.log x * prodOneSubPrimeReciprocal x

/-- The defining limit of the Mertens constant `B₁`: `log x · ∏_{p ≤ x} (1 - 1/p)` tends to
`Nat.mertensConstantB₁`. This is the characteristic property that the source's printed decimal
`B₁ ≈ 0.561459483566885` describes. -/
theorem mertensConstantB₁_spec :
    Tendsto (fun x : ℝ ↦ Real.log x * prodOneSubPrimeReciprocal x) atTop
      (𝓝 mertensConstantB₁) :=
  sorry

/-- Definitional unfolding of `Nat.mertensConstantB₁` as the `atTop` limit of
`log x · ∏_{p ≤ x} (1 - 1/p)`. -/
theorem mertensConstantB₁_def :
    mertensConstantB₁ = limUnder atTop fun x : ℝ ↦ Real.log x * prodOneSubPrimeReciprocal x :=
  sorry

end Nat
