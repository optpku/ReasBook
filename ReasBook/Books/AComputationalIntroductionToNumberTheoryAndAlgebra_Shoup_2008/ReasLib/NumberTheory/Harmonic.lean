/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.UnitsSum

/-!
# Divisibility of the numerator of the harmonic sum

For an odd prime `p`, the reduced fraction `harmonic (p - 1) = ∑_{i = 1}^{p - 1} 1 / i` has a
numerator divisible by `p`, `(p : ℤ) ∣ (harmonic (p - 1)).num`. Equivalently, the class of the
harmonic sum in the residue ring `ZMod p` vanishes, `∑ i ∈ Finset.Icc 1 (p - 1), (i : ZMod p)⁻¹ = 0`.

The hypothesis `Odd p` is exactly the condition making the unit sum over `(ZMod p)ˣ` vanish for a
prime `p`, and the two statements are linked by clearing denominators in `ZMod p`.
-/

public section

open Finset

namespace Harmonic

/-- For an odd prime `p`, the numerator in lowest terms of the harmonic sum
`harmonic (p - 1) = ∑_{i = 1}^{p - 1} 1 / i` is divisible by `p`,
`(p : ℤ) ∣ (harmonic (p - 1)).num`. -/
theorem harmonic_num_dvd (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (p : ℤ) ∣ (harmonic (p - 1)).num := sorry

/-- For an odd prime `p`, the class in `ZMod p` of the harmonic sum
`∑_{i = 1}^{p - 1} 1 / i`, namely `∑ i ∈ Finset.Icc 1 (p - 1), (i : ZMod p)⁻¹`, vanishes. -/
theorem sum_Icc_inv_eq_zero (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    (∑ i ∈ Finset.Icc 1 (p - 1), ((i : ZMod p))⁻¹) = 0 := sorry

end Harmonic

end
