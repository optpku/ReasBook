/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Units
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_1_InputModel

/-!
# Notation 15.3.1 (foundation): the units `πᵢ = [pᵢ]ₙ ∈ Zₙ^*` of the primes up to `y`

Reusable primitive API for Shoup, §15.3 *An algorithm for factoring integers*. Fix the integer `n`
to be factored and the smoothness parameter `y`; let `p₁, …, p_k` be the primes up to `y`, and set

> `πᵢ := [pᵢ]ₙ ∈ Zₙ^*`   for `i = 1, …, k`.

Translation. "The primes up to `y`" is mathlib's finite set `Nat.primesLE y`, enumerated
increasingly by `Ch15.selectionPrime` (`i : Fin (Nat.primesLE y).card`). The residue unit `[pᵢ]ₙ` is
the repository atom `Ch15.primeUnit n (selectionPrime y i) h`, taken under the coprimality
`h : Nat.Coprime (selectionPrime y i) n` (without it the residue need not be a unit, e.g. for
`n = 2` and `pᵢ = 2`). Since a residue is a unit in `ZMod n` exactly when it is coprime to `n`,
the notation `πᵢ ∈ Zₙ^*` is intrinsically a notation for a unit, and the source-facing owner
`Ch15.primeUnits n y i h` takes the §15.3 standing assumptions `h : Ch15.IsFactorInput n y`, which
supply this coprimality through `primeUnits_coprime_of_isFactorInput`. The general
coprime-input constructor is kept separately as `Ch15.primeUnitsOfCoprime`.
-/

public section

namespace Ch15

/-- Under the §15.3 standing assumptions, every enumerated prime `pᵢ` up to `y` is coprime to the
integer `n` to be factored, so `πᵢ = [pᵢ]ₙ` is a unit. -/
theorem primeUnits_coprime_of_isFactorInput {n y : ℕ} (hn : IsFactorInput n y)
    (i : Fin (Nat.primesLE y).card) : Nat.Coprime (selectionPrime y i) n :=
  sorry

/-- The unit `πᵢ := [pᵢ]ₙ ∈ Zₙ^*` is the residue of the `i`-th prime `pᵢ = selectionPrime y i`
up to `y`, under the §15.3 standing assumptions on `n` and `y`. -/
noncomputable def primeUnits (n y : ℕ) (i : Fin (Nat.primesLE y).card) (h : IsFactorInput n y) :
    (ZMod n)ˣ :=
  primeUnit n (selectionPrime y i) (primeUnits_coprime_of_isFactorInput h i)

/-- Defining companion for `primeUnits`: the labelled unit family is the residue-unit constructor
applied to the enumerated prime `selectionPrime y i`. -/
theorem primeUnits_def (n y : ℕ) (i : Fin (Nat.primesLE y).card) (h : IsFactorInput n y) :
    primeUnits n y i h = primeUnit n (selectionPrime y i) (primeUnits_coprime_of_isFactorInput h i) :=
  sorry

/-- Display bridge for `primeUnits`: inside `ZMod n` the unit `πᵢ = [pᵢ]ₙ` reduces to the residue
of the `i`-th prime `pᵢ = selectionPrime y i`. -/
theorem primeUnits_coe (n y : ℕ) (i : Fin (Nat.primesLE y).card) (h : IsFactorInput n y) :
    (primeUnits n y i h : ZMod n) = (selectionPrime y i : ZMod n) :=
  sorry

/-- Coprimality companion for `primeUnits`: the unit `πᵢ = [pᵢ]ₙ` is built from the residue of the
enumerated prime `pᵢ`, which is coprime to `n`. -/
theorem primeUnits_coprime (n y : ℕ) (i : Fin (Nat.primesLE y).card) (h : IsFactorInput n y) :
    Nat.Coprime (selectionPrime y i) n :=
  primeUnits_coprime_of_isFactorInput h i

/-- The general residue-unit family: `[pᵢ]ₙ` as a unit whenever the enumerated prime `pᵢ` is
coprime to `n`. This does not require the §15.3 standing assumptions; use `primeUnits` for the
source-facing notation. -/
noncomputable def primeUnitsOfCoprime (n y : ℕ) (i : Fin (Nat.primesLE y).card)
    (h : Nat.Coprime (selectionPrime y i) n) : (ZMod n)ˣ :=
  primeUnit n (selectionPrime y i) h

/-- Defining companion for `primeUnitsOfCoprime`: it is the residue-unit constructor applied to the
enumerated prime `selectionPrime y i`. -/
theorem primeUnitsOfCoprime_def (n y : ℕ) (i : Fin (Nat.primesLE y).card)
    (h : Nat.Coprime (selectionPrime y i) n) :
    primeUnitsOfCoprime n y i h = primeUnit n (selectionPrime y i) h :=
  sorry

/-- Display bridge for `primeUnitsOfCoprime`: inside `ZMod n` the unit reduces to the residue of the
enumerated prime `selectionPrime y i`. -/
theorem primeUnitsOfCoprime_coe (n y : ℕ) (i : Fin (Nat.primesLE y).card)
    (h : Nat.Coprime (selectionPrime y i) n) :
    (primeUnitsOfCoprime n y i h : ZMod n) = (selectionPrime y i : ZMod n) :=
  sorry

end Ch15

end
