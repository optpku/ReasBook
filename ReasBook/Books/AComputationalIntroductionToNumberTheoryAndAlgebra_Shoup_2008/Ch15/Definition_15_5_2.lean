/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Init
public import Mathlib.NumberTheory.SmoothNumbers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_5_1

/-!
# Definition 15.5.2

Setting up the quadratic sieve: for a modulus `n` one puts `ñ := Nat.sqrt n` (so that
`ñ^2 ≤ n < (ñ + 1)^2`, i.e. `ñ = ⌊√n⌋`), forms the polynomial `F := (X + ñ)^2 - n ∈ ℤ[X]`,
and for each sieving parameter `s` collects the "good" values where `F(s)` is `y`-smooth.
This item records the two concrete data owners `ñ` and `F`, the residue `α := [s + ñ]_n`
attached to a parameter `s`, the defining congruence `F(s) ≡ (s + ñ)^2 (mod n)`, and the
good centers `s = 1, 2, …, z` whose sieve value is `y`-smooth, together with the relation
they produce.
-/

open Polynomial

public section

namespace QuadraticSieve

alias good_centers_yield_square_root := ANTLocal.Ch15.SieveRelations.parity_relation_root


/-- Definition 15.5.2: the integer `ñ := ⌊√n⌋` of the quadratic sieve, realized as
`Nat.sqrt n` (see `nTilde_floor` for the identification with `Real.sqrt`). -/
noncomputable def nTilde (n : ℕ) : ℤ := (Nat.sqrt n : ℤ)

/-- Identification `⌊Real.sqrt n⌋ = nTilde n`, i.e. `ñ = ⌊√n⌋`. -/
theorem nTilde_floor (n : ℕ) : ⌊Real.sqrt n⌋ = nTilde n :=
  sorry

/-- Definition 15.5.2: the quadratic-sieve polynomial `F := (X + ñ)^2 - n ∈ ℤ[X]`, where
`ñ = ⌊√n⌋`. The heuristics on the smoothness parameter `y` and the sieving parameter `z`
from the surrounding prose are not defining data of `F` and are not formalized here. -/
noncomputable def polynomial (n : ℕ) : ℤ[X] := ((X : ℤ[X]) + C (nTilde n)) ^ 2 - C (n : ℤ)

/-- Evaluation rule for `polynomial`: `F(s) = (s + ñ)^2 - n`. -/
theorem polynomial_apply (n s : ℕ) :
    (polynomial n).eval (s : ℤ) = ((s : ℤ) + nTilde n) ^ 2 - (n : ℤ) :=
  sorry

/-- Definition 15.5.2: for a parameter `s`, the value `F(s) ∈ ℤ` of the sieve polynomial at
the sieving center `s`. -/
noncomputable def value (n s : ℕ) : ℤ := (polynomial n).eval (s : ℤ)

/-- Expanded normal form of the sieve value: `F(s) = (s + ñ)^2 - n`. -/
theorem value_def (n s : ℕ) : value n s = ((s : ℤ) + nTilde n) ^ 2 - (n : ℤ) :=
  sorry

/-- Definition 15.5.2: the source's residue `α := [s + ñ]_n` of a parameter `s`, as an element
of `ZMod n`. -/
noncomputable def residue (n s : ℕ) : ZMod n := ((s : ℤ) + nTilde n : ZMod n)

/-- Unfolding lemma for `residue`: `α = [s + ñ]_n` is `s + ñ` reduced modulo `n`. -/
theorem residue_def (n s : ℕ) : residue n s = ((s : ℤ) + nTilde n : ZMod n) :=
  sorry

/-- Divisibility form of the defining congruence:
`n ∣ (s + ñ)^2 - F(s)`. -/
theorem n_dvd_sq_sub_value (n s : ℕ) :
    (n : ℤ) ∣ ((s : ℤ) + nTilde n) ^ 2 - value n s :=
  sorry

/-- The sieve value `F(s)` as a natural number: the smoothness test of the quadratic sieve is
applied to the magnitude of `F(s)` at the sieving center `s`. -/
noncomputable def sieveValueNat (n s : ℕ) : ℕ := (value n s).toNat

/-- Unfolding lemma for `sieveValueNat`: it is `F(s)` viewed as a natural number. -/
theorem sieveValueNat_def (n s : ℕ) : sieveValueNat n s = (value n s).toNat :=
  sorry

/-- Definition 15.5.2 (1): a sieving center `s` is *good* when the corresponding value `F(s)`
is `y`-smooth. Mathlib's `Nat.smoothNumbers y` collects the positive naturals all of whose
prime divisors are strictly below `y`; the source's phrase "`y`-smooth" (prime divisors at
most `y`) is therefore represented by the parameter `y + 1`. -/
def IsSmoothValue (n y s : ℕ) : Prop :=
  sieveValueNat n s ∈ Nat.smoothNumbers (y + 1)

/-- Prime-divisor characterization of goodness, available when `y ≥ 2`: `F(s)` is
`y`-smooth exactly when `F(s)` is nonzero and every prime divisor of `F(s)` is at most `y`.
The nonzeroness clause is needed since `Nat.smoothNumbers` contains only positive naturals;
`y ≥ 2` is needed because the converse uses `p ≤ y → p < y + 1`, which fails at `y = 0`. -/
theorem isSmoothValue_iff (n s : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    IsSmoothValue n y s ↔
      sieveValueNat n s ≠ 0 ∧ ∀ p, p.Prime → p ∣ sieveValueNat n s → p ≤ y :=
  sorry

/-- One direction of the prime-divisor characterization holds for every `y`: a `y`-smooth
sieve value has all its prime divisors at most `y`. -/
theorem prime_le_of_isSmoothValue (n y s p : ℕ) (hp : p.Prime)
    (hdiv : p ∣ sieveValueNat n s) (hsmooth : IsSmoothValue n y s) : p ≤ y :=
  sorry

/-- A `y`-smooth sieve value is nonzero. -/
theorem sieveValueNat_ne_zero_of_isSmoothValue (n y s : ℕ) (hsmooth : IsSmoothValue n y s) :
    sieveValueNat n s ≠ 0 :=
  sorry

/-- `s` is a good center in the sieving range `1, 2, …, z`, i.e. `1 ≤ s ≤ z` and `F(s)` is
`y`-smooth. -/
def IsGoodCenter (n y z s : ℕ) : Prop := s ∈ Finset.Icc 1 z ∧ IsSmoothValue n y s

/-- Decidability of the good-center predicate, derived from the decidable smoothness test. -/
instance instDecidablePredIsGoodCenter (n y z : ℕ) [DecidablePred (IsSmoothValue n y)] :
    DecidablePred (IsGoodCenter n y z) :=
  fun s ↦ inferInstanceAs (Decidable (s ∈ Finset.Icc 1 z ∧ IsSmoothValue n y s))

/-- Definition 15.5.2 (2): the set of good centers among `s = 1, 2, …, z`, i.e. those values of
the sieving parameter for which `F(s)` is `y`-smooth. -/
def goodCenters (n y z : ℕ) [DecidablePred (IsGoodCenter n y z)] : Finset ℕ :=
  (Finset.range (z + 1)).filter (IsGoodCenter n y z)

/-- Membership in `goodCenters`: `s` is good exactly when `1 ≤ s ≤ z` and `F(s)` is
`y`-smooth. -/
theorem mem_goodCenters (n y z s : ℕ) [DecidablePred (IsGoodCenter n y z)] :
    s ∈ goodCenters n y z ↔ 1 ≤ s ∧ s ≤ z ∧ IsSmoothValue n y s :=
  sorry

/-- The good centers form a subset of the sieving range `1 ≤ s ≤ z`. -/
theorem goodCenters_subset_sieveRange (n y z s : ℕ) [DecidablePred (IsGoodCenter n y z)]
    (hs : s ∈ goodCenters n y z) : 1 ≤ s ∧ s ≤ z :=
  sorry

/-- Definition 15.5.2 (3): for every sieving parameter `s` the sieve value satisfies the
congruence `F(s) ≡ (s + ñ)^2 (mod n)`, with `α := [s + ñ]_n = residue n s`. This is the
unconditional arithmetic fact underlying the relations (15.6) collected at good centers. -/
theorem relation_residue (n s : ℕ) : (value n s : ZMod n) = residue n s ^ 2 :=
  sorry

/-- Each good center yields a relation of the form (15.6): the congruence
`F(s) ≡ (s + ñ)^2 (mod n)` with `α := residue n s`, restricted to `s ∈ goodCenters n y z`. -/
theorem good_relation_residue (n y z s : ℕ) [DecidablePred (IsGoodCenter n y z)]
    (hs : s ∈ goodCenters n y z) : (value n s : ZMod n) = residue n s ^ 2 :=
  sorry

end QuadraticSieve

end
