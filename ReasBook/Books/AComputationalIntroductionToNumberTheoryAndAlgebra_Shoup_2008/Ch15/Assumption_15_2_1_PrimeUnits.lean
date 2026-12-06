/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units

/-!
# Assumption 15.2.1 (foundation): the prime units `πᵢ = [pᵢ]_p ∈ Z_p^*`

Reusable primitive API for Shoup, §15.2 *An algorithm for discrete logarithms*. Algorithm SEDL
uses a smoothness parameter `y` and an enumeration `p₁, …, p_k` of the primes up to `y`, and sets

> `πᵢ := [pᵢ]_p ∈ Z_p^*`   for `i = 1, …, k`.

The residue `[pᵢ]_p` of a prime `pᵢ` in the unit group of `ZMod p` is mathlib's canonical
`ZMod.unitOfCoprime pᵢ h`, valid whenever `pᵢ` and `p` are coprime. This module names that atom
(`primeUnit`) together with its coercion bridge, and names the standing assumption `y < p`
(`isSmoothnessParameter`) for downstream §15.2/§15.3 items.
-/

public section

namespace Ch15

/-- The source atom `πᵢ := [pᵢ]_p ∈ Z_p^*` in its natural generality: the residue `[p]ₙ` of a
natural number `p` coprime to `n`, as an element of the unit group `(ZMod n)ˣ`. -/
noncomputable def primeUnit (n p : ℕ) (h : Nat.Coprime p n) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime p h

/-- Defining companion for `primeUnit`: the prime unit is mathlib's canonical constructor
`ZMod.unitOfCoprime`, so `primeUnit n p h = ZMod.unitOfCoprime p h`. -/
theorem primeUnit_def (n p : ℕ) (h : Nat.Coprime p n) :
    primeUnit n p h = ZMod.unitOfCoprime p h :=
  sorry

/-- Coercion bridge for `primeUnit`: inside `ZMod n` the unit `π = [p]ₙ` reduces to the residue of
`p`, matching the source's `πᵢ = [pᵢ]_p`. -/
theorem primeUnit_coe (n p : ℕ) (h : Nat.Coprime p n) :
    (primeUnit n p h : ZMod n) = (p : ZMod n) :=
  sorry

/-- The standing assumption of Algorithm SEDL on the smoothness parameter: `y < p`. -/
def isSmoothnessParameter (p y : ℕ) : Prop :=
  y < p

/-- Unfolding companion for `isSmoothnessParameter`: the assumption is exactly the bound `y < p`. -/
theorem isSmoothnessParameter_iff (p y : ℕ) : isSmoothnessParameter p y ↔ y < p :=
  Iff.rfl

/-- Projection companion for `isSmoothnessParameter`: the bound `y < p` may be recovered from the
named assumption by downstream items. -/
theorem isSmoothnessParameter.out {p y : ℕ} (h : isSmoothnessParameter p y) : y < p :=
  sorry

end Ch15

end

-- Canonical mathlib owners reused by Assumption 15.2.1: the unit group of `ZMod n`, its coprime
-- residue constructor `ZMod.unitOfCoprime` with coercion `ZMod.coe_unitOfCoprime`, and the
-- smoothness-parameter bound vocabulary owned by `Ch15.primeUnit` and `Ch15.isSmoothnessParameter`.
