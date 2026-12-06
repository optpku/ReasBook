/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_15_CRT
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Exercise 6.4.15: squares in `(ZMod n)ˣ` and the squaring automorphism

Shoup, Exercise 6.36 (labelled `Exercise 6.4.15` here), §6.4 *Group homomorphisms and
isomorphisms*. Let `n = p₁^{e₁} ⋯ p_r^{e_r}` be the factorization of an odd, positive integer.

* (a) The quotient `(ZMod n)ˣ ⧸ (ZMod n)ˣ²` of the unit group by its squares is isomorphic to the
  group `(ℤ₂)^{×r}`, realized here as the function group `Fin r → Multiplicative (ZMod 2)`.
* (b) If every prime `pᵢ ≡ 3 (mod 4)`, the squaring map `x ↦ x²` is a group automorphism of the
  square subgroup `(ZMod n)ˣ²`.

The isomorphism of (a) is assembled from the unit-group Chinese remainder decomposition
`Ch6.unitsChineseRemainder` (unit split into prime-power components) followed by per-component
parity characters: for an odd prime power `p^e`, `(ZMod (p^e))ˣ` is cyclic of even order, so its
quotient by squares is the cyclic group `ℤ₂`.
-/

public section

open Function Finset

universe u

namespace Ch6

/-- Every prime factor `p i` of the odd integer `n = ∏ i, p i ^ e i` is odd, hence distinct from
`2`. Used to instantiate `ZMod.isCyclic_units_of_prime_pow` when selecting a unit representing
the nontrivial class of each component's square quotient. -/
theorem primeFactor_ne_two {r : ℕ} (p e : Fin r → ℕ) {n : ℕ} (hn : n = ∏ i, p i ^ e i)
    (hodd : Odd n) (he : ∀ i, 0 < e i) (i : Fin r) : p i ≠ 2 := by
  refine hodd.ne_two_of_dvd_nat ?_
  rw [hn]
  exact dvd_trans (dvd_pow_self (p i) (he i).ne')
    (Finset.dvd_prod_of_mem (fun i ↦ p i ^ e i) (Finset.mem_univ i))

/-- Distinct prime factors of `n` give pairwise coprime prime-power components, so the unit Chinese
remainder split applies to the factorization of `n`. The source's clause (b) states only that
`p₁, …, p_r` are distinct primes, so coprimality of the prime powers is derived here rather than
assumed. -/
theorem unitsSquareCoprime {r : ℕ} (p e : Fin r → ℕ) (hp : ∀ i, (p i).Prime)
    (hpd : Function.Injective p) :
    Pairwise (Nat.Coprime on fun i ↦ p i ^ e i) := by
  intro i j hij
  exact Nat.coprime_pow_primes _ _ (hp i) (hp j) fun h ↦ hij (hpd h)

/-- A chosen representative unit of the nontrivial class of the `i`-th component's square quotient:
the selected generator `Ch6.primePowerUnitGenerator` of `(ZMod (p i ^ e i))ˣ`, a non-square. -/
noncomputable def unitsComponentCosetRep {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (i : Fin r) : (ZMod (p i ^ e i))ˣ :=
  primePowerUnitGenerator (p i) (e i) (hp i) (primeFactor_ne_two p e hn hodd he i)

/-- Parity character of a cyclic unit group: the quotient map
`(ZMod m)ˣ → (ZMod m)ˣ ⧸ ((ZMod m)ˣ)²`, read as the value `1` (encoded additively as `1`) on
non-squares and the identity on squares. Concrete on values; multiplicativity is deferred. -/
noncomputable def componentParity (m : ℕ) (hcyclic : IsCyclic (ZMod m)ˣ) : (ZMod m)ˣ →* Multiplicative (ZMod 2) := by
  classical
  exact
    { toFun := fun u ↦ Multiplicative.ofAdd (if IsSquare u then 0 else 1)
      map_one' := by sorry
      map_mul' := by sorry }

/-- The parity character `(ZMod n)ˣ →* (Fin r → Multiplicative (ZMod 2))` attached to the
factorization `n = ∏ i, p i ^ e i`: the `i`-th coordinate records whether the `i`-th prime-power
component of a unit (under the unit Chinese remainder decomposition) is a square. -/
noncomputable def unitsParityChar {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hp : ∀ i, (p i).Prime)
    (he : ∀ i, 0 < e i) (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i)) :
    (ZMod n)ˣ →* (Fin r → Multiplicative (ZMod 2)) := by
  classical
  exact
    { toFun := fun u i ↦ componentParity (p i ^ e i)
        (ZMod.isCyclic_units_of_prime_pow (p i) (hp i) (primeFactor_ne_two p e hn hodd he i) (e i))
        ((unitsChineseRemainder (fun i ↦ p i ^ e i) hcop (hn ▸ u) :
          (i : Fin r) → (ZMod (p i ^ e i))ˣ) i)
      map_one' := by sorry
      map_mul' := by sorry }

/-- Section of the parity character `Ch6.unitsParityChar` over the unit Chinese remainder split:
assemble a unit whose `i`-th component is the chosen non-square generator
`Ch6.unitsComponentCosetRep` exactly when the `i`-th parity coordinate is `1`, and is `1` otherwise.
This is the concrete inverse of the quotient isomorphism of Exercise 6.4.15 (1). -/
noncomputable def unitsParitySection {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hp : ∀ i, (p i).Prime) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i))
    (v : Fin r → Multiplicative (ZMod 2)) : (ZMod n)ˣ :=
  hn ▸ (unitsChineseRemainder (fun i ↦ p i ^ e i) hcop).symm
    (fun i ↦ if Multiplicative.toAdd (v i) = 0 then 1
      else unitsComponentCosetRep p e hn hodd hp he i)

/-- Exercise 6.4.15 (1): for an odd positive integer `n` with prime factorization
`n = p₁^{e₁} ⋯ p_r^{e_r}`, the quotient `(ZMod n)ˣ ⧸ (ZMod n)ˣ²` of the unit group by its square
subgroup is isomorphic to the group `(ℤ₂)^{×r}`, realized as the function group
`Fin r → Multiplicative (ZMod 2)`. The isomorphism descends `Ch6.unitsParityChar` through the
quotient by the square subgroup; the inverse picks a representative of each parity vector. -/
noncomputable def unitsSquareQuotientEquivPiZModTwo {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hpos : 0 < n)
    (hp : ∀ i, (p i).Prime) (hpd : Function.Injective p) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i)) :
    (ZMod n)ˣ ⧸ Subgroup.square (ZMod n)ˣ ≃* (Fin r → Multiplicative (ZMod 2)) where
  toFun := QuotientGroup.lift (Subgroup.square (ZMod n)ˣ) (unitsParityChar p e hn hodd hp he hcop) (by
    intro u hu
    rw [Subgroup.mem_square] at hu
    sorry)
  invFun v := QuotientGroup.mk' (Subgroup.square (ZMod n)ˣ)
    (unitsParitySection p e hn hodd hp he hcop v)
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

/-- Value law for `Ch6.unitsSquareQuotientEquivPiZModTwo`: on the class of a unit `u`, the
isomorphism is the parity vector `Ch6.unitsParityChar u`. -/
theorem unitsSquareQuotientEquivPiZModTwo_apply {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hpos : 0 < n)
    (hp : ∀ i, (p i).Prime) (hpd : Function.Injective p) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i))
    (u : (ZMod n)ˣ) :
    unitsSquareQuotientEquivPiZModTwo p e hn hodd hpos hp hpd he hcop
        (QuotientGroup.mk' (Subgroup.square (ZMod n)ˣ) u) =
      unitsParityChar p e hn hodd hp he hcop u :=
  sorry

/-- Kernel/iff bridge for Exercise 6.4.15 (1): a unit `u` lies in the square subgroup
`(ZMod n)ˣ²` exactly when its parity vector `Ch6.unitsParityChar u` is trivial. -/
theorem mem_square_iff_parity {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hpos : 0 < n)
    (hp : ∀ i, (p i).Prime) (hpd : Function.Injective p) (he : ∀ i, 0 < e i)
    (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i))
    (u : (ZMod n)ˣ) :
    u ∈ Subgroup.square (ZMod n)ˣ ↔ unitsParityChar p e hn hodd hp he hcop u = 1 :=
  sorry

/-- Concrete inverse of squaring on the square subgroup `(ZMod n)ˣ²`, built from the Chinese
remainder split: send a square unit to the unit whose `i`-th component is the `i`-th component of
the argument raised to `Ch6.primePowerSquareExponent (p i) (e i)`, the inverse of `2` modulo the
order `Nat.totient (p i ^ e i) / 2` of `(ZMod (p i ^ e i))ˣ²` (integral because `p i ≡ 3 (mod 4)`
makes that order odd). -/
noncomputable def unitsSquareInverse {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i))
    (x : (Subgroup.square (ZMod n)ˣ)) : (ZMod n)ˣ :=
  hn ▸ squareInverseUnitCRT (fun i ↦ p i ^ e i) hcop
    (fun i ↦ primePowerSquareExponent (p i) (e i)) (hn ▸ (x : (ZMod n)ˣ))

/-- The concrete inverse `Ch6.unitsSquareInverse` lies in the square subgroup, so it defines a
self-map of `(ZMod n)ˣ²`; squareness is preserved because every component is a power of a square. -/
theorem isSquare_unitsSquareInverse {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hcop : Pairwise (Nat.Coprime on fun i ↦ p i ^ e i))
    (x : (Subgroup.square (ZMod n)ˣ)) : IsSquare (unitsSquareInverse p e hn hcop x) :=
  sorry

/-- Exercise 6.4.15 (2): if `n` is odd and positive with prime factorization
`n = p₁^{e₁} ⋯ p_r^{e_r}` where every `pᵢ ≡ 3 (mod 4)`, then the squaring map `x ↦ x²` is a group
automorphism of the square subgroup `(ZMod n)ˣ²`. -/
noncomputable def squaringAutomorphismOnUnitsSquare {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hpos : 0 < n)
    (hp : ∀ i, (p i).Prime) (hpd : Function.Injective p) (he : ∀ i, 0 < e i)
    (h3mod4 : ∀ i, p i % 4 = 3) :
    (Subgroup.square (ZMod n)ˣ) ≃* (Subgroup.square (ZMod n)ˣ) where
  toFun x := ⟨(x : (ZMod n)ˣ) ^ 2, by
    rw [Subgroup.mem_square]
    exact IsSquare.sq (x : (ZMod n)ˣ)⟩
  invFun x := ⟨unitsSquareInverse p e hn (unitsSquareCoprime p e hp hpd) x,
    isSquare_unitsSquareInverse p e hn (unitsSquareCoprime p e hp hpd) x⟩
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

/-- Value law for `Ch6.squaringAutomorphismOnUnitsSquare`: the automorphism sends an element `x` of
the square subgroup to `x²`. -/
theorem squaringAutomorphismOnUnitsSquare_apply {r : ℕ} (p e : Fin r → ℕ) {n : ℕ}
    (hn : n = ∏ i, p i ^ e i) (hodd : Odd n) (hpos : 0 < n)
    (hp : ∀ i, (p i).Prime) (hpd : Function.Injective p) (he : ∀ i, 0 < e i)
    (h3mod4 : ∀ i, p i % 4 = 3) (x : (Subgroup.square (ZMod n)ˣ)) :
    ((squaringAutomorphismOnUnitsSquare p e hn hodd hpos hp hpd he h3mod4) x : (ZMod n)ˣ) =
      (x : (ZMod n)ˣ) ^ 2 :=
  sorry

end Ch6

end

-- Canonical mathlib and project owners reused by Exercise 6.4.15: the unit group `(ZMod n)ˣ`, the
-- square subgroup `Subgroup.square`, the quotient-group construction, the ring Chinese remainder
-- isomorphism `ZMod.prodEquivPi`, the unit split `Units.mapEquiv`, and the multiplicative `ℤ₂`.
#check @ZMod.chineseRemainder
#check @ZMod.prodEquivPi
#check @Units.mapEquiv
#check @MulEquiv.prodUnits
#check @Subgroup.square
#check @Subgroup.mem_square
#check @QuotientGroup.mk'
#check @QuotientGroup.lift
#check @powMonoidHom
#check @Multiplicative.ofAdd
#check Ch6.unitsChineseRemainder
#check Ch6.unitsSquareQuotientEquivPiZModTwo
#check Ch6.squaringAutomorphismOnUnitsSquare
