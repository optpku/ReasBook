/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Unit-group Chinese remainder decomposition

Reusable foundation for Shoup, Exercise 6.36 (labelled `Exercise 6.4.15` here), §6.4
*Group homomorphisms and isomorphisms*.

For a finite family `a : ι → ℕ` of pairwise coprime moduli, the Chinese remainder isomorphism of
rings `ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)` (`ZMod.prodEquivPi`) induces an isomorphism of unit
groups `(ZMod (∏ i, a i))ˣ ≃* Π i, (ZMod (a i))ˣ`. This split of the units of `ZMod n` into
the units of the prime-power factors is the reusable primitive; the source-facing statements of
`Exercise 6.4.15` are built from it in `Ch6.Exercise_6_4_15`.
-/

public section

open Function Finset

universe u

namespace Ch6

/-- Units of a finite product of monoids, as the product of the unit groups: the tautological
equivalence `(Π i, R i)ˣ ≃* Π i, (R i)ˣ` whose components are the coordinate projections. -/
noncomputable def piUnits {ι : Type u} {R : ι → Type*} [∀ i, Monoid (R i)] :
    (Π i, R i)ˣ ≃* (Π i, (R i)ˣ) where
  toFun u := fun i => Units.mk (u.val i) (u.inv i)
    (by simpa using congrFun u.val_inv i)
    (by simpa using congrFun u.inv_val i)
  invFun v :=
    { val := fun i => (v i : R i)
      inv := fun i => ↑(v i)⁻¹
      val_inv := by funext i; simp
      inv_val := by funext i; simp }
  left_inv u := by ext i; simp
  right_inv v := by ext i; simp
  map_mul' u v := by ext i; simp

/-- Chinese remainder decomposition of the unit group `(ZMod (∏ i, a i))ˣ` of a product of pairwise
coprime moduli into the product of the unit groups `Π i, (ZMod (a i))ˣ`. Obtained from the ring
Chinese remainder isomorphism `ZMod.prodEquivPi` by applying `Units.mapEquiv` and `Ch6.piUnits`. -/
noncomputable def unitsChineseRemainder {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) :
    (ZMod (∏ i, a i))ˣ ≃* (Π i, (ZMod (a i))ˣ) :=
  (Units.mapEquiv (ZMod.prodEquivPi a coprime)).trans piUnits

/-- Value law for `Ch6.unitsChineseRemainder`: the `i`-th coordinate of the CRT image of a unit `u`
is the image of `u` under the ring reduction `ZMod (∏ i, a i) → ZMod (a i)`. -/
theorem unitsChineseRemainder_apply {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) (u : (ZMod (∏ i, a i))ˣ) (i : ι) :
    (unitsChineseRemainder a coprime u : Π i, (ZMod (a i))ˣ) i =
      Units.map (ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) (ZMod (a i))) u :=
  sorry

/-- Square transfer along `Ch6.unitsChineseRemainder`: a unit of `ZMod (∏ i, a i)` is a square
if and only if each of its Chinese-remainder components is a square. -/
theorem isSquare_unitsChineseRemainder_iff {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) (u : (ZMod (∏ i, a i))ˣ) :
    IsSquare u ↔ ∀ i, IsSquare ((unitsChineseRemainder a coprime u : Π i, (ZMod (a i))ˣ) i) :=
  sorry

/-- The square subgroup of `(ZMod (∏ i, a i))ˣ` is carried by `Ch6.unitsChineseRemainder` onto the
product of the square subgroups `Π i, ↥(Subgroup.square (ZMod (a i))ˣ)`. -/
theorem unitsSquare_map_unitsChineseRemainder {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) :
    (Subgroup.square (ZMod (∏ i, a i))ˣ).map (unitsChineseRemainder a coprime).toMonoidHom =
      Subgroup.pi Set.univ (fun i => Subgroup.square (ZMod (a i))ˣ) :=
  sorry


/-- A chosen generator of the cyclic unit group `(ZMod (p ^ m))ˣ` of an odd prime power. For an odd
prime `p`, `(ZMod (p ^ m))ˣ` is cyclic (`ZMod.isCyclic_units_of_prime_pow`); this names a generator
so that the parity section of `Ch6.unitsSquareQuotientEquivPiZModTwo` has an explicit representative
of the nontrivial coset of the square subgroup. -/
noncomputable def primePowerUnitGenerator (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (ZMod (p ^ m))ˣ :=
  haveI : IsCyclic (ZMod (p ^ m))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 m
  Classical.choose (IsCyclic.exists_generator (α := (ZMod (p ^ m))ˣ))

/-- A generator of `(ZMod (p ^ m))ˣ` generates the whole group, so it is not a square when the group
has even order: its class is the nontrivial element of the square quotient. -/
theorem not_isSquare_primePowerUnitGenerator (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ IsSquare (primePowerUnitGenerator p m hp hp2) :=
  sorry

/-- The exponent inverting squaring on the square subgroup `(ZMod (p ^ m))ˣ²` of the unit group of
an odd prime power: `2⁻¹` modulo the order `Nat.totient (p ^ m) / 2` of `(ZMod (p ^ m))ˣ²`. This is
integral exactly because `p` is odd, and the source hypothesis `p ≡ 3 (mod 4)` makes the order odd
so that `2` is invertible. -/
def primePowerSquareExponent (p m : ℕ) : ℕ := (Nat.totient (p ^ m) / 2 + 1) / 2

/-- The componentwise inverse of squaring, as a unit of `ZMod (∏ i, a i)`: send each
Chinese-remainder component `u i` to `u i ^ e i`, exponentiation being the inverse of squaring on
the odd-order square subgroup of `(ZMod (a i))ˣ`. -/
noncomputable def squareInverseUnitCRT {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) (exp : ι → ℕ) (u : (ZMod (∏ i, a i))ˣ) :
    (ZMod (∏ i, a i))ˣ :=
  (unitsChineseRemainder a coprime).symm
    (fun i => ((unitsChineseRemainder a coprime u : (i : ι) → (ZMod (a i))ˣ) i) ^ exp i)

/-- The componentwise inverse of squaring lands in the square subgroup: raising a square to any
power keeps it a square, and squareness transfers along the unit Chinese remainder split. -/
theorem isSquare_squareInverseUnitCRT {ι : Type u} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Nat.Coprime on a)) (exp : ι → ℕ) (u : (ZMod (∏ i, a i))ˣ)
    (hu : IsSquare u) : IsSquare (squareInverseUnitCRT a coprime exp u) :=
  sorry

end Ch6
