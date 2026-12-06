/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Exercise 6.5.8: the torsion quotient `ℚ ⧸ ℤ`

As additive groups `ℤ` is a subgroup of `ℚ`, and for the quotient group `G := ℚ ⧸ ℤ` one shows:

(a) all elements of `G` have finite order;
(b) `G` has exponent `0`;
(c) for all positive integers `m`, `mG = G`, and the `m`-torsion subgroup `G{m}` is additive
cyclic, hence isomorphic to `Z_m`;
(d) all finite subgroups of `G` are cyclic.

The quotient is the canonical mathlib owner `ℚ ⧸ (AddSubgroup.map (Int.castAddHom ℚ) ⊤)`
(the integers embedded in `ℚ`), named `Ch6.ratModInt`. The subgroup `mG` is
`Ch6.mulImage m`, the image of multiplication by `m`, so that `mG = G` becomes surjectivity of
`g ↦ m • g`. The `m`-torsion subgroup `G{m}` is `Ch6.mulTorsion m`, i.e. mathlib's
`AddSubgroup.torsionBy ratModInt m`; its elements are exactly the classes `[k / m]`, where
`Ch6.ratModIntDiv m k` is the class of `k / m` in `G`.
-/

public section

namespace Ch6

/-- The quotient group `G := ℚ ⧸ ℤ` of the source, realized as the additive quotient
`ℚ ⧸ (AddSubgroup.map (Int.castAddHom ℚ) ⊤)`, where `AddSubgroup.map (Int.castAddHom ℚ) ⊤` is
the subgroup of integers in `ℚ`. -/
abbrev ratModInt : Type := ℚ ⧸ (AddSubgroup.map (Int.castAddHom ℚ) ⊤)

/-- The subgroup `mG := {m • g | g ∈ G}` of `G := ℚ ⧸ ℤ`, as the image of multiplication by
`m`. -/
def mulImage (m : ℤ) : AddSubgroup ratModInt :=
  AddMonoidHom.range (zsmulAddGroupHom m)

/-- The `m`-torsion subgroup `G{m} := {g | m • g = 0}` of `G := ℚ ⧸ ℤ`. -/
def mulTorsion (m : ℤ) : AddSubgroup ratModInt :=
  AddSubgroup.torsionBy ratModInt m

/-- The class `[k / m]` in `G := ℚ ⧸ ℤ`. -/
def ratModIntDiv (m : ℤ) (k : ℤ) : ratModInt :=
  (((k : ℚ) / (m : ℚ)) : ratModInt)

/-! ## Exercise 6.5.8 (a): all elements have finite order -/

/-- Exercise 6.5.8 (a): every element of `G := ℚ ⧸ ℤ` has finite order. -/
theorem ratModInt_isOfFinAddOrder (g : ratModInt) : IsOfFinAddOrder g :=
  sorry

/-- Exercise 6.5.8 (a): the torsion subgroup of `G := ℚ ⧸ ℤ` is all of `G`. -/
theorem ratModInt_torsion_eq_top : AddCommGroup.torsion ratModInt = ⊤ :=
  sorry

/-! ## Exercise 6.5.8 (b): `G` has exponent `0` -/

/-- Exercise 6.5.8 (b): `G := ℚ ⧸ ℤ` has exponent `0`, i.e. no positive integer kills every
element. -/
theorem ratModInt_exponent_eq_zero : AddMonoid.exponent ratModInt = 0 :=
  sorry

/-- Exercise 6.5.8 (b): the exponent vanishing condition is equivalent to the quantitative
statement that for every positive `n` there is an element not killed by `n`. -/
theorem ratModInt_exponent_eq_zero_iff : ∀ n : ℕ, 0 < n → ∃ g : ratModInt, n • g ≠ 0 :=
  sorry

/-! ## Exercise 6.5.8 (c) (1): `mG = G` for positive `m` -/

/-- Exercise 6.5.8 (c) (1): for every positive integer `m`, `mG = G`. -/
theorem ratModInt_mul_subgroup_eq_top (m : ℤ) (hm : 0 < m) :
    mulImage m = ⊤ :=
  sorry

/-- Exercise 6.5.8 (c) (1): for every positive integer `m`, multiplication by `m` on
`G := ℚ ⧸ ℤ` is surjective. -/
theorem ratModInt_mul_surjective (m : ℤ) (hm : 0 < m) :
    Function.Surjective fun g : ratModInt ↦ m • g :=
  sorry

/-! ## Exercise 6.5.8 (c) (2): `G{m}` is cyclic, hence `G{m} ≅ Z_m` -/

/-- `g ∈ G{m}` iff `m • g = 0`. -/
theorem mem_mulTorsion_iff (m : ℤ) (g : ratModInt) :
    g ∈ mulTorsion m ↔ m • g = 0 :=
  sorry

/-- The class `[k / m]` lies in `G{m}` for positive `m`. -/
theorem ratModIntDiv_mem (m k : ℤ) (hm : 0 < m) :
    ratModIntDiv m k ∈ mulTorsion m :=
  sorry

/-- The class `[k / m]` depends only on the residue class of `k` modulo `m`. -/
theorem ratModIntDiv_eq_iff (m k l : ℤ) (hm : 0 < m) :
    ratModIntDiv m k = ratModIntDiv m l ↔ (k : ZMod m.natAbs) = (l : ZMod m.natAbs) :=
  sorry

/-- Every element of `G{m}` is the class `[k / m]` of some integer `k`. -/
theorem exists_ratModIntDiv_eq_of_mem_mulTorsion (m : ℤ) (hm : 0 < m)
    (g : mulTorsion m) :
    ∃ k : ℤ, (⟨ratModIntDiv m k, ratModIntDiv_mem m k hm⟩ : mulTorsion m) = g :=
  sorry

/-- Exercise 6.5.8 (c) (2): for every positive integer `m`, the `m`-torsion subgroup `G{m}`
is additive cyclic, i.e. isomorphic to `Z_m`. -/
instance ratModInt_mulTorsion_isAddCyclic (m : ℤ) [NeZero m] :
    IsAddCyclic (mulTorsion m) :=
  sorry

/-- Exercise 6.5.8 (c) (2): for every positive integer `m`, the `m`-torsion subgroup `G{m}`
is additive cyclic; here `hm : 0 < m` gives the `NeZero` instance used by the canonical
instance declaration. -/
theorem ratModInt_mulTorsion_cyclic (m : ℤ) (hm : 0 < m) :
    IsAddCyclic (mulTorsion m) :=
  sorry

/-- Exercise 6.5.8 (c) (2): for every positive integer `m`, the `m`-torsion subgroup `G{m}`
is additively isomorphic to `Z_m`. -/
theorem mulTorsion_addEquivZMod (m : ℤ) (hm : 0 < m) :
    Nonempty (mulTorsion m ≃+ ZMod m.natAbs) :=
  sorry

/-! ## Exercise 6.5.8 (d): finite subgroups are cyclic -/

/-- Exercise 6.5.8 (d): all finite subgroups of `G := ℚ ⧸ ℤ` are cyclic; here `hH` provides
the `Finite` instance used by the canonical instance declaration. -/
theorem ratModInt_cyclic_of_finite (H : AddSubgroup ratModInt) (hH : Finite H) :
    IsAddCyclic H :=
  sorry

/-- Exercise 6.5.8 (d): all finite subgroups of `G := ℚ ⧸ ℤ` are cyclic. -/
instance ratModInt_isAddCyclic_of_finite (H : AddSubgroup ratModInt) [Finite H] :
    IsAddCyclic H :=
  sorry

/-! ## Bridges and companion API -/

/-- The elements `q : ℚ` whose class `[q] ∈ G` is zero are exactly the integers `z : ℤ`. -/
theorem ratModInt_class_eq_zero_iff (q : ℚ) :
    ((q : ratModInt)) = 0 ↔ ∃ z : ℤ, q = z :=
  sorry

/-- The subgroup `mG` consists exactly of the multiples `m • g` with `g ∈ G`. -/
theorem mem_mulImage_iff (m : ℤ) (g : ratModInt) :
    g ∈ mulImage m ↔ ∃ h : ratModInt, m • h = g :=
  sorry

/-- The subgroup `mG` is all of `G` iff `g ↦ m • g` is surjective. -/
theorem mulImage_eq_top_iff_surjective (m : ℤ) :
    mulImage m = ⊤ ↔ Function.Surjective fun g : ratModInt ↦ m • g :=
  sorry

/-- For positive `m` the class `[k / m]` is zero in `G := ℚ ⧸ ℤ` exactly when `m ∣ k`. -/
theorem ratModIntDiv_zero_iff (m k : ℤ) (hm : 0 < m) :
    ratModIntDiv m k = 0 ↔ (m : ℤ) ∣ k :=
  sorry

/-- If the reduced denominator divides `m`, this is the numerator when `q` is written with
denominator `m`, reduced modulo `m`. -/
def ratNumToZMod (m : ℕ) (q : ℚ) : ZMod m :=
  ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ZMod m)

/-- The class map sends `[k / m]` to the residue class of `k` modulo `m`. -/
theorem ratNumToZMod_div (m k : ℤ) (hm : 0 < m) :
    ratNumToZMod m.natAbs ((k : ℚ) / (m : ℚ)) = (k : ZMod m.natAbs) :=
  sorry

/-- Integers represent the zero element of the quotient. -/
theorem ratNumToZMod_intCast (m : ℕ) (k : ℤ) :
    ratNumToZMod m (k : ℚ) = 0 :=
  sorry

/-- On `m`-torsion classes the value is invariant under adding an integer. -/
theorem ratNumToZMod_spec (m : ℕ) (q : ℚ) (z : ℤ) (h : q.den ∣ m) :
    ratNumToZMod m (q + z) = ratNumToZMod m q :=
  sorry
end Ch6

end
