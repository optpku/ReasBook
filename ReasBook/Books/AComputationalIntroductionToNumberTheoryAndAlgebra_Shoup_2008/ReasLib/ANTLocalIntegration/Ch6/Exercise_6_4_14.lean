/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_14_Sign
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_14_Exponent
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_20_Map
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Exercise 6.4.14: the multiplicative structure of `ℚ*` and `ℚ*/(ℚ*)²`

Shoup, Exercise 6.35 (labelled Exercise 6.4.14 here), §6.4 *Group homomorphisms and isomorphisms*.
Let `ℤ⁺` be the set of positive integers and `ℚ*` the multiplicative group of nonzero rationals, and
let `Map#(ℤ⁺, A)` be the group of finitely supported maps `ℤ⁺ → A` (Exercise 6.2.7). The source
asserts group isomorphisms

* (a) `ℚ* ≃* ℤ₂ × Map#(ℤ⁺, ℤ)`, and
* (b) `ℚ*/(ℚ*)² ≃* Map#(ℤ⁺, ℤ₂)`.

Translation: the source's `ℚ*` is the unit group `ℚˣ` of the field `ℚ`; `ℤ⁺` is the type `ℕ+` of
positive naturals; `ℤ₂` is the cyclic multiplicative group of order two, modeled as
`Multiplicative (ZMod 2)`; `Map#(ℤ⁺, A)` is `Multiplicative (ℕ+ →₀ A)`, the multiplicative reading
of the finitely supported function group `ℕ+ →₀ A`; and `(ℚ*)²` is the square subgroup
`Subgroup.square ℚˣ`.

Part (a) is realized by the *sign* character `Ch6.ratSign` (`ℤ₂`-component) together with the
*prime-exponent* map `Ch6.ratIndexedExponent` (`Map#(ℤ⁺, ℤ)`-component). Index `i` labels the
`i`-th prime, so a nonzero rational is determined by its sign and the exponents in its factorization.
For part (b): modding out `ℚ*` by its squares, the sign and the parities of the prime exponents are
the only invariants, giving the canonical isomorphism `ℚ*/(ℚ*)² ≃* ℤ₂ × Map#(ℤ⁺, ℤ₂)`. Since
`ℤ₂ × Map#(ℤ⁺, ℤ₂)` and `Map#(ℤ⁺, ℤ₂)` are both elementary abelian `2`-groups on a countably
infinite generating set, an isomorphism onto the source's `Map#(ℤ⁺, ℤ₂)` also exists; the source's
target is obtained by composing the canonical isomorphism with the shift `ℤ₂ × Map# ≃ Map#` that
shifts the indices of `ℕ+` by one.
-/

public section

universe u

namespace Ch6

/-- `ℤ⁺ = ℕ+` as the multiplicative unit `ratPNatUnit p ∈ ℚˣ` attached to a positive integer `p`,
used to invert the prime-exponent map. -/
noncomputable def ratPNatUnit (p : ℕ+) : ℚˣ :=
  Units.mk0 (p : ℚ) (by exact_mod_cast p.pos.ne')

/-- Positive integers enumerate all primes once, starting with index 1 for the prime 2. -/
noncomputable def positivePrimeIndex : ℕ+ ≃ {p : ℕ // p.Prime} :=
  Equiv.ofBijective
    (fun i : ℕ+ ↦ ⟨Nat.nth Nat.Prime i.natPred,
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i.natPred⟩)
    ⟨fun i j h ↦ by
        have hij := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective (congrArg Subtype.val h)
        simpa only [PNat.succPNat_natPred] using congrArg Nat.succPNat hij,
      fun p ↦ by
        obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Nat.Prime) p.property
        exact ⟨Nat.succPNat k, Subtype.ext (by simpa only [Nat.natPred_succPNat] using hk)⟩⟩

/-- The unit represented by the prime at a given positive index. -/
noncomputable def indexedPrimeUnit (i : ℕ+) : ℚˣ :=
  ratPNatUnit ⟨(positivePrimeIndex i).val, (positivePrimeIndex i).property.pos⟩

/-- Reindex the finitely supported prime valuations by positive integers. -/
noncomputable def ratIndexedExponent (q : ℚˣ) : ℕ+ →₀ ℤ where
  support := (ratAbsExponentFinsupp q).support.preimage
    (fun i : ℕ+ ↦ ⟨(positivePrimeIndex i).val, (positivePrimeIndex i).property.pos⟩)
    (by
      intro i _ j _ h
      apply positivePrimeIndex.injective
      exact Subtype.ext (congrArg PNat.val h))
  toFun i := ratAbsExponentFinsupp q
    ⟨(positivePrimeIndex i).val, (positivePrimeIndex i).property.pos⟩
  mem_support_toFun := by
    intro i
    exact Finset.mem_preimage.trans Finsupp.mem_support_iff

/-- Inverse of the exponent map on `Map#(ℤ⁺, ℤ)`: the finite product `∏ p ^ (v p)` over the support
of a finitely supported `v : ℤ⁺ →₀ ℤ`, where `p` is the prime at that index. -/
noncomputable def ratOfExponent (v : ℕ+ →₀ ℤ) : ℚˣ :=
  v.prod (fun i e ↦ (indexedPrimeUnit i) ^ e)

/-- Inverse of part (a) on the codomain `ℤ₂ × Map#(ℤ⁺, ℤ)`: given a sign and a finitely supported
exponent vector `v`, produce `(±1) · ∏ p ^ (v p) ∈ ℚ*`. -/
noncomputable def ratOfSignExp (s : Multiplicative (ZMod 2)) (v : ℕ+ →₀ ℤ) : ℚˣ :=
  (Units.mk0 (if Multiplicative.toAdd s = 0 then (1 : ℚ) else (-1 : ℚ)) (by split <;> simp)) *
    ratOfExponent v

/-- Exercise 6.4.14 (1): the multiplicative group `ℚ*` of nonzero rationals is isomorphic to the
product `ℤ₂ × Map#(ℤ⁺, ℤ)` of the cyclic group `ℤ₂` of order two with the group of finitely
supported maps `ℤ⁺ → ℤ`. The isomorphism sends `q` to its sign `Ch6.ratSign q` together with its
prime-exponent vector `Ch6.ratIndexedExponent q`; the inverse is `Ch6.ratOfSignExp`. -/
noncomputable def ratUnitsEquivSignProdMapSharp :
    ℚˣ ≃* Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ℤ) where
  toFun q := (ratSign q, Multiplicative.ofAdd (ratIndexedExponent q))
  invFun x := ratOfSignExp x.1 (Multiplicative.toAdd x.2)
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

/-- Value law for Exercise 6.4.14 (a): the isomorphism sends a nonzero rational `q` to the pair
`(Ch6.ratSign q, Ch6.ratAbsExponent q)` of its sign and its prime-exponent vector. -/
theorem ratUnitsEquivSignProdMapSharp_apply (q : ℚˣ) :
    ratUnitsEquivSignProdMapSharp q = (ratSign q, Multiplicative.ofAdd (ratIndexedExponent q)) :=
  sorry

/-- The parity character `ℚ* → Map#(ℤ⁺, ℤ₂)`: the prime-exponent vector reduced modulo `2`,
encoded as a finitely supported map `ℤ⁺ → ZMod 2` under the multiplicative reading. -/
noncomputable def ratParity : ℚˣ →* Multiplicative (ℕ+ →₀ ZMod 2) where
  toFun q := Multiplicative.ofAdd
    (Finsupp.mapRange (Int.castAddHom (ZMod 2)).toFun (by simp) (ratIndexedExponent q))
  map_one' := sorry
  map_mul' := sorry

/-- The combined sign-and-parity character `ℚ* → ℤ₂ × Map#(ℤ⁺, ℤ₂)`, whose kernel is exactly the
square subgroup `(ℚ*)²`; it induces the canonical isomorphism of Exercise 6.4.14 (b). -/
noncomputable def ratSignParity : ℚˣ →* Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2) where
  toFun q := (ratSign q, ratParity q)
  map_one' := sorry
  map_mul' := sorry

/-- A representative in `ℚ*` of a class of `ℚ*/(ℚ*)²` specified by its sign and its `ℤ₂`-valued
exponent parity vector: `(±1) · ∏ p ^ (v p)`, reading each `ZMod 2` coefficient as `0` or `1`. -/
noncomputable def ratSignParityRep
    (x : Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2)) : ℚˣ :=
  (Units.mk0 (if Multiplicative.toAdd x.1 = 0 then (1 : ℚ) else (-1 : ℚ)) (by split <;> simp)) *
    ((Finsupp.mapRange (fun k : ZMod 2 ↦ (k.val : ℤ)) (by simp)
        (Multiplicative.toAdd x.2)).prod (fun i e ↦ (indexedPrimeUnit i) ^ e))

/-- The canonical isomorphism `ℚ*/(ℚ*)² ≃* ℤ₂ × Map#(ℤ⁺, ℤ₂)` underlying Exercise 6.4.14 (b): the
sign-and-parity character `Ch6.ratSignParity` has kernel exactly the square subgroup
`Subgroup.square ℚˣ`, so it descends to an isomorphism of the quotient by its squares; the inverse
sends `(s, w)` to the class of `Ch6.ratSignParityRep (s, w)`. -/
noncomputable def ratUnitsQuotSquareEquivSignProdMapSharp :
    (ℚˣ ⧸ Subgroup.square ℚˣ) ≃* Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2) where
  toFun := QuotientGroup.lift (Subgroup.square ℚˣ) ratSignParity (by sorry)
  invFun x := QuotientGroup.mk' (Subgroup.square ℚˣ) (ratSignParityRep x)
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

/-- The bijection `ℤ⁺ ≃ ℕ` sending `n` to `n - 1`, with inverse `k ↦ k + 1`, used to shift the index
set of `Map#(ℤ⁺, ℤ₂)` by one. -/
noncomputable def pnatNatEquiv : ℕ+ ≃ ℕ where
  toFun n := n.natPred
  invFun k := Nat.succPNat k
  left_inv n := PNat.succPNat_natPred n
  right_inv k := Nat.natPred_succPNat k

/-- The bijection `ℕ ≃ Option ℕ` carrying `0` to `none` and `k + 1` to `some k`. -/
noncomputable def natOptionEquiv : ℕ ≃ Option ℕ where
  toFun k := if k = 0 then none else some (k - 1)
  invFun o := o.elim 0 (· + 1)
  left_inv k := by
    by_cases h : k = 0
    · simp [h]
    · simp only [h, dite_false, Option.elim_some]
      exact Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h)
  right_inv o := by cases o <;> simp

/-- The bijection `ℤ⁺ ≃ Option ℤ⁺` used to split off one coordinate of `Map#(ℤ⁺, ℤ₂)`. -/
noncomputable def pnatOptionEquiv : ℕ+ ≃ Option ℕ+ :=
  pnatNatEquiv.trans (natOptionEquiv.trans (Equiv.optionCongr pnatNatEquiv.symm))

/-- The forward direction of the shift `ℤ₂ × Map#(ℤ⁺, ℤ₂) ≃* Map#(ℤ⁺, ℤ₂)`: a sign and a finitely
supported parity vector are reassembled into a finitely supported parity vector on `ℤ⁺` by
identifying `ℤ⁺` with `Option ℤ⁺`. -/
noncomputable def ratSignProdMapSharpShiftTo :
    Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2) → Multiplicative (ℕ+ →₀ ZMod 2) :=
  fun x ↦ Multiplicative.ofAdd
    ((Finsupp.domCongr pnatOptionEquiv.symm)
      (Finsupp.optionEquiv.invFun (Multiplicative.toAdd x.1, Multiplicative.toAdd x.2)))

/-- The inverse direction of the shift `ℤ₂ × Map#(ℤ⁺, ℤ₂) ≃* Map#(ℤ⁺, ℤ₂)`: a finitely supported
parity vector on `ℤ⁺` is split into the value at `1` (the `ℤ₂` factor) and the remaining values. -/
noncomputable def ratSignProdMapSharpShiftInv :
    Multiplicative (ℕ+ →₀ ZMod 2) → Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2) :=
  fun w ↦
    (Multiplicative.ofAdd ((Finsupp.domCongr pnatOptionEquiv (Multiplicative.toAdd w)) none),
      Multiplicative.ofAdd ((Finsupp.domCongr pnatOptionEquiv (Multiplicative.toAdd w)).some))

/-- The shift `ℤ₂ × Map#(ℤ⁺, ℤ₂) ≃* Map#(ℤ⁺, ℤ₂)`: both groups are elementary abelian `2`-groups on
a countably infinite generating set, and the bijection `ℤ⁺ ≃ Option ℤ⁺` moves the extra generator to
the front. This converts the canonical description `ℚ*/(ℚ*)² ≃* ℤ₂ × Map#(ℤ⁺, ℤ₂)` into the
source's target `Map#(ℤ⁺, ℤ₂)`. -/
noncomputable def ratSignProdMapSharpShift :
    Multiplicative (ZMod 2) × Multiplicative (ℕ+ →₀ ZMod 2) ≃* Multiplicative (ℕ+ →₀ ZMod 2) where
  toFun := ratSignProdMapSharpShiftTo
  invFun := ratSignProdMapSharpShiftInv
  left_inv := sorry
  right_inv := sorry
  map_mul' := sorry

/-- Exercise 6.4.14 (2): the quotient `ℚ*/(ℚ*)²` of the multiplicative group of nonzero rationals
by its square subgroup is isomorphic to the group `Map#(ℤ⁺, ℤ₂)` of finitely supported maps from the
positive integers to `ℤ₂`. The isomorphism is the canonical sign-and-parity isomorphism
`ℚ*/(ℚ*)² ≃* ℤ₂ × Map#(ℤ⁺, ℤ₂)` followed by the index shift `ℤ₂ × Map# ≃ Map#`. -/
noncomputable def ratUnitsQuotSquareEquivMapSharp :
    (ℚˣ ⧸ Subgroup.square ℚˣ) ≃* Multiplicative (ℕ+ →₀ ZMod 2) :=
  ratUnitsQuotSquareEquivSignProdMapSharp.trans ratSignProdMapSharpShift

end Ch6

end

-- Canonical mathlib and project owners reused by Exercise 6.4.14: the finitely supported function
-- group `Map#(I, G)` (Exercise 6.2.7), the unit group `ℚˣ` and the square subgroup
-- `Subgroup.square`, the quotient-group construction, the squaring criterion `Rat.isSquare_iff`,
-- and the additive-to-multiplicative dictionaries.
#check @Finsupp.coeFnAddHom
#check @AddMonoidHom.range
#check @Subgroup.square
#check @Subgroup.mem_square
#check @Rat.isSquare_iff
#check @QuotientGroup.mk'
#check @QuotientGroup.lift
#check @Multiplicative.ofAdd
#check @AddEquiv.toMultiplicative
#check @Finsupp.optionEquiv
#check @Finsupp.domCongr
#check Ch6.ratSign
#check Ch6.ratAbsExponent
#check Ch6.ratUnitsEquivSignProdMapSharp
#check Ch6.ratUnitsQuotSquareEquivSignProdMapSharp
#check Ch6.ratUnitsQuotSquareEquivMapSharp
