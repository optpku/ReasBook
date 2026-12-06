/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_4_Subgroups

/-!
# Example 6.4.16: kernel and image of the composite `ℤ ⟶ ℤ_n` (Shoup, Example 6.50)

Shoup, Example 6.50, carried under this item's label `Example 6.4.16`. Let `n` be a positive
integer and `m` any integer. The natural map `ρ₁ : ℤ ⟶ ℤ_n` composed with multiplication by `m`
gives the homomorphism `ρ : ℤ ⟶ ℤ_n`, `z ↦ m[z]_n = [mz]_n`. Its kernel is the set of `z` with
`mz ≡ 0 (mod n)`, namely `(n/d)ℤ` with `d := gcd(m, n)`; its image is `mℤ_n`. The first
isomorphism theorem then gives the isomorphism `ρ̄ : ℤ_{n/d} ⟶ mℤ_n`, `[z]_{n/d} ↦ m[z]_n`.

Translation. Multiplication by `m` is modelled on `ℤ` (`AddMonoidHom.mulRight m`), since it is
not an additive endomorphism of `ℤ_n`, and then composed with the natural map
`Int.castAddHom (ZMod n)`; this composite is `rho`. In the kernel formula `Int.gcd m n` is the
gcd of absolute values. The quotient `ℤ ⧸ (n/d)ℤ` is identified with `ℤ_{n/d}` through
`Int.quotientZMultiplesNatEquivZMod` (so the kernel statement uses the natural-number modulus
`↑(n / d)`), and the image `mℤ_n` is the existing project owner `Ch6.mZMod n m`. The isomorphism
`reducedRangeEquiv` has codomain `mZMod n m`; it is built from the first-isomorphism equivalence
`ℤ ⧸ ker ρ ≃+ range ρ`, the range identification `range ρ = mℤ_n` and the reduced-modulus
identification, so its two directions are explicit, and its action on residue classes is exposed
by `reducedRangeEquiv_apply` and `reducedRangeEquiv_apply_mk`.
-/

public section

namespace Ch6

/-- The composite `ρ = ρ₂ ∘ ρ₁ : ℤ ⟶ ℤ_n` of the natural map to `ZMod n` with multiplication
by `m` on `ℤ`; concretely `ρ z = m * z` in `ZMod n`. -/
def rho (n : ℕ) (m : ℤ) : ℤ →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (AddMonoidHom.mulRight m)

/-- Example 6.4.16 (1): value formula `ρ z = m[z]_n = [mz]_n` for the composite map. -/
theorem rho_apply (n : ℕ) (m z : ℤ) : rho n m z = (m * z : ZMod n) :=
  sorry

/-- Example 6.4.16 (2): `z` lies in `ker ρ` exactly when the reduced product `m[z]_n` is zero. -/
theorem ker_mem (n : ℕ) (m z : ℤ) : z ∈ (rho n m).ker ↔ (m * z : ZMod n) = 0 :=
  sorry

/-- Example 6.4.16 (3): the source's congruence reading of the kernel,
`z ∈ ker ρ ↔ mz ≡ 0 (mod n)`, for a positive modulus `n`. -/
theorem ker_mem_modEq (n : ℕ) (m z : ℤ) (hn : 0 < n) :
    z ∈ (rho n m).ker ↔ Int.ModEq (n : ℤ) (m * z) 0 :=
  sorry

/-- Example 6.4.16 (4): the kernel of `ρ` is `(n/d)ℤ`, where `d = gcd(m, n) = Int.gcd m n` is the
gcd of absolute values; the modulus is the natural number `n / d`. -/
theorem ker_eq_zmultiples (n : ℕ) (m : ℤ) (hn : 0 < n) :
    (rho n m).ker = AddSubgroup.zmultiples (((n / Int.gcd m n : ℕ) : ℤ)) :=
  sorry

/-- Example 6.4.16 (5): the image of `ρ` is `mℤ_n`, the existing subgroup `Ch6.mZMod n m` of
`ZMod n`. -/
theorem range_eq_mZMod (n : ℕ) (m : ℤ) : (rho n m).range = mZMod n m :=
  sorry

/-- Membership in `range ρ` transported across the range identity `range ρ = mℤ_n`. -/
theorem mem_range_iff_mZMod (n : ℕ) (m : ℤ) (x : ZMod n) :
    x ∈ (rho n m).range ↔ x ∈ mZMod n m :=
  sorry

/-- The additive equivalence `range ρ ≃+ mℤ_n` carried by the range identity `range ρ = mℤ_n`; the
underlying functions are the identity on the ambient group `ZMod n`. -/
noncomputable def rangeCongrMZMod (n : ℕ) (m : ℤ) : (rho n m).range ≃+ mZMod n m where
  toFun x := ⟨(x : ZMod n), (mem_range_iff_mZMod n m (x : ZMod n)).mp x.2⟩
  invFun y := ⟨(y : ZMod n), (mem_range_iff_mZMod n m (y : ZMod n)).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The first-isomorphism equivalence `ℤ ⧸ ker ρ ≃+ range ρ`, transported to the concrete subgroup
`mℤ_n` using the range identity `range ρ = mℤ_n`. -/
noncomputable def quotientKernelEquivMZMod (n : ℕ) (m : ℤ) : ℤ ⧸ (rho n m).ker ≃+ mZMod n m :=
  (QuotientAddGroup.quotientKerEquivRange (rho n m)).trans (rangeCongrMZMod n m)

/-- The quotient `ℤ ⧸ ker ρ` identified with `ℤ_{n/d}`, `d := Int.gcd m n`, by transporting the
kernel identification `ker ρ = (n/d)ℤ` and the quotient isomorphism
`ℤ ⧸ (n/d)ℤ ≃+ ZMod (n / d)`. -/
noncomputable def quotientKernelEquivReduced (n : ℕ) (m : ℤ) (hn : 0 < n) :
    ℤ ⧸ (rho n m).ker ≃+ ZMod (n / Int.gcd m n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_eq_zmultiples n m hn)).trans
    (Int.quotientZMultiplesNatEquivZMod (n / Int.gcd m n))

/-- The displayed isomorphism `ρ̄ : ℤ_{n/d} ⟶ mℤ_n` of the source, `d := Int.gcd m n`, with
`mℤ_n` the existing subgroup `Ch6.mZMod n m`. -/
noncomputable def reducedRangeEquiv (n : ℕ) (m : ℤ) (hn : 0 < n) :
    ZMod (n / Int.gcd m n) ≃+ mZMod n m :=
  (quotientKernelEquivReduced n m hn).symm.trans (quotientKernelEquivMZMod n m)

/-- Example 6.4.16 (6): the displayed action of `ρ̄`, namely that the class of `z` in
`ℤ_{n/d}` is sent to `m[z]_n`, read in the ambient group `ZMod n`. -/
theorem reducedRangeEquiv_apply (n : ℕ) (m z : ℤ) (hn : 0 < n) :
    ((reducedRangeEquiv n m hn) (z : ZMod (n / Int.gcd m n)) : ZMod n) = (m * z : ZMod n) :=
  sorry

/-- Example 6.4.16 (6): representative form of the displayed action, sending the class
`[z]_{n/d}` in `ℤ ⧸ (n/d)ℤ` to `m[z]_n`, read in the ambient group `ZMod n`. -/
theorem reducedRangeEquiv_apply_mk (n : ℕ) (m z : ℤ) (hn : 0 < n) :
    ((reducedRangeEquiv n m hn)
        ((Int.quotientZMultiplesNatEquivZMod (n / Int.gcd m n))
          (QuotientAddGroup.mk z)) : ZMod n) = (m * z : ZMod n) :=
  sorry

/-- Example 6.4.16 (7): `ρ̄` is an isomorphism of additive groups, in particular a bijection
`ℤ_{n/d} ⟶ mℤ_n`. -/
theorem reducedRangeEquiv_bijective (n : ℕ) (m : ℤ) (hn : 0 < n) :
    Function.Bijective (reducedRangeEquiv n m hn) :=
  sorry

end Ch6

end
