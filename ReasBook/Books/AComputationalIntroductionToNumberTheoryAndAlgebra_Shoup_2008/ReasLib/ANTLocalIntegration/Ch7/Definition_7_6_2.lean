/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Aut

/-!
# Definition 7.6.2: ring isomorphisms and ring automorphisms

A bijective ring homomorphism `ρ : R →+* R'` is called a **ring isomorphism** of `R` with `R'`.
If such a `ρ` exists, `R` is isomorphic to `R'`, written `R ≅ R'`. When `R = R'`, `ρ` is called a
**ring automorphism** on `R`.

The canonical mathlib owners are `RingEquiv R R'` (notation `R ≃+* R'`), a bundled equivalence
extending `R ≃* R'` and `R ≃+ R'`, whose underlying ring homomorphism is
`RingEquiv.toRingHom`; `RingEquiv.ofBijective` constructs the isomorphism from a bijective ring
homomorphism `ρ` and `RingEquiv.coe_ofBijective` records that its underlying function is `ρ`;
and `RingAut R = RingEquiv R R` is the diagonal specialization. The existence statement of the
second clause is `Nonempty (R ≃+* R')`.
-/

@[expose] public section

universe u v

namespace Ch7

/- Definition 7.6.2: (i) a ring homomorphism `ρ : R → R'` that is a bijection is a ring
isomorphism of `R` with `R'`, i.e. a bundled `RingEquiv R R'` with underlying ring homomorphism
`RingEquiv.toRingHom` and bijectivity `RingEquiv.bijective`, constructed from `ρ` and its
bijectivity by `RingEquiv.ofBijective` with `RingEquiv.coe_ofBijective`; (ii) if such a `ρ`
exists, `R` is isomorphic to `R'`, i.e. `Nonempty (R ≃+* R')`; (iii) if `R = R'`, `ρ` is a ring
automorphism on `R`, i.e. an element of the bundled `RingAut R = RingEquiv R R`. -/
#check (RingEquiv : (R : Type u) → (R' : Type v) → [Mul R] → [Mul R'] → [Add R] → [Add R'] →
  Type (max u v))
#check (fun {R : Type u} {R' : Type v} [NonAssocSemiring R] [NonAssocSemiring R'] ↦
  @RingEquiv.toRingHom R R' _ _)
#check (RingEquiv.ofBijective : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R]
  [NonAssocSemiring R'] (ρ : R →+* R'), Function.Bijective ρ → (R ≃+* R'))
#check (RingEquiv.coe_ofBijective : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R]
  [NonAssocSemiring R'] (ρ : R →+* R') (hρ : Function.Bijective ρ),
  ((RingEquiv.ofBijective ρ hρ : R ≃+* R') : R → R') = ρ)
#check (RingEquiv.bijective : ∀ {R : Type u} {R' : Type v} [NonAssocSemiring R]
  [NonAssocSemiring R'] (e : R ≃+* R'), Function.Bijective e)
#check (RingAut : (R : Type u) → [Mul R] → [Add R] → Type u)

/-- Definition 7.6.2 (1): a bijective ring homomorphism `ρ : R →+* R'` gives the ring isomorphism
of `R` with `R'` that it defines, namely the bundled `RingEquiv R R'`. -/
noncomputable def definition_7_6_2_isomorphismOfBijective {R : Type u} {R' : Type v}
    [NonAssocSemiring R] [NonAssocSemiring R'] (ρ : R →+* R') (hρ : Function.Bijective ρ) :
    R ≃+* R' :=
  RingEquiv.ofBijective ρ hρ

/-- Definition 7.6.2 (1): the ring isomorphism attached to a bijective ring homomorphism `ρ`
acts pointwise as `ρ` itself. -/
theorem definition_7_6_2_isomorphismOfBijective_apply {R : Type u} {R' : Type v}
    [NonAssocSemiring R] [NonAssocSemiring R'] (ρ : R →+* R') (hρ : Function.Bijective ρ)
    (a : R) :
    definition_7_6_2_isomorphismOfBijective ρ hρ a = ρ a :=
  RingEquiv.ofBijective_apply ρ hρ a

/-- Definition 7.6.2 (2): `R` is isomorphic to `R'` exactly when a bijective ring homomorphism
`ρ : R →+* R'` exists, with isomorphisms taken as the bundled `RingEquiv R R'`. -/
theorem definition_7_6_2_isomorphic_iff {R : Type u} {R' : Type v} [NonAssocSemiring R]
    [NonAssocSemiring R'] :
    (∃ ρ : R →+* R', Function.Bijective ρ) ↔ Nonempty (R ≃+* R') :=
  sorry

/-- Definition 7.6.2 (3): in the case `R = R'`, a bijective ring homomorphism `ρ : R →+* R` is a
ring automorphism on `R`, an element of the bundled `RingAut R = RingEquiv R R`. -/
noncomputable def definition_7_6_2_automorphismOfBijective {R : Type u} [NonAssocSemiring R]
    (ρ : R →+* R) (hρ : Function.Bijective ρ) : RingAut R :=
  RingEquiv.ofBijective ρ hρ

/-- Definition 7.6.2 (3): `R` admits a ring automorphism, equivalently a bijective ring
endomorphism `ρ : R →+* R`, exactly when `RingAut R = RingEquiv R R` is nonempty. -/
theorem definition_7_6_2_automorphism_iff {R : Type u} [NonAssocSemiring R] :
    (∃ ρ : R →+* R, Function.Bijective ρ) ↔ Nonempty (RingAut R) :=
  sorry

end Ch7
