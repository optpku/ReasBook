/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_4_7

/-!
# Definition 6.4.4: the internal direct product of two subgroups

Shoup, Definition 6.4.4 (§6.4 Group homomorphisms and isomorphisms): if `H₁, H₂` are as in
Theorem 6.4.7 — additive subgroups of an abelian group `G` with `H₁ ⊓ H₂ = ⊥` (the source
condition `H₁ ∩ H₂ = {0_G}`) — then the subgroup sum `H₁ + H₂`, formalized as the lattice
supremum `H₁ ⊔ H₂`, is sometimes called the *internal direct product* of `H₁` and `H₂`.

The source names the subgroup `H₁ + H₂`; the owner `internalDirectProductSubgroup` returns that
subgroup directly, and the Theorem 6.4.7 equivalence `H₁ × H₂ ≃+ H₁ + H₂` is exposed by
`internalDirectProductSubgroup_equiv`.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- Definition 6.4.4: the internal direct product of additive subgroups `H₁, H₂` of an abelian
group `G`, i.e. the subgroup sum `H₁ + H₂`, formalized as the lattice supremum `H₁ ⊔ H₂`. -/
def internalDirectProductSubgroup (H₁ H₂ : AddSubgroup G) : AddSubgroup G :=
  H₁ ⊔ H₂

/-- The internal direct product subgroup is the subgroup sum `H₁ + H₂`, i.e. `H₁ ⊔ H₂`. -/
theorem internalDirectProductSubgroup_eq_sup (H₁ H₂ : AddSubgroup G) :
    internalDirectProductSubgroup H₁ H₂ = H₁ ⊔ H₂ :=
  sorry

/-- Membership in the internal direct product subgroup is membership in the subgroup sum. -/
theorem mem_internalDirectProductSubgroup_iff (H₁ H₂ : AddSubgroup G) (x : G) :
    x ∈ internalDirectProductSubgroup H₁ H₂ ↔ x ∈ H₁ ⊔ H₂ :=
  sorry

/-- The Theorem 6.4.7 hypothesis `H₁ ⊓ H₂ = ⊥` is exactly the source condition
`H₁ ∩ H₂ = {0_G}`. -/
theorem isInternalDirectProduct_iff_disjoint (H₁ H₂ : AddSubgroup G) :
    AddSubgroup.IsInternalDirectProduct H₁ H₂ ↔ H₁ ⊓ H₂ = ⊥ :=
  sorry

/-- Under the Theorem 6.4.7 hypothesis, the internal direct product is additive-equivalent to the
product of its summands: `H₁ × H₂ ≃+ H₁ + H₂`. -/
noncomputable def internalDirectProductSubgroup_equiv (H₁ H₂ : AddSubgroup G)
    (h : AddSubgroup.IsInternalDirectProduct H₁ H₂) :
    H₁ × H₂ ≃+ internalDirectProductSubgroup H₁ H₂ :=
  prodAddEquivSup H₁ H₂ h

/-- The equivalence of Theorem 6.4.7 applied to an internal direct product sends `(a₁, a₂)` to
the sum `a₁ + a₂` in the subgroup sum. -/
theorem internalDirectProductSubgroup_equiv_apply_coe (H₁ H₂ : AddSubgroup G)
    (h : AddSubgroup.IsInternalDirectProduct H₁ H₂) (a : H₁ × H₂) :
    ((internalDirectProductSubgroup_equiv H₁ H₂ h a :
        internalDirectProductSubgroup H₁ H₂) : G) = (a.1 : G) + (a.2 : G) :=
  sorry

end Ch6

end
