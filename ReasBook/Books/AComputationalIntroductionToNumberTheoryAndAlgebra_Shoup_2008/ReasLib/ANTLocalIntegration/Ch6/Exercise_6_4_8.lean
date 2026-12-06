/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Exercise 6.4.8: `(H ∩ A)/(K ∩ A)` embeds in `H/K`

Shoup, Exercise 6.29 (labelled Exercise 6.4.8 here): let `G` be an abelian group with subgroups
`H`, `K`, and `A`, where `K ⊆ H`. Then `(H ∩ A)/(K ∩ A)` is isomorphic to a subgroup of `H/K`.

Translation: the intersection `H ⊓ A` is the subgroup of `G` that should be quotiented, and
`K ⊓ A` is the subgroup of `H ⊓ A` by which we quotient. In mathlib the additive "view a subgroup
`B` inside a subgroup `C`" combination is `B.comap C.subtype : AddSubgroup C`, so the source
quotients are the bundled quotient types

  `(H ⊓ A) ⧸ (K ⊓ A).comap (H ⊓ A).subtype`   and   `H ⧸ K.comap H.subtype`.

The source's map is the concrete homomorphism `restrictionHom H K A` sending a coset representative
`h ∈ H ∩ A` to the class of `h ∈ H` in `H ⧸ K`; the hypothesis `K ≤ H` is exactly what makes the
source denominator `K ∩ A` agree with its kernel (see `restrictionHom_ker`). The canonical
first-isomorphism owner `QuotientAddGroup.quotientKerEquivRange` then turns this homomorphism into
an isomorphism of `(H ∩ A)/(K ∩ A)` with its range `(restrictionHom H K A).range`, a subgroup of
`H/K`.

The subgroup intersections `H ⊓ A`, `K ⊓ A` are carried with an explicit `AddSubgroup G`
ascription in the declaration headers; without it Lean re-reads the carrier of the coercion
`H ⊓ A : AddSubgroup G` and tries to re-elaborate `⊓` at `Type u`.
-/

public section

universe u

namespace Ch6

variable {G : Type u} [AddCommGroup G]

/-- Exercise 6.4.8 (1) (restriction homomorphism): the map `H ∩ A → H/K` sending `h ↦ h + K`, the
concrete homomorphism whose range is the subgroup of `H/K` and whose kernel is `K ∩ A`. It is the
composite of the inclusion `H ∩ A ↪ H` (`AddSubgroup.inclusion inf_le_left`) with the quotient
projection `QuotientAddGroup.mk' (K.comap H.subtype)`. -/
def restrictionHom (H K A : AddSubgroup G) :
    (H ⊓ A : AddSubgroup G) →+ (H ⧸ K.comap H.subtype) :=
  (QuotientAddGroup.mk' (K.comap H.subtype)).comp
    (AddSubgroup.inclusion (show H ⊓ A ≤ H from inf_le_left))

/-- Exercise 6.4.8 (2) (kernel form): under the source hypothesis `K ≤ H`, the kernel of the
restriction homomorphism `H ∩ A → H/K` is exactly `K ∩ A` viewed inside `H ∩ A`, i.e.
`(K ⊓ A).comap (H ⊓ A).subtype`. This identifies the source denominator `K ∩ A` with the kernel of
the concrete map, so the first isomorphism theorem applies. -/
theorem restrictionHom_ker (H K A : AddSubgroup G) (hKH : K ≤ H) :
    (restrictionHom H K A).ker = (K ⊓ A).comap (H ⊓ A : AddSubgroup G).subtype :=
  sorry

/-- Exercise 6.4.8 (3) (range membership): an element `x` of `H/K` lies in the range subgroup of
the restriction homomorphism `H ∩ A → H/K` exactly when it has a representative `a ∈ H ∩ A`, i.e.
`x = a + K` for some `a ∈ H ∩ A`. This names the "subgroup of `H/K`" of the source by its
representatives. -/
theorem restrictionHom_mem_range (H K A : AddSubgroup G) (hKH : K ≤ H)
    (x : (H ⧸ K.comap H.subtype)) :
    x ∈ (restrictionHom H K A).range ↔
      ∃ a : (H ⊓ A : AddSubgroup G),
        QuotientAddGroup.mk' (K.comap H.subtype) ⟨(a : G), a.2.1⟩ = x :=
  sorry

/-- Exercise 6.4.8 (4) (isomorphism form): for an abelian group `G` with subgroups `H`, `K`, `A`
and `K ≤ H`, the quotient `(H ∩ A)/(K ∩ A)` — realized as
`(H ⊓ A) ⧸ (K ⊓ A).comap (H ⊓ A).subtype` — is isomorphic to a subgroup of `H/K`, namely the
range subgroup `(restrictionHom H K A).range` of the concrete restriction homomorphism. The
isomorphism is the canonical `QuotientAddGroup.quotientKerEquivRange` applied to `restrictionHom`,
using `restrictionHom_ker` to identify `K ∩ A` with the kernel. -/
theorem exercise_6_4_8 (H K A : AddSubgroup G) (hKH : K ≤ H) :
    Nonempty
      (((H ⊓ A : AddSubgroup G) ⧸ (K ⊓ A).comap (H ⊓ A : AddSubgroup G).subtype) ≃+
        (restrictionHom H K A).range) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.4.8: the "subgroup viewed in a subgroup" owner
-- `AddSubgroup.comap _ subtype`, the first-isomorphism equivalence "quotient by kernel ≅ range",
-- the kernel law for the quotient projection, and the subgroup inclusion homomorphism, together
-- with the source-facing entries shipped by this file.
#check @AddSubgroup.comap
#check @QuotientAddGroup.quotientKerEquivRange
#check @QuotientAddGroup.ker_mk'
#check @AddSubgroup.inclusion
#check @Ch6.restrictionHom
#check @Ch6.restrictionHom_ker
#check @Ch6.restrictionHom_mem_range
#check @Ch6.exercise_6_4_8
