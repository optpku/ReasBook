/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_5_6_Multiples
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_4
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Exponent

/-!
# Exercise 6.5.6: an abelian group of exponent `m₁m₂` splits over `m₁G` and `m₂G`

Shoup, Exercise 6.43 (§6.5, carried here under the label `Exercise 6.5.6`): let `G` be an abelian
group of exponent `m₁m₂`, where `m₁` and `m₂` are relatively prime. Then `G` is the *internal
direct product* of the scalar-multiple subgroups `m₁G` and `m₂G`.

The source's `mG := {m·a : a ∈ G}` is owned by `Ch6.scalarMultipleRange G m` (the range of the
scalar endomorphism `zsmulAddGroupHom m`, defined in the sibling foundation module). The source's
phrase *internal direct product* (Theorem 6.25) is the canonical mathlib notion
`AddSubgroup.IsComplement' H₁ H₂`, i.e. `(+) : H₁ × H₂ → G` is a bijection; its two literal clauses
`H₁ + H₂ = G` and `H₁ ∩ H₂ = {0_G}` are recovered below by `sup_eq_top` and `disjoint`, and the
lattice form by `IsCompl`. The exponent hypothesis is stated with the project owner
`Ch6.exponentAsNat G = m₁ * m₂`.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.5.6: let `G` be an abelian group of exponent `m₁ * m₂`, where `m₁` and `m₂` are
relatively prime. Then `G` is the internal direct product of the scalar-multiple subgroups
`m₁G = {m₁·a : a ∈ G}` and `m₂G = {m₂·a : a ∈ G}`. Formally, the two subgroups
`scalarMultipleRange G (m₁ : ℤ)` and `scalarMultipleRange G (m₂ : ℤ)` are complementary in the
canonical sense `AddSubgroup.IsComplement'`, i.e. `(+) : m₁G × m₂G → G` is a bijection. -/
theorem exercise_6_5_6 {G : Type u} [AddCommGroup G] (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂)
    (hexp : exponentAsNat G = m₁ * m₂) :
    AddSubgroup.IsComplement' (scalarMultipleRange G (m₁ : ℤ)) (scalarMultipleRange G (m₂ : ℤ)) :=
  sorry

/-- Exercise 6.5.6 (sum clause, Theorem 6.25): under the hypotheses of `exercise_6_5_6`, the sum
`m₁G + m₂G` is all of `G`, i.e. `scalarMultipleRange G (m₁ : ℤ) ⊔ scalarMultipleRange G (m₂ : ℤ)`
equals `⊤`. -/
theorem exercise_6_5_6_sup_eq_top {G : Type u} [AddCommGroup G] (m₁ m₂ : ℕ)
    (hcop : Nat.Coprime m₁ m₂) (hexp : exponentAsNat G = m₁ * m₂) :
    scalarMultipleRange G (m₁ : ℤ) ⊔ scalarMultipleRange G (m₂ : ℤ) = ⊤ :=
  sorry

/-- Exercise 6.5.6 (intersection clause, Theorem 6.25): under the hypotheses of `exercise_6_5_6`,
the intersections `m₁G ∩ m₂G` is trivial, expressed as
`Disjoint (scalarMultipleRange G (m₁ : ℤ)) (scalarMultipleRange G (m₂ : ℤ))`. -/
theorem exercise_6_5_6_disjoint {G : Type u} [AddCommGroup G] (m₁ m₂ : ℕ)
    (hcop : Nat.Coprime m₁ m₂) (hexp : exponentAsNat G = m₁ * m₂) :
    Disjoint (scalarMultipleRange G (m₁ : ℤ)) (scalarMultipleRange G (m₂ : ℤ)) :=
  sorry

/-- Exercise 6.5.6 (lattice form): under the hypotheses of `exercise_6_5_6`, the two
scalar-multiple subgroups form an `IsCompl` pair. This is the canonical-lattice face of the
internal-direct-product conclusion. -/
theorem exercise_6_5_6_isCompl {G : Type u} [AddCommGroup G] (m₁ m₂ : ℕ)
    (hcop : Nat.Coprime m₁ m₂) (hexp : exponentAsNat G = m₁ * m₂) :
    IsCompl (scalarMultipleRange G (m₁ : ℤ)) (scalarMultipleRange G (m₂ : ℤ)) :=
  sorry

/-- Bridge from the exponent hypothesis `exponentAsNat G = m₁ * m₂` of Exercise 6.5.6 to the
pointwise killing condition `kills G (m₁ * m₂)` of Definition 6.5.4, i.e. `(m₁ * m₂) • g = 0` for
every `g : G`. This exposes the source's exponent hypothesis in the consumable form
`m₁m₂ kills G`. -/
theorem kills_scalarMultipleRange_hypothesis {G : Type u} [AddCommGroup G] (m₁ m₂ : ℕ) :
    exponentAsNat G = m₁ * m₂ → kills G ((m₁ * m₂ : ℕ) : ℤ) :=
  sorry

end Ch6

end

-- Canonical mathlib/project owners reused by Exercise 6.5.6: the internal-direct-product owner
-- `AddSubgroup.IsComplement'` and its lattice bridges, the scalar endomorphism `zsmulAddGroupHom`
-- underlying `mG`, the exponent owner `AddMonoid.exponent` (project: `Ch6.exponentAsNat`), and the
-- coprimality predicate `Nat.Coprime`.
#check @AddSubgroup.IsComplement'
#check @AddSubgroup.isComplement_iff_existsUnique
#check @Subgroup.IsComplement'.sup_eq_top
#check @Subgroup.IsComplement'.disjoint
#check @zsmulAddGroupHom
#check @AddMonoid.exponent
#check @Nat.Coprime
#check @Ch6.scalarMultipleRange
#check @Ch6.mem_scalarMultipleRange
#check @Ch6.scalarMultipleRange_coe
#check @Ch6.exercise_6_5_6
#check @Ch6.exercise_6_5_6_sup_eq_top
#check @Ch6.exercise_6_5_6_disjoint
#check @Ch6.exercise_6_5_6_isCompl
#check @Ch6.kills_scalarMultipleRange_hypothesis
