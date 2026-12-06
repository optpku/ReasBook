/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.CoordSum

/-!
# Example 6.4.11: the coordinate sum into an abelian group

Shoup, Example 6.45 (carried under this item's label `Example 6.4.11`): let `H_1, …, H_k` be
subgroups of an abelian group `G`. The map `ρ : H_1 × ⋯ × H_k → G`, `(a_1, …, a_k) ↦
a_1 + ⋯ + a_k`, is a group homomorphism whose image is the subgroup `H_1 + ⋯ + H_k`.

Translation. The ordered family `H_1, …, H_k` is `H : Fin k → AddSubgroup G` and the product
`H_1 × ⋯ × H_k` is the dependent function type `(i : Fin k) → H i`. The homomorphism is the
bundled `AddSubgroup.coordSum H`; its value formula is `AddSubgroup.coordSum_apply`, the source's
subgroup sum `H_1 + ⋯ + H_k` is `AddSubgroup.finsetSum H Finset.univ`, and the image equality is
`AddSubgroup.coordSum_range`, with the lattice reading `⨆ i, H i` in
`AddSubgroup.coordSum_range_eq_iSup`.
-/

public section

universe u

-- The coordinate-sum homomorphism `ρ : H_1 × ⋯ × H_k →+ G` of an ordered family `H` of additive
-- subgroups of an abelian group.
#check (AddSubgroup.coordSum : ∀ {G : Type u} [AddCommGroup G] {k : ℕ} (H : Fin k → AddSubgroup G),
  ((i : Fin k) → H i) →+ G)

-- The coordinate-sum homomorphism sends `(a_1, …, a_k)` to `a_1 + ⋯ + a_k`.
#check (AddSubgroup.coordSum_apply :
  ∀ {G : Type u} [AddCommGroup G] {k : ℕ} (H : Fin k → AddSubgroup G)
    (a : (i : Fin k) → H i), AddSubgroup.coordSum H a = Finset.univ.sum (fun i ↦ (a i : G)))

-- The coordinate sum of a family supported at a single coordinate returns that coordinate.
#check (AddSubgroup.coordSum_single :
  ∀ {G : Type u} [AddCommGroup G] {k : ℕ} (H : Fin k → AddSubgroup G) (i : Fin k) (y : H i),
    AddSubgroup.coordSum H (Pi.single i y) = (y : G))

/-
Example 6.4.11: for subgroups `H_1, …, H_k` of an abelian group `G`, the image of the map
`ρ : H_1 × ⋯ × H_k → G`, `(a_1, …, a_k) ↦ a_1 + ⋯ + a_k` is the subgroup `H_1 + ⋯ + H_k`.
-/
#check (AddSubgroup.coordSum_range :
  ∀ {G : Type u} [AddCommGroup G] {k : ℕ} (H : Fin k → AddSubgroup G),
    (AddSubgroup.coordSum H).range = AddSubgroup.finsetSum H Finset.univ)

-- The image of the coordinate-sum homomorphism is the lattice supremum `⨆ i, H i`.
#check (AddSubgroup.coordSum_range_eq_iSup :
  ∀ {G : Type u} [AddCommGroup G] {k : ℕ} (H : Fin k → AddSubgroup G),
    (AddSubgroup.coordSum H).range = ⨆ i, H i)

end
