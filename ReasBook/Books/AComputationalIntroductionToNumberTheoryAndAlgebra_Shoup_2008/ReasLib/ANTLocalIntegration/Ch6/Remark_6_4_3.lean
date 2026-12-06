/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_4_3_Isomorphism
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_4_4

/-!
# Remark 6.4.3: isomorphy is an undirected relation

Shoup, Remark 6.4.3 (§6.4 Group homomorphisms and isomorphisms): because the inverse of a group
isomorphism is again a group isomorphism (Theorem 6.4.4), one does not need a preferred
direction when saying that `G` is isomorphic to `G'`: if `G ≅ G'` then also `G' ≅ G`, so one may
simply say that `G` and `G'` *are isomorphic*.

Translation. The chapter relation `Ch6.IsIsomorphic G G'` is `Nonempty (G ≃+ G')` for abelian
groups. The statement below records the mechanism behind the undirected wording at the level of a
visible isomorphism witness: if `G` and `G'` are isomorphic through a concrete
`ρ : G ≃+ G'`, then `G'` and `G` are isomorphic through the inverse isomorphism `ρ.symm`, which is
Theorem 6.4.4's `AddEquiv.symm ρ`. The relation-level symmetry of `IsIsomorphic` itself is already
supplied by `Ch6.theorem_6_4_4_inverse_is_isomorphic` and is not duplicated here.
-/

public section

universe u v

namespace Ch6

/-- Remark 6.4.3: because the inverse of a group isomorphism is a group isomorphism
(Theorem 6.4.4), a concrete isomorphism `ρ : G ≃+ G'` witnessing `G ≅ G'` also witnesses the
reverse isomorphy `G' ≅ G` through its inverse `ρ.symm`. Hence one may say without a preferred
direction that `G` and `G'` *are isomorphic*. The relation-level form of this statement is
`Ch6.theorem_6_4_4_inverse_is_isomorphic`. -/
theorem isIsomorphic_symm_of_equiv {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G']
    (ρ : G ≃+ G') : IsIsomorphic G' G :=
  sorry

/-- Relation-level companion for Remark 6.4.3: from a bundled isomorphism witness `ρ`, the
symmetry `IsIsomorphic G G' → IsIsomorphic G' G` holds by applying `isIsomorphic_symm_of_equiv`
to a witness extracted with `Ch6.isIsomorphic_def`. This is a secondary bridge; the canonical
relation-level statement remains `Ch6.theorem_6_4_4_inverse_is_isomorphic`. -/
theorem isIsomorphic_symm {G : Type u} {G' : Type v} [AddCommGroup G] [AddCommGroup G'] :
    IsIsomorphic G G' → IsIsomorphic G' G :=
  sorry

end Ch6

end
