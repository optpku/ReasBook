/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1_Regular
public import Mathlib.GroupTheory.Index

/-!
# Regularity of a surjective additive homomorphism from a finite additive group

The group-theoretic step in the proof of Theorem 8.5 of *A Computational Introduction to Number
Theory and Algebra* (printed as Theorem 8.3.2 in the chapter): a surjective additive homomorphism
`f : G →+ M` with `G` a finite additive group is regular, because every fiber is a coset of
`ker f` and all cosets of a subgroup of a finite group have the same cardinality.

`AddMonoidHom.regular_of_surjective` depends only on additivity, finiteness of the domain, and
surjectivity, so it is stated at that layer; the source-facing uniform-distribution theorem in
`Ch8/Theorem_8_3_2.lean` applies it with finite abelian groups. Later items needing regularity of a
surjective homomorphism should import this module directly rather than the full source file.
-/

open Function

universe v w

@[expose] public section

namespace AddMonoidHom

/-- A surjective additive homomorphism from a finite additive group is regular: all fibers of `f`
have the same cardinality, namely the cardinality of the kernel. This is the group-theoretic step
of the source proof (every fiber is a coset of `ker f`, and all cosets have equal size), stated at
the algebraic layer supported by mathlib's `AddMonoidHom.card_fiber_eq_of_mem_range`;
commutativity and a group structure on the codomain are not needed. -/
theorem regular_of_surjective {G : Type v} {M : Type w} [AddGroup G] [Finite G] [AddMonoid M]
    {f : G →+ M} (hf : Function.Surjective f) : Function.Regular f := by
      classical
      letI := Fintype.ofFinite G
      apply (Function.regular_iff_of_surjective hf).2
      intro x y
      have hcard (z : M) :
          (↑(Finset.univ.filter (fun g : G => f g = z)) : Set G) = f ⁻¹' {z} := by
        ext g
        simp
      rw [← hcard x, ← hcard y, Set.ncard_coe_finset, Set.ncard_coe_finset]
      exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf x) (hf y)

end AddMonoidHom

end
