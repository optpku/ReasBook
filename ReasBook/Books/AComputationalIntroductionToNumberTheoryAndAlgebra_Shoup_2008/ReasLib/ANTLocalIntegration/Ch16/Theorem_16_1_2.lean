/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Theorem 16.1.2

"A computational introduction to number theory and algebra", §16.1 (*Algebras*). The source prints
this result as Theorem 16.3:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 440.






The structure map `τ` is the canonical owner `algebraMap R E : R →+* E` fixed by the sibling item
`Theorem 16.1.1`. Rings in the source are commutative, so `E` is a `CommSemiring`. The dichotomy is
stated directly as `Subsingleton E ∨ Function.Injective (algebraMap R E)`: the trivial ring is
`Subsingleton E`, the injective branch is `τ` being injective, and "contains an isomorphic copy of
`R`" is exposed through the `Subalgebra`-valued range bridge
`R ≃ₐ[R] (Algebra.ofId R E).range`, and, since `E` is commutative, through the `Subring`
`RingHom.range (algebraMap R E)` with its injective range restriction. The branch companions and the canonical facts are collected in
the `#check` block at the end of the file.
-/

public section

universe u v

variable {R : Type u} {E : Type v} [Field R] [CommSemiring E] [Algebra R E]

/-- Theorem 16.1.2: if `R` is a field, then an `R`-algebra `E` is either the trivial ring
(`Subsingleton E`, i.e. `1 = 0`) or the structure map `τ = algebraMap R E`, `c ↦ c • (1 : E)`, is
injective. -/
theorem field_algebra_subsingleton_or_algebraMap_injective :
    Subsingleton E ∨ Function.Injective (algebraMap R E) := by
  exact (IsSimpleRing.injective_ringHom_or_subsingleton_codomain (algebraMap R E)).symm

/-- Theorem 16.1.2 (1): the eliminator form of the non-trivial branch, consuming a hypothesis
`¬ Subsingleton E`: over a field `R` the structure map `algebraMap R E` is injective. -/
theorem field_algebra_algebraMap_injective_of_not_subsingleton (h : ¬ Subsingleton E) :
    Function.Injective (algebraMap R E) := by
  exact (field_algebra_subsingleton_or_algebraMap_injective (R := R) (E := E)).resolve_left h

/-- Theorem 16.1.2 (2): kernel view of the non-trivial branch: over a field `R` with `E`
non-trivial, the kernel of the structure map `algebraMap R E` is the zero ideal, so
`algebraMap R E c = 0` holds exactly for `c = 0`. -/
theorem field_algebra_ker_algebraMap_eq_bot (h : ¬ Subsingleton E) :
    RingHom.ker (algebraMap R E) = ⊥ := by
  exact (RingHom.injective_iff_ker_eq_bot (algebraMap R E)).mp
    (field_algebra_algebraMap_injective_of_not_subsingleton h)

/-- Theorem 16.1.2 (3): the `Subalgebra`-valued copy of `R` inside `E`. When the structure map
`algebraMap R E` is injective, it identifies `R` with the `Subalgebra` `(Algebra.ofId R E).range`
of `E`; this is the `Subalgebra`-valued, rather than `Subring`-valued, form of the copy. -/
noncomputable def field_algebra_algebraMap_algEquiv_range (h_inj : Function.Injective (algebraMap R E)) :
    R ≃ₐ[R] (Algebra.ofId R E).range :=
  AlgEquiv.ofInjective (Algebra.ofId R E) (by
    intro x y hxy
    exact h_inj hxy)

/-- Theorem 16.1.2 (4): in the commutative setting the copy of `R` can be taken to be the
`Subring` `(Algebra.ofId R E).range.toSubring` of `E`. When the structure map `algebraMap R E` is
injective, the range restriction of `Algebra.ofId R E` to the underlying `Subring` of its range,
`(Algebra.ofId R E).range.val.rangeRestrict`, is injective, so `R` is isomorphic to that subring
of `E`. -/
theorem field_algebra_algebraMap_subring_range_injective (h_inj : Function.Injective (algebraMap R E)) :
    Function.Injective ((Algebra.ofId R E).range.val.rangeRestrict) := by
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : (Algebra.ofId R E).range.val.range => (z : E)) hxy)

end

#check @algebraMap
#check @Algebra.ofId
#check @AlgHom.range
#check @Subsingleton
#check @FaithfulSMul.algebraMap_injective
#check @faithfulSMul_iff_algebraMap_injective
#check @IsSimpleRing.injective_ringHom_or_subsingleton_codomain
#check @Ideal.eq_bot_or_top
#check @RingHom.rangeRestrict
#check @AlgEquiv.ofInjective
#check @field_algebra_subsingleton_or_algebraMap_injective
#check @field_algebra_algebraMap_injective_of_not_subsingleton
#check @field_algebra_ker_algebraMap_eq_bot
#check @field_algebra_algebraMap_algEquiv_range
#check @field_algebra_algebraMap_subring_range_injective
