/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Example 13.2.4: ideals versus submodules, and the quotient module

If `E` is an extension ring of `R`, viewed as an `R`-module via the algebra structure
`algebraMap R E`, then every ideal of `E` is, in particular, an `R`-submodule of `E`:
`Ideal E := Submodule E E`, and the scalar action along the homomorphism is restriction of
scalars.  The converse fails in general; the graded-degree submodule `R[X]_{<ℓ}` of `R[X]`
(in the chapter numbering of the source bundle, the graded submodule `Polynomial.degreeLT R ℓ`) is not an ideal of `R[X]` when `1 ≤ ℓ` (for `ℓ = 0`
it is `⊥`, which is an ideal).

For a submodule `N ≤ M`, the quotient group `M/N` consists of the cosets
`[α]_N = Submodule.Quotient.mk α`, and the formula `c • [α]_N := [cα]_N` is well defined
because `N` is closed under scalar multiplication; it is the mathlib law
`Submodule.Quotient.mk_smul`, and gives `M ⧸ N` its `Module R` structure, the quotient module.
-/

universe u

@[expose] public section

/-!
### Example 13.2.4 (1): ideals are submodules (canonical reuse)

`E` is an `R`-module (via `algebraMap R E`), every ideal `I : Ideal E` restricts to the
`R`-submodule `I.restrictScalars R : Submodule R E` with the same carrier, and ideal
membership is submodule membership.  Mathlib owns all of this.
-/
#check @Submodule.restrictScalars
#check @Submodule.coe_restrictScalars
#check @Ideal.coe_restrictScalars
#check @Submodule.restrictScalars_mem

section RestrictScalarsIdeal

variable {R E : Type u} [CommRing R] [Ring E] [Algebra R E] (I : Ideal E)

-- Example 13.2.4 (1): for an extension ring `E` of `R`, an ideal `I : Ideal E` is an
-- `R`-submodule of `E` for the `R`-action through `algebraMap R E`, with the same carrier.
#check (I.restrictScalars R : Submodule R E)

-- Example 13.2.4 (1): the carrier of an ideal of `E`, viewed as a submodule of the
-- `R`-module `E`, is the carrier of the ideal itself.
#check ((I.restrictScalars R : Submodule R E) : Set E) = (I : Set E)

end RestrictScalarsIdeal

/-!
### Example 13.2.4 (2): the quotient module and its scalar law (canonical reuse)

`Submodule.Quotient.mk` is the coset map, `Submodule.Quotient.eq` is representative
independence (unambiguity of the scalar definition), `Submodule.Quotient.mk_smul` is the
scalar law `[cα]_N = c • [α]_N` (source orientation: `c • [α]_N := [cα]_N`), and
`Submodule.Quotient.addCommGroup` with
`Submodule.Quotient.module` make `M ⧸ N` the quotient module over `R`.
-/
#check @Submodule.Quotient.mk
#check @Submodule.Quotient.eq
#check @Submodule.Quotient.addCommGroup
#check @Submodule.Quotient.module
#check @Submodule.Quotient.mk_smul

-- Example 13.2.4 (2): the source scalar formula `c • [α]_N := [cα]_N`, stated
-- in mathlib orientation `[cα]_N = c • [α]_N` for `M ⧸ N`.
example {R M : Type u} [Ring R] [AddCommGroup M] [Module R M] (N : Submodule R M) (c : R)
    (α : M) : (Submodule.Quotient.mk (c • α) : M ⧸ N) = c • Submodule.Quotient.mk α :=
  Submodule.Quotient.mk_smul N c α

/-- Example 13.2.4 (3): the converse of Example 13.2.4 (1) fails: for `ℓ ≥ 1` the submodule
`R[X]_{<ℓ} = Polynomial.degreeLT R ℓ` is the underlying set of no ideal of `R[X]`
(while `Polynomial.degreeLT R 0 = ⊥`, which is an ideal). -/
theorem Polynomial.degreeLT_ne_ideal {R : Type u} [CommRing R] [Nontrivial R] (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ¬ ∃ I : Ideal (Polynomial R),
      (I : Set (Polynomial R)) = (Polynomial.degreeLT R ℓ : Set (Polynomial R)) :=
  sorry

end
