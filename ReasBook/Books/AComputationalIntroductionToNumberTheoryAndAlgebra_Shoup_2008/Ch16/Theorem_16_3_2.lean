/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_3_2_FixedField

/-!
# Theorem 16.3.2

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*).
The source prints this result as Theorem 16.6:

> Let `E` be an `R`-algebra, and let `ρ : E ⟶ E` be an `R`-algebra homomorphism. Then the set
> `S := {α ∈ E : ρ α = α}` is a subalgebra of `E`, called the subalgebra of `E` fixed by `ρ`.
> Moreover, if `E` is a field, then so is `S`.

The fixed set is owned by the dependency item `Remark 16.3.1` as the bundled subalgebra
`AlgHom.fixedSubalgebra ρ`, whose carrier is characterized by `AlgHom.mem_fixedSubalgebra`.
Clause (1) is canonical reuse of that owner. Clause (2) states that the fixed set is itself a field
when `E` is a field, via the bundled subfield `AlgHom.fixedSubfieldOfEndo ρ` whose carrier is
`S` and the canonical `Field` instance on that carrier.
-/

public section

universe u

variable {R E : Type u} [CommRing R] [Field E] [Algebra R E]

/- Theorem 16.3.2 (1): for an `R`-algebra endomorphism `ρ : E →ₐ[R] E`, the set
`S := {α ∈ E : ρ α = α}` is an `R`-subalgebra of `E`, the subalgebra of `E` fixed by `ρ`.
This is canonical reuse of the bundled owner `AlgHom.fixedSubalgebra ρ`, whose carrier is
characterized by `AlgHom.mem_fixedSubalgebra`. -/
section FixedSubalgebra

#check @AlgHom.fixedSubalgebra
#check @AlgHom.mem_fixedSubalgebra

end FixedSubalgebra

/- Theorem 16.3.2 (2): if `E` is a field, then the set `S := {α ∈ E : ρ α = α}` of elements fixed
by the `R`-algebra endomorphism `ρ` is itself a field. The field structure is carried by the
bundled subfield `AlgHom.fixedSubfieldOfEndo ρ` (carrier `S`) with canonical instance
`AlgHom.fixedSubfieldOfEndo.instField`. -/
section FixedSubfield

#check @AlgHom.fixedSubfieldOfEndo
#check @AlgHom.mem_fixedSubfieldOfEndo
#check @AlgHom.fixedSubfieldOfEndo_toSubalgebra
#check @AlgHom.fixedSubfieldOfEndo.instField

end FixedSubfield

/-
Example 16.10 (a separate source item): the subalgebra of `ℂ` fixed by complex conjugation is `ℝ`,
i.e. `z ∈ AlgHom.fixedSubalgebra Complex.conjAe ↔ ∃ r : ℝ, z = r`. It is stated in its own item
and is not part of Theorem 16.3.2.
-/

end
