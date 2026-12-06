/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Basis.Cardinality

/-!
# Modules with bases of the same size are isomorphic (Theorem 13.4.2)

Shoup, §13.4 "Linear independence and bases", **Theorem 13.4.2** (Shoup, Theorem 13.15): any two
`R`-modules with bases of the same size are isomorphic.

The reusable content lives in the canonical owner `ReasLib.LinearAlgebra.Basis.Cardinality`:
`Module.Basis.equivOfCardEq` builds the concrete linear equivalence `M ≃ₗ[R] M'` from bases
`b : Module.Basis ι R M` and `b' : Module.Basis ι' R M'` with `Fintype.card ι = Fintype.card ι'`,
and `Module.Basis.nonempty_linearEquiv_of_card_eq` states the mere existence form. This file
records the source entry as labeled checks of these declarations.
-/

public section

universe u v

namespace Module.Basis

variable {R : Type u} {M : Type v} {M' : Type v} {ι : Type v} {ι' : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
variable [Fintype ι] [Fintype ι']

/-
Theorem 13.4.2 (Shoup, Theorem 13.15, §13.4): any two `R`-modules `M` and `M'` with bases `b`
and `b'` whose finite index types have the same cardinality are isomorphic as `R`-modules.
-/
#check (Module.Basis.equivOfCardEq :
  ∀ (b : Module.Basis ι R M) (b' : Module.Basis ι' R M'),
    Fintype.card ι = Fintype.card ι' → M ≃ₗ[R] M')

/-
Theorem 13.4.2 (Shoup, Theorem 13.15, §13.4), existence form: two such modules admit a linear
equivalence between them.
-/
#check (Module.Basis.nonempty_linearEquiv_of_card_eq :
  ∀ (b : Module.Basis ι R M) (b' : Module.Basis ι' R M'),
    Fintype.card ι = Fintype.card ι' → Nonempty (M ≃ₗ[R] M'))

end Module.Basis

end
