/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# Linear equivalences of modules with bases of equal cardinality

Two bases indexed by finite types of equal cardinality induce a linear equivalence between the
corresponding modules: transport one basis along the induced equivalence of index types and
compare it with the other basis.

## Main definitions

* `Module.Basis.equivOfCardEq`: the linear equivalence `M ≃ₗ[R] M'` built from two bases with
  `Fintype.card ι = Fintype.card ι'`.
-/

public section

universe u v

namespace Module.Basis

variable {R : Type u} {M : Type v} {M' : Type v} {ι : Type v} {ι' : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
variable [Fintype ι] [Fintype ι']

/-- The linear equivalence `M ≃ₗ[R] M'` obtained from a basis `b` of `M` and a basis `b'` of `M'`
whose finite index types have the same cardinality. -/
noncomputable def equivOfCardEq (b : Module.Basis ι R M) (b' : Module.Basis ι' R M')
    (hcard : Fintype.card ι = Fintype.card ι') : M ≃ₗ[R] M' :=
  b.equiv (b'.reindex (Fintype.equivOfCardEq hcard).symm) (Equiv.refl ι)

/-- The linear equivalence `equivOfCardEq` sends the basis vector `b i` to the basis vector
`b' (Fintype.equivOfCardEq hcard i)`. -/
theorem equivOfCardEq_apply (b : Module.Basis ι R M) (b' : Module.Basis ι' R M')
    (hcard : Fintype.card ι = Fintype.card ι') (i : ι) :
    equivOfCardEq b b' hcard (b i) = b' (Fintype.equivOfCardEq hcard i) :=
  sorry

/-- Two modules over a ring that admit bases whose finite index types have the same cardinality
are linearly equivalent. -/
theorem nonempty_linearEquiv_of_card_eq (b : Module.Basis ι R M) (b' : Module.Basis ι' R M')
    (hcard : Fintype.card ι = Fintype.card ι') : Nonempty (M ≃ₗ[R] M') :=
  ⟨equivOfCardEq b b' hcard⟩

end Module.Basis

end
