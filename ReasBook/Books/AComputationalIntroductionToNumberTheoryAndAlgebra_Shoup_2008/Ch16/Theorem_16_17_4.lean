/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Theorem 16.17.4: every ideal of a Euclidean domain is principal

Source (Shoup, Theorem 16.17.4): if `D` is a Euclidean domain and `I` is an ideal of `D`, then
there exists `d ∈ D` such that `I = dD`.

Translation: the canonical owner of this fact is mathlib's instance
`EuclideanDomain.to_principal_ideal_domain : IsPrincipalIdealRing D`, and the ideal-level
predicate is `Submodule.IsPrincipal` (`∃ a, I = Ideal.span {a}`). The source's "`I = dD`" is the
singleton span `Ideal.span ({d} : Set D)`; its divisor semantics, "`d` divides every element of
`I`", is exposed through `Ideal.mem_span_singleton`.
-/

public section

variable {D : Type u} [EuclideanDomain D]

/- Theorem 16.17.4: if `D` is a Euclidean domain and `I` is an ideal of `D`, then there exists
`d ∈ D` such that `I = dD`; equivalently every ideal of a Euclidean domain is principal. The
source's per-ideal quantifier is the canonical predicate `I.IsPrincipal` below, whose unfolding
is `∃ d, I = Ideal.span ({d} : Set D)`. -/
#check (fun (I : Ideal D) ↦ IsPrincipalIdealRing.principal I : ∀ I : Ideal D, I.IsPrincipal)

#check (EuclideanDomain.to_principal_ideal_domain : IsPrincipalIdealRing D)
#check (Submodule.isPrincipal_iff :
  ∀ (S : Ideal D), S.IsPrincipal ↔ ∃ d : D, S = Ideal.span ({d} : Set D))
#check (Ideal.mem_span_singleton : ∀ {x d : D}, x ∈ Ideal.span ({d} : Set D) ↔ d ∣ x)

end
