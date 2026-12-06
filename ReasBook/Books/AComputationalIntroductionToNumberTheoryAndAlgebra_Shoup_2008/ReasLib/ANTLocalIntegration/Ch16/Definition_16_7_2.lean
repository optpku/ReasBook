/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_7_1

/-!
# Definition 16.7.2: the multiplicity `ν_p` of the zero polynomial

Source (Shoup, §16.3). For a monic irreducible polynomial `p` over a field `F`, the multiplicity
`ν_p` is defined on nonzero polynomials by writing `f = p^e * g` with `p ∤ g` and setting
`ν_p f = e`. This definition is extended to the zero polynomial by the convention
`ν_p 0 := ∞`, so that `ν_p` becomes an additive function on the whole group `F[X]`.

The chapter owner of `ν_p` is the `WithTop ℕ`-valued multiplicity `nu` from Proposition 16.7.1,
which is total in its second argument and takes the value `⊤` (that is, `∞`) on the zero
polynomial. The labeled entry below records the source's defining convention for `nu` for a monic
irreducible `p`, matching the setup of `ν_p`. The behavior of `nu` for reducible `p` at nonzero
inputs is irrelevant to the zero clause.
-/

@[expose] public section

open Polynomial

/-- **Definition 16.7.2**: for a monic irreducible `p ∈ F[X]` over a field `F`, the multiplicity
`ν_p` of the zero polynomial is `∞`, i.e. `nu p 0 = ⊤` in `WithTop ℕ`. This is the source's
convention extending `ν_p` from nonzero polynomials to `0`. -/
theorem nu_zero_of_monic_irreducible {F : Type u} [Field F] (p : Polynomial F) (hp : p.Monic)
    (hirr : Irreducible p) : nu p 0 = ⊤ := sorry

/-- The zero polynomial has multiplicity `∞` for every `p ∈ F[X]` over a field `F`; this is the
arbitrary-`p` bridge to the chapter owner `nu_zero`. -/
theorem nu_zero_of_polynomial {F : Type u} [Field F] (p : Polynomial F) : nu p 0 = ⊤ := sorry

end
