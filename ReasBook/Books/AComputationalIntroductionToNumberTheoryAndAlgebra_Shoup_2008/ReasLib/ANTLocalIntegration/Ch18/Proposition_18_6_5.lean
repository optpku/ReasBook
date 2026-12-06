/-
Authors: Yankun Wang
-/

module

import Init
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_3

public section

/-- Proposition 18.6.5 (Shoup, §18.6): every `F[X]`-module structure induced by a choice of
`τ : A` extends the usual `F`-vector-space structure on `V`; for all `c : F` and `α : V`,
the action of the constant polynomial `C c` is the ambient scalar action,
`(C c) ⊙ α = c • α`, i.e. `polynomialSmul τ (C c) α = c • α`. -/
theorem AnnihilatingPolynomial.proposition_18_6_5
    {F : Type u} {A : Type v} {V : Type w}
    [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V] [Module A V]
    [IsScalarTower F A V] (τ : A) (c : F) (α : V) :
    AnnihilatingPolynomial.polynomialSmul τ (Polynomial.C c) α = c • α :=
  sorry

end

public section

/-- The polynomial action determines the endomorphism through the action of `X`. -/
theorem AnnihilatingPolynomial.polynomial_action_injective
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] :
    Function.Injective (fun t : Module.End F V =>
      fun p : Polynomial F => fun v : V => AnnihilatingPolynomial.polynomialSmul t p v) :=
  sorry

end
