/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Exponents
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Assumption_21_3_4
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# The evaluation maps `σ̂_k : Z_p[X] → E` of Definition 21.3.3

For an AKS setup `S` with `E = Z_p[X] ⧸ (X^r - 1)` and `ξ = [X]`, Definition 21.3.3 introduces,
for `k` coprime to `r`, the `Z_p`-algebra homomorphism `σ̂_k` sending `g ∈ Z_p[X]` to `g(ξ^k)`.
It is formalized as `AKSSetup.quotientEvaluation S k = Polynomial.aeval (xi S ^ k)`, which makes
sense for every natural exponent; the source restriction `k ∈ PowAction.PosZ S.r` appears in
`quotientEvaluation_spec`.
-/

public section

noncomputable section

open Polynomial

namespace PowAction

/-- Under `(A0)`, the integer `n` lies in the source exponent set `Z^(r)`:
`S.n ∈ PowAction.PosZ S.r`. -/
theorem n_mem_PosZ (S : AKSSetup) : S.n ∈ PosZ S.r := sorry

/-- Under `(A0)`, the prime `p` lies in the source exponent set `Z^(r)`:
`S.p ∈ PowAction.PosZ S.r`. -/
theorem p_mem_PosZ (S : AKSSetup) : S.p ∈ PosZ S.r := sorry

end PowAction

namespace AKSSetup

/-- The polynomial evaluation map `σ̂_k : Z_p[X] → E` of the setup `S`, sending `g` to `g(ξ^k)`:
the `Z_p`-algebra homomorphism `Polynomial.aeval (xi S ^ k)`. -/
noncomputable def quotientEvaluation (S : AKSSetup) (k : ℕ) :
    Polynomial (ZMod S.p) →ₐ[ZMod S.p] S.QuotientRing :=
  Polynomial.aeval (xi S ^ k)

/-- Normal form of `σ̂_k`: it is the `Z_p`-algebra homomorphism `Polynomial.aeval (xi S ^ k)`. -/
theorem quotientEvaluation_def (S : AKSSetup) (k : ℕ) :
    S.quotientEvaluation k = Polynomial.aeval (xi S ^ k) := sorry

/-- Definition 21.3.3, source form: for `k ∈ Z^(r)` the map `σ̂_k : Z_p[X] → E` is the
`Z_p`-algebra homomorphism `Polynomial.aeval (xi S ^ k)` sending `g` to `g(ξ^k)`. -/
theorem quotientEvaluation_spec (S : AKSSetup) {k : ℕ} (hk : k ∈ PowAction.PosZ S.r) :
    S.quotientEvaluation k = Polynomial.aeval (xi S ^ k) := sorry

/-- The defining equation of `σ̂_k` on the indeterminate: `σ̂_k(X) = ξ^k`. -/
theorem quotientEvaluation_X_apply (S : AKSSetup) (k : ℕ) :
    S.quotientEvaluation k Polynomial.X = xi S ^ k := sorry

/-- The defining equation of `σ̂_k` on monomials: `σ̂_k(X ^ m) = ξ ^ (m * k)`. -/
theorem quotientEvaluation_X_pow_apply (S : AKSSetup) (k m : ℕ) :
    S.quotientEvaluation k (Polynomial.X ^ m) = xi S ^ (m * k) := sorry

/-- The defining equation of `σ̂_k` on an arbitrary polynomial: `σ̂_k(g) = g(ξ^k)`. -/
theorem quotientEvaluation_apply (S : AKSSetup) (k : ℕ) (g : Polynomial (ZMod S.p)) :
    S.quotientEvaluation k g
      = Polynomial.eval₂ (algebraMap (ZMod S.p) S.QuotientRing) (xi S ^ k) g := sorry

/-- `σ̂_k` is a `Z_p`-algebra homomorphism, so it fixes constants:
`σ̂_k(C a) = algebraMap Z_p E a`. -/
theorem quotientEvaluation_C_apply (S : AKSSetup) (k : ℕ) (a : ZMod S.p) :
    S.quotientEvaluation k (Polynomial.C a)
      = algebraMap (ZMod S.p) S.QuotientRing a := sorry

/-- Agreement with the existing endomorphism `σ_k` of `E`: both send `g(ξ)` to `g(ξ^k)`. -/
theorem sigma_comp_aeval (S : AKSSetup) (k : ℕ) (g : Polynomial (ZMod S.p)) :
    S.sigma k (Polynomial.aeval (xi S) g) = S.quotientEvaluation k g := sorry

end AKSSetup

end

end
