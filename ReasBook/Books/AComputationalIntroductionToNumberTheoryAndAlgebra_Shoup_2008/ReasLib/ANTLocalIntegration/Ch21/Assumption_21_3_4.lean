/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Assumption 21.3.4 — restating `(A3)` via `σ_n(ξ + j) = (ξ + j)^n`

Shoup, Section 21.2.2, works in `E = Z_p[X] / (X^r - 1)` with `ξ = [X]` and, for `k ∈ Z(r)`, the
`Z_p`-algebra endomorphism `σ_k` sending `ξ` to `ξ^k`. Assumption `(A3)` of Remark 21.3.3
states the congruences `(X + j)^n ≡ X^n + j (mod X^r - 1)` in `Z_p[X]`, equivalently
`(ξ + j)^n = ξ^n + j` in `E`. Since `σ_n` is a ring homomorphism fixing constants and
`(σ_n ξ)^n = ξ^n`, this is the same as saying that `σ_n` acts like the `n`-power map on
each of the elements `ξ + j`, `j = 1, …, ℓ`:

  `σ_n(ξ + j) = (ξ + j)^n  (j = 1, …, ℓ)`.
-/

public section

open AKS

namespace AKSSetup

/-- The rings `E = Z_p[X] ⧸ (X^r - 1)` of the correctness stage. -/
abbrev QuotientRing (S : AKSSetup) :=
  Polynomial (ZMod S.p) ⧸ Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p)))

/-- The class `ξ = S.quotientXi` of `X` in `E = Z_p[X] ⧸ (X^r - 1)`. -/
noncomputable def quotientXi (S : AKSSetup) : S.QuotientRing :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
    Polynomial.X

/-- The defining equation of `ξ`: `S.quotientXi` is the class of `X` in `E`, so that
`Polynomial.aeval S.quotientXi g` computes `g(ξ)` for `g : Z_p[X]`. -/
theorem aeval_quotientXi_eq_mk (S : AKSSetup) (g : Polynomial (ZMod S.p)) :
    Polynomial.aeval S.quotientXi g
      = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p)))) g :=
  by
    let I := Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p)))
    have h : Polynomial.aeval S.quotientXi = Ideal.Quotient.mkₐ (ZMod S.p) I :=
      Polynomial.algHom_ext (by simp [quotientXi, I])
    exact DFunLike.congr_fun h g

/-- The `Z_p`-algebra endomorphism `σ_k` of `E` induced by `X ↦ X^k`.  The source only uses these
maps for `k ∈ Z(r)`, where `Z(r)` consists of the positive integers coprime to `r`; the
substitution formula makes sense for every `k`. -/
noncomputable def sigma (S : AKSSetup) (k : ℕ) : S.QuotientRing →ₐ[ZMod S.p] S.QuotientRing :=
  Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
    (Polynomial.aeval (S.quotientXi ^ k))
    (by
      exact (by
        let I := Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p)))
        have hξ : S.quotientXi ^ S.r = 1 := by
          apply sub_eq_zero.mp
          change (Ideal.Quotient.mk I Polynomial.X) ^ S.r - 1 = 0
          rw [← map_pow, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Set.mem_singleton _)
        intro g hg
        have hI : I ≤ RingHom.ker (Polynomial.aeval (S.quotientXi ^ k)).toRingHom := by
          apply Ideal.span_le.mpr
          intro a ha
          obtain rfl := Set.mem_singleton_iff.mp ha
          change Polynomial.aeval (S.quotientXi ^ k) (Polynomial.X ^ S.r - 1) = 0
          simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
          rw [← pow_mul, Nat.mul_comm, pow_mul, hξ, one_pow]
        exact hI hg))

/-- The defining property of `σ_k`: it sends the class of `X` to the class of `X^k`. -/
theorem sigma_apply_xi (S : AKSSetup) (k : ℕ) :
    S.sigma k S.quotientXi
      = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
        (Polynomial.X ^ k) :=
  by
    unfold sigma
    change Ideal.Quotient.liftₐ _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = _
    rw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    change Polynomial.aeval (S.quotientXi ^ k) Polynomial.X = _
    rw [Polynomial.aeval_X, map_pow]
    rfl

/-- The action of `σ_k` on `g(ξ)`: it sends `g(ξ)` to `g(ξ^k)`. -/
theorem sigma_aeval (S : AKSSetup) (k : ℕ) (g : Polynomial (ZMod S.p)) :
    S.sigma k (Polynomial.aeval S.quotientXi g)
      = Polynomial.aeval S.quotientXi
          (Polynomial.eval₂ Polynomial.C (Polynomial.X ^ k : Polynomial (ZMod S.p)) g) :=
  sorry

/-- Assumption 21.3.4: restating `(A3)`.  With `ξ` the class of `X` in `E = Z_p[X] ⧸ (X^r - 1)`
and `σ_k` the `Z_p`-algebra endomorphism sending `ξ` to `ξ^k`, the map `σ_n` acts like the
`n`-power map on the elements `ξ + j` for `j = 1, …, ℓ`:
`σ_n (ξ + j) = (ξ + j)^n`.  The scalar `j` is the image `((j : ZMod S.p) : S.QuotientRing)` of the
integer `j` in `E`.

This is the same restriction as `S.CongruencesHold` of Remark 21.3.3, which is phrased as the
polynomial congruences `(X + j)^n ≡ X^n + j (mod X^r - 1)` in `Z_p[X]`. -/
theorem sigma_acts_pow_on_xi_add (S : AKSSetup) (hC : S.CongruencesHold) :
    ∀ j ∈ Finset.Icc 1 S.ell,
      S.sigma S.n (S.quotientXi + (j : S.QuotientRing))
        = (S.quotientXi + (j : S.QuotientRing)) ^ S.n := sorry

end AKSSetup

end
