/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Notation_21_3_1_PowAction
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Exponents
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Proposition_21_3_3_Composition
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_3_Multiplicativity

/-!
# Lemma 21.3.3 — `C(α)` is closed under multiplication (Shoup, Section 21.2)

The source (internally labelled *Lemma 21.7*) states: for every `α ∈ E`, if `k ∈ C(α)` and
`k' ∈ C(α)`, then `k k' ∈ C(α)`, where `E = Z_p[X] / (X^r - 1)`, `ξ = [X]`,
`C(α) = {k ∈ Z(r) : σ_k(α) = α^k}`, and `σ_k` is the `Z_p`-algebra endomorphism sending `ξ` to
`ξ^k`. The reusable closure theorem lives in `Ch21.Lemma_21_3_3_Multiplicativity`; this file keeps
the labeled source-facing entry over the source letter `C(α)` (here `PowAction.C`).
-/

public section

universe u

variable {E : Type u} [CommRing E]

/-- Lemma 21.3.3: for every `α ∈ E`, if `k ∈ C(α)` and `k' ∈ C(α)` then `k k' ∈ C(α)`, i.e. the
exponent set `C(α) = {k ∈ Z(r) : σ_k(α) = α^k}` is closed under multiplication. Stated over the
source letters `σ`, `r`, `α` using the letter set `PowAction.C σ r α = C(α)`. -/
theorem PowAction.CAlpha_mul_mem (σ : ℕ → E →+* E) (r : ℕ) (α : E) (k k' : ℕ)
    (hk : k ∈ PowAction.C σ r α) (hk' : k' ∈ PowAction.C σ r α)
    (hσ : ∀ a b : ℕ, σ (a * b) = σ a * σ b) :
    k * k' ∈ PowAction.C σ r α := by
      change (r.Coprime k ∧ 0 < k) ∧ σ k α = α^k at hk
      change (r.Coprime k' ∧ 0 < k') ∧ σ k' α = α^k' at hk'
      change (r.Coprime (k*k') ∧ 0 < k*k') ∧ σ (k*k') α = α^(k*k')
      refine ⟨⟨hk.1.1.mul_right hk'.1.1, Nat.mul_pos hk.1.2 hk'.1.2⟩, ?_⟩
      rw [hσ]
      change σ k (σ k' α) = α^(k*k')
      rw [hk'.2, map_pow, hk.2, ← pow_mul]


namespace ANTLocal.Ch21

/-- Closure under multiplication for the actual quotient substitutions of
Lemma 21.7, with the original positive coprime exponent conditions. -/
theorem quotient_powerLocus_mul_mem
    (p r k k' : ℕ) [Fact p.Prime] (hr : 0 < r) (a : ANTLocal.Ch21.E p r)
    (h : k ∈ PowAction.C (fun i ↦ (substitution p r i hr).toRingHom) r a)
    (h' : k' ∈ PowAction.C (fun i ↦ (substitution p r i hr).toRingHom) r a) :
    k * k' ∈ PowAction.C (fun i ↦ (substitution p r i hr).toRingHom) r a := by
      refine PowAction.CAlpha_mul_mem _ r a k k' h h' ?_
      intro i j
      have hg (k : ℕ) : substitution p r k hr (ξ p r) = (ξ p r)^k := by
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have he : substitution p r (i*j) hr = (substitution p r i hr).comp (substitution p r j hr) := by
        apply AlgHom.ext
        intro x
        obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
        rw [← AdjoinRoot.aeval_eq]
        change ((substitution p r (i*j) hr).comp (Polynomial.aeval (ξ p r))) f =
          (((substitution p r i hr).comp (substitution p r j hr)).comp (Polynomial.aeval (ξ p r))) f
        congr 1
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, Polynomial.aeval_X, hg, map_pow, ← pow_mul]
      rw [he]
      rfl

end ANTLocal.Ch21
end
