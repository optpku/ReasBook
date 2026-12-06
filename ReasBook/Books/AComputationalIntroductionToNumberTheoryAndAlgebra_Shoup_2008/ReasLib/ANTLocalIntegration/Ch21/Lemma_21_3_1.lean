/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Evaluation
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Evaluation
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_3_Exponents
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Lemma 21.3.1 — kernel and image of `σ̂_k` (Shoup, Section 21.2.2)

For `k ∈ Z^(r)` (here `k ∈ PowAction.PosZ S.r`), the `Z_p`-algebra homomorphism
`σ̂_k = S.quotientEvaluation k : Z_p[X] → E`, `g ↦ g(ξ^k)`, has kernel `(X^r - 1)` and is
surjective onto `E = S.QuotientRing = Z_p[X] ⧸ (X^r - 1)`.
-/

public section

noncomputable section

namespace AKSSetup

/-- Lemma 21.3.1 (1): for `k ∈ Z^(r)`, the kernel of `σ̂_k` is `(X^r - 1)`, the ideal generated
by `X ^ S.r - 1` in `Z_p[X]`. -/
theorem quotientEvaluation_ker (S : AKSSetup) {k : ℕ} (hk : k ∈ PowAction.PosZ S.r) :
    RingHom.ker (S.quotientEvaluation k)
      = Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))) := by
        let I : Ideal (Polynomial (ZMod S.p)) := Ideal.span {Polynomial.X ^ S.r - 1}
        let ρ : Polynomial (ZMod S.p) →ₐ[ZMod S.p] S.QuotientRing := Ideal.Quotient.mkₐ _ I
        have hx : ρ Polynomial.X = xi S := rfl
        have hpow : (xi S) ^ S.r = 1 := by
          apply sub_eq_zero.mp
          have hz : ρ (Polynomial.X ^ S.r - 1) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
          simpa only [map_sub, map_pow, map_one, hx] using hz
        change S.r.Coprime k ∧ 0 < k at hk
        let j := ((k : ZMod S.r)⁻¹).val
        have hmod : (k * j) % S.r = 1 % S.r :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa [j] using ZMod.mul_val_inv hk.1.symm)
        have hkj : (xi S) ^ (k * j) = xi S := by
          rw [pow_eq_pow_mod (k * j) hpow, hmod, ← pow_eq_pow_mod 1 hpow, pow_one]
        have hlift (n : ℕ) : ∀ a ∈ I,
            Polynomial.aeval ((xi S) ^ n) a = 0 := by
          have hle : I ≤ RingHom.ker (Polynomial.aeval ((xi S)^n)) := by
            apply Ideal.span_le.mpr
            intro f hf
            have hf' : f = Polynomial.X ^ S.r - 1 := Set.mem_singleton_iff.mp hf
            subst f
            change (Polynomial.X ^ S.r - 1) ∈ RingHom.ker (Polynomial.aeval ((xi S)^n))
            apply RingHom.mem_ker.mpr
            rw [map_sub, map_pow, Polynomial.aeval_X, map_one,
              ← pow_mul, Nat.mul_comm n S.r, pow_mul, hpow, one_pow, sub_self]
          intro a ha
          exact RingHom.mem_ker.mp (hle ha)
        let lift (n : ℕ) : S.QuotientRing →ₐ[ZMod S.p] S.QuotientRing :=
          Ideal.Quotient.liftₐ I (Polynomial.aeval ((xi S) ^ n)) (hlift n)
        have hcomp (n : ℕ) : (lift n).comp ρ = Polynomial.aeval ((xi S) ^ n) :=
          Ideal.Quotient.liftₐ_comp I _ _
        have hxi (n : ℕ) : lift n (xi S) = (xi S) ^ n := by
          rw [← hx]
          change ((lift n).comp ρ) Polynomial.X = _
          rw [hcomp, Polynomial.aeval_X, hx]
        have he (n m : ℕ) (hnm : (xi S) ^ (n * m) = xi S) :
            (lift m).comp (Polynomial.aeval ((xi S) ^ n)) = ρ := by
          apply Polynomial.algHom_ext
          rw [AlgHom.comp_apply, Polynomial.aeval_X, map_pow, hxi, ← pow_mul,
            Nat.mul_comm m n, hnm, hx]
        change RingHom.ker (Polynomial.aeval ((xi S) ^ k)) = I
        ext a
        constructor
        · intro ha
          have hk' := RingHom.mem_ker.mp ha
          have hp := DFunLike.congr_fun (he k j hkj) a
          rw [AlgHom.comp_apply, hk', map_zero] at hp
          exact Ideal.Quotient.eq_zero_iff_mem.mp hp.symm
        · intro ha
          exact RingHom.mem_ker.mpr (hlift k a ha)

/-- Lemma 21.3.1 (2): for `k ∈ Z^(r)`, the image of `σ̂_k` is `E`, i.e. `σ̂_k` is surjective. -/
theorem quotientEvaluation_surjective (S : AKSSetup) {k : ℕ} (hk : k ∈ PowAction.PosZ S.r) :
    Function.Surjective (S.quotientEvaluation k) := by
      let I : Ideal (Polynomial (ZMod S.p)) := Ideal.span {Polynomial.X ^ S.r - 1}
      let ρ : Polynomial (ZMod S.p) →ₐ[ZMod S.p] S.QuotientRing := Ideal.Quotient.mkₐ _ I
      have hx : ρ Polynomial.X = xi S := rfl
      have hpow : (xi S) ^ S.r = 1 := by
        apply sub_eq_zero.mp
        have hz : ρ (Polynomial.X ^ S.r - 1) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        simpa only [map_sub, map_pow, map_one, hx] using hz
      change S.r.Coprime k ∧ 0 < k at hk
      let j := ((k : ZMod S.r)⁻¹).val
      have hmod : (k * j) % S.r = 1 % S.r :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa [j] using ZMod.mul_val_inv hk.1.symm)
      have hkj : (xi S) ^ (k * j) = xi S := by
        rw [pow_eq_pow_mod (k * j) hpow, hmod, ← pow_eq_pow_mod 1 hpow, pow_one]
      have hlift (n : ℕ) : ∀ a ∈ I,
          Polynomial.aeval ((xi S) ^ n) a = 0 := by
        have hle : I ≤ RingHom.ker (Polynomial.aeval ((xi S)^n)) := by
          apply Ideal.span_le.mpr
          intro f hf
          have hf' : f = Polynomial.X ^ S.r - 1 := Set.mem_singleton_iff.mp hf
          subst f
          change (Polynomial.X ^ S.r - 1) ∈ RingHom.ker (Polynomial.aeval ((xi S)^n))
          apply RingHom.mem_ker.mpr
          rw [map_sub, map_pow, Polynomial.aeval_X, map_one,
            ← pow_mul, Nat.mul_comm n S.r, pow_mul, hpow, one_pow, sub_self]
        intro a ha
        exact RingHom.mem_ker.mp (hle ha)
      let lift (n : ℕ) : S.QuotientRing →ₐ[ZMod S.p] S.QuotientRing :=
        Ideal.Quotient.liftₐ I (Polynomial.aeval ((xi S) ^ n)) (hlift n)
      have hcomp (n : ℕ) : (lift n).comp ρ = Polynomial.aeval ((xi S) ^ n) :=
        Ideal.Quotient.liftₐ_comp I _ _
      have hxi (n : ℕ) : lift n (xi S) = (xi S) ^ n := by
        rw [← hx]
        change ((lift n).comp ρ) Polynomial.X = _
        rw [hcomp, Polynomial.aeval_X, hx]
      have he (n m : ℕ) (hnm : (xi S) ^ (n * m) = xi S) :
          (lift m).comp (Polynomial.aeval ((xi S) ^ n)) = ρ := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, Polynomial.aeval_X, map_pow, hxi, ← pow_mul,
          Nat.mul_comm m n, hnm, hx]
      change Function.Surjective (Polynomial.aeval ((xi S)^k))
      intro y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective (ZMod S.p) I y
      refine ⟨Polynomial.comp a (Polynomial.X ^ j), ?_⟩
      have he' := DFunLike.congr_fun (he j k (by rwa [Nat.mul_comm])) a
      rw [AlgHom.comp_apply] at he'
      have hcomp' := DFunLike.congr_fun (hcomp k) (Polynomial.comp a (Polynomial.X ^ j))
      have hpoly : ρ (Polynomial.comp a (Polynomial.X ^ j)) = Polynomial.aeval ((xi S)^j) a := by
        have ha' : ρ = Polynomial.aeval (xi S) := by
          apply Polynomial.algHom_ext
          simp [hx]
        rw [ha']
        simp [Polynomial.aeval_comp, Polynomial.aeval_def]
      rw [AlgHom.comp_apply, hpoly, he'] at hcomp'
      exact hcomp'.symm.trans ha

/-- Range form of the image statement: `σ̂_k : Z_p[X] → E` has range `⊤` in `E`, for
`k ∈ Z^(r)`. -/
theorem quotientEvaluation_range (S : AKSSetup) {k : ℕ} (hk : k ∈ PowAction.PosZ S.r) :
    (S.quotientEvaluation k).range = ⊤ := by
      exact (AlgHom.range_eq_top _).2 (quotientEvaluation_surjective S hk)

end AKSSetup

end

end
