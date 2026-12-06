/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_1
/-! The substitution ξ↦ξ^k induces an actual algebra automorphism.
The book's Z^(r) denotes positive integers coprime to r. -/
@[expose] public section
namespace ANTLocal.Ch21
open Polynomial
noncomputable def substitution (p r k : ℕ) (hr : 0<r) : E p r →ₐ[ZMod p] E p r :=
  AdjoinRoot.liftAlgHom (modulus p r) (Algebra.ofId (ZMod p) (E p r))
    ((ξ p r)^k) (by
      have hu : (ξ p r)^r = 1 := by
        apply sub_eq_zero.mp
        have hzero : AdjoinRoot.mk (modulus p r) (X^r - 1) = 0 := by
          change AdjoinRoot.mk (modulus p r) (modulus p r) = 0
          exact AdjoinRoot.mk_self
        simpa only [map_sub, map_pow, map_one, ξ, AdjoinRoot.root] using hzero
      change Polynomial.eval₂ (algebraMap (ZMod p) (E p r)) ((ξ p r)^k) (X^r-1) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [← pow_mul, Nat.mul_comm k r, pow_mul, hu, one_pow, sub_self])
theorem substitution_bijective (p r k : ℕ) [Fact p.Prime]
    (hr : 0<r) (hk : Nat.Coprime k r) :
    Function.Bijective (substitution p r k hr) := by
      have hu : (ξ p r)^r = 1 := by
        apply sub_eq_zero.mp
        have hzero : AdjoinRoot.mk (modulus p r) (X^r - 1) = 0 := by
          change AdjoinRoot.mk (modulus p r) (modulus p r) = 0
          exact AdjoinRoot.mk_self
        simpa only [map_sub, map_pow, map_one, ξ, AdjoinRoot.root] using hzero
      let j := ((k : ZMod r)⁻¹).val
      have hmod : (k * j) % r = 1 % r :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa [j] using ZMod.mul_val_inv hk)
      have hw : (ξ p r) ^ (k * j) = ξ p r := by
        rw [pow_eq_pow_mod (k*j) hu, hmod, ← pow_eq_pow_mod 1 hu, pow_one]
      have hg (i : ℕ) : substitution p r i hr (ξ p r) = (ξ p r)^i := by
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have hi (a b : ℕ) (hab : (ξ p r)^(a*b) = ξ p r) :
          (substitution p r b hr).comp (substitution p r a hr) = AlgHom.id (ZMod p) (E p r) := by
        apply AlgHom.ext
        intro x
        obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
        rw [← AdjoinRoot.aeval_eq]
        change (((substitution p r b hr).comp (substitution p r a hr)).comp
          (Polynomial.aeval (ξ p r))) f = _
        have he : ((substitution p r b hr).comp (substitution p r a hr)).comp
              (Polynomial.aeval (ξ p r)) = Polynomial.aeval (ξ p r) := by
          apply Polynomial.algHom_ext
          simp only [AlgHom.comp_apply, Polynomial.aeval_X, hg, map_pow, ← pow_mul,
            Nat.mul_comm b a, hab]
        rw [he]
        rfl
      have hleft : Function.LeftInverse (substitution p r j hr) (substitution p r k hr) :=
        DFunLike.congr_fun (hi k j hw)
      have hright : Function.RightInverse (substitution p r j hr) (substitution p r k hr) :=
        DFunLike.congr_fun (hi j k (by rwa [Nat.mul_comm]))
      exact ⟨hleft.injective, hright.surjective⟩
noncomputable def σ (p r k : ℕ) [Fact p.Prime]
    (hr : 0<r) (hk : Nat.Coprime k r) : E p r ≃ₐ[ZMod p] E p r :=
  AlgEquiv.ofBijective (substitution p r k hr) (substitution_bijective p r k hr hk)
theorem sigma_substitution (p r k : ℕ) [Fact p.Prime]
    (hr : 0<r) (hk : Nat.Coprime k r) (g : (ZMod p)[X]) :
    σ p r k hr hk (AdjoinRoot.mk (modulus p r) g)=Polynomial.aeval ((ξ p r)^k) g := by
  change substitution p r k hr (AdjoinRoot.mk (modulus p r) g) = _
  rw [← AdjoinRoot.aeval_eq]
  change ((substitution p r k hr).comp (Polynomial.aeval (ξ p r))) g = _
  have h : (substitution p r k hr).comp (Polynomial.aeval (ξ p r)) =
      Polynomial.aeval ((ξ p r)^k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [h]
end ANTLocal.Ch21
