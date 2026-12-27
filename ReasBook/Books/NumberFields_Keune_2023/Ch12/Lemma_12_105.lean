/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_107_Idempotents
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import NumberFields_Keune_2023.Ch12.Remark_12_98
import Mathlib.FieldTheory.Finite.Basic

/-! # Lemma 12.44 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

open scoped MonoidAlgebra

namespace Metacyclic

variable {G : Type v} [Group G] [Fintype G]

private theorem of_mul_norm (R : Type u) [Semiring R] (H : Subgroup G) (h : H) :
    MonoidAlgebra.of R G (h : G) * MonoidAlgebra.normElementMap R H =
      MonoidAlgebra.normElementMap R H := by
  classical
  unfold MonoidAlgebra.normElementMap
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
  intro a
  simp [MonoidAlgebra.of, MonoidAlgebra.single_mul_single]

private theorem norm_eq_sum_powers (R : Type u) [Semiring R] (x : G) :
    MonoidAlgebra.normElementMap R (Subgroup.zpowers x) =
      ∑ n : Fin (orderOf x), MonoidAlgebra.of R G (x ^ (n : ℕ)) := by
  classical
  have hx : IsOfFinOrder x := isOfFinOrder_of_finite x
  unfold MonoidAlgebra.normElementMap
  refine (Fintype.sum_equiv (finEquivZPowers hx) _ _ ?_).symm
  intro n
  simp [finEquivZPowers_apply, MonoidAlgebra.of]

private theorem permute_nonzero_powers (R : Type u) [CommRing R] (p g : ℕ)
    (hp : p.Prime) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (σ : G) (hσ : orderOf σ = p) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ p - 1) :
    (∑ r : Fin (p-1), MonoidAlgebra.of R G (σ ^ (g ^ (r : ℕ) * i))) =
      MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) - 1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hm : 0 < p-1 := by omega
  have hg0 : (g : ZMod p) ≠ 0 := by
    intro h
    have h' := hg.pow_eq_one
    rw [h, zero_pow (Nat.ne_of_gt hm)] at h'
    exact zero_ne_one h'
  have hi0 : (i : ZMod p) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : i < p), ZMod.val_zero] at he
    omega
  let a (r : Fin (p-1)) : ZMod p := (g : ZMod p) ^ (r : ℕ) * i
  have ha0 (r : Fin (p-1)) : a r ≠ 0 := mul_ne_zero (pow_ne_zero _ hg0) hi0
  have hav (r : Fin (p-1)) : 0 < (a r).val :=
    Nat.pos_of_ne_zero (fun h => ha0 r ((ZMod.val_eq_zero _).mp h))
  let f (r : Fin (p-1)) : Fin (p-1) :=
    ⟨(a r).val - 1, by have := ZMod.val_lt (a r); have := hav r; omega⟩
  have hf : Function.Injective f := by
    intro r s hrs
    have he := congrArg Fin.val hrs
    change (a r).val - 1 = (a s).val - 1 at he
    have he' : (a r).val = (a s).val := by have := hav r; have := hav s; omega
    have he'' := ZMod.val_injective p he'
    have hpow : (g : ZMod p) ^ (r : ℕ) = (g : ZMod p) ^ (s : ℕ) :=
      mul_right_cancel₀ hi0 he''
    exact Fin.ext (hg.pow_inj r.isLt s.isLt hpow)
  let e : Fin (p-1) ≃ Fin (p-1) :=
    Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  have hpow (r : Fin (p-1)) : σ ^ (g ^ (r : ℕ) * i) = σ ^ ((e r : ℕ) + 1) := by
    apply pow_eq_pow_of_modEq (n := p) _ (by rw [← hσ]; exact pow_orderOf_eq_one σ)
    have hval : (a r).val = (g ^ (r : ℕ) * i) % p := by
      change (((g : ZMod p) ^ (r : ℕ) * i)).val = _
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast]
    have he' : ((e r : ℕ) + 1) = (a r).val := by
      change (a r).val - 1 + 1 = (a r).val
      have := hav r
      omega
    rw [he', hval]
    exact (Nat.mod_mod _ _).symm
  have hsum : (∑ r : Fin (p-1), MonoidAlgebra.of R G (σ ^ (g ^ (r : ℕ) * i))) =
      ∑ r : Fin (p-1), MonoidAlgebra.of R G (σ ^ ((r : ℕ) + 1)) :=
    Fintype.sum_equiv e _ _ (fun r => congrArg _ (hpow r))
  rw [hsum, norm_eq_sum_powers, hσ, ← Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, map_one, Fin.val_succ]
  abel

theorem normElement_zpowers_theta_mul_sigmaPow_mul_normElement_eq_neg
    (R : Type u) [CommRing R] (p g : ℕ) (hunit : IsUnit (p : R)) (hp : p.Prime)
    (hg : IsPrimitiveRoot (g : ZMod p) (p - 1)) (σ ρ : G) (hσ : orderOf σ = p)
    (hρ : orderOf ρ = p - 1) (hrel : ρ * σ * ρ⁻¹ = σ ^ g)
    (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤) (hcard : Nat.card G = p * (p - 1))
    (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ p - 1) (hj : j ≤ p - 1) :
    normSigmaQuotientMap_12_98 R σ
        (MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ)) *
            MonoidAlgebra.of R G (σ ^ i) *
          MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ))) =
      normSigmaQuotientMap_12_98 R σ
        (-MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ))) := by
  classical
  let τ := theta g σ ^ j * ρ
  change normSigmaQuotientMap_12_98 R σ
      (MonoidAlgebra.normElementMap R (Subgroup.zpowers τ) *
        MonoidAlgebra.of R G (σ ^ i) *
        MonoidAlgebra.normElementMap R (Subgroup.zpowers τ)) =
    normSigmaQuotientMap_12_98 R σ (-MonoidAlgebra.normElementMap R (Subgroup.zpowers τ))
  have hs : SemiconjBy ρ σ (σ ^ g) := by
    change ρ * σ = σ ^ g * ρ
    rw [← hrel]
    group
  have hc : Commute σ (σ ^ g) := (Commute.refl σ).pow_right g
  have hθj : theta g σ ^ j = σ ^ j * ((σ ^ g) ^ j)⁻¹ := by
    rw [theta, hc.inv_right.mul_pow, inv_pow]
  have hτ : SemiconjBy (σ ^ j) ρ τ := by
    change σ ^ j * ρ = (theta g σ ^ j * ρ) * σ ^ j
    rw [hθj, mul_assoc, (hs.pow_right j).eq]
    group
  have horder : orderOf τ = p - 1 := (hτ.orderOf_eq _).symm.trans hρ
  have hθcomm : Commute (theta g σ ^ j) (σ ^ g) :=
    ((hc.mul_left (Commute.refl (σ ^ g)).inv_left).pow_left j)
  have hτσ : SemiconjBy τ σ (σ ^ g) := SemiconjBy.mul_left hθcomm hs
  have hiter (r : ℕ) : SemiconjBy (τ ^ r) (σ ^ i) (σ ^ (g ^ r * i)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ' g, Nat.mul_assoc]
      rw [pow_mul]
      exact SemiconjBy.mul_left (hτσ.pow_right (g ^ r * i)) ih
  let N := MonoidAlgebra.normElementMap R (Subgroup.zpowers τ)
  have hfix (r : ℕ) : MonoidAlgebra.of R G (τ ^ r) * N = N := by
    exact of_mul_norm R (Subgroup.zpowers τ) ⟨τ ^ r, r, by simp⟩
  have hcalc : N * MonoidAlgebra.of R G (σ ^ i) * N =
      (MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) - 1) * N := by
    conv_lhs =>
      arg 1
      arg 1
      rw [show N = ∑ r : Fin (p-1), MonoidAlgebra.of R G (τ ^ (r : ℕ)) by
        unfold N; rw [norm_eq_sum_powers, horder]]
    rw [Finset.sum_mul, Finset.sum_mul, ← permute_nonzero_powers R p g hp hg σ hσ i hi hi',
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [← map_mul, (hiter (r : ℕ)).eq, map_mul, mul_assoc, hfix]
  have hN : normSigmaQuotientMap_12_98 R σ
      (MonoidAlgebra.normElementMap R (Subgroup.zpowers σ)) = 0 := by
    have hm : MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) ∈ normSigmaIdeal_12_98 R σ :=
      TwoSidedIdeal.subset_span (Set.mem_singleton _)
    exact Quotient.sound ((TwoSidedIdeal.mem_iff _ _).mp hm)
  change normSigmaQuotientMap_12_98 R σ (N * MonoidAlgebra.of R G (σ ^ i) * N) =
    normSigmaQuotientMap_12_98 R σ (-N)
  rw [hcalc, map_mul, map_sub, hN, map_one, map_neg]
  simp

end Metacyclic
