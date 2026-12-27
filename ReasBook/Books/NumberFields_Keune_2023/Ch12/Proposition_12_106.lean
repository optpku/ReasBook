/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Lemma_12_105
import Mathlib.GroupTheory.Complement
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.FieldTheory.Finite.Basic

/-! # Proposition 12.45 · Keune, *Number Fields* -/

@[expose] public section

open scoped MonoidAlgebra Pointwise

namespace Metacyclic

private theorem metacyclic_card {G : Type*} [Group G] [Fintype G] (p g : ℕ)
    (hp : p.Prime) (σ ρ : G) (hσ : orderOf σ = p) (hρ : orderOf ρ = p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g)
    (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤) : Nat.card G = p*(p-1) := by
  classical
  have hnorm : Subgroup.zpowers ρ ≤ Subgroup.normalizer (Subgroup.zpowers σ) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff_map_conj_eq]
    apply Subgroup.eq_of_le_of_card_ge
    · rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
      change ρ * σ * ρ⁻¹ ∈ _
      rw [hrel]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    · rw [Subgroup.card_map_of_injective (MulAut.conj ρ).injective]
  have hsup : Subgroup.zpowers σ ⊔ Subgroup.zpowers ρ = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]
    simpa only [Set.singleton_union] using hgen
  have hd : Disjoint (Subgroup.zpowers σ) (Subgroup.zpowers ρ) := by
    apply Subgroup.disjoint_of_coprime_natCard
    rw [Nat.card_zpowers, Nat.card_zpowers, hσ, hρ]
    exact (Nat.coprime_self_sub_right hp.one_le).mpr (by simp)
  have hc := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hd (by
    rw [← Subgroup.coe_mul_of_right_le_normalizer_left _ _ hnorm, hsup, Subgroup.coe_top])
  simpa only [Nat.card_zpowers, hσ, hρ] using hc.card_mul.symm

private theorem norm_sum_pow {R G : Type*} [Semiring R] [Group G] [Fintype G] (x : G) :
    MonoidAlgebra.normElementMap R (Subgroup.zpowers x) =
      ∑ i : Fin (orderOf x), MonoidAlgebra.of R G (x ^ (i : ℕ)) := by
  classical
  unfold MonoidAlgebra.normElementMap
  refine (Fintype.sum_equiv (finEquivZPowers (isOfFinOrder_of_finite x)) _ _ ?_).symm
  intro n
  simp [finEquivZPowers_apply, MonoidAlgebra.of]

private theorem conjugate_norm {R G : Type*} [Semiring R] [Group G] [Fintype G]
    {x y a : G} (h : SemiconjBy a x y) :
    MonoidAlgebra.normElementMap R (Subgroup.zpowers y) =
      MonoidAlgebra.of R G a * MonoidAlgebra.normElementMap R (Subgroup.zpowers x) *
        MonoidAlgebra.of R G a⁻¹ := by
  classical
  rw [norm_sum_pow, norm_sum_pow, ← h.orderOf_eq _, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_mul, ← map_mul, (h.pow_right (i : ℕ)).eq, mul_assoc, mul_inv_cancel, mul_one]

private theorem conjugate_generator {G : Type*} [Group G] {g : ℕ} {σ ρ : G}
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) (j : ℕ) :
    SemiconjBy (σ ^ j) ρ (theta g σ ^ j * ρ) := by
  have hs : SemiconjBy ρ σ (σ ^ g) := by
    change ρ * σ = σ ^ g * ρ
    rw [← hrel]
    group
  have hc : Commute σ (σ ^ g) := (Commute.refl σ).pow_right g
  have hθj : theta g σ ^ j = σ ^ j * ((σ ^ g) ^ j)⁻¹ := by
    rw [theta, hc.inv_right.mul_pow, inv_pow]
  change σ ^ j * ρ = (theta g σ ^ j * ρ) * σ ^ j
  rw [hθj, mul_assoc, (hs.pow_right j).eq]
  group

private theorem sum_zpow_conjugates {R G : Type*} [Semiring R] [Group G] [Fintype G]
    (p g : ℕ) (hp : p.Prime) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (σ ρ : G) (hσ : orderOf σ = p) (r : ℕ) (hr : 0 < r) (hr' : r < p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) :
    (∑ j : Fin p, MonoidAlgebra.of R G (σ ^ (j : ℕ) * ρ ^ r * (σ ^ (j : ℕ))⁻¹)) =
      MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) * MonoidAlgebra.of R G (ρ ^ r) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hs : SemiconjBy ρ σ (σ ^ g) := by
    change ρ * σ = σ ^ g * ρ
    rw [← hrel]
    group
  have hiter (r : ℕ) : SemiconjBy (ρ ^ r) σ (σ ^ (g ^ r)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', pow_succ' g, pow_mul]
      exact SemiconjBy.mul_left (hs.pow_right (g ^ r)) ih
  let c : ZMod p := 1 - (g : ZMod p) ^ r
  have hc : c ≠ 0 := by
    intro h
    have hdiv := (hg.pow_eq_one_iff_dvd r).mp (sub_eq_zero.mp h).symm
    exact (Nat.not_dvd_of_pos_of_lt hr hr') hdiv
  let f (j : Fin p) : Fin p := ⟨((j : ℕ) * c).val, ZMod.val_lt _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have h := ZMod.val_injective p (congrArg Fin.val hij)
    have hh : (i : ℕ) = (j : ℕ) := by
      have h' : ((i : ℕ) : ZMod p) = (j : ℕ) := mul_right_cancel₀ hc h
      simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val h'
    exact Fin.ext hh
  let e : Fin p ≃ Fin p := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  have hecast (j : Fin p) : (((e j : Fin p) : ℕ) : ZMod p) = (j : ℕ) * c := by
    change ((((j : ℕ) * c).val : ℕ) : ZMod p) = _
    exact ZMod.natCast_zmod_val _
  have heq (j : Fin p) : σ ^ (e j : ℕ) * σ ^ (g ^ r * (j : ℕ)) = σ ^ (j : ℕ) := by
    rw [← pow_add]
    apply pow_eq_pow_of_modEq (n := p) _ (by rw [← hσ]; exact pow_orderOf_eq_one σ)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [hecast]
    dsimp [c]
    ring
  suffices hs' : ∀ j : Fin p, σ ^ (j : ℕ) * ρ ^ r * (σ ^ (j : ℕ))⁻¹ =
      σ ^ (e j : ℕ) * ρ ^ r by
    rw [norm_sum_pow, hσ, Finset.sum_mul]
    refine Fintype.sum_equiv e _ _ (fun j ↦ ?_)
    rw [hs' j, map_mul]
  intro j
  apply (mul_right_cancel (b := σ ^ (j : ℕ)))
  rw [mul_assoc (σ ^ (e j : ℕ)), (hiter r |>.pow_right (j : ℕ)).eq]
  rw [← pow_mul, ← mul_assoc, heq]
  group

theorem quotientEpsilon_completeOrthogonalIdempotents_12_106
    {R G : Type*} [CommRing R] [Group G] [Fintype G]
    (p g : ℕ) (hp : p.Prime) (hg : IsPrimitiveRoot (g : ZMod p) (p - 1))
    (hunit : IsUnit (p : R)) (σ ρ : G) (hσ : orderOf σ = p) (hρ : orderOf ρ = p - 1)
    (hrel : ρ * σ * ρ⁻¹ = σ ^ g) (hgen : Subgroup.closure ({σ, ρ} : Set G) = ⊤) :
    CompleteOrthogonalIdempotents
      (fun j : Fin (p - 1) => quotientEpsilon_12_98 R p g (j.val + 1) σ ρ) := by
  classical
  let Q := normSigmaQuotient_12_98 R σ
  let φ : MonoidAlgebra R G →+* Q := normSigmaQuotientMap_12_98 R σ
  let S : G →* Q := φ.toMonoidHom.comp (MonoidAlgebra.of R G)
  let N : ℕ → Q := fun j ↦ φ (MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ)))
  let C : Q := φ (algebraMap R (MonoidAlgebra R G) (Ring.inverse (p : R)))
  have hcard := metacyclic_card p g hp σ ρ hσ hρ hrel hgen
  have hSN : φ (MonoidAlgebra.normElementMap R (Subgroup.zpowers σ)) = 0 := by
    have hm : MonoidAlgebra.normElementMap R (Subgroup.zpowers σ) ∈ normSigmaIdeal_12_98 R σ :=
      TwoSidedIdeal.subset_span (Set.mem_singleton _)
    exact Quotient.sound ((TwoSidedIdeal.mem_iff _ _).mp hm)
  have hC (x : Q) : Commute C x := by
    obtain ⟨y, rfl⟩ := (normSigmaIdeal_12_98 R σ).ringCon.mk'_surjective x
    exact (Algebra.commute_algebraMap_left _ _).map φ
  have hCp : C * (p : Q) = 1 := by
    change φ (algebraMap R (MonoidAlgebra R G) (Ring.inverse (p : R))) * _ = _
    rw [← map_natCast φ, ← map_mul, ← map_natCast (algebraMap R (MonoidAlgebra R G)), ← map_mul,
      Ring.inverse_mul_cancel _ hunit, map_one, map_one]
  have hN0 : N 0 = φ (MonoidAlgebra.normElementMap R (Subgroup.zpowers ρ)) := by simp [N]
  have hNconj (j : ℕ) : N j = S (σ ^ j) * N 0 * S ((σ ^ j)⁻¹) := by
    rw [hN0]
    change φ (MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ))) = _
    rw [conjugate_norm (conjugate_generator hrel j), map_mul, map_mul]
    rfl
  have hSand (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ p-1) :
      N 0 * S (σ ^ k) * N 0 = -N 0 := by
    have h := normElement_zpowers_theta_mul_sigmaPow_mul_normElement_eq_neg
      R p g hunit hp hg σ ρ hσ hρ hrel hgen hcard k 0 hk hk' (Nat.zero_le _)
    simp only [map_mul, map_neg] at h
    exact h
  have hSNsum : (∑ j : Fin p, S (σ ^ (j : ℕ))) = 0 := by
    have h := congrArg φ (norm_sum_pow (R := R) σ)
    rw [hσ, map_sum, hSN] at h
    exact h.symm
  have hNmul : (∑ j : Fin p, N (j : ℕ) * S (σ ^ (j : ℕ))) = 0 := by
    calc
      _ = ∑ j : Fin p, S (σ ^ (j : ℕ)) * N 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hNconj, mul_assoc, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = 0 := by rw [← Finset.sum_mul, hSNsum, zero_mul]
  have hNsum : (∑ j : Fin p, N (j : ℕ)) = (p : Q) := by
    have hpow (j : ℕ) : N j = ∑ r : Fin (p-1),
        φ (MonoidAlgebra.of R G (σ ^ j * ρ ^ (r : ℕ) * (σ ^ j)⁻¹)) := by
      have ht := conjugate_generator hrel j
      have ho : orderOf (theta g σ ^ j * ρ) = p-1 := (ht.orderOf_eq _).symm.trans hρ
      change φ (MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ))) = _
      rw [norm_sum_pow, ho, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      congr 2
      apply (mul_right_cancel (b := σ ^ j))
      rw [mul_assoc, inv_mul_cancel, mul_one]
      exact (ht.pow_right (r : ℕ)).eq.symm
    simp_rw [hpow]
    rw [Finset.sum_comm]
    have hp' : 1 ≤ p-1 := by have := hp.two_le; omega
    rw [← Nat.sub_add_cancel hp', Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, mul_inv_cancel, map_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    suffices hz : (∑ r : Fin (p-1-1), ∑ j : Fin p,
        φ (MonoidAlgebra.of R G (σ ^ (j : ℕ) * ρ ^ (r.succ : ℕ) * (σ ^ (j : ℕ))⁻¹))) = 0 by
      rw [hz, add_zero]
    apply Finset.sum_eq_zero
    intro r _
    rw [← map_sum, sum_zpow_conjugates p g hp hg σ ρ hσ (r.succ : ℕ)
      (Nat.succ_pos _) (by change (r : ℕ)+1 < p-1; have := r.isLt; omega) hrel, map_mul, hSN, zero_mul]
  have hdiff (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ p-1)
      (hj : 1 ≤ j) (hj' : j ≤ p-1) (hne : i ≠ j) :
      N 0 * (S ((σ ^ i)⁻¹) * S (σ ^ j)) * N 0 = -N 0 := by
    have hpσ : σ ^ p = 1 := by rw [← hσ]; exact pow_orderOf_eq_one _
    obtain ⟨k, hk, hk', hpow⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p-1 ∧ σ ^ i * σ ^ k = σ ^ j := by
      by_cases hle : i ≤ j
      · refine ⟨j-i, by omega, by omega, ?_⟩
        rw [← pow_add, show i+(j-i)=j by omega]
      · refine ⟨p+j-i, by omega, by omega, ?_⟩
        rw [← pow_add, show i+(p+j-i)=p+j by omega, pow_add, hpσ, one_mul]
    rw [← hpow, ← map_mul, inv_mul_cancel_left]
    exact hSand k hk hk'
  have hOrth (i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ p-1) (hj : 1 ≤ j) (hj' : j ≤ p-1)
      (hne : i ≠ j) : N i * (1-S (σ ^ i)) * N j = 0 := by
    rw [hNconj i, hNconj j]
    have hcancel : S ((σ ^ i)⁻¹) * S (σ ^ i) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hmid : S ((σ ^ i)⁻¹) * (1 - S (σ ^ i)) * S (σ ^ j) =
        S ((σ ^ i)⁻¹) * S (σ ^ j) - S (σ ^ j) := by
      rw [mul_sub, mul_one, hcancel, sub_mul, one_mul]
    calc
      _ = S (σ ^ i) * (N 0 * (S ((σ ^ i)⁻¹) * (1 - S (σ ^ i)) * S (σ ^ j)) * N 0) *
          S ((σ ^ j)⁻¹) := by simp only [mul_assoc]
      _ = 0 := by
        rw [hmid, mul_sub, sub_mul, hdiff i j hi hi' hj hj' hne, hSand j hj hj', sub_self, mul_zero, zero_mul]
  have heq (j : Fin (p-1)) :
      quotientEpsilon_12_98 R p g (j.val+1) σ ρ = C * (N (j.val+1) * (1-S (σ ^ (j.val+1)))) := by
    unfold quotientEpsilon_12_98 epsilonPow
    rw [Algebra.smul_def, map_mul, map_mul, map_sub, map_one]
    rfl
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro i j hne
    rw [heq, heq]
    let A := N (i.val+1) * (1-S (σ ^ (i.val+1)))
    let B := N (j.val+1) * (1-S (σ ^ (j.val+1)))
    change C*A*(C*B)=0
    have h := hOrth (i.val+1) (j.val+1) (by omega) (by have := i.isLt; omega)
      (by omega) (by have := j.isLt; omega) (by intro hh; exact hne (Fin.ext (by omega)))
    have hAB : A * B = 0 := by
      dsimp [A, B]
      rw [← mul_assoc, h, zero_mul]
    calc
      C*A*(C*B) = C*C*(A*B) := by rw [← mul_assoc, mul_assoc C A C, (hC A).symm.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hAB,mul_zero]
  · simp_rw [heq, ← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
    have hsum : (∑ j : Fin (p-1), N (j.val+1)) - (∑ j : Fin (p-1), N (j.val+1) * S (σ ^ (j.val+1))) = (p : Q) := by
      have hp' := hp.one_le
      rw [← Nat.sub_add_cancel hp', Fin.sum_univ_succ] at hNsum hNmul
      simp only [Fin.val_zero, pow_zero, map_one, mul_one, Fin.val_succ] at hNsum hNmul
      rw [← add_left_cancel_iff (a := N 0), ← add_sub_assoc, hNsum, Nat.sub_add_cancel hp']
      have hh := eq_neg_of_add_eq_zero_left hNmul
      rw [hh]
      abel
    rw [hsum, hCp]

end Metacyclic
