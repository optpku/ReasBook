/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Definition_15_71
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Lemma_13_40
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
import NumberFields_Keune_2023.Ch20.Lemma_20_40
import Mathlib.Tactic.Group

/-! # Proposition 15.45 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField WithZero nonZeroDivisors IsMulCommutative
open NumberField.InfinitePlace
open IsDedekindDomain

universe u

namespace NumberField.Modulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

private theorem exp_neg_lt_one' (t : ℕ) (ht : 0 < t) :
    WithZero.exp (-(t : ℤ)) < (1 : ℤᵐ⁰) := by
  change WithZero.exp (-(t : ℤ)) < WithZero.exp (0 : ℤ)
  rw [WithZero.exp_lt_exp]
  omega

private theorem localRayUnits_mono (p : HeightOneSpectrum (𝓞 K)) {t s : ℕ}
    (ht : 0 < t) (h : t ≤ s) : localRayUnits p s ≤ localRayUnits p t := by
  intro a ha
  have hs : 0 < s := ht.trans_le h
  change (if s = 0 then _ else Valued.v ((a : p.adicCompletion K) - 1) ≤
    WithZero.exp (-(s : ℤ))) at ha
  change if t = 0 then _ else Valued.v ((a : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ))
  simp only [hs.ne', ht.ne', if_false] at ha ⊢
  exact ha.trans (WithZero.exp_le_exp.mpr (by exact_mod_cast (neg_le_neg (show (t : ℤ) ≤ (s : ℤ) by exact_mod_cast h))))

set_option maxHeartbeats 500000 in
private theorem local_approx_finite (m : Modulus K) (p : HeightOneSpectrum (𝓞 K))
    (hp : m.finiteExponent p = 0) (a : (p.adicCompletion K)ˣ) {t : ℕ} (ht : 0 < t) :
    ∃ b ∈ m.oneModSubgroup, a⁻¹ * Units.map (algebraMap K (p.adicCompletion K)) b ∈
      localRayUnits p t := by
  classical
  let S := insert p (exponentSupport_finite m).toFinset
  let F (q : HeightOneSpectrum (𝓞 K)) : Set (q.adicCompletion K) :=
    if h : q = p then h.symm ▸
      {z : p.adicCompletion K | Valued.v ((a : p.adicCompletion K)⁻¹ * z - 1) ≤ WithZero.exp (-(t : ℤ))}
    else {z : q.adicCompletion K | 0 < m.finiteExponent q →
      Valued.v (z - 1) ≤ WithZero.exp (-(m.finiteExponent q : ℤ))}
  let A (v : InfinitePlace K) : Set v.Completion :=
    {z | ∀ hv : v.IsReal, v ∈ m.infinitePart → 0 < Completion.extensionEmbeddingOfIsReal hv
      (algebraMap K v.Completion (↑(1 : Kˣ)) * z)}
  have hFo (q : HeightOneSpectrum (𝓞 K)) (_ : q ∈ S) : IsOpen (F q) := by
    by_cases h : q = p
    · subst q
      simp only [F, dif_pos rfl]
      exact (openValBall p _).preimage ((continuous_const.mul continuous_id).sub continuous_const)
    · simp only [F, dif_neg h]
      by_cases hq : 0 < m.finiteExponent q
      · simp only [hq, true_implies]
        exact (openValBall q _).preimage (continuous_id.sub continuous_const)
      · simp [hq]
  have hFn (q : HeightOneSpectrum (𝓞 K)) (_ : q ∈ S) : (F q).Nonempty := by
    by_cases h : q = p
    · subst q
      refine ⟨(a : p.adicCompletion K), ?_⟩
      simp [F]
    · exact ⟨1, by simp [F, h]⟩
  have hAo (v : InfinitePlace K) : IsOpen (A v) := openInfiniteCongruence m v 1
  have hAn (v : InfinitePlace K) : (A v).Nonempty := ⟨1, by simp [A]⟩
  obtain ⟨x,hxF,hxA⟩ := exists_mixed_approx K S F A hFo hFn hAo hAn
  have hp' : algebraMap K (p.adicCompletion K) x ∈ F p := hxF p (Finset.mem_insert_self ..)
  have happrox : Valued.v ((a : p.adicCompletion K)⁻¹ * algebraMap K (p.adicCompletion K) x - 1)
      ≤ WithZero.exp (-(t : ℤ)) := by simpa [F] using hp'
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, map_zero, mul_zero, zero_sub, Valuation.map_neg, map_one] at happrox
    exact (not_le_of_gt (exp_neg_lt_one' t ht)) happrox
  let b : Kˣ := Units.mk0 x hx0
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    have hqp : q ≠ p := by rintro rfl; simp [hp] at hq
    have hqS : q ∈ S := Finset.mem_insert_of_mem ((exponentSupport_finite m).mem_toFinset.mpr hq)
    have hF := hxF q hqS
    simp only [F, dif_neg hqp, Set.mem_setOf_eq] at hF
    have hh := hF hq
    have he : Valued.v (algebraMap K (q.adicCompletion K) (x - 1)) =
        q.valuation K (x - 1) := q.valuedAdicCompletion_eq_valuation' _
    rw [← map_one (algebraMap K (q.adicCompletion K)), ← map_sub, he] at hh
    exact hh
  · intro v hv hr
    have hA := hxA v hr hv
    rw [sign_mem_completion, Units.val_one, one_mul] at hA
    exact hA
  · let d : (p.adicCompletion K)ˣ := a⁻¹ * Units.map (algebraMap K (p.adicCompletion K)) b
    have hd' : (d : p.adicCompletion K) = (a : p.adicCompletion K)⁻¹ *
        algebraMap K (p.adicCompletion K) x := by
      dsimp only [d]
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
      rfl
    have hd : Valued.v ((d : p.adicCompletion K) - 1) ≤ WithZero.exp (-(t : ℤ)) := by
      rw [hd']
      exact happrox
    exact (mem_localRayUnits_iff_of_pos p ht d).2 hd

private theorem principal_count (q : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    FractionalIdeal.count K q (toPrincipalIdeal (𝓞 K) K x : FractionalIdeal (𝓞 K)⁰ K) =
      q.adicValuation K (x : q.adicCompletion K) := by
  classical
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha,map_zero,zero_div] at hx
    exact x.ne_zero hx.symm
  have hrepr : (toPrincipalIdeal (𝓞 K) K x : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) b)⁻¹ *
        (Ideal.span {a} : Ideal (𝓞 K)) := by
    rw [coe_toPrincipalIdeal, ← hx, div_eq_mul_inv, FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton, mul_comm]
  rw [FractionalIdeal.count_well_defined K q (Units.ne_zero _) hrepr,
    HeightOneSpectrum.adicValuation_coe, ← hx, map_div₀, q.valuation_of_algebraMap,
    q.valuation_of_algebraMap, q.intValuation_if_neg ha0, q.intValuation_if_neg hb0,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  omega

private theorem cofactor_exp_zero {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor n p) : P.fullCofactor.finiteExponent p = 0 := by
  by_contra h
  exact P.not_dvd_cofactor ((finiteExponent_pos_iff_dvd P.fullCofactor p).mp (Nat.pos_of_ne_zero h))

private theorem cofactor_exp_pos {n : Modulus K} {p q : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor n p) (hqp : q ≠ p) (hq : 0 < n.finiteExponent q) :
    0 < P.fullCofactor.finiteExponent q := by
  have hq' := (finiteExponent_pos_iff_dvd n q).mp hq
  rw [P.factorization] at hq'
  rcases q.irreducible.prime.dvd_mul.mp hq' with hd | hd
  · have h := q.irreducible.prime.dvd_of_dvd_pow hd
    exact (hqp (HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq q.irreducible.prime p.irreducible.prime).mp h))).elim
  · exact (finiteExponent_pos_iff_dvd P.fullCofactor q).mpr hd

private theorem normalizedPrincipalIdeal_mem_coprime {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor n p) {a : Kˣ} (ha : a ∈ P.fullCofactor.oneModSubgroup) :
    p.normalizedPrincipalIdeal K a ∈ n.coprimeSubgroup := by
  intro q hq
  rw [HeightOneSpectrum.normalizedPrincipalIdeal_spec, Units.val_mul,
    FractionalIdeal.count_mul K q (Units.ne_zero _) (Units.ne_zero _), principal_count,
    Units.val_zpow_eq_zpow_val, FractionalIdeal.count_zpow,
    HeightOneSpectrum.coe_primeIdealUnit]
  by_cases h : q = p
  · subst q
    rw [FractionalIdeal.count_self, mul_one, add_neg_cancel]
  · rw [FractionalIdeal.count_maximal_coprime K q (Ne.symm h), mul_zero, add_zero,
      HeightOneSpectrum.adicValuation_coe]
    have hlt := lt_of_le_of_lt (ha.1 q (cofactor_exp_pos P h hq))
      (exp_neg_lt_one' _ (cofactor_exp_pos P h hq))
    have hev : q.valuation K (a : K) = 1 := by
      have he := (q.valuation K).map_add_eq_of_lt_right (y := (1 : K)) (x := (a : K) - 1) (by simpa using hlt)
      rwa [sub_add_cancel, map_one] at he
    rw [hev, WithZero.log_one, neg_zero]

private theorem isArtinMapFor_mono {n m : Modulus K} (h : n ≤ m)
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (hφ : n.IsArtinMapFor L φ) :
    m.IsArtinMapFor L φ := by
  refine ⟨⟨?_, ?_⟩, hφ.2⟩
  · intro q hq
    exact (hφ.1.1 q hq).trans h.1
  · exact (Subgroup.map_mono (oneModSubgroup_antitone_of_le h)).trans hφ.1.2

private theorem local_approx_infinite (m : Modulus K) (v : InfinitePlace K)
    (hv : v.IsReal) (hm : v ∉ m.infinitePart) (a : v.Completionˣ) :
    ∃ b ∈ m.oneModSubgroup, a⁻¹ * Units.map (algebraMap K v.Completion) b ∈ infiniteRayUnits v := by
  classical
  let e := Completion.extensionEmbeddingOfIsReal hv
  have ha0 : e (a : v.Completion) ≠ 0 := (map_ne_zero e).2 a.ne_zero
  let c : Kˣ := if 0 < e (a : v.Completion) then 1 else -1
  have hc : c*c = 1 := by dsimp [c]; split <;> simp
  let S := (exponentSupport_finite m).toFinset
  let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
    {z : p.adicCompletion K | 0 < m.finiteExponent p →
      Valued.v (z - 1) ≤ WithZero.exp (-(m.finiteExponent p : ℤ))}
  let m' : Modulus K := {m with infinitePart := insert v m.infinitePart}
  let u (w : InfinitePlace K) : Kˣ := if w = v then c else 1
  let A (w : InfinitePlace K) : Set w.Completion :=
    {z | ∀ hw : w.IsReal, w ∈ m'.infinitePart → 0 < Completion.extensionEmbeddingOfIsReal hw
      (algebraMap K w.Completion (u w : K) * z)}
  have hFo (p : HeightOneSpectrum (𝓞 K)) (_ : p ∈ S) : IsOpen (F p) := by
    by_cases h : 0 < m.finiteExponent p
    · simp only [F,h,true_implies]
      exact (openValBall p _).preimage (continuous_id.sub continuous_const)
    · simp [F,h]
  have hFn (p : HeightOneSpectrum (𝓞 K)) (_ : p ∈ S) : (F p).Nonempty := ⟨1, by simp [F]⟩
  have hAo (w : InfinitePlace K) : IsOpen (A w) := openInfiniteCongruence m' w (u w)
  have hAn (w : InfinitePlace K) : (A w).Nonempty := by
    refine ⟨algebraMap K w.Completion ((u w : Kˣ)⁻¹ : K), ?_⟩
    intro hw hw'
    rw [← map_mul, mul_inv_cancel₀ (u w).ne_zero, map_one, map_one]
    exact zero_lt_one
  obtain ⟨x,hxF,hxA⟩ := exists_mixed_approx K S F A hFo hFn hAo hAn
  have hv' : v ∈ m'.infinitePart := Set.mem_insert _ _
  have hxpos := hxA v hv hv'
  change 0 < e (algebraMap K v.Completion (u v : K) * algebraMap K v.Completion x) at hxpos
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx,map_zero,mul_zero,map_zero] at hxpos
    exact (lt_irrefl 0) hxpos
  let b : Kˣ := Units.mk0 x hx0
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    have h := hxF p ((exponentSupport_finite m).mem_toFinset.mpr hp) hp
    have he : Valued.v (algebraMap K (p.adicCompletion K) (x - 1)) =
        p.valuation K (x - 1) := p.valuedAdicCompletion_eq_valuation' _
    rw [← map_one (algebraMap K (p.adicCompletion K)), ← map_sub, he] at h
    exact h
  · intro w hw hr
    have hwv : w ≠ v := by rintro rfl; exact hm hw
    have h := hxA w hr (Set.mem_insert_of_mem v hw)
    rw [sign_mem_completion w hr (u w) x] at h
    simpa [u,hwv,b] using h
  · intro hv''
    change 0 < e (((a⁻¹ * Units.map (algebraMap K v.Completion) b : v.Completionˣ) : v.Completion))
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    change 0 < (e (a : v.Completion))⁻¹ * e (algebraMap K v.Completion x)
    rw [map_mul] at hxpos
    by_cases ha : 0 < e (a : v.Completion)
    · have hu : (u v : K) = 1 := by simp [u,c,ha]
      rw [hu,map_one,map_one,one_mul] at hxpos
      exact mul_pos (inv_pos.mpr ha) hxpos
    · have han : e (a : v.Completion) < 0 := lt_of_le_of_ne (le_of_not_gt ha) ha0
      have hu : (u v : K) = -1 := by simp [u,c,ha]
      rw [hu,map_neg,map_one,map_neg,map_one,neg_one_mul,neg_pos] at hxpos
      exact mul_pos_of_neg_of_neg (inv_neg''.mpr han) hxpos

private theorem principal_mem_coprime_of_remove {n : Modulus K} {v : InfinitePlace K}
    {b : Kˣ} (hb : b ∈ (n.removeInfinitePlace v).oneModSubgroup) :
    toPrincipalIdeal (𝓞 K) K b ∈ n.coprimeSubgroup := by
  intro q hq
  rw [principal_count, HeightOneSpectrum.adicValuation_coe]
  have hq' : 0 < (n.removeInfinitePlace v).finiteExponent q := hq
  have hlt := lt_of_le_of_lt (hb.1 q hq') (exp_neg_lt_one' _ hq')
  have hev : q.valuation K (b : K) = 1 := by
    have he := (q.valuation K).map_add_eq_of_lt_right (y := (1 : K)) (x := (b : K) - 1) (by simpa using hlt)
    rwa [sub_add_cancel, map_one] at he
  rw [hev, WithZero.log_one, neg_zero]

/-- The local Artin map is compatible with restriction to intermediate fields. -/
theorem finiteArtinAt_restrict (E : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
    (θ : (p.adicCompletion K)ˣ →* (L ≃ₐ[K] L)) (θE : (p.adicCompletion K)ˣ →* (E ≃ₐ[K] E))
    (hθ : IsFiniteArtinAt p θ) (hθE : IsFiniteArtinAt p θE) :
    (AlgEquiv.restrictNormalHom E).comp θ = θE := by
  classical
  obtain ⟨n,P,φ,hφ,hker,hvalue⟩ := hθ
  obtain ⟨nE,PE,φE,hφE,hkerE,hvalueE⟩ := hθE
  let m := P.fullCofactor ⊔ PE.fullCofactor
  have hp : m.finiteExponent p = 0 := by
    rw [show m = P.fullCofactor ⊔ PE.fullCofactor from rfl, finiteExponent_sup_eq,
      cofactor_exp_zero P, cofactor_exp_zero PE, max_self]
  apply MonoidHom.ext
  intro a
  obtain ⟨b,hb,hbapprox⟩ := local_approx_finite m p hp a (lt_of_lt_of_le P.ht (le_max_left P.t PE.t))
  have hb1 := oneModSubgroup_antitone_of_le (show P.fullCofactor ≤ m from le_sup_left) hb
  have hb2 := oneModSubgroup_antitone_of_le (show PE.fullCofactor ≤ m from le_sup_right) hb
  have ha1 : θ a = θ (Units.map (algebraMap K (p.adicCompletion K)) b) := by
    have he := hker (localRayUnits_mono p P.ht (le_max_left P.t PE.t) hbapprox)
    change θ (a⁻¹ * _) = 1 at he
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  have ha2 : θE a = θE (Units.map (algebraMap K (p.adicCompletion K)) b) := by
    have he := hkerE (localRayUnits_mono p PE.ht (le_max_right P.t PE.t) hbapprox)
    change θE (a⁻¹ * _) = 1 at he
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  change AlgEquiv.restrictNormalHom E (θ a) = θE a
  rw [ha1, ha2, hvalue ⟨b,hb1⟩, hvalueE ⟨b,hb2⟩]
  change AlgEquiv.restrictNormalHom E ((φ (p.normalizedPrincipalIdeal K b))⁻¹) =
    (φE (p.normalizedPrincipalIdeal K b))⁻¹
  rw [map_inv]
  congr 1
  have hcop := normalizedPrincipalIdeal_mem_coprime P hb1
  have hU : p.normalizedPrincipalIdeal K b ∈ unramifiedIdealGroup K L :=
    ArtinAtModulus.coprimeSubgroup_le_unramifiedIdealGroup n hφ.1.1 hcop
  exact artinMap_restrict_intermediateField_apply (n ⊔ nE) E φ φE
    (isArtinMapFor_mono le_sup_left hφ) (isArtinMapFor_mono le_sup_right hφE)
    ⟨_,hU⟩

theorem infiniteArtinAt_restrict (E : IntermediateField K L) (v : InfinitePlace K)
    (θ : v.Completionˣ →* (L ≃ₐ[K] L)) (θE : v.Completionˣ →* (E ≃ₐ[K] E))
    (hθ : IsInfiniteArtinAt v θ) (hθE : IsInfiniteArtinAt v θE) :
    (AlgEquiv.restrictNormalHom E).comp θ = θE := by
  classical
  obtain ⟨n,φ,hn,hφ,hker,hvalue⟩ := hθ
  obtain ⟨nE,φE,hnE,hφE,hkerE,hvalueE⟩ := hθE
  apply MonoidHom.ext
  intro a
  by_cases hv : v.IsReal
  · let m := n.removeInfinitePlace v ⊔ nE.removeInfinitePlace v
    have hm : v ∉ m.infinitePart := by
      rw [show m = _ from rfl, infinitePart_sup]
      simp [removeInfinitePlace]
    obtain ⟨b,hb,hbapprox⟩ := local_approx_infinite m v hv hm a
    have hb1 := oneModSubgroup_antitone_of_le (show n.removeInfinitePlace v ≤ m from le_sup_left) hb
    have hb2 := oneModSubgroup_antitone_of_le (show nE.removeInfinitePlace v ≤ m from le_sup_right) hb
    have ha1 : θ a = θ (Units.map (algebraMap K v.Completion) b) := by
      have he := hker hbapprox
      change θ (a⁻¹ * _) = 1 at he
      rw [map_mul, map_inv, inv_mul_eq_one] at he
      exact he
    have ha2 : θE a = θE (Units.map (algebraMap K v.Completion) b) := by
      have he := hkerE hbapprox
      change θE (a⁻¹ * _) = 1 at he
      rw [map_mul, map_inv, inv_mul_eq_one] at he
      exact he
    change AlgEquiv.restrictNormalHom E (θ a) = θE a
    rw [ha1, ha2, hvalue ⟨b,hb1⟩, hvalueE ⟨b,hb2⟩]
    change AlgEquiv.restrictNormalHom E ((φ (toPrincipalIdeal (𝓞 K) K b))⁻¹) =
      (φE (toPrincipalIdeal (𝓞 K) K b))⁻¹
    rw [map_inv]
    congr 1
    have hcop := principal_mem_coprime_of_remove hb1
    have hU : toPrincipalIdeal (𝓞 K) K b ∈ unramifiedIdealGroup K L :=
      ArtinAtModulus.coprimeSubgroup_le_unramifiedIdealGroup n hφ.1.1 hcop
    exact artinMap_restrict_intermediateField_apply (n ⊔ nE) E φ φE
      (isArtinMapFor_mono le_sup_left hφ) (isArtinMapFor_mono le_sup_right hφE)
      ⟨_,hU⟩
  · have h : a ∈ infiniteRayUnits v := fun hv' => (hv hv').elim
    change AlgEquiv.restrictNormalHom E (θ a) = θE a
    rw [show θ a = 1 from hker h, show θE a = 1 from hkerE h, map_one]

end NumberField.Modulus
