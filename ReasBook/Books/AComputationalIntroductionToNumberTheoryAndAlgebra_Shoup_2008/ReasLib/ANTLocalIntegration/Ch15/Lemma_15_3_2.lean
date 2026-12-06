/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_2
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch15
open MeasureTheory ProbabilityTheory
open scoped ENNReal
attribute [local instance] Classical.propDecidable

private theorem conditionalAlpha_eq_of_square {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (d : SourceSEFPositiveShift A) (a b : G) (h : a^2=b^2) :
    sourceSEFConditionalAlpha A d a = sourceSEFConditionalAlpha A d b := by
  unfold sourceSEFConditionalAlpha AntStatements.Ch9.sourceAcceptedLaw
  simp only [DFunLike.coe, Set.mem_setOf_eq]
  split
  · rename_i hm
    have hm' : b^2*d.val ∈ A := h ▸ hm
    split
    · change (PMF.uniformOfFintype G) a / _ = (PMF.uniformOfFintype G) b / _
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
    · contradiction
  · rename_i hm
    have hm' : b^2*d.val ∉ A := h ▸ hm
    split
    · contradiction
    · rfl

private theorem conditionalAlpha_zero_of_not_mem {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (A : Finset G) (d : SourceSEFPositiveShift A) (a : G) (h : a^2*d.val ∉ A) :
    sourceSEFConditionalAlpha A d a = 0 := by
  unfold sourceSEFConditionalAlpha AntStatements.Ch9.sourceAcceptedLaw
  simp only [DFunLike.coe, Set.mem_setOf_eq]
  split
  · contradiction
  · rfl

/-- The uniform root law holds for every deterministic nonempty parity-kernel
support selected from the squares. This permits an actual elimination program
to replace the finite powerset choice used to define the book's output law. -/
theorem sourceSEF_selected_root_uniform (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y)
    (d : SourceSEFPositiveShift (sourceSEFSmoothUnits n y))
    (choose : (Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) → Finset (Fin ((sourceSEFFactorBase y).card+2)))
    (nonempty : ∀ sq, (choose sq).Nonempty)
    (even : ∀ sq, ∀ j, Even (∑ i ∈ choose sq, sourceSEFRow n y d.val (sq i) j)) :
    (sourceSEFProductLaw ((sourceSEFFactorBase y).card+2)
      (fun _ => sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) d)).map
        (fun a => let sq := fun i => (a i)^2
          let J := choose sq
          (∏ i ∈ J, a i) / sourceSEFBeta n y _ hv d.val sq J) =
      PMF.uniformOfFinset (sourceSEFRootSet n) (sourceSEFRootSet_nonempty n) := by
  classical
  let G := (ZMod n)ˣ
  let A := sourceSEFSmoothUnits n y
  let k := (sourceSEFFactorBase y).card
  let N := k+2
  let p := sourceSEFConditionalAlpha A d
  let W := sourceSEFProductLaw N (fun _ => p)
  let γ (a : Fin N → G) := (∏ i ∈ choose (fun i => (a i)^2), a i) /
    sourceSEFBeta n y N hv d.val (fun i => (a i)^2) (choose (fun i => (a i)^2))
  let L := W.map γ
  let U := sourceSEFRootSet n
  let sq (a : Fin N → G) : Fin N → G := fun i => (a i)^2
  let J (a : Fin N → G) := choose (sq a)
  have Jne (a : Fin N → G) : (J a).Nonempty := nonempty _
  let j (a : Fin N → G) := (J a).min' (Jne a)
  have hj (a : Fin N → G) : j a ∈ J a := Finset.min'_mem _ _
  have covar (u v : G) (hv2 : v^2=1) : L (v*u) = L u := by
    let T (a : Fin N → G) := Function.update a (j a) (v*a (j a))
    have Tsq (a : Fin N → G) : sq (T a) = sq a := by
      funext i
      by_cases hi : i = j a
      · subst i
        simp only [sq, T, Function.update_self, mul_pow, hv2, one_mul]
      · simp only [sq,T,Function.update_of_ne hi]
    have TJ (a : Fin N → G) : J (T a) = J a := by
      unfold J
      rw [Tsq]
    have Tj (a : Fin N → G) : j (T a) = j a := by
      dsimp only [j]
      congr 1
      exact TJ a
    have inv (a : Fin N → G) : T (T a) = a := by
      funext i
      dsimp only [T] at Tj ⊢
      rw [Tj a]
      by_cases hi : i = j a
      · rw [hi]
        simp only [Function.update_self, ← mul_assoc, ← pow_two, hv2, one_mul]
      · simp only [Function.update_of_ne hi]
    let E : (Fin N → G) ≃ (Fin N → G) := ⟨T,T,inv,inv⟩
    have Wcov (a : Fin N → G) : W (T a) = W a := by
      change (∏ i, p (T a i)) = ∏ i, p (a i)
      apply Finset.prod_congr rfl
      intro i _
      exact conditionalAlpha_eq_of_square A d _ _ (congrFun (Tsq a) i)
    have γcov (a : Fin N → G) : γ (T a) = v*γ a := by
      have hp : (∏ i ∈ J a, T a i) = v*(∏ i ∈ J a, a i) := by
        rw [← Finset.mul_prod_erase _ _ (hj a), ← Finset.mul_prod_erase _ _ (hj a)]
        have hs : (∏ i ∈ (J a).erase (j a), T a i) = ∏ i ∈ (J a).erase (j a), a i := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [hs]
        simp only [T, Function.update_self, mul_assoc]
      change (∏ i ∈ J (T a), T a i) /
          sourceSEFBeta n y N hv d.val (sq (T a)) (J (T a)) =
        v*((∏ i ∈ J a, a i) / sourceSEFBeta n y N hv d.val (sq a) (J a))
      rw [TJ, Tsq, hp, mul_div_assoc]
    unfold L
    rw [PMF.map_apply, PMF.map_apply]
    let f (a : Fin N → G) := @ite ℝ≥0∞ (v*u = γ a) (Classical.propDecidable _) (W a) 0
    change (∑' a, f a) = _
    rw [← E.tsum_eq f]
    apply tsum_congr
    intro a
    change f (T a) = _
    unfold f
    rw [γcov, Wcov]
    simp
  have nonroot (z : G) (hz : z ∉ U) : L z = 0 := by
    by_contra h
    have hz' : z ∈ L.support := (PMF.mem_support_iff L z).mpr h
    obtain ⟨a, ha, ha'⟩ := (PMF.mem_support_map_iff γ W z).mp hz'
    have hass (i : Fin N) : (a i)^2*d.val ∈ A := by
      by_contra hn
      have hzero : W a = 0 := by
        change (∏ i, p (a i)) = 0
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        exact conditionalAlpha_zero_of_not_mem A d (a i) hn
      exact ((PMF.mem_support_iff W a).mp ha) hzero
    apply hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← ha']
    exact sourceSEF_selected_gamma_sq_eq_one n y hv d.val a _ (even _) hass
  have onroot (z : G) (hz : z ∈ U) : L z = L 1 := by
    have hz2 : z^2=1 := (Finset.mem_filter.mp hz).2
    simpa only [mul_one] using covar 1 z hz2
  have mass : (U.card : ℝ≥0∞) * L 1 = 1 := by
    calc
      _ = ∑ z ∈ U, L 1 := by simp
      _ = ∑ z ∈ U, L z := Finset.sum_congr rfl fun z hz => (onroot z hz).symm
      _ = ∑ z : G, L z :=
        Finset.sum_subset (Finset.subset_univ U) fun z _ hz => nonroot z hz
      _ = 1 := by simpa only [tsum_fintype] using L.tsum_coe
  have ht : (U.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr (sourceSEFRootSet_nonempty n))
  have ht' : (U.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have mone : L 1 = (U.card : ℝ≥0∞)⁻¹ := by
    calc
      _ = (U.card : ℝ≥0∞)⁻¹ * ((U.card : ℝ≥0∞) * L 1) := by
        rw [← mul_assoc, mul_comm (U.card : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel ht ht', one_mul]
      _ = _ := by rw [mass,mul_one]
  change L = PMF.uniformOfFinset U _
  ext z
  rw [PMF.uniformOfFinset_apply]
  by_cases hz : z ∈ U
  · rw [onroot z hz, mone, if_pos hz]
  · rw [nonroot z hz, if_neg hz]

private theorem sourceSEFConditionalRoot_uniform (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y)
    (d : SourceSEFPositiveShift (sourceSEFSmoothUnits n y)) :
    (sourceSEFProductLaw ((sourceSEFFactorBase y).card+2)
      (fun _ => sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) d)).map
        (sourceSEFGamma n y ((sourceSEFFactorBase y).card+2) hv d.val) =
      PMF.uniformOfFinset (sourceSEFRootSet n) (sourceSEFRootSet_nonempty n) := by
  apply sourceSEF_selected_root_uniform n y hv d (sourceSEFSupport n y _ d.val)
  · intro sq
    exact (sourceSEFKernelWitness_spec _ _ (by omega) _).1
  · intro sq
    exact (sourceSEFKernelWitness_spec _ _ (by omega) _).2

private theorem sourceSEFRootLaw_mixture (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y) :
    sourceSEFRootLaw n y hv =
      (sourceSEFPositiveDeltaLaw (sourceSEFSmoothUnits n y)
        (sourceSEFSmoothUnits_nonempty n y hv.1)).bind
        (fun d => (sourceSEFProductLaw ((sourceSEFFactorBase y).card+2)
          (fun _ => sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) d)).map
            (sourceSEFGamma n y ((sourceSEFFactorBase y).card+2) hv d.val)) := by
  unfold sourceSEFRootLaw sourceSEFRelationsLaw
  rw [PMF.map_bind]
  congr 1
  funext d
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext a
  rw [PMF.map_comp]
  change PMF.map (Function.const _ (sourceSEFGamma n y _ hv d.val a)) _ =
    PMF.pure (sourceSEFGamma n y _ hv d.val a)
  exact PMF.map_const _ _

/-- The deterministic dependence support and beta use only delta and the squares, never the hidden root signs. -/
theorem sef_root_law_uniform (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) :
    sourceSEFRootLaw n y hvalid = PMF.uniformOfFinset (sourceSEFRootSet n)
      (sourceSEFRootSet_nonempty n) := by
  rw [sourceSEFRootLaw_mixture]
  simp only [sourceSEFConditionalRoot_uniform, PMF.bind_const]

end AntStatements.Ch15

namespace AntStatements.Ch15
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem units_one_ne_neg_one (n : ℕ) [NeZero n] (hn : 1 < n) (ho : Odd n) :
    (1 : ZMod n) ≠ -1 := by
  intro h
  obtain hz | h₂ := (ZMod.neg_eq_self_iff (1 : ZMod n)).mp h.symm
  · have hv := congrArg ZMod.val hz
    rw [ZMod.val_one'' hn.ne', ZMod.val_zero] at hv
    omega
  · rw [ZMod.val_one'' hn.ne'] at h₂
    obtain ⟨k,hk⟩ := ho
    omega

private theorem sqrt_prime_power {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (x : ZMod (p^e)) (hx : x^2=1) : x=1 ∨ x = -1 := by
  have hm : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  letI : NeZero (p^e) := ⟨by omega⟩
  have hp₂ : ¬p ∣ 2 := by
    intro h
    have h₂ := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h
    subst p
    exact (by decide : ¬ Odd 2) ho
  have hx₀ : 0 < x.val := by
    apply ZMod.val_pos.mpr
    intro h
    rw [h, zero_pow (by decide)] at hx
    have hval := congrArg ZMod.val hx
    rw [ZMod.val_zero, ZMod.val_one'' hm.ne'] at hval
    omega
  have xl : ((x.val-1 : ℕ) : ZMod (p^e)) = x-1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hx₀), Nat.cast_one, ZMod.natCast_zmod_val]
  have xr : ((x.val+1 : ℕ) : ZMod (p^e)) = x+1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hd : p^e ∣ (x.val-1)*(x.val+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,xl,xr, show (x-1)*(x+1) = x^2-1 by ring, hx, sub_self]
  by_cases hl : p ∣ x.val-1
  · have hr : ¬p ∣ x.val+1 := by
      intro h
      have hsub := Nat.dvd_sub h hl
      exact hp₂ (show p ∣ 2 by convert hsub using 1 <;> omega)
    have h := ((hp.coprime_iff_not_dvd.mpr hr).pow_left e).dvd_of_dvd_mul_right hd
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact Or.inl (sub_eq_zero.mp (xl ▸ hzero))
  · have h := ((hp.coprime_iff_not_dvd.mpr hl).pow_left e).dvd_of_dvd_mul_left hd
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    exact Or.inr (eq_neg_of_add_eq_zero_left (xr ▸ hzero))

private theorem zmod_crt_apply (n : ℕ) [NeZero n]
    (a : ZMod n) (p : n.primeFactors) :
    ZMod.equivPi n (NeZero.ne n) a p = (a.val : ZMod ((p:ℕ)^n.factorization p)) := by
  let f : ZMod n →+* ZMod ((p:ℕ)^n.factorization p) :=
    (Pi.evalRingHom (fun q : n.primeFactors => ZMod ((q:ℕ)^n.factorization q)) p).comp
      (ZMod.equivPi n (NeZero.ne n)).toRingHom
  change f a = _
  nth_rw 1 [← ZMod.natCast_zmod_val a]
  exact map_natCast f _

private theorem sef_roots_count_and_factor (n : ℕ) [NeZero n] (hn : 1 < n) (ho : Odd n) :
    (sourceSEFRootSet n).card = 2 ^ n.primeFactors.card ∧
    ∀ a : (ZMod n)ˣ, a ∈ sourceSEFRootSet n → a ≠ 1 → a ≠ -1 →
      1 < Nat.gcd (((a : ZMod n)-1).val) n ∧
        Nat.gcd (((a : ZMod n)-1).val) n < n := by
  classical
  let Q (p : n.primeFactors) := (p : ℕ)^n.factorization p
  let θ := ZMod.equivPi n (NeZero.ne n)
  have hp (p : n.primeFactors) : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have hd (p : n.primeFactors) : (p : ℕ) ∣ n := Nat.dvd_of_mem_primeFactors p.property
  have he (p : n.primeFactors) : 0 < n.factorization p := by
    apply Nat.pos_of_ne_zero
    apply Finsupp.mem_support_iff.mp
    simpa only [Nat.support_factorization] using p.property
  have hnq (p : n.primeFactors) : 1 < Q p := one_lt_pow₀ (hp p).one_lt (he p).ne'
  have hoq (p : n.primeFactors) : Odd (Q p) := (ho.of_dvd_nat (hd p)).pow
  have signs (a : ZMod n) (h : a^2=1) (p : n.primeFactors) :
      θ a p = 1 ∨ θ a p = -1 := by
    apply sqrt_prime_power (hp p) (ho.of_dvd_nat (hd p)) (he p)
    have z := congrFun (congrArg θ h) p
    simpa only [map_pow, map_one, Pi.pow_apply, Pi.one_apply] using z
  have sign_ne (p : n.primeFactors) : (1 : ZMod (Q p)) ≠ -1 := by
    letI : NeZero (Q p) := ⟨by have hp := hnq p; omega⟩
    exact units_one_ne_neg_one (Q p) (hnq p) (hoq p)
  let U := sourceSEFRootSet n
  let sign (p : n.primeFactors) (b : Bool) : ZMod (Q p) := if b then 1 else -1
  have sign_sq (p : n.primeFactors) (b : Bool) : (sign p b)^2 = 1 := by
    cases b <;> simp [sign]
  have sign_ne' (p : n.primeFactors) : (-1 : ZMod (Q p)) ≠ 1 := (sign_ne p).symm
  let z (b : n.primeFactors → Bool) : ZMod n := θ.symm (fun p => sign p (b p))
  have hzs (b : n.primeFactors → Bool) : z b * z b = 1 := by
    apply θ.injective
    rw [map_mul,map_one]
    have hz : θ (z b) = fun p => sign p (b p) := θ.apply_symm_apply _
    rw [hz]
    funext p
    exact (pow_two _).symm.trans (sign_sq p (b p))
  let unit (b : n.primeFactors → Bool) : (ZMod n)ˣ := Units.mkOfMulEqOne (z b) (z b) (hzs b)
  have hu (b : n.primeFactors → Bool) : unit b ∈ U := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Units.ext ?_⟩
    change (z b)^2=1
    exact (pow_two _).trans (hzs b)
  have θz (b : n.primeFactors → Bool) (p : n.primeFactors) :
      θ ((unit b : (ZMod n)ˣ) : ZMod n) p = sign p (b p) := by
    change θ (z b) p = _
    exact congrFun (θ.apply_symm_apply _) p
  let pick (a : U) (p : n.primeFactors) := decide (θ (a.val : ZMod n) p = 1)
  let E : U ≃ (n.primeFactors → Bool) :=
    { toFun := pick
      invFun := fun b => ⟨unit b, hu b⟩
      left_inv := by
        intro a
        have hs : (a.val : ZMod n)^2=1 := by
          have h := (Finset.mem_filter.mp a.property).2
          exact congrArg Units.val h
        apply Subtype.ext
        apply Units.ext
        apply θ.injective
        funext p
        rw [θz]
        obtain h | h := signs _ hs p
        · simp [sign, pick, h]
        · simp [sign, pick, h, sign_ne' p]
      right_inv := by
        intro b
        funext p
        change decide (θ (unit b : ZMod n) p = 1) = b p
        rw [θz]
        cases b p <;> simp [sign, sign_ne' p] }
  constructor
  · change U.card = 2 ^ n.primeFactors.card
    rw [← Fintype.card_coe, Fintype.card_congr E]
    simp
  · intro a ha hanone hanneg
    let d : ZMod n := (a : ZMod n)-1
    have hsq : (a : ZMod n)^2=1 := congrArg Units.val (Finset.mem_filter.mp ha).2
    have poscoord : ∃ p : n.primeFactors, θ (a : ZMod n) p = 1 := by
      by_contra hnop
      apply hanneg
      apply Units.ext
      apply θ.injective
      funext p
      have hs := signs (a : ZMod n) hsq p
      apply hs.resolve_left (fun h => hnop ⟨p,h⟩) |>.trans
      simp only [Units.val_neg, Units.val_one, map_neg, map_one, Pi.neg_apply, Pi.one_apply]
    obtain ⟨p, hp₁⟩ := poscoord
    have hp_d : Q p ∣ d.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← zmod_crt_apply n d p]
      change θ ((a : ZMod n)-1) p = 0
      rw [map_sub,map_one,Pi.sub_apply,Pi.one_apply,hp₁,sub_self]
    have hp_n : Q p ∣ n := by
      let q (p : ℕ) := p ^ n.factorization p
      have hN : (∏ p : n.primeFactors, Q p) = n :=
        (Finset.prod_coe_sort n.primeFactors q).trans
          (Nat.prod_primeFactors_pow_factorization (NeZero.ne n)).symm
      exact (Finset.dvd_prod_of_mem Q (Finset.mem_univ p)).trans (dvd_of_eq hN)
    have h₁ : 1 < Nat.gcd d.val n := lt_of_lt_of_le (hnq p) (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd hp_d hp_n))
    have hdpos : 0 < d.val := ZMod.val_pos.mpr (fun h => hanone (Units.ext (sub_eq_zero.mp h)))
    exact ⟨h₁, (Nat.gcd_le_left n hdpos).trans_lt d.val_lt⟩

private theorem sef_at_least_two_prime_factors (n y : ℕ) [NeZero n]
    (hv : SourceSEFValid n y) : 2 ≤ n.primeFactors.card := by
  by_contra! h
  have hnprod := Nat.prod_primeFactors_pow_factorization (NeZero.ne n)
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with hc | hc
  · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hnprod
    exact hv.1.ne' hnprod
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
    have hm : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hm
    have he : 0 < n.factorization p := by
      apply Nat.pos_of_ne_zero
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hm
    rw [hp,Finset.prod_singleton] at hnprod
    by_cases h₁ : n.factorization p = 1
    · rw [h₁,pow_one] at hnprod
      exact hv.2.2.1 (hnprod ▸ hpp)
    · exact hv.2.2.2.1 ⟨p, n.factorization p, hpp.one_lt, by omega, hnprod⟩

end AntStatements.Ch15

namespace AntStatements.Ch15
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Exact source failure probability; every other output is a genuine non-trivial factor. -/
theorem sef_exact_failure_probability (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) :
    sourceSEFOutputLaw n y hvalid (-1) = 2 / (2 : ℝ≥0∞)^n.primeFactors.card ∧
    sourceSEFOutputLaw n y hvalid (-1) ≤ 1 / 2 ∧
    (∀ z ∈ (sourceSEFOutputLaw n y hvalid).support,
      z = -1 ∨ ∃ factor : ℕ, z = factor ∧ 1 < factor ∧ factor < n ∧ factor ∣ n) := by
  classical
  let U := sourceSEFRootSet n
  let p := PMF.uniformOfFinset U (sourceSEFRootSet_nonempty n)
  let f := sourceSEFFactorOrFailure n
  let w := n.primeFactors.card
  have hw : 2 ≤ w := sef_at_least_two_prime_factors n y hvalid
  have hs := sef_roots_count_and_factor n hvalid.1 hvalid.2.1
  have hc : U.card = 2^w := hs.1
  have hU₁ : (1 : (ZMod n)ˣ) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hUₙ : (-1 : (ZMod n)ˣ) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hne : (1 : (ZMod n)ˣ) ≠ -1 := fun h =>
    units_one_ne_neg_one n hvalid.1 hvalid.2.1 (congrArg Units.val h)
  have hone : p 1 = (U.card : ℝ≥0∞)⁻¹ := PMF.uniformOfFinset_apply_of_mem (sourceSEFRootSet_nonempty n) hU₁
  have hneg : p (-1) = (U.card : ℝ≥0∞)⁻¹ := PMF.uniformOfFinset_apply_of_mem (sourceSEFRootSet_nonempty n) hUₙ
  have law : sourceSEFOutputLaw n y hvalid = p.map f := by
    unfold sourceSEFOutputLaw
    rw [sef_root_law_uniform]
  have hfail : p.map f (-1) = 2 / (2 : ℝ≥0∞)^w := by
    rw [PMF.map_apply, tsum_fintype]
    have ht (a : (ZMod n)ˣ) : (if (-1 : ℤ) = f a then p a else 0) =
        (if a = 1 then (U.card : ℝ≥0∞)⁻¹ else 0) +
        (if a = -1 then (U.card : ℝ≥0∞)⁻¹ else 0) := by
      by_cases h₁ : a = 1
      · subst a
        simp [f, sourceSEFFactorOrFailure, hne, hone]
      by_cases h₂ : a = -1
      · subst a
        simp [f, sourceSEFFactorOrFailure, hne.symm, hneg]
      have hf : (-1 : ℤ) ≠ f a := by
        unfold f sourceSEFFactorOrFailure
        rw [if_neg (not_or.mpr ⟨h₁,h₂⟩)]
        omega
      simp [hf,h₁,h₂]
    calc
      _ = ∑ a : (ZMod n)ˣ, ((if a = 1 then (U.card : ℝ≥0∞)⁻¹ else 0) +
          (if a = -1 then (U.card : ℝ≥0∞)⁻¹ else 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ht' : (-1 : ℤ) = f a <;>
          simpa only [ht', if_true, if_false] using ht a
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          ← two_mul, hc, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
  rw [law]
  refine ⟨hfail, ?_, ?_⟩
  · rw [hfail]
    have hd : (4:ℝ≥0∞) ≤ (2:ℝ≥0∞)^w := by
      rw [show (4:ℝ≥0∞) = (2:ℝ≥0∞)^2 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) hw
    calc
      _ ≤ (2 : ℝ≥0∞) / 4 := by gcongr
      _ = _ := by
        have hn : (2 : ℝ≥0∞) ≠ 0 := by norm_num
        have ht : (2 : ℝ≥0∞) ≠ ∞ := by simp
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl hn) (Or.inl ht), ← mul_assoc,
          ENNReal.mul_inv_cancel hn ht, one_mul, one_div]
  · intro z hz
    obtain ⟨a, ha, hazi⟩ := (PMF.mem_support_map_iff f p z).mp hz
    have hau : a ∈ U := by
      by_contra h
      apply (PMF.mem_support_iff p a).mp ha
      exact PMF.uniformOfFinset_apply_of_notMem (sourceSEFRootSet_nonempty n) h
    by_cases hdeg : a = 1 ∨ a = -1
    · left
      rw [← hazi]
      exact if_pos hdeg
    · have hdeg' := not_or.mp hdeg
      have hproper := hs.2 a hau hdeg'.1 hdeg'.2
      right
      refine ⟨Nat.gcd (((a : ZMod n)-1).val) n, ?_, hproper.1, hproper.2, Nat.gcd_dvd_right ..⟩
      rw [← hazi]
      exact if_neg hdeg

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.

-/
