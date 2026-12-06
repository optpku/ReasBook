/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch15
open AntStatements.Ch9
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private noncomputable def pmfWeighted {Ω : Type*} (p : PMF Ω) (f : Ω → ℝ≥0∞) :=
  ∑' o, p o * f o

private theorem weighted_bind {X Y : Type*} (p : PMF X) (q : X → PMF Y)
    (f : Y → ℝ≥0∞) :
    pmfWeighted (p.bind q) f = pmfWeighted p (fun x => pmfWeighted (q x) f) := by
  unfold pmfWeighted
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc, ENNReal.tsum_mul_left]

private theorem weighted_map {X Y : Type*} (p : PMF X) (f : X → Y)
    (g : Y → ℝ≥0∞) :
    pmfWeighted (p.map f) g = pmfWeighted p (g ∘ f) := by
  classical
  unfold PMF.map
  rw [weighted_bind]
  unfold pmfWeighted
  simp only [Function.comp_apply]
  apply tsum_congr
  intro x
  congr 1
  simp only [PMF.pure_apply, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq _ _

private theorem weighted_toMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (p : PMF X) (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂p.toMeasure) = pmfWeighted p f := by
  rw [lintegral_countable']
  unfold pmfWeighted
  exact tsum_congr fun x => by rw [p.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

private theorem tsum_fin_product {S : Type*} (n : ℕ) (f : Fin n → S → ℝ≥0∞) :
    (∑' x : Fin n → S, ∏ i, f i (x i)) = ∏ i, ∑' s, f i s := by
  classical
  induction n with
  | zero =>
    letI : Unique (Fin 0 → S) := ⟨⟨fun i => Fin.elim0 i⟩, fun g =>
      funext fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    let e : S × (Fin n → S) ≃ (Fin (n+1) → S) :=
      { toFun := fun x => Fin.cons x.1 x.2
        invFun := fun g => (g 0, fun j => g j.succ)
        left_inv := by
          intro x
          simp
        right_inv := by
          intro g
          funext j
          exact Fin.cases (by simp) (fun i => by simp) j }
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih (fun i => f i.succ), ENNReal.tsum_mul_right]

private theorem weighted_product_coordinate {S : Type*} (n : ℕ) (p : Fin n → PMF S)
    (i : Fin n) (f : S → ℝ≥0∞) :
    pmfWeighted (sourceSEFProductLaw n p) (fun y => f (y i)) = pmfWeighted (p i) f := by
  classical
  let w (j : Fin n) (s : S) : ℝ≥0∞ := if j = i then p j s * f s else p j s
  have hprod (y : Fin n → S) : (∏ j, p j (y j)) * f (y i) = ∏ j, w j (y j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [w, if_true]
    have hrest : ∏ j ∈ Finset.univ.erase i, w j (y j) =
        ∏ j ∈ Finset.univ.erase i, p j (y j) :=
      Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    rw [hrest]
    ac_rfl
  unfold pmfWeighted
  change (∑' y : Fin n → S, (∏ j, p j (y j)) * f (y i)) = _
  simp only [hprod, tsum_fin_product]
  rw [Finset.prod_eq_single i]
  · simp [w]
  · intro j hj hn
    simp [w, hn, PMF.tsum_coe]
  · simp

private theorem weighted_geometric (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    pmfWeighted (sourceGeometric p hp hp1) (fun n => (n : ℝ≥0∞) + 1) =
      (ENNReal.ofReal p)⁻¹ := by
  let a : ℝ := 1 - p
  have ha : 0 ≤ a := sub_nonneg.mpr hp1
  have haf : a < 1 := sub_lt_self _ hp
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one (r := a)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using haf)
  have h₂ := hasSum_geometric_of_lt_one ha haf
  have hreal : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (a ^ n * p)) p⁻¹ := by
    have hs := (h₁.add h₂).mul_right p
    have hf : (fun n : ℕ => ((n : ℝ) * a^n + a^n)*p) =
        (fun n : ℕ => ((n : ℝ) + 1) * (a ^ n * p)) := by
      funext n
      ring
    have he : (a / (1-a)^2 + (1-a)⁻¹)*p = p⁻¹ := by
      dsimp [a]
      rw [sub_sub_cancel]
      field_simp [hp.ne'] <;> ring
    exact hf ▸ he ▸ hs
  have hnn (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * (a ^ n * p) := by positivity
  have h := ENNReal.hasSum_coe.mpr (hreal.toNNReal hnn)
  have hev : pmfWeighted (sourceGeometric p hp hp1) (fun n => (n : ℝ≥0∞) + 1) =
      (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) * (a ^ n * p))) := by
    unfold pmfWeighted sourceGeometric
    congr 1
    funext n
    change ENNReal.ofReal ((1-p)^n * p) * ((n : ℝ≥0∞)+1) = _
    simp only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) + 1), a]
    ac_rfl
  rw [hev]
  change (∑' n : ℕ, (↑(((n : ℝ) + 1) * (a ^ n * p)).toNNReal : ℝ≥0∞)) = _
  rw [h.tsum_eq]
  exact ENNReal.ofReal_inv_of_pos hp

end AntStatements.Ch15

namespace AntStatements.Ch15
open AntStatements.Ch9
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem pmfWeighted_const {X : Type*} (p : PMF X) (c : ℝ≥0∞) :
    pmfWeighted p (fun _ => c) = c := by
  unfold pmfWeighted
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem normalized_first_acceptance {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (A : Finset G) :
    (PMF.uniformOfFintype (G×G)).toMeasure {o | o.1^2 * o.2 ∈ A} =
      ENNReal.ofReal (sourceSEFFraction A) := by
  classical
  let k : ℝ≥0∞ := Fintype.card G
  have hk0 : k ≠ 0 := by
    change (Fintype.card G : ℝ≥0∞) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hkt : k ≠ ∞ := ENNReal.natCast_ne_top _
  have hki : (k*k)⁻¹ = k⁻¹*k⁻¹ := ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)
  have hi (a : G) : ∑ b : G, (if a^2*b ∈ A then (k*k)⁻¹ else 0) =
      (A.card : ℝ≥0∞) * (k*k)⁻¹ := by
    let e : G ≃ G := Equiv.mulLeft (a^2)
    let f (b : G) : ℝ≥0∞ := if b ∈ A then (k*k)⁻¹ else 0
    have hf : (∑ b : G, if a^2*b ∈ A then (k*k)⁻¹ else 0) = ∑ b : G, f (e b) := by
      apply Finset.sum_congr rfl
      intro b _
      have he : e b = a^2*b := rfl
      rw [he]
    rw [hf, e.sum_comp, show f = (fun b : G => if b ∈ A then (k*k)⁻¹ else 0) from rfl]
    simp only [Finset.sum_ite, Finset.sum_const, mul_zero, add_zero, nsmul_eq_mul]
    rw [show Finset.univ.filter (fun b => b ∈ A) = A by ext b; simp]
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
  simp only [Set.indicator, Set.mem_setOf_eq, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul]
  change (∑ a : G, ∑ b : G, if a^2*b ∈ A then (k*k)⁻¹ else 0) = _
  simp only [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold sourceSEFFraction
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv]
  change k * ((A.card : ℝ≥0∞) * (k*k)⁻¹) = (A.card : ℝ≥0∞) * k⁻¹
  rw [hki, show k * ((A.card : ℝ≥0∞) * (k⁻¹ * k⁻¹)) =
    (k*k⁻¹) * ((A.card : ℝ≥0∞)*k⁻¹) by ac_rfl,
    ENNReal.mul_inv_cancel hk0 hkt, one_mul]

private theorem delta_mass {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (A : Finset G) (hA : A.Nonempty)
    (d : SourceSEFPositiveShift A) :
    sourceSEFPositiveDeltaLaw A hA d =
      (Fintype.card G : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (sourceSEFFraction A))⁻¹ *
        ENNReal.ofReal (sourceSEFShiftFraction A d.val) := by
  classical
  let k : ℝ≥0∞ := Fintype.card G
  let s := ENNReal.ofReal (sourceSEFFraction A)
  have hk0 : k ≠ 0 := by
    change (Fintype.card G : ℝ≥0∞) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hkt : k ≠ ∞ := ENNReal.natCast_ne_top _
  have hki : (k*k)⁻¹ = k⁻¹*k⁻¹ := ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)
  change sourceSEFDeltaLaw A hA d.val = _
  unfold sourceSEFDeltaLaw
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  have hg (a b : G) :
      sourceSEFFirstRelation A hA (a,b) =
        if a^2*b ∈ A then (k*k)⁻¹ / s else 0 := by
    unfold sourceSEFFirstRelation sourceAcceptedLaw
    simp only [DFunLike.coe, Set.mem_setOf_eq]
    split
    · change (PMF.uniformOfFintype (G×G)) (a,b) /
        (PMF.uniformOfFintype (G×G)).toMeasure {o | o.1^2*o.2 ∈ A} = _
      rw [normalized_first_acceptance, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
    · rfl
  simp only [hg, Prod.snd, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  unfold sourceSEFShiftFraction
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [hki]
  change (_:ℝ≥0∞) * ((k⁻¹*k⁻¹)/s) = k⁻¹*s⁻¹*(_/k)
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end AntStatements.Ch15

namespace AntStatements.Ch15
open AntStatements.Ch9
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

theorem sef_relation_attempt_expectations {G : Type*} [CommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G]
    (N : ℕ) (hN : 0 < N) (A : Finset G) (hA : A.Nonempty) :
    let law := sourceSEFRelationsLaw N A hA
    (∫⁻ o, (o.2.2 ⟨0,hN⟩ + 1 : ℝ≥0∞) ∂law.toMeasure) =
      (ENNReal.ofReal (sourceSEFFraction A))⁻¹ ∧
    (∀ i : Fin N, (∫⁻ o, (o.2.2 i + 1 : ℝ≥0∞) ∂law.toMeasure) ≤
      (ENNReal.ofReal (sourceSEFFraction A))⁻¹) ∧
    (∀ δ : SourceSEFPositiveShift A, ∀ i : Fin N, i.val ≠ 0 →
      (∫⁻ o, (o.2.2 i + 1 : ℝ≥0∞) ∂law.toMeasure.restrict {o | o.1 = δ}) /
        law.toMeasure {o | o.1 = δ} = (ENNReal.ofReal (sourceSEFShiftFraction A δ.val))⁻¹) := by
  classical
  dsimp only
  let D := SourceSEFPositiveShift A
  let k : ℝ≥0∞ := Fintype.card G
  let σ : ℝ := sourceSEFFraction A
  let dlaw : PMF D := sourceSEFPositiveDeltaLaw A hA
  let law := sourceSEFRelationsLaw N A hA
  have hσ : 0 < σ := by
    unfold σ sourceSEFFraction
    exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hA))
      (Nat.cast_pos.mpr Fintype.card_pos)
  let rate (d : D) (i : Fin N) : ℝ :=
    if i.val = 0 then σ else sourceSEFShiftFraction A d.val
  have rate_pos (d : D) (i : Fin N) : 0 < rate d i := by
    unfold rate
    split
    · exact hσ
    · exact d.property
  have rate_le (d : D) (i : Fin N) : rate d i ≤ 1 := by
    unfold rate
    split
    · unfold σ sourceSEFFraction
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ A) (by positivity)
    · unfold sourceSEFShiftFraction
      exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)
  let geom (d : D) (i : Fin N) := sourceGeometric (rate d i) (rate_pos d i) (rate_le d i)
  let attempts  (n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) + 1
  have law_val : law = dlaw.bind (fun d =>
      (sourceSEFProductLaw N (fun _ => sourceSEFConditionalAlpha A d)).bind fun alphas =>
        (sourceSEFProductLaw N (geom d)).map (fun failures => (d, alphas, failures))) := by
    classical
    unfold law sourceSEFRelationsLaw dlaw geom rate σ
    congr 1
  have weight (i : Fin N) (f : D → ℕ → ℝ≥0∞) :
      pmfWeighted law (fun o => f o.1 (o.2.2 i)) =
        pmfWeighted dlaw (fun d => pmfWeighted (geom d i) (f d)) := by
    rw [law_val, weighted_bind]
    unfold pmfWeighted
    apply tsum_congr
    intro d
    congr 1
    let xs := sourceSEFProductLaw N (fun _ => sourceSEFConditionalAlpha A d)
    let qs (alpha : Fin N → G) := (sourceSEFProductLaw N (geom d)).map
      (fun failures => (d, alpha, failures))
    let observation (o : D × (Fin N → G) × (Fin N → ℕ)) := f o.1 (o.2.2 i)
    change pmfWeighted (xs.bind qs) observation = pmfWeighted (geom d i) (f d)
    rw [weighted_bind]
    have he : (fun alpha => pmfWeighted (qs alpha) observation) =
        fun _ => pmfWeighted (geom d i) (f d) := by
      funext alpha
      unfold qs
      rw [weighted_map]
      exact weighted_product_coordinate N (geom d) i (f d)
    rw [he, pmfWeighted_const]
  have expected (i : Fin N) :
      (∫⁻ o, attempts (o.2.2 i) ∂law.toMeasure) =
        ∑' d, dlaw d * (ENNReal.ofReal (rate d i))⁻¹ := by
    rw [weighted_toMeasure, weight i (fun _ => attempts)]
    unfold pmfWeighted
    apply tsum_congr
    intro d
    congr 1
    exact weighted_geometric _ _ _
  have expected_zero (i : Fin N) (hi : i.val = 0) :
      (∫⁻ o, attempts (o.2.2 i) ∂law.toMeasure) = (ENNReal.ofReal σ)⁻¹ := by
    rw [expected]
    simp only [rate, hi, if_true, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have rhomul (d : D) :
      ENNReal.ofReal (sourceSEFShiftFraction A d.val) *
        (ENNReal.ofReal (sourceSEFShiftFraction A d.val))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr d.property).ne' ENNReal.ofReal_ne_top
  have expected_later (i : Fin N) (hi : i.val ≠ 0) :
      (∫⁻ o, attempts (o.2.2 i) ∂law.toMeasure) ≤ (ENNReal.ofReal σ)⁻¹ := by
    rw [expected]
    have term (d : D) :
        dlaw d * (ENNReal.ofReal (rate d i))⁻¹ = k⁻¹ * (ENNReal.ofReal σ)⁻¹ := by
      rw [show dlaw d = sourceSEFPositiveDeltaLaw A hA d from rfl, delta_mass]
      simp only [rate, hi, if_false, ← mul_assoc]
      change (k⁻¹ * (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal (sourceSEFShiftFraction A d.val)) *
        (ENNReal.ofReal (sourceSEFShiftFraction A d.val))⁻¹ = _
      rw [mul_assoc (k⁻¹ * (ENNReal.ofReal σ)⁻¹), rhomul, mul_one]
    simp only [term, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hD : Fintype.card D ≤ Fintype.card G :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hk : k ≠ 0 := by
      change (Fintype.card G : ℝ≥0∞) ≠ 0
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
    calc
      (Fintype.card D : ℝ≥0∞) * (k⁻¹ * (ENNReal.ofReal σ)⁻¹) ≤
          k * (k⁻¹ * (ENNReal.ofReal σ)⁻¹) := by
        apply mul_le_mul_right'
        change (Fintype.card D : ℝ≥0∞) ≤ Fintype.card G
        exact_mod_cast hD
      _ = _ := ENNReal.mul_inv_cancel_left hk (ENNReal.natCast_ne_top _)
  refine ⟨expected_zero ⟨0,hN⟩ rfl, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0
    · exact (expected_zero i hi).le
    · exact expected_later i hi
  · intro d i hi
    let U : Set (D × (Fin N → G) × (Fin N → ℕ)) := {o | o.1 = d}
    have hU : MeasurableSet U := U.to_countable.measurableSet
    have den : law.toMeasure U = dlaw d := by
      rw [← lintegral_indicator_fun_one hU, weighted_toMeasure]
      have a : U.indicator (fun _ => (1 : ℝ≥0∞)) =
          fun (o : D × (Fin N → G) × (Fin N → ℕ)) => if o.1 = d then 1 else 0 := by
        funext o
        by_cases h : o.1 = d <;> simp [U, h]
      rw [a, weight i (fun e _ => if e = d then 1 else 0)]
      simp_rw [pmfWeighted_const]
      unfold pmfWeighted
      simp only [mul_ite, mul_one, mul_zero]
      exact tsum_ite_eq _ _
    have num : (∫⁻ o, attempts (o.2.2 i) ∂law.toMeasure.restrict U) =
        dlaw d * (ENNReal.ofReal (sourceSEFShiftFraction A d.val))⁻¹ := by
      rw [← lintegral_indicator hU, weighted_toMeasure]
      have a : U.indicator (fun o => attempts (o.2.2 i)) =
          fun (o : D × (Fin N → G) × (Fin N → ℕ)) =>
            if o.1 = d then attempts (o.2.2 i) else 0 := by
        funext o
        by_cases h : o.1 = d <;> simp [U, h]
      rw [a, weight i (fun e n => if e = d then attempts n else 0)]
      have term (e : D) :
          pmfWeighted (geom e i) (fun n => if e = d then attempts n else 0) =
            if e = d then (ENNReal.ofReal (sourceSEFShiftFraction A e.val))⁻¹ else 0 := by
        by_cases h : e = d
        · simp only [h, if_true]
          simpa [geom, rate, hi, attempts] using weighted_geometric (rate d i)
            (rate_pos d i) (rate_le d i)
        · simp [h, pmfWeighted_const]
      change (∑' e : D, dlaw e * pmfWeighted (geom e i) (fun n =>
        if e = d then attempts n else 0)) = _
      calc
        _ = ∑' e : D, if e = d then
            dlaw e * (ENNReal.ofReal (sourceSEFShiftFraction A e.val))⁻¹ else 0 := by
          apply tsum_congr
          intro e
          rw [term, mul_ite, mul_zero]
        _ = _ := tsum_ite_eq d _
    have hz : dlaw d ≠ 0 := by
      change sourceSEFPositiveDeltaLaw A hA d ≠ 0
      rw [delta_mass]
      exact mul_ne_zero (mul_ne_zero
        (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
        (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne')
        (ENNReal.ofReal_pos.mpr d.property).ne'
    change (∫⁻ o, attempts (o.2.2 i) ∂law.toMeasure.restrict U) / law.toMeasure U = _
    rw [num, den, mul_comm]
    exact ENNReal.mul_div_cancel_right hz (dlaw.apply_ne_top d)

end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), Chapter 15.

-/
