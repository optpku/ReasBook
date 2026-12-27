/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Codes
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Counting
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Sector
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingAsymptotics
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Coset

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

section

open _root_.Ideal Submodule mixedEmbedding mixedEmbedding.fundamentalCone

lemma principal (I : (Ideal (𝓞 K))⁰) (h : FractionalIdeal.mk0 K I ∈ M.raySubgroup) :
    IsPrincipal I.val := by
  apply (ClassGroup.mk0_eq_one_iff I.property).mp
  apply (ClassGroup.equiv K).injective
  rw [map_one,ClassGroup.equiv_mk0]
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,he⟩

def candidates (J : (Ideal (𝓞 K))⁰) (n : ℕ) : Set (Ideal (𝓞 K))⁰ :=
  {I | J.val ∣ I.val ∧ IsPrincipal I.val ∧ absNorm I.val ≤ n * absNorm J.val ∧
    FractionalIdeal.mk0 K I ∈ M.raySubgroup}

set_option maxHeartbeats 1300000 in
lemma card_product (J : (Ideal (𝓞 K))⁰) (hj : FractionalIdeal.mk0 K J ∈ M.coprimeSubgroup)
    (C : M.RayClassGroup) (he : idealClass M J hj = C⁻¹) (n : ℕ) :
    rayClassCountLe M C n = Nat.card (candidates M J n) := by
  rw [count]
  unfold rayClassIdealsLe candidates
  simp only [Set.coe_setOf,← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  change (absNorm I.val ≤ n ∧ ∃ h, idealClass M I h = C) ↔
    IsPrincipal (J*I).val ∧ absNorm (J*I).val ≤ n * absNorm J.val ∧
    FractionalIdeal.mk0 K (J*I) ∈ M.raySubgroup
  rw [class_iff M J I hj C he,Submonoid.coe_mul,map_mul absNorm,mul_comm (absNorm J.val),
    Nat.mul_le_mul_right_iff (absNorm_pos_of_nonZeroDivisors J)]
  exact ⟨fun h => ⟨principal M _ h.2,h⟩,fun h => h.2⟩

set_option maxHeartbeats 1300000 in
lemma code_integer (a : integerSet K) :
    code M (preimageOfMemIntegerSet a) ∈ allowed M ↔
      FractionalIdeal.mk0 K (integerSetEquiv K a).1.val ∈ M.raySubgroup := by
  let b := preimageOfMemIntegerSet a
  let x := _root_.Units.mk0 (algebraMap (𝓞 K) K b.val)
    (fun h => nonZeroDivisors.ne_zero b.property
      (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm)))
  rw [code_iff M (x := x) rfl]
  have h : toPrincipalIdeal (𝓞 K) K x = FractionalIdeal.mk0 K (integerSetEquiv K a).1.val := by
    apply _root_.Units.ext
    rw [coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ _ =
      (((integerSetEquiv K a).1.val.val : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [integerSetEquiv_apply_fst,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  rw [h]

end

section

open _root_.Ideal Submodule mixedEmbedding mixedEmbedding.fundamentalCone Units

def generators (J : (Ideal (𝓞 K))⁰) (n : ℕ) : Set (integerSet K) :=
  {a | (preimageOfMemIntegerSet a).val ∈ J.val ∧
    intNorm a ≤ n * absNorm J.val ∧ code M (preimageOfMemIntegerSet a) ∈ allowed M}

set_option maxHeartbeats 1300000 in
lemma generators_card (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Nat.card (generators M J n) = Nat.card (candidates M J n) * torsionOrder K := by
  let P := fun I : (Ideal (𝓞 K))⁰ => J.val ∣ I.val ∧ absNorm I.val ≤ n * absNorm J.val ∧
    FractionalIdeal.mk0 K I ∈ M.raySubgroup
  let F := fun I : {I : (Ideal (𝓞 K))⁰ // IsPrincipal I.val} => P I.val
  have e : (generators M J n) ≃ ({I // F I} × torsion K) := by
    refine (Equiv.subtypeEquiv (integerSetEquiv K) (q := fun z => F z.1) ?_).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
    intro a
    change ((preimageOfMemIntegerSet a).val ∈ J.val ∧ intNorm a ≤ n * absNorm J.val ∧
      code M (preimageOfMemIntegerSet a) ∈ allowed M) ↔ _
    unfold F P
    rw [code_integer,integerSetEquiv_apply_fst,dvd_span_singleton,absNorm_span_singleton]
    rfl
  have e' : {I // F I} ≃ (candidates M J n) := by
    refine (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ => IsPrincipal I.val) P).trans ?_
    exact Equiv.subtypeEquivRight fun I =>
      show (IsPrincipal I.val ∧ P I) ↔ (J.val ∣ I.val ∧ IsPrincipal I.val ∧
        absNorm I.val ≤ n * absNorm J.val ∧ FractionalIdeal.mk0 K I ∈ M.raySubgroup) from
        and_left_comm
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_congr e']
  simp [torsionOrder]

def piece (J : (Ideal (𝓞 K))⁰) (n : ℕ) (c : Code M) : Set (integerSet K) :=
  {a | (preimageOfMemIntegerSet a).val ∈ J.val ∧
    intNorm a ≤ n * absNorm J.val ∧ code M (preimageOfMemIntegerSet a) = c}

set_option maxHeartbeats 1300000 in
lemma pieces (J : (Ideal (𝓞 K))⁰) (n : ℕ) [Fintype (allowed M)]
    (hf : ∀ c : allowed M, Finite (piece M J n c)) :
    Nat.card (generators M J n) = ∑ c : allowed M, Nat.card (piece M J n c) := by
  letI : ∀ c : allowed M, Fintype (piece M J n c) := fun c => Fintype.ofFinite _
  have e : (generators M J n) ≃ Σ c : allowed M,piece M J n c := by
    exact {
      toFun := fun a => ⟨⟨_,a.property.2.2⟩,a.val,a.property.1,a.property.2.1,rfl⟩
      invFun := fun z => ⟨z.2.val,z.2.property.1,z.2.property.2.1,
        z.2.property.2.2.symm ▸ z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨c,hc⟩,a,ha,hn,he⟩
        change code M (preimageOfMemIntegerSet a) = c at he
        subst c
        rfl }
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

end

section

open Filter Topology mixedEmbedding mixedEmbedding.fundamentalCone euclidean MeasureTheory InfinitePlace

def wedge (b : InfinitePlace K → Prop) : Set (mixedSpace K) :=
  {x | x ∈ fundamentalCone K ∧ signature x = b}

lemma sector_meas (b : InfinitePlace K → Prop) : MeasurableSet (sector b) := by
  have he : sector b = normLeOne K ∩ interior {x : mixedSpace K | signature x = b} := by
    ext x
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨hx,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [sig_near hx.1] with y hy
      exact hy.trans he
    · exact fun h => ⟨h.1,show x ∈ {z : mixedSpace K | signature z = b} from interior_subset h.2⟩
  rw [he]
  exact (measurableSet_normLeOne K).inter isOpen_interior.measurableSet

def points (b : InfinitePlace K → Prop) (I : (Ideal (𝓞 K))⁰) (s : ℝ) : ℕ :=
  Nat.card {x : idealLattice K (FractionalIdeal.mk0 K I) //
    x.val ∈ wedge b ∧ mixedEmbedding.norm x.val ≤ s}

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma volume_limit (b : InfinitePlace K → Prop) (I : (Ideal (𝓞 K))⁰) :
    Tendsto (fun s : ℝ => (points b I s : ℝ)/s) atTop
      (𝓝 (volume.real (sector b) / ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K I)))) := by
  let L := idealLattice K (FractionalIdeal.mk0 K I)
  let T := toMixed K
  have hset : {x | x ∈ T ⁻¹' wedge b ∧ mixedEmbedding.norm (T x) ≤ 1} = T ⁻¹' sector b := by
    ext x
    change ((T x ∈ fundamentalCone K ∧ signature (T x) = b) ∧ mixedEmbedding.norm (T x) ≤ 1) ↔ ((T x ∈ fundamentalCone K ∧ mixedEmbedding.norm (T x) ≤ 1) ∧ signature (T x) = b)
    tauto
  have hb : Bornology.IsBounded (sector b) := (isBounded_normLeOne K).subset fun _ h => h.1
  have hl := ZLattice.covolume.tendsto_card_le_div'
    (ZLattice.comap ℝ L T.toLinearMap)
    (F := fun x => mixedEmbedding.norm (T x)) (X := T ⁻¹' wedge b)
    (by
      intro x r hx hr
      change T x ∈ wedge b at hx
      change T (r • x) ∈ wedge b
      rw [map_smul]
      exact ⟨(smul_mem_iff_mem hr.ne').mpr hx.1,(sig_scale hr _).trans hx.2⟩)
    (by intro x r hr;rw [map_smul,mixedEmbedding.norm_smul,euclidean.finrank,abs_of_nonneg hr])
    (by rw [hset]; exact T.antilipschitz.isBounded_preimage hb)
    (by rw [hset]; exact T.continuous.measurable (sector_meas b))
    (by
      rw [hset,← T.coe_toHomeomorph, ← Homeomorph.preimage_frontier,T.coe_toHomeomorph,
        (volumePreserving_toMixed K).measure_preimage measurableSet_frontier.nullMeasurableSet]
      exact measure_mono_null (edge b) (volume_frontier_normLeOne K))
  rw [hset,ZLattice.covolume_comap _ _ _ (volumePreserving_toMixed K),measureReal_def,
    (volumePreserving_toMixed K).measure_preimage (sector_meas b).nullMeasurableSet] at hl
  refine hl.congr fun s => ?_
  congr 2
  unfold points
  apply Nat.card_congr
  rw [ZLattice.coe_comap]
  refine (T.toEquiv.image _).trans ?_
  refine (Equiv.subtypeEquivProp ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : mixedSpace K => x ∈ L) (fun x => x ∈ wedge b ∧ mixedEmbedding.norm x ≤ s)).symm
  ext y
  constructor
  · rintro ⟨x,⟨h,hx⟩,rfl⟩
    exact ⟨hx,h⟩
  · rintro ⟨hy,h⟩
    refine ⟨T.symm y,?_,T.apply_symm_apply _⟩
    change (T (T.symm y) ∈ wedge b ∧ mixedEmbedding.norm (T (T.symm y)) ≤ s) ∧ T (T.symm y) ∈ L
    rw [T.apply_symm_apply]
    exact ⟨h,hy⟩

end

section

open Filter Topology mixedEmbedding mixedEmbedding.fundamentalCone MeasureTheory InfinitePlace
open scoped Pointwise
open _root_.Ideal

def prodIdeal (J : (Ideal (𝓞 K))⁰) : (Ideal (𝓞 K))⁰ :=
  J * ⟨M.finitePart,mem_nonZeroDivisors_of_ne_zero M.finitePart_ne_bot⟩

open scoped Classical in
def density (b : InfinitePlace K → Prop) : ℝ :=
  volume.real (sector b) / ((absNorm M.finitePart : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|)

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma limit (b : InfinitePlace K → Prop) (J : (Ideal (𝓞 K))⁰) :
    Tendsto (fun n : ℕ => (points b (prodIdeal M J) (n * (absNorm J.val : ℝ)) : ℝ)/n)
      atTop (𝓝 (density M b)) := by
  let a := (absNorm J.val : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have h := ((volume_limit b (prodIdeal M J)).mul (tendsto_const_nhds (x := a))).comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  have hvol : ZLattice.covolume (idealLattice K (FractionalIdeal.mk0 K (prodIdeal M J))) =
      a * ((absNorm M.finitePart : ℝ) * (2⁻¹ : ℝ) ^ nrComplexPlaces K * √|discr K|) := by
    rw [covolume_idealLattice,FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm,Rat.cast_natCast]
    change (((absNorm (J.val * M.finitePart) : ℕ) : ℝ) * _ * _) = _
    rw [map_mul,Nat.cast_mul]
    unfold a
    ring
  rw [hvol,mul_comm a,← div_div,div_mul_cancel₀ _ ha.ne'] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,← div_div,div_mul_cancel₀ _ ha.ne']
  rfl

set_option maxHeartbeats 1300000 in
lemma dilate (b : InfinitePlace K → Prop) (x : mixedSpace K) {r : ℝ} (hr : 0 < r) :
    x ∈ r • sector b ↔ x ∈ wedge b ∧ mixedEmbedding.norm x ≤ r ^ Module.finrank ℚ K := by
  have hp := pow_pos hr (Module.finrank ℚ K)
  obtain ⟨y,rfl⟩ : ∃ y : mixedSpace K,r • y = x := ⟨_,smul_inv_smul₀ hr.ne' x⟩
  change r • y ∈ r • sector b ↔ r • y ∈ wedge b ∧
    mixedEmbedding.norm (r • y) ≤ r ^ Module.finrank ℚ K
  rw [Set.smul_mem_smul_set_iff₀ hr.ne']
  change ((y ∈ fundamentalCone K ∧ mixedEmbedding.norm y ≤ 1) ∧ signature y = b) ↔
    ((r • y ∈ fundamentalCone K ∧ signature (r • y) = b) ∧ _)
  rw [smul_mem_iff_mem hr.ne',sig_scale hr,mixedEmbedding.norm_smul,abs_of_pos hr]
  have hh : r ^ Module.finrank ℚ K * mixedEmbedding.norm y ≤ r ^ Module.finrank ℚ K ↔
      mixedEmbedding.norm y ≤ 1 := by simpa using
        (mul_le_mul_iff_right₀ hp : r ^ Module.finrank ℚ K * mixedEmbedding.norm y ≤
          r ^ Module.finrank ℚ K * 1 ↔ _)
  rw [hh]
  tauto

end

section

open Filter Topology mixedEmbedding mixedEmbedding.fundamentalCone Asymptotics _root_.Ideal
open scoped Pointwise

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma unshifted (b : InfinitePlace K → Prop) (J : (Ideal (𝓞 K))⁰) :
    (fun n : ℕ => (points b (prodIdeal M J) (n * (absNorm J.val : ℝ)) : ℝ) - density M b * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := by
  let L := idealLattice K (FractionalIdeal.mk0 K (prodIdeal M J))
  let G := fun r : ℝ => Nat.card {l : L // (l : mixedSpace K) ∈ r • sector b}
  refine Ideal.grid_to_rate _ G _ _ 1 (absNorm J.val) Module.finrank_pos (by decide)
    (absNorm_pos_of_nonZeroDivisors J) (limit M b J) ?_ ?_
  · intro n r hr he
    rw [mul_one]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun l => by rw [dilate b _ hr,he]
  · have h := LatticeEstimate.double_bound L (sector b)
      ((isBounded_normLeOne K).subset (fun _ hx => hx.1))
      ((thin_frontier_normLeOne K).mono (edge b))
    rw [ZLattice.rank ℝ L,mixedEmbedding.finrank] at h
    exact h

set_option maxHeartbeats 1300000 in
lemma shifted_error (A G : ℕ → ℕ) (d b : ℕ) (hd : 0 < d) (hb : 0 < b)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ r : ℝ, 1 ≤ r → r ^ d = (n : ℝ) * b →
      |(A n : ℝ) - G n| ≤ C * r ^ (d-1)) :
    (fun n : ℕ => (A n : ℝ) - G n) =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (d : ℝ))) := by
  obtain ⟨C,hC,h⟩ := h
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hdR : (0 : ℝ) < d := by positivity
  refine IsBigO.of_bound (C * (b : ℝ) ^ (1 - 1 / (d : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnb : (1 : ℝ) ≤ (n : ℝ) * b := one_le_mul_of_one_le_of_one_le hnR hbR
  have hnb0 : (0 : ℝ) ≤ (n : ℝ) * b := mul_nonneg hn0 hb0
  let r : ℝ := ((n : ℝ) * b) ^ (1 / (d : ℝ))
  have hr1 : 1 ≤ r := by
    exact Real.one_le_rpow hnb (by positivity)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hrpow : r ^ d = (n : ℝ) * b := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnb0,
      div_mul_cancel₀ _ hdR.ne', Real.rpow_one]
  have hexp : (1 / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) = 1 - 1 / (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, mul_sub,div_mul_cancel₀ _ hdR.ne', mul_one]
  have hh := h n r hr1 hrpow
  unfold r at hh
  rw [← Real.rpow_natCast,← Real.rpow_mul hnb0,hexp,Real.mul_rpow hn0 hb0] at hh
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  exact hh.trans_eq (by ring)

end

section

open mixedEmbedding mixedEmbedding.fundamentalCone _root_.Ideal
open scoped Pointwise

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma shift_equiv (J : (Ideal (𝓞 K))⁰) (c : Code M)
    (a : 𝓞 K) (ha : ∀ x : 𝓞 K, x ∈ J.val ∧ Ideal.Quotient.mk M.finitePart x = c.1 ↔
      x-a ∈ J.val * M.finitePart) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (he : r ^ Module.finrank ℚ K = n * (absNorm J.val : ℝ)) :
    Nonempty (piece M J n c ≃ {l : idealLattice K (FractionalIdeal.mk0 K (prodIdeal M J)) //
      l.val + mixedEmbedding K a ∈ r • sector c.2}) := by
  let L := idealLattice K (FractionalIdeal.mk0 K (prodIdeal M J))
  let v := mixedEmbedding K a
  have hL (z : mixedSpace K) : z ∈ L ↔ ∃ y : 𝓞 K,y ∈ J.val * M.finitePart ∧ mixedEmbedding K y = z := by
    unfold L
    rw [mem_idealLattice,FractionalIdeal.coe_mk0]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,⟨y,hy,rfl⟩,rfl⟩
  have spec (x : integerSet K) : x ∈ piece M J n c ↔
      x.val-v ∈ L ∧ x.val ∈ r • sector c.2 := by
    let b := (preimageOfMemIntegerSet x).val
    have hx : mixedEmbedding K b = x.val := mixedEmbedding_preimageOfMemIntegerSet _
    have h₁ : x.val-v ∈ L ↔ b ∈ J.val ∧ Ideal.Quotient.mk M.finitePart b = c.1 := by
      rw [ha,hL,← hx]
      unfold v
      rw [← map_sub]
      constructor
      · rintro ⟨y,hy,h⟩
        exact (show y = b-a from RingOfIntegers.coe_injective ((mixedEmbedding_injective K) h)) ▸ hy
      · exact fun h => ⟨_,h,rfl⟩
    have h₂ : signature x.val = signs b := hx ▸ sig_integer b
    rw [h₁,dilate _ _ hr,he,← intNorm_coe,← Nat.cast_mul,Nat.cast_le]
    change (b ∈ J.val ∧ _ ∧ (Ideal.Quotient.mk M.finitePart b,signs b) = c) ↔
      _ ∧ ((x.val ∈ fundamentalCone K ∧ signature x.val = c.2) ∧ _)
    rw [Prod.ext_iff,h₂]
    have h₃ := (mem_integerSet.mp x.property).1
    tauto
  let f : piece M J n c → {l : L // l.val + v ∈ r • sector c.2} := fun x =>
    ⟨⟨x.val.val-v,((spec _).mp x.property).1⟩,by
      change x.val.val-v+v ∈ _
      rw [sub_add_cancel]
      exact ((spec _).mp x.property).2⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y h
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp (show x.val.val-v = y.val.val-v from
      congrArg (fun z => z.val.val) h)))
  · rintro ⟨l,hl⟩
    obtain ⟨y,hy,he'⟩ := (hL l.val).mp l.property
    let x : integerSet K := ⟨l.val + v,mem_integerSet.mpr
      ⟨((dilate _ _ hr).mp hl).1.1,y+a,by simp [v,he']⟩⟩
    have h : x ∈ piece M J n c := (spec _).mpr
      ⟨show l.val+v-v ∈ L by rw [add_sub_cancel_right];exact l.property,hl⟩
    exact ⟨⟨x,h⟩,Subtype.ext (Subtype.ext (add_sub_cancel_right l.val v))⟩

end

section

open Filter Topology mixedEmbedding mixedEmbedding.fundamentalCone Asymptotics _root_.Ideal
open scoped Pointwise

set_option maxHeartbeats 1300000 in
lemma piece_finite (J : (Ideal (𝓞 K))⁰) (c : Code M) (n : ℕ) :
    Finite (piece M J n c) := by
  let S := {a : integerSet K // intNorm a ≤ n * absNorm J.val}
  have hf : Finite S := by
    let P := {I : (Ideal (𝓞 K))⁰ // absNorm I.val ≤ n * absNorm J.val}
    letI : Finite P := Ideal.finite_setOf_absNorm_le₀ _
    let f : S → P × NumberField.Units.torsion K := fun a =>
      (⟨(integerSetEquiv K a.val).1.val,by
        rw [integerSetEquiv_apply_fst,absNorm_span_singleton]
        exact a.property⟩,(integerSetEquiv K a.val).2)
    apply Finite.of_injective f
    intro a b h
    apply Subtype.ext
    apply (integerSetEquiv K).injective
    exact Prod.ext (Subtype.ext (congrArg (fun z : P × NumberField.Units.torsion K => z.1.val) h))
      (congrArg (fun z : P × NumberField.Units.torsion K => z.2) h)
  apply Finite.of_injective (fun a : piece M J n c => (⟨a.val,a.property.2.1⟩ : S))
  exact fun a b h => Subtype.ext (congrArg (fun z : S => z.val) h)

set_option maxHeartbeats 1300000 in
open scoped Classical in
lemma rate (J : (Ideal (𝓞 K))⁰) (hj : FractionalIdeal.mk0 K J ∈ M.coprimeSubgroup)
    (c : Code M) :
    (fun n : ℕ => (Nat.card (piece M J n c) : ℝ) - density M c.2 * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := by
  let L := idealLattice K (FractionalIdeal.mk0 K (prodIdeal M J))
  let A (n : ℕ) := Nat.card (piece M J n c)
  let G (n : ℕ) := points c.2 (prodIdeal M J) (n * (absNorm J.val : ℝ))
  obtain ⟨a,ha⟩ := shifted M J hj c.1
  obtain ⟨B,hB,h⟩ := LatticeEstimate.shift_bound L (sector c.2)
    ((isBounded_normLeOne K).subset (fun _ hx => hx.1))
    ((thin_frontier_normLeOne K).mono (edge c.2)) (mixedEmbedding K a)
  have he : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ r : ℝ, 1 ≤ r →
      r ^ Module.finrank ℚ K = (n:ℝ) * absNorm J.val →
      |(A n : ℝ) - G n| ≤ B * r ^ (Module.finrank ℚ K - 1) := by
    refine ⟨B,hB,?_⟩
    intro n r hr hn
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    obtain ⟨e⟩ := shift_equiv M J c a ha n r hr0 hn
    have hG : G n = Nat.card {l : L // l.val ∈ r • sector c.2} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun l => by rw [dilate _ _ hr0,hn]
    unfold A
    rw [Nat.card_congr e,hG]
    exact h r hr
  have err := shifted_error A G _ _ Module.finrank_pos (absNorm_pos_of_nonZeroDivisors J) he
  have hh : (fun n : ℕ => (G n : ℝ) - density M c.2 * n) =O[atTop]
      (fun n => (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := unshifted M _ _
  simpa only [sub_add_sub_cancel] using err.add hh

end

section

open Filter Asymptotics Units
set_option maxHeartbeats 1300000 in
lemma uniform_rate :
    ∃ c : ℝ, ∀ C : M.RayClassGroup,
      (fun n : ℕ => (rayClassCountLe M C n : ℝ) - c * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))) := by
  letI : Fintype (allowed M) := (allowed_finite M).fintype
  let w : ℝ := torsionOrder K
  have hw : w ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  refine ⟨(∑ c : allowed M, density M c.val.2) / w,?_⟩
  intro C
  obtain ⟨J,hj,h⟩ := RayClassGroup.mk_integral_surjective M C⁻¹
  have hs := IsBigO.sum (s := Finset.univ)
    (A := fun (c : allowed M) (n : ℕ) => (Nat.card (piece M J n c) : ℝ) - density M c.val.2 * n)
    (fun c _ => rate M J hj c.val)
  refine (hs.const_mul_left w⁻¹).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have he : (rayClassCountLe M C n : ℝ) * w =
      ∑ c : allowed M,(Nat.card (piece M J n c) : ℝ) := by
    unfold w
    rw [← Nat.cast_mul,card_product M J hj C h,← generators_card,
      pieces M J n (fun c => piece_finite M J c.val n),Nat.cast_sum]
  rw [Finset.sum_sub_distrib,← he,← Finset.sum_mul]
  field_simp

end

end NumberField.Modulus.NFRay
