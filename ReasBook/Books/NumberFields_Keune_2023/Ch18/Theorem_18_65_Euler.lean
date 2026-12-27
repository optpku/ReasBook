/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64
public import NumberFields_Keune_2023.Ch8.Proposition_8_86
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors BigOperators Pointwise
namespace NumberField.NormZeta
open Module IntermediateField MulAction
universe u
set_option backward.isDefEq.respectTransparency false

abbrev Pr (F : Type u) [Field F] [NumberField F] := {P : Ideal (𝓞 F) // P.IsMaximal}

def term (s : ℂ) (m : ℕ) : ℂ := -Complex.log (1 - ((m : ℂ) ^ s)⁻¹)

def primeEquiv (F : Type u) [Field F] [NumberField F] :
    {p : (Ideal (𝓞 F))⁰ // (p : Ideal (𝓞 F)).IsMaximal} ≃ Pr F where
  toFun p := ⟨p.1.1,p.2⟩
  invFun p := ⟨⟨p.1,mem_nonZeroDivisors_iff_ne_zero.mpr
    (Ring.ne_bot_of_isMaximal_of_not_isField p.2 (RingOfIntegers.not_isField F))⟩,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (F : Type u) [Field F] [NumberField F]

set_option maxHeartbeats 800000 in
lemma series {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = ∑' a : (Ideal (𝓞 F))⁰, ((Ideal.absNorm a.1 : ℂ)^s)⁻¹ := by
  let f (a : Ideal (𝓞 F)) := ((Ideal.absNorm a : ℂ)^s)⁻¹
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have hf0 (a : Ideal (𝓞 F)) (h : Ideal.absNorm a = 0) : f a = 0 := by
    simp [f,h,Complex.zero_cpow hs0]
  have hsum : Summable f := by
    apply Summable.of_norm
    refine (summable_inverse_absNorm_rpow F hs).congr fun a => ?_
    by_cases ha : Ideal.absNorm a = 0
    · simp [hf0 a ha,ha,Real.zero_rpow (by linarith : -s.re ≠ 0)]
    · rw [show f a = _ from rfl,norm_inv,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero ha),
        Real.rpow_neg (Nat.cast_nonneg _)]
  have hsup : Function.support f ⊆ ((Ideal (𝓞 F))⁰ : Set (Ideal (𝓞 F))) := by
    intro a h
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun ha => h (hf0 a (ha ▸ map_zero _)))
  change _ = ∑' a : ↥((Ideal (𝓞 F))⁰ : Set (Ideal (𝓞 F))), f a.1
  rw [tsum_subtype_eq_of_support_subset hsup,
    ← (hsum.hasSum.tsum_fiberwise (Ideal.absNorm : Ideal (𝓞 F) → ℕ)).tsum_eq]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  change LSeries.term _ s n = ∑' a : {a : Ideal (𝓞 F) // Ideal.absNorm a = n},f a.1
  have hfin : Finite {a : Ideal (𝓞 F) // Ideal.absNorm a = n} := Ideal.finite_setOf_absNorm_eq _
  letI := Fintype.ofFinite {a : Ideal (𝓞 F) // Ideal.absNorm a = n}
  have hf (a : {a : Ideal (𝓞 F) // Ideal.absNorm a = n}) :
      f a.1 = ((n:ℂ)^s)⁻¹ := by simp only [f,a.2]
  simp_rw [hf]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  by_cases hn : n = 0
  · subst n; simp [LSeries.term_zero, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv]

set_option maxHeartbeats 800000 in
lemma euler {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : Pr F => term s (Ideal.absNorm q.1)) ∧
    Complex.exp (∑' q : Pr F, term s (Ideal.absNorm q.1)) = dedekindZeta F s := by
  let χ : (Ideal (𝓞 F))⁰ → ℂ := fun _ => 1
  have hχ : IsIdealCharacter χ := by
    exact ⟨fun _ _ => by simp [χ],fun _ => Or.inl (by simp [χ])⟩
  let g := Ideal.characterPrimeTerm χ s
  have hl : Summable (fun p => -Complex.log (1 - g p)) := by
    have h := (Ideal.idealCharacter_series_eulerProduct χ hχ rfl s hs).2.1.of_norm
    simpa only [g,sub_eq_add_neg] using (Complex.summable_log_one_add_of_summable h.neg).neg
  let f := fun q : Pr F => term s (Ideal.absNorm q.1)
  have eq : f ∘ primeEquiv F = fun p => -Complex.log (1 - g p) := by
    funext p
    simp [f,primeEquiv,term,g,Ideal.characterPrimeTerm,χ,one_div]
  constructor
  · exact (primeEquiv F).summable_iff.mp (eq.symm ▸ hl)
  · change Complex.exp (∑' q, f q) = _
    rw [← (primeEquiv F).tsum_eq f]
    change Complex.exp (∑' p, (f ∘ primeEquiv F) p) = _
    rw [eq,series F hs]
    simpa only [χ,one_div] using! Ideal.exp_idealCharacterEulerLog χ hχ rfl s hs

set_option maxHeartbeats 800000 in
/-- Pull an absolutely convergent sum back across finite fibers with a
fixed total weight. This lets all intermediate Euler products be indexed by L. -/
lemma lift_sum {X Y : Type u} (π : X → Y) (w : X → ℕ) (N : ℕ)
    (hf : ∀ y, Finite {x : X // π x = y})
    (hm : ∀ y, ∑' x : {x : X // π x = y}, w x.1 = N)
    (g : Y → ℂ) (hg : Summable g) :
    HasSum (fun x => (w x : ℂ) * g (π x)) ((N:ℂ) * ∑' y, g y) := by
  let f (x : X) := (w x : ℂ) * g (π x)
  let e := Equiv.sigmaFiberEquiv π
  have hsum : Summable f := by
    apply Summable.of_norm
    apply e.summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun y => by letI := hf y; exact Summable.of_finite,?_⟩
    refine (hg.norm.mul_left (N:ℝ)).congr fun y => ?_
    letI := Fintype.ofFinite {x : X // π x = y}
    have h := hm y
    rw [tsum_fintype] at h
    change (N:ℝ) * ‖g y‖ = ∑' x : {x : X // π x = y}, ‖f x.1‖
    simp_rw [f,norm_mul,Complex.norm_natCast,show ∀ x : {x : X // π x = y}, π x.1 = y from fun x => x.2]
    rw [tsum_fintype,← Finset.sum_mul,← Nat.cast_sum,h]
  suffices he : ∑' x, f x = (N:ℂ) * ∑' y, g y by rw [← he]; exact hsum.hasSum
  rw [← (hsum.hasSum.tsum_fiberwise π).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun y => ?_
  change (∑' x : {x : X // π x = y}, f x.1) = _
  letI := Fintype.ofFinite {x : X // π x = y}
  have h := hm y
  rw [tsum_fintype] at h
  simp_rw [f,show ∀ x : {x : X // π x = y}, π x.1 = y from fun x => x.2]
  rw [tsum_fintype,← Finset.sum_mul,← Nat.cast_sum,h]

section
variable {G : Type u} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
open scoped Classical in
lemma weighted_zero (Z T : Subgroup G) (hTZ : T ≤ Z)
    [(T.subgroupOf Z).Normal] (hc : IsCyclic (Z ⧸ T.subgroupOf Z))
    (n : Subgroup G →₀ ℤ) (hn : IsNormRelation n) (g : Subgroup G → ℂ)
    (hg : ∀ A B : Subgroup G, (T ⊓ A).relIndex (Z ⊓ A) = (T ⊓ B).relIndex (Z ⊓ B) →
      g A = g B) :
    ∑ U ∈ n.support, (n U : ℂ) * ((Nat.card (Z ⊓ U : Subgroup G) : ℂ) * g U) = 0 := by
  let k : Subgroup G → ℕ := fun U => (T ⊓ U).relIndex (Z ⊓ U)
  have hd (U : Subgroup G) : k U ∣ T.relIndex Z := by
    have h := Subgroup.relIndex_dvd_index_of_normal (T.subgroupOf Z) ((Z ⊓ U).subgroupOf Z)
    rw [Subgroup.relIndex_subgroupOf (show Z ⊓ U ≤ Z from inf_le_left),
      ← Subgroup.inf_relIndex_right T (Z ⊓ U),← inf_assoc,inf_of_le_left hTZ] at h
    exact h
  let f (U : Subgroup G) := (n U : ℂ) * ((Nat.card (Z ⊓ U : Subgroup G) : ℂ) * g U)
  have hall : ∑ U ∈ n.support, f U = ∑ U, f U := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    simp [f, Finsupp.notMem_support_iff.mp hU]
  rw [hall,← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (g:=k)
    (t:=Finset.univ.image k) (fun U hU => Finset.mem_image_of_mem k hU)]
  apply Finset.sum_eq_zero
  rintro _ hd'
  obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hd'
  have he := normRelation_sum_relIndex_eq_zero Z T hTZ hc n hn (k A) (hd A)
  calc
    _ = ((∑ U ∈ Finset.univ.filter (fun U => k U = k A),
           n U * Nat.card (Z ⊓ U : Subgroup G) : ℤ) : ℂ) * g A := by
        rw [Int.cast_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun B hB => ?_
        rw [Int.cast_mul,Int.cast_natCast,mul_assoc,← hg B A (Finset.mem_filter.mp hB).2]
    _ = 0 := by rw [show (∑ U ∈ Finset.univ.filter (fun U => k U = k A),
           n U * Nat.card (Z ⊓ U : Subgroup G) : ℤ) = 0 from he]; simp

set_option maxHeartbeats 800000 in
lemma card_cut (Z U : Subgroup G) :
    Nat.card (Z ⊓ U : Subgroup G) = Nat.card (Z.subgroupOf U) := by
  rw [← Subgroup.inf_subgroupOf_right Z U]
  exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show Z ⊓ U ≤ U from inf_le_right)).toEquiv).symm

end

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]

local notation "𝔊" => Gal(L/K)
local notation "S" => 𝓞 L
local notation "A[" H "]" => 𝓞 (fixedField H)
local notation "Z[" P "]" => stabilizer 𝔊 P
local notation "T[" P "]" => Ideal.inertia 𝔊 P

-- The group acting on the integers of L over its fixed field.
lemma fixed_galois (U : Subgroup 𝔊) : IsGaloisGroup U A[U] S := by
  letI : IsGaloisGroup U (fixedField U) L :=
    show IsGaloisGroup U (FixedPoints.intermediateField U : IntermediateField K L) L from inferInstance
  exact IsGaloisGroup.of_isFractionRing U A[U] S (fixedField U) L

set_option maxHeartbeats 800000 in
variable (K) in
lemma cyclic_residue (Q : Pr L) :
    letI : (T[Q.1].subgroupOf Z[Q.1]).Normal :=
      inferInstanceAs (Q.1.inertia Z[Q.1]).Normal
    IsCyclic (Z[Q.1] ⧸ T[Q.1].subgroupOf Z[Q.1]) := by
  letI : IsGaloisGroup 𝔊 (𝓞 K) S := IsGaloisGroup.of_isFractionRing 𝔊 (𝓞 K) S K L
  letI : Q.1.IsMaximal := Q.2
  let p := Ideal.under (𝓞 K) Q.1
  letI : p.IsMaximal := Ideal.IsMaximal.under _ _
  letI := Ideal.Quotient.field p
  letI := Ideal.Quotient.field Q.1
  letI := Ideal.finiteQuotientOfFreeOfNeBot Q.1 (Ring.ne_bot_of_isMaximal_of_not_isField
    Q.2 (RingOfIntegers.not_isField L))
  let f := Ideal.Quotient.stabilizerHom Q.1 p 𝔊
  have h : IsCyclic (Z[Q.1] ⧸ f.ker) := by
    let e := QuotientGroup.quotientKerEquivRange f
    exact isCyclic_of_surjective e.symm e.symm.surjective
  let e := QuotientGroup.quotientMulEquivOfEq (show f.ker = Q.1.inertia Z[Q.1] from
    Ideal.Quotient.ker_stabilizerHom Q.1 p 𝔊)
  exact (isCyclic_of_surjective e e.surjective : IsCyclic (Z[Q.1] ⧸ Q.1.inertia Z[Q.1]))

lemma stabilizer_size (U : Subgroup 𝔊) (Q : Pr L) :
    Nat.card (Z[Q.1] ⊓ U : Subgroup 𝔊) =
      (Ideal.under A[U] Q.1).ramificationIdxIn S * (Ideal.under A[U] Q.1).inertiaDegIn S := by
  letI := fixed_galois U
  letI : Q.1.IsMaximal := Q.2
  rw [card_cut]
  exact Ideal.card_stabilizer_eq (G:=U) (Ideal.under A[U] Q.1) Q.1

set_option maxHeartbeats 800000 in
lemma relative_degree (U : Subgroup 𝔊) (Q : Pr L) :
    (T[Q.1] ⊓ U).relIndex (Z[Q.1] ⊓ U) = Q.1.inertiaDeg A[U] := by
  letI := fixed_galois U
  letI : Q.1.IsMaximal := Q.2
  let p := Ideal.under A[U] Q.1
  have hle : T[Q.1] ⊓ U ≤ Z[Q.1] ⊓ U := inf_le_inf (Ideal.inertia_le_stabilizer _) le_rfl
  have h : Nat.card (T[Q.1] ⊓ U : Subgroup 𝔊) = p.ramificationIdxIn S := by
    rw [card_cut]
    exact Ideal.card_inertia_eq_ramificationIdxIn (G:=U) p Q.1
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=(T[Q.1] ⊓ U : Subgroup 𝔊)))
  have ht := ((T[Q.1] ⊓ U).subgroupOf (Z[Q.1] ⊓ U)).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,stabilizer_size U Q] at ht
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg p Q.1 U]
  exact ht.trans (congrArg (· * p.inertiaDegIn S) h.symm)

def lower (U : Subgroup 𝔊) (Q : Pr L) : Pr (fixedField U) :=
  haveI : Q.1.IsMaximal := Q.2
  ⟨Ideal.under A[U] Q.1,Ideal.IsMaximal.under _ _⟩

set_option maxHeartbeats 800000 in
def fiberEquiv (U : Subgroup 𝔊) (P : Pr (fixedField U)) :
    {Q : Pr L // lower U Q = P} ≃ P.1.primesOver S where
  toFun Q := by
    haveI : Q.1.1.IsMaximal := Q.1.2
    exact ⟨Q.1.1, inferInstanceAs Q.1.1.IsPrime, (Ideal.liesOver_iff _ _).mpr
      (congrArg Subtype.val Q.2.symm)⟩
  invFun q := by
    haveI : q.1.IsPrime := q.2.1
    have h := (Ideal.liesOver_iff _ _).mp q.2.2
    have hm : (Ideal.under A[U] q.1).IsMaximal := h ▸ P.2
    exact ⟨⟨q.1,Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q.1 (R:=A[U]) hm⟩,
      Subtype.ext h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma fiber_finite (U : Subgroup 𝔊) (P : Pr (fixedField U)) :
    Finite {Q : Pr L // lower U Q = P} := by
  haveI : Finite (P.1.primesOver S) := (Algebra.QuasiFinite.finite_primesOver P.1).to_subtype
  exact Finite.of_equiv _ (fiberEquiv U P).symm

set_option maxHeartbeats 800000 in
lemma total_weight (U : Subgroup 𝔊) (P : Pr (fixedField U)) :
    ∑' Q : {Q : Pr L // lower U Q = P}, Nat.card (Z[Q.1.1] ⊓ U : Subgroup 𝔊) =
      Nat.card U := by
  letI := fixed_galois U
  letI : P.1.IsMaximal := P.2
  letI := fiber_finite U P
  letI := Fintype.ofFinite {Q : Pr L // lower U Q = P}
  have h (Q : {Q : Pr L // lower U Q = P}) : Nat.card (Z[Q.1.1] ⊓ U : Subgroup 𝔊) =
      P.1.ramificationIdxIn S * P.1.inertiaDegIn S := by
    rw [stabilizer_size U Q.1]
    have he : Ideal.under A[U] Q.1.1 = P.1 := congrArg Subtype.val Q.2
    rw [he]
  simp_rw [h]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_congr (fiberEquiv U P),Nat.card_coe_set_eq]
  exact Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P.1 S U

set_option maxHeartbeats 800000 in
lemma norm_lower (U : Subgroup 𝔊) (Q : Pr L) :
    Ideal.absNorm Q.1 =
      Ideal.absNorm (lower U Q).1 ^ (T[Q.1] ⊓ U).relIndex (Z[Q.1] ⊓ U) := by
  letI : Q.1.IsMaximal := Q.2
  let p := Ideal.under A[U] Q.1
  haveI : p.IsMaximal := Ideal.IsMaximal.under _ _
  have hp := Ring.ne_bot_of_isMaximal_of_not_isField (inferInstance : p.IsMaximal)
    (RingOfIntegers.not_isField (fixedField U))
  rw [relative_degree,← Ideal.inertiaDeg'_eq_inertiaDeg p Q.1]
  exact Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver Q.1 p inferInstance hp

set_option maxHeartbeats 800000 in
lemma cancel_prime (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) (s : ℂ) (Q : Pr L) :
    ∑ U ∈ n.support, (n U : ℂ) * ((Nat.card (Z[Q.1] ⊓ U : Subgroup 𝔊) : ℂ) *
      term s (Ideal.absNorm (lower U Q).1)) = 0 := by
  letI : (T[Q.1].subgroupOf Z[Q.1]).Normal := inferInstanceAs (Q.1.inertia Z[Q.1]).Normal
  letI : Q.1.IsMaximal := Q.2
  apply weighted_zero Z[Q.1] T[Q.1] (Ideal.inertia_le_stabilizer _) (cyclic_residue K Q)
    n hn (fun U => term s (Ideal.absNorm (lower U Q).1))
  intro U V h
  have hd : (T[Q.1] ⊓ U).relIndex (Z[Q.1] ⊓ U) ≠ 0 := by
    rw [relative_degree]
    exact (Ideal.inertiaDeg_pos Q.1 A[U]).ne'
  exact congrArg (term s) ((Nat.pow_left_inj hd).mp
    ((norm_lower U Q).symm.trans (by rw [h]; exact norm_lower V Q)))

set_option maxHeartbeats 800000 in
lemma relation (n : Subgroup 𝔊 →₀ ℤ) (hn : IsNormRelation n) {s : ℂ} (hs : 1 < s.re) :
    ∏ U ∈ n.support, (dedekindZeta (fixedField U) s) ^ (n U * (Nat.card U : ℤ)) = 1 := by
  let f (U : Subgroup 𝔊) (Q : Pr L) := (n U : ℂ) *
    ((Nat.card (Z[Q.1] ⊓ U : Subgroup 𝔊) : ℂ) * term s (Ideal.absNorm (lower U Q).1))
  let b (U : Subgroup 𝔊) := ∑' P : Pr (fixedField U), term s (Ideal.absNorm P.1)
  let a (U : Subgroup 𝔊) := (n U : ℂ) * ((Nat.card U : ℂ) * b U)
  have hf (U : Subgroup 𝔊) : HasSum (f U) (a U) := by
    exact (lift_sum (lower U) (fun Q => Nat.card (Z[Q.1] ⊓ U : Subgroup 𝔊)) (Nat.card U)
      (fiber_finite U) (total_weight U) _ (euler (fixedField U) hs).1).mul_left _
  have ha : ∑ U ∈ n.support, a U = 0 := by
    have hh := hasSum_sum (s:=n.support) (f:=f) (a:=a) (fun U _ => hf U)
    exact hh.unique (hasSum_zero.congr_fun fun Q => cancel_prime n hn s Q)
  calc
    _ = ∏ U ∈ n.support, Complex.exp (a U) := by
      refine Finset.prod_congr rfl fun U _ => ?_
      change _ = Complex.exp ((n U : ℂ) * ((Nat.card U : ℂ) * b U))
      rw [← mul_assoc,← (euler (fixedField U) hs).2,← Complex.exp_int_mul,Int.cast_mul,Int.cast_natCast]
    _ = 1 := by rw [← Complex.exp_sum,ha,Complex.exp_zero]

end NumberField.NormZeta
