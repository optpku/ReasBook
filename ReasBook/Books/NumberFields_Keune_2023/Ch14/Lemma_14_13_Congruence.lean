/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.Tactic

@[expose] public noncomputable section
universe u
open IsDedekindDomain WithZero Filter
open scoped NumberField Topology
namespace NumberField.Modulus.NFLocalRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

open scoped Classical in
lemma discrete (x : ℤᵐ⁰) : x < 1 ↔ x ≤ exp (-1 : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← exp_log hx, ← exp_zero, exp_lt_exp, exp_le_exp]
  omega

set_option maxHeartbeats 1000000 in
lemma max_power (t : ℕ) (a : p.adicCompletionIntegers K) :
    a ∈ IsLocalRing.maximalIdeal (p.adicCompletionIntegers K) ^ t ↔
      Valued.v (a : p.adicCompletion K) ≤ exp (-(t : ℤ)) := by
  let F := p.adicCompletion K
  let v : Valuation F ℤᵐ⁰ := Valued.v
  let A := p.adicCompletionIntegers K
  have hi : v.Integers A := HeightOneSpectrum.adicCompletionIntegers.integers _ _
  obtain ⟨x,hx⟩ := p.valuation_exists_uniformizer K
  have he : v (algebraMap K F x) = exp (-1 : ℤ) := by
    change Valued.v (↑x : p.adicCompletion K) = _
    rw [HeightOneSpectrum.adicCompletion.valued_coe,hx]
  let π : A := ⟨algebraMap K F x, show v (algebraMap K F x) ≤ 1 by
    rw [he,← exp_zero,exp_le_exp]; norm_num⟩
  have hπ : v (algebraMap A F π) = exp (-1 : ℤ) := he
  have hm : IsLocalRing.maximalIdeal A = Ideal.span {π} := by
    ext y
    rw [Ideal.mem_span_singleton,hi.dvd_iff_le,hπ]
    exact (v.mem_maximalIdeal_iff (a := y)).trans (discrete _)
  change a ∈ IsLocalRing.maximalIdeal A ^ t ↔ _
  rw [hm,Ideal.span_singleton_pow,Ideal.mem_span_singleton,hi.dvd_iff_le,
    map_pow,map_pow,hπ,← exp_nsmul]
  rw [nsmul_eq_mul,mul_neg,mul_one]
  rfl

set_option maxHeartbeats 1000000 in
lemma principal (t : ℕ) (ht : 1 ≤ t) (x : (p.adicCompletion K)ˣ) :
    x ∈ (p.adicCompletionIntegers K).higherPrincipalUnitGroup t ↔
    Valued.v (x.val - 1) ≤ exp (-(t : ℤ)) := by
  constructor
  · rintro ⟨_,a,ha,he⟩
    rw [he,add_sub_cancel_left]
    exact (max_power p t a).mp ha
  intro h
  have hl : Valued.v (x.val - 1) < 1 :=
    h.trans_lt (by rw [← exp_zero,exp_lt_exp]; omega)
  have hv : Valued.v x.val = 1 := by
    have e := Valued.v.map_add_eq_of_lt_right (x := x.val - 1) (y := 1)
    rw [map_one, sub_add_cancel] at e
    exact e hl
  exact ⟨(Valuation.mem_unitGroup_iff (K := p.adicCompletion K) (v := Valued.v) (x := x)).mpr hv,⟨x.val-1,hl.le⟩,
    (max_power p t _).mpr h,by change x.val = 1 + (x.val - 1); abel⟩

lemma exp_prime (t : ℕ) (h : p.asIdeal ^ t ≠ ⊥) :
    (ofIdeal (p.asIdeal ^ t) h).finiteExponent p = t := by
  change Associates.count (Associates.mk p.asIdeal)
    (Associates.mk (p.asIdeal ^ t)).factors = t
  rw [Associates.mk_pow,Associates.count_pow p.associates_irreducible.ne_zero
    p.associates_irreducible,Associates.count_self p.associates_irreducible,mul_one]

set_option maxHeartbeats 1000000 in
lemma global_iff (t : ℕ) (h : p.asIdeal ^ t ≠ ⊥) (ht : 1 ≤ t) (x : Kˣ) :
    x ∈ (ofIdeal (p.asIdeal ^ t) h).oneModSubgroup ↔
      Units.map (algebraMap K (p.adicCompletion K)) x ∈
        (p.adicCompletionIntegers K).higherPrincipalUnitGroup t := by
  rw [principal p t ht]
  change _ ↔ Valued.v (algebraMap K (p.adicCompletion K) x.val - 1) ≤ _
  rw [← map_one (algebraMap K (p.adicCompletion K)), ← map_sub]
  change _ ↔ Valued.v (↑(x.val - 1) : p.adicCompletion K) ≤ _
  rw [HeightOneSpectrum.adicCompletion.valued_coe]
  constructor
  · intro hx
    have he := hx.1 p (by rw [exp_prime]; exact ht)
    rwa [exp_prime] at he
  intro hx
  refine ⟨fun v hv => ?_,fun _ h' => False.elim h'⟩
  have hd : v.asIdeal ∣ p.asIdeal ^ t := (finiteExponent_pos_iff_dvd _ _).mp hv
  have eq : v = p := by
    apply HeightOneSpectrum.ext
    exact p.isMaximal.eq_of_le v.isPrime.ne_top
      (Ideal.dvd_iff_le.mp (v.prime.dvd_of_dvd_pow hd)) |>.symm
  subst v
  rwa [exp_prime]

set_option maxHeartbeats 1000000 in
lemma open_bound (t : ℕ) :
    IsOpen {a : p.adicCompletion K | Valued.v a ≤ exp (-(t : ℤ))} := by
  obtain ⟨x,hx⟩ := p.valuation_exists_uniformizer K
  let F := p.adicCompletion K
  let v : Valuation F ℤᵐ⁰ := Valued.v
  have he : v ((algebraMap K F x)^t) = exp (-(t : ℤ)) := by
    rw [map_pow,show v (algebraMap K F x) = exp (-1 : ℤ) from
      (HeightOneSpectrum.adicCompletion.valued_coe _ _ _).trans hx, ← exp_nsmul]
    simp
  have hn : v.restrict ((algebraMap K F x)^t) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero v).mp (by rw [he]; simp))
  have ho := Valued.isOpen_closedBall F hn
  simpa only [Valuation.restrict_le_iff_le_embedding,Valuation.embedding_restrict,he,v,F]
    using ho

end NumberField.Modulus.NFLocalRay
