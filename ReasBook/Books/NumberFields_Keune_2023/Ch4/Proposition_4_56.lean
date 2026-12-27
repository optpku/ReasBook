/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Root
public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Primitive
public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Basis
public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Orbit
public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Form
public import NumberFields_Keune_2023.Ch4.Corollary_4_60_ClassMap
public import Mathlib.Analysis.Complex.Basic

/-! # Proposition 4.29 · Keune, *Number Fields* -/

@[expose] public noncomputable section

open scoped NumberField

namespace NumberField.Quadratic

variable {K : Type*} [Field K] [NumberField K]

/-- A normalized form of negative discriminant gives the root
((-b)+√D)/(2a), using the chosen square root 2ω-D. -/
def gammaOfNormalizedForm (ω : 𝓞 K) (t : ↥(RealQuadratic.Vm (discr K))) : K :=
  (2 * (ω : K) - (discr K : K) - (t.1.2.1 : K)) / (2 * (t.1.1 : K))

open scoped nonZeroDivisors UpperHalfPlane MatrixGroups
section
variable [Algebra.IsQuadraticExtension ℚ K]

set_option maxHeartbeats 1800000 in
private lemma nf_isUnit_of_gcd_one
    {a b c : ℤ}
    (hg : a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1) :
    ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d := by
  intro d hda hdb hdc
  have hd : d.natAbs ∣ a.natAbs.gcd (b.natAbs.gcd c.natAbs) :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hda)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdb)
        (Int.natAbs_dvd_natAbs.mpr hdc))
  rw [hg] at hd
  apply isUnit_iff_dvd_one.mpr
  apply Int.natAbs_dvd_natAbs.mp
  simpa using hd

set_option maxHeartbeats 1800000 in
private lemma nf_fdReps_iff (z : ℂ) (hz : 0 < z.im) :
    (⟨z, hz⟩ : ℍ) ∈ ModularGroup.fdReps ↔
      (-(1 / 2 : ℝ) < z.re ∧ z.re ≤ 1 / 2 ∧
        1 ≤ ‖z‖ ∧ (z.re < 0 → 1 < ‖z‖)) := by
  change (-(1 : ℝ) / 2 < z.re ∧ z.re ≤ (1 : ℝ) / 2 ∧
    1 ≤ Complex.normSq z ∧
    (z.re < 0 → 1 < Complex.normSq z)) ↔ _
  rw [neg_div, ← Complex.sq_norm]
  have hn : 0 ≤ ‖z‖ := norm_nonneg _
  constructor
  · rintro ⟨hl, hr, hn₁, hn₂⟩
    refine ⟨hl, hr, ?_, ?_⟩
    · nlinarith
    · intro h
      specialize hn₂ h
      nlinarith
  · rintro ⟨hl, hr, hn₁, hn₂⟩
    refine ⟨hl, hr, ?_, ?_⟩
    · nlinarith
    · intro h
      specialize hn₂ h
      nlinarith

set_option maxHeartbeats 1800000 in
private lemma nf_range_of_root
    (hD : NumberField.discr K < 0)
    (ω : 𝓞 K) (ι : K →+* ℂ)
    (hω : (2 * (ω : K) - (NumberField.discr K : K)) ^ 2 =
      (NumberField.discr K : K))
    (hpos : 0 < (ι (2 * (ω : K) - (NumberField.discr K : K))).im)
    (γ : K) (a b c : ℤ)
    (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = NumberField.discr K)
    (hγ : 0 < (ι γ).im)
    (hr : (a : ℂ) * (ι γ) ^ 2 + (b : ℂ) * ι γ + (c : ℂ) = 0)
    (hb : -(1 / 2 : ℝ) < (ι γ).re ∧ (ι γ).re ≤ 1 / 2 ∧
      1 ≤ ‖ι γ‖ ∧ ((ι γ).re < 0 → 1 < ‖ι γ‖)) :
    γ ∈ Set.range (gammaOfNormalizedForm ω) := by
  let s : ℂ := ι (2 * (ω : K) - (NumberField.discr K : K))
  have hs : s ^ 2 = (NumberField.discr K : ℂ) := by
    simpa only [s, map_pow, map_intCast] using congrArg ι hω
  have heq : ι γ = (s - (b : ℂ)) / (2 * (a : ℂ)) :=
    (nf_root (NumberField.discr K) a b c s (ι γ)
      hD hs hpos ha hd).mpr ⟨hγ, hr⟩
  have habc : -a ≤ b ∧ b < a ∧ a ≤ c ∧ (0 < b → a < c) :=
    (nf_bounds (NumberField.discr K) a b c s (ι γ)
      hD hs hpos ha hd heq).mpr hb
  have ht : (a, b, c) ∈ RealQuadratic.Vm (NumberField.discr K) :=
    ⟨ha, hd, habc⟩
  refine ⟨⟨(a, b, c), ht⟩, ?_⟩
  apply ι.injective
  change ι ((2 * (ω : K) - (NumberField.discr K : K) - (b : K)) /
    (2 * (a : K))) = ι γ
  rw [map_div₀, map_sub, map_mul, map_ofNat, map_intCast, map_intCast]
  exact heq.symm

set_option maxHeartbeats 1800000 in
lemma nf_range
    (hD : NumberField.discr K < 0)
    (ω : 𝓞 K) (ι : K →+* ℂ)
    (hω : (2 * (ω : K) - (NumberField.discr K : K)) ^ 2 =
      (NumberField.discr K : K))
    (hpos : 0 < (ι (2 * (ω : K) - (NumberField.discr K : K))).im)
    (γ : K) :
    γ ∈ Set.range (gammaOfNormalizedForm ω) ↔
      0 < (ι γ).im ∧
      -(1 / 2 : ℝ) < (ι γ).re ∧
      (ι γ).re ≤ 1 / 2 ∧
      1 ≤ ‖ι γ‖ ∧
      ((ι γ).re < 0 → 1 < ‖ι γ‖) ∧
      ∃ a b c : ℤ, 0 < a ∧
        a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1 ∧
        b ^ 2 - 4 * a * c = NumberField.discr K ∧
        (a : K) * γ ^ 2 + (b : K) * γ + (c : K) = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases t with ⟨⟨a, b, c⟩, ht⟩
    change 0 < a ∧ b ^ 2 - 4 * a * c = NumberField.discr K ∧
      -a ≤ b ∧ b < a ∧ a ≤ c ∧ (0 < b → a < c) at ht
    obtain ⟨ha, hd, habc⟩ := ht
    let z : K :=
      (2 * (ω : K) - (NumberField.discr K : K) - (b : K)) /
        (2 * (a : K))
    let s : ℂ := ι (2 * (ω : K) - (NumberField.discr K : K))
    have hs : s ^ 2 = (NumberField.discr K : ℂ) := by
      simpa only [s, map_pow, map_intCast] using congrArg ι hω
    have heq : ι z = (s - (b : ℂ)) / (2 * (a : ℂ)) := by
      dsimp only [z, s]
      simp only [map_div₀, map_sub, map_mul, map_ofNat, map_intCast]
    obtain ⟨hz, hr⟩ :=
      (nf_root (NumberField.discr K) a b c s (ι z)
        hD hs hpos ha hd).mp heq
    obtain ⟨hl, hu, hn, hn'⟩ :=
      (nf_bounds (NumberField.discr K) a b c s (ι z)
        hD hs hpos ha hd heq).mp habc
    have hp : a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1 :=
      nf_primitive ι z hz a b c ha hd hr
    have hrK : (a : K) * z ^ 2 + (b : K) * z + (c : K) = 0 := by
      apply ι.injective
      simpa only [map_add, map_mul, map_pow, map_intCast, map_zero]
        using hr
    exact ⟨hz, hl, hu, hn, hn', a, b, c, ha, hp, hd, hrK⟩
  · rintro ⟨hγ, hl, hu, hn, hn', a, b, c, ha, _, hd, hr⟩
    have hrC : (a : ℂ) * (ι γ) ^ 2 + (b : ℂ) * ι γ + (c : ℂ) = 0 := by
      simpa only [map_add, map_mul, map_pow, map_intCast, map_zero]
        using congrArg ι hr
    exact nf_range_of_root hD ω ι hω hpos γ a b c ha hd hγ hrC
      ⟨hl, hu, hn, hn'⟩

set_option maxHeartbeats 1800000 in
lemma nf_triple
    (hD : NumberField.discr K < 0)
    (ω : 𝓞 K) (ι : K →+* ℂ)
    (hω : (2 * (ω : K) - (NumberField.discr K : K)) ^ 2 =
      (NumberField.discr K : K))
    (hpos : 0 < (ι (2 * (ω : K) - (NumberField.discr K : K))).im)
    (t : ↥(RealQuadratic.Vm (NumberField.discr K))) :
    ∃ (u : K) (I : (Ideal (𝓞 K))⁰)
      (hz : 0 < (ι (gammaOfNormalizedForm ω t)).im),
      u ≠ 0 ∧ nfRep I u (gammaOfNormalizedForm ω t) ∧
      ClassGroup.mk0 I = classOfVmTriple (NumberField.discr K) ω t ∧
      (⟨ι (gammaOfNormalizedForm ω t), hz⟩ : ℍ) ∈ ModularGroup.fdReps := by
  let z := gammaOfNormalizedForm ω t
  have hmem : z ∈ Set.range (gammaOfNormalizedForm ω) := ⟨t, rfl⟩
  obtain ⟨hz, hl, hu, hn, hn', a, b, c, ha, hg, hd, hr⟩ :=
    (nf_range hD ω ι hω hpos z).mp hmem
  have hq : Complex.IsQuadraticNumber (ι z) := nf_deg ι z hz
  have hrC : (a : ℂ) * (ι z) ^ 2 + (b : ℂ) * ι z + (c : ℂ) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_intCast, map_zero]
      using congrArg ι hr
  have hp : Complex.HasPrimitiveQuadraticPoly (ι z) a b c :=
    ⟨ha, nf_isUnit_of_gcd_one hg, hrC⟩
  have hdisc : Complex.quadraticNumberDisc (ι z) = NumberField.discr K := by
    exact (Complex.quadraticNumberDisc_eq_discrim hq hp).trans hd
  have hf : ∃ J : FractionalIdeal (𝓞 K)⁰ K,
      (J : Submodule (𝓞 K) K).restrictScalars ℤ =
        Submodule.span ℤ ({(1 : K), z} : Set K) :=
    (span_one_isFractionalIdeal_iff_disc_eq_fieldDisc ι z hq).mpr hdisc
  have ht₁ : 0 < t.1.1 := t.2.1
  have ht₂ : t.1.2.1 ^ 2 - 4 * t.1.1 * t.1.2.2 = NumberField.discr K :=
    t.2.2.1
  refine ⟨(t.1.1 : K),
    ⟨formIdeal (NumberField.discr K) ω t.1.1 t.1.2.1,
      formIdeal_mem_nonZeroDivisors (NumberField.discr K) ω
        t.1.1 t.1.2.1 ht₁⟩,
    hz, ?_, ?_, rfl, ?_⟩
  · exact_mod_cast (ne_of_gt ht₁)
  · exact nf_assoc (NumberField.discr K) t.1.1 t.1.2.1 t.1.2.2
      ω z ht₁ ht₂ rfl hf
  · exact (nf_fdReps_iff (ι z) hz).mpr ⟨hl, hu, hn, hn'⟩

set_option maxHeartbeats 1800000 in
lemma nf_domain
    (hD : NumberField.discr K < 0)
    (ω : 𝓞 K) (ι : K →+* ℂ)
    (hω : (2 * (ω : K) - (NumberField.discr K : K)) ^ 2 =
      (NumberField.discr K : K))
    (hpos : 0 < (ι (2 * (ω : K) - (NumberField.discr K : K))).im)
    (I : (Ideal (𝓞 K))⁰) (u z : K)
    (hu : u ≠ 0) (h : nfRep I u z)
    (hz : 0 < (ι z).im)
    (hd : (⟨ι z, hz⟩ : ℍ) ∈ ModularGroup.fdReps) :
    z ∈ Set.range (gammaOfNormalizedForm ω) := by
  have hq : Complex.IsQuadraticNumber (ι z) := nf_deg ι z hz
  have hf := nf_frac hu h
  have hdisc : Complex.quadraticNumberDisc (ι z) = NumberField.discr K :=
    (span_one_isFractionalIdeal_iff_disc_eq_fieldDisc ι z hq).mp hf
  obtain ⟨a, b, c, ha, hprim, hr⟩ := primitive_exists (nf_deg ι z hz)
  have hp : Complex.HasPrimitiveQuadraticPoly (ι z) a b c :=
    ⟨ha, hprim, hr⟩
  have habc : b ^ 2 - 4 * a * c = NumberField.discr K := by
    exact (Complex.quadraticNumberDisc_eq_discrim hq hp).symm.trans hdisc
  exact nf_range_of_root hD ω ι hω hpos z a b c ha habc hz hr
    ((nf_fdReps_iff (ι z) hz).mp hd)
end

set_option maxHeartbeats 1800000 in
/-- The points of G_m have precisely the normalized primitive forms of
discriminant D_m. The sign of the square root fixes the upper half plane. -/
theorem mem_range_gammaOfNormalizedForm_iff
    [Algebra.IsQuadraticExtension ℚ K]
    (hD : discr K < 0) (ω : 𝓞 K) (ι : K →+* ℂ)
    (hω : (2 * (ω : K) - (discr K : K)) ^ 2 = (discr K : K))
    (hpos : 0 < (ι (2 * (ω : K) - (discr K : K))).im) (γ : K) :
    γ ∈ Set.range (gammaOfNormalizedForm ω) ↔
      0 < (ι γ).im ∧ -(1 / 2 : ℝ) < (ι γ).re ∧ (ι γ).re ≤ 1 / 2 ∧
      1 ≤ ‖ι γ‖ ∧ ((ι γ).re < 0 → 1 < ‖ι γ‖) ∧
      ∃ a b c : ℤ, 0 < a ∧ a.natAbs.gcd (b.natAbs.gcd c.natAbs) = 1 ∧
        b ^ 2 - 4 * a * c = discr K ∧ (a : K) * γ ^ 2 + (b : K) * γ + (c : K) = 0 := by
  exact nf_range hD ω ι hω hpos γ

set_option maxHeartbeats 1800000 in
theorem exists_bijective_classMap_Gm
    [Algebra.IsQuadraticExtension ℚ K] (hD : discr K < 0) (ω : 𝓞 K)
    (hω : (2 * (ω : K) - (discr K : K)) ^ 2 = (discr K : K))
    (hgen : Algebra.adjoin ℤ ({ω} : Set (𝓞 K)) = ⊤) :
    ∃ f : ↥(Set.range (gammaOfNormalizedForm ω)) → ClassGroup (𝓞 K),
      Function.Bijective f ∧ ∀ t : ↥(RealQuadratic.Vm (discr K)),
        f ⟨gammaOfNormalizedForm ω t, ⟨t, rfl⟩⟩ = classOfVmTriple (discr K) ω t := by
  classical
  obtain ⟨ι, hpos⟩ := nf_emb (2 * (ω : K) - (discr K : K)) hω hD
  have reps : ∀ x : ↥(Set.range (gammaOfNormalizedForm ω)),
      ∃ (u : K) (I : (Ideal (𝓞 K))⁰),
        u ≠ 0 ∧ nfRep I u x.1 ∧
        ∃ hz : 0 < (ι x.1).im,
          (⟨ι x.1, hz⟩ : ℍ) ∈ ModularGroup.fdReps := by
    rintro ⟨z, t, rfl⟩
    obtain ⟨u, I, hz, hu, hr, _, hd⟩ := nf_triple hD ω ι hω hpos t
    exact ⟨u, I, hu, hr, hz, hd⟩
  choose u I hrep using reps
  let f : ↥(Set.range (gammaOfNormalizedForm ω)) → ClassGroup (𝓞 K) :=
    fun x => ClassGroup.mk0 (I x)
  have hagree : ∀ t : ↥(RealQuadratic.Vm (discr K)),
      f ⟨gammaOfNormalizedForm ω t, ⟨t, rfl⟩⟩ =
        classOfVmTriple (discr K) ω t := by
    intro t
    let x : ↥(Set.range (gammaOfNormalizedForm ω)) :=
      ⟨gammaOfNormalizedForm ω t, ⟨t, rfl⟩⟩
    obtain ⟨v, J, _, hv, hr, hc, _⟩ := nf_triple hD ω ι hω hpos t
    change ClassGroup.mk0 (I x) = classOfVmTriple (discr K) ω t
    exact (nf_class (hrep x).1 hv (hrep x).2.1 hr).trans hc
  refine ⟨f, ⟨?_, ?_⟩, hagree⟩
  · intro x y he
    change ClassGroup.mk0 (I x) = ClassGroup.mk0 (I y) at he
    obtain ⟨hx, hrx, hzx, hdx⟩ := hrep x
    obtain ⟨hy, hry, hzy, hdy⟩ := hrep y
    obtain ⟨a, ha, heq⟩ := nf_homothetic hx hy hrx hry he
    have horb := nf_orbit ι x.1 y.1 hzx hzy a (u y) ha hy heq
    have he' := ModularGroup.eq_of_mem_fdReps_of_mem_orbit hdx hdy horb
    apply Subtype.ext
    apply ι.injective
    exact (congrArg (fun z : ℍ => (z : ℂ)) he').symm
  · intro C
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective C
    have hsInt : IsIntegral ℤ (2 * (ω : K) - (discr K : K)) := by
      have ha := (2 * ω - (discr K : 𝓞 K) : 𝓞 K).property
      change IsIntegral ℤ (algebraMap (𝓞 K) K (2 * ω - (discr K : 𝓞 K))) at ha
      rw [map_sub, map_mul, map_ofNat, map_intCast] at ha
      exact ha
    obtain ⟨a, z, ha, hz, hr⟩ :=
      nf_basis ι (2 * (ω : K) - (discr K : K)) hpos hsInt J
    obtain ⟨p, hp, horb⟩ :=
      ModularGroup.exists_mem_fdReps_orbit (⟨ι z, hz⟩ : ℍ)
    obtain ⟨g, hg⟩ := horb
    obtain ⟨b, w, hb, hw, hspan⟩ := nf_shift ι z hz a ha g
    have hwp : ι w = (p : ℂ) := by
      exact hw.trans (congrArg (fun t : ℍ => (t : ℂ)) hg)
    have hwpos : 0 < (ι w).im := by
      rw [hwp]
      exact p.im_pos
    have hwd : (⟨ι w, hwpos⟩ : ℍ) ∈ ModularGroup.fdReps := by
      have heq : (⟨ι w, hwpos⟩ : ℍ) = p := by
        apply UpperHalfPlane.ext
        exact hwp
      rw [heq]
      exact hp
    have hrw : nfRep J b w := by
      intro y
      rw [← hspan]
      exact hr y
    have hmem := nf_domain hD ω ι hω hpos J b w hb hrw hwpos hwd
    let x : ↥(Set.range (gammaOfNormalizedForm ω)) := ⟨w, hmem⟩
    refine ⟨x, ?_⟩
    change ClassGroup.mk0 (I x) = ClassGroup.mk0 J
    exact nf_class (hrep x).1 hb (hrep x).2.1 hrw

end NumberField.Quadratic
