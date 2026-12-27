/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic

@[expose] public section

namespace NumberField.Quadratic

open Polynomial

/-- The trace in a two-element basis is the sum of the two diagonal
    coefficients of the multiplication matrix. -/
private lemma quadtrace_diagonal {K : Type*} [Field K] [Algebra ℚ K]
    (e : Module.Basis (Fin 2) ℚ K) (y : K) :
    Algebra.trace ℚ K y =
      e.repr (y * e 0) 0 + e.repr (y * e 1) 1 := by
  change LinearMap.trace ℚ K (Algebra.lmul ℚ K y) = _
  rw [LinearMap.trace_eq_matrix_trace (b := e)]
  change (∑ i : Fin 2,
    LinearMap.toMatrix e e (Algebra.lmul ℚ K y) i i) = _
  simp only [Fin.sum_univ_two, LinearMap.toMatrix_apply]
  rfl

set_option maxHeartbeats 1600000 in
/-- The two-automorphism trace formula in the basis (1, x).
    This proves the quadratic specialization directly, without needing
    to enumerate the Galois group as a finite type. -/
private lemma quadtrace_two_automorphisms
    {K : Type*} [Field K] [Algebra ℚ K]
    (e : Module.Basis (Fin 2) ℚ K)
    (σ : K ≃ₐ[ℚ] K) (x : K)
    (he0 : e 0 = 1) (he1 : e 1 = x)
    (hne : σ x ≠ x) (y : K) :
    algebraMap ℚ K (Algebra.trace ℚ K y) = y + σ y := by
  have coord (z : K) :
      algebraMap ℚ K (e.repr z 0) +
        algebraMap ℚ K (e.repr z 1) * x = z := by
    simpa only [Fin.sum_univ_two, he0, he1, Algebra.smul_def, mul_one]
      using e.sum_repr z
  have coord' (z : K) :
      algebraMap ℚ K (e.repr z 0) +
        algebraMap ℚ K (e.repr z 1) * σ x = σ z := by
    simpa only [map_add, map_mul, σ.commutes]
      using congrArg σ (coord z)
  have hyx := coord' (y * x)
  rw [map_mul σ] at hyx
  rw [quadtrace_diagonal e y, he0, he1, mul_one, map_add]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination
    (σ x) * (coord y) - x * (coord' y) + hyx - (coord (y * x))

set_option maxHeartbeats 1600000 in
lemma quadtrace {K : Type*} [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K]
    (ι : K →+* ℂ) (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1)
    (x : K) (b d : ℤ)
    (hx : (minpoly ℚ (ι x)).natDegree = 2)
    (h : (ι x) ^ 2 + (b : ℂ) * ι x + (d : ℂ) = 0) :
    x + σ x = -(b : K) ∧
    x * σ x = (d : K) ∧
    Algebra.discr ℚ ![(1 : K), x] = ((b : ℚ)^2 - 4*d) := by
  -- A rational element would have minimal polynomial of degree at most one.
  have hirr : ∀ q : ℚ, x ≠ algebraMap ℚ K q := by
    intro q hq
    have hι : ι x = algebraMap ℚ ℂ q := by
      simp [hq]
    have hdvd : minpoly ℚ (ι x) ∣ (X - C q : Polynomial ℚ) := by
      apply minpoly.dvd ℚ (ι x)
      simp [hι]
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.monic_X_sub_C q).ne_zero
    rw [hx, Polynomial.natDegree_X_sub_C] at hle
    omega

  -- Consequently 1 and x are linearly independent over ℚ.
  have hli : LinearIndependent ℚ ![(1 : K), x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    change g 0 • (1 : K) + g 1 • x = 0 at hg
    simp only [Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hn
      have hn' : algebraMap ℚ K (g 1) ≠ 0 := by
        intro hz
        apply hn
        apply (algebraMap ℚ K).injective
        rw [map_zero]
        exact hz
      apply hirr (-(g 0) / g 1)
      rw [map_div₀, map_neg, eq_div_iff hn']
      linear_combination hg
    have hg0 : g 0 = 0 := by
      apply (algebraMap ℚ K).injective
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      rw [map_zero]
      exact hg
    fin_cases i <;> assumption

  -- Since the extension has degree two, (1,x) is a basis.
  have hfin : Module.finrank ℚ K = 2 := by
    apply Algebra.IsQuadraticExtension.finrank_eq_two
  have hspan :
      Submodule.span ℚ (Set.range ![(1 : K), x]) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    simp [hfin]
  let e : Module.Basis (Fin 2) ℚ K := Module.Basis.mk hli hspan.ge
  have he : ⇑e = ![(1 : K), x] := by
    simp [e]
  have he0 : e 0 = 1 := by simp [he]
  have he1 : e 1 = x := by simp [he]

  -- An automorphism fixing x would fix the entire basis.
  have hne : σ x ≠ x := by
    intro hfix
    have hfixed : ∀ i : Fin 2, σ (e i) = e i := by
      intro i
      fin_cases i <;> simp [he0, he1, hfix]
    apply hσ
    apply AlgEquiv.ext
    intro y
    change σ y = y
    rw [← e.sum_repr y]
    simp only [map_sum, Algebra.smul_def, map_mul, σ.commutes, hfixed]

  -- Transport the quadratic equation through the injective embedding.
  have hK : x^2 + (b : K) * x + (d : K) = 0 := by
    apply ι.injective
    simpa only [map_add, map_mul, map_pow, map_intCast, map_zero]
      using h

  -- The conjugate is a distinct root of the same polynomial.
  have hconj : (σ x)^2 + (b : K) * σ x + (d : K) = 0 := by
    simpa only [map_add, map_mul, map_pow, map_intCast, map_zero]
      using congrArg σ hK

  have hsum : x + σ x = -(b : K) := by
    have hf : (σ x - x) * (x + σ x + (b : K)) = 0 := by
      linear_combination hconj - hK
    have hz := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
    linear_combination hz

  have hprod : x * σ x = (d : K) := by
    linear_combination x * hsum - hK

  refine ⟨hsum, hprod, ?_⟩

  -- The trace is the sum over the identity and the nontrivial automorphism.
  have htrace (y : K) :
      algebraMap ℚ K (Algebra.trace ℚ K y) = y + σ y :=
    quadtrace_two_automorphisms e σ x he0 he1 hne y

  -- Expand the determinant of the 2 × 2 trace-pairing matrix.
  unfold Algebra.discr
  rw [Matrix.det_fin_two]
  change Algebra.trace ℚ K (1 * 1) * Algebra.trace ℚ K (x * x) -
    Algebra.trace ℚ K (1 * x) * Algebra.trace ℚ K (x * 1) = _
  rw [one_mul, one_mul, mul_one]
  apply (algebraMap ℚ K).injective
  simp only [map_sub, map_mul, map_pow, map_intCast, map_ofNat,
    htrace, map_one]
  have hb : (b : K) = -(x + σ x) := by
    rw [hsum, neg_neg]
  rw [hb, ← hprod]
  ring

open scoped Pointwise NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- The rank-at-most-two integer lattice generated by `a` and `x`. -/
def Λ (a : ℤ) (x : K) : Submodule ℤ K :=
  Submodule.span ℤ ({(a : K), x} : Set K)

private lemma ql_left (a : ℤ) (x : K) : (a : K) ∈ Λ a x := by
  unfold Λ
  apply Submodule.subset_span
  simp

private lemma ql_right (a : ℤ) (x : K) : x ∈ Λ a x := by
  unfold Λ
  apply Submodule.subset_span
  simp

private lemma ql_one (x : K) : (1 : K) ∈ Λ 1 x := by
  simpa only [Int.cast_one] using ql_left (1 : ℤ) x

private lemma ql_zmul {M : Submodule ℤ K} {z : K}
    (n : ℤ) (hz : z ∈ M) : (n : K) * z ∈ M := by
  rw [← zsmul_eq_mul]
  exact M.smul_mem n hz

private lemma ql_int_mem (n : ℤ) (x : K) : (n : K) ∈ Λ 1 x := by
  simpa only [mul_one] using ql_zmul n (ql_one x)

private lemma ql_le {a : ℤ} {x : K} {M : Submodule ℤ K}
    (ha : (a : K) ∈ M) (hx : x ∈ M) : Λ a x ≤ M := by
  unfold Λ
  apply Submodule.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hx

set_option maxHeartbeats 1600000 in
/-- Test a multiplication map on the two lattice generators. -/
private lemma ql_mul_mem {a : ℤ} {x : K} {M : Submodule ℤ K}
    (r : K) (ha : r * (a : K) ∈ M) (hx : r * x ∈ M)
    {z : K} (hz : z ∈ Λ a x) : r * z ∈ M := by
  unfold Λ at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hx
  | zero =>
    rw [mul_zero]
    exact M.zero_mem
  | add u v _ _ hu hv =>
    rw [mul_add]
    exact M.add_mem hu hv
  | smul n u _ hu =>
    rw [mul_smul_comm]
    exact M.smul_mem n hu

private lemma ql_scale {r z : K} {M : Submodule ℤ K} :
    z ∈ r • M ↔ ∃ w ∈ M, r * w = z := by
  rfl

/-- Reduce an inclusion of a lattice product to products of generators. -/
private lemma ql_product_le {a : ℤ} {x y : K} {M : Submodule ℤ K}
    (h : ∀ u ∈ ({(a : K), x} : Set K),
      ∀ v ∈ ({(a : K), y} : Set K), u * v ∈ M) :
    Λ a x * Λ a y ≤ M := by
  unfold Λ
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact h u hu v hv

set_option maxHeartbeats 1600000 in
/-- The three-coefficient Bézout argument, stated for an arbitrary
integer submodule. -/
private lemma ql_primitive_mem {M : Submodule ℤ K} {z : K}
    (a b c : ℤ)
    (hprim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d)
    (ha : a • z ∈ M) (hb : b • z ∈ M) (hc : c • z ∈ M) :
    z ∈ M := by
  have hg (m n : ℤ) (hm : m • z ∈ M) (hn : n • z ∈ M) :
      (Int.gcd m n : ℤ) • z ∈ M := by
    rw [Int.gcd_eq_gcd_ab, add_smul]
    apply M.add_mem
    · rw [mul_comm, mul_smul]
      exact M.smul_mem _ hm
    · rw [mul_comm, mul_smul]
      exact M.smul_mem _ hn
  let g : ℤ := Int.gcd a b
  let d : ℤ := Int.gcd g c
  have hdg : d ∣ g := Int.gcd_dvd_left g c
  have hda : d ∣ a := hdg.trans (Int.gcd_dvd_left a b)
  have hdb : d ∣ b := hdg.trans (Int.gcd_dvd_right a b)
  have hdc : d ∣ c := Int.gcd_dvd_right g c
  have hd : IsUnit d := hprim d hda hdb hdc
  have hdm : d • z ∈ M := hg g c (hg a b ha hb) hc
  obtain ⟨u, hu⟩ := hd
  rw [← hu] at hdm
  have hm := M.smul_mem (↑(u⁻¹) : ℤ) hdm
  rw [← mul_smul, Units.inv_mul, one_smul] at hm
  exact hm

set_option maxHeartbeats 1600000 in
/-- The product of the two conjugate primitive quadratic lattices. -/
lemma lattice_product (x y : K) (a b c : ℤ) (ha : 0 < a)
    (hprim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d)
    (hs : x + y = -(b : K)) (hp : x * y = (a : K) * c) :
    Λ a x * Λ a y = (a : K) • Λ 1 x := by
  have hy : y ∈ Λ 1 x := by
    have he : y = -(b : K) - x := by
      rw [← hs]
      ring
    rw [he]
    exact (Λ 1 x).sub_mem
      ((Λ 1 x).neg_mem (ql_int_mem b x)) (ql_right 1 x)
  apply le_antisymm
  · apply ql_product_le
    intro u hu v hv
    apply ql_scale.mpr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
    · exact ⟨(a : K), ql_int_mem a x, rfl⟩
    · exact ⟨y, hy, rfl⟩
    · exact ⟨x, ql_right 1 x, mul_comm _ _⟩
    · exact ⟨(c : K), ql_int_mem c x, hp.symm⟩
  · let P : Submodule ℤ K := Λ a x * Λ a y
    have haa : (a : K) * (a : K) ∈ P :=
      Submodule.mul_mem_mul (ql_left a x) (ql_left a y)
    have hxa : x * (a : K) ∈ P :=
      Submodule.mul_mem_mul (ql_right a x) (ql_left a y)
    have hay : (a : K) * y ∈ P :=
      Submodule.mul_mem_mul (ql_left a x) (ql_right a y)
    have hxy : x * y ∈ P :=
      Submodule.mul_mem_mul (ql_right a x) (ql_right a y)
    have hax : (a : K) * x ∈ P := by
      rw [mul_comm]
      exact hxa
    have haP : (a : K) ∈ P := by
      apply ql_primitive_mem a b c hprim
      · rw [zsmul_eq_mul]
        exact haa
      · rw [zsmul_eq_mul]
        have he : (b : K) * (a : K) =
            -(x * (a : K) + (a : K) * y) := by
          rw [mul_comm (a : K) y, ← add_mul, hs, neg_mul, neg_neg]
        rw [he]
        exact P.neg_mem (P.add_mem hxa hay)
      · rw [zsmul_eq_mul, mul_comm, ← hp]
        exact hxy
    intro z hz
    obtain ⟨w, hw, rfl⟩ := ql_scale.mp hz
    exact ql_mul_mem (a := 1) (x := x) (M := P) (a : K)
      (by simpa only [Int.cast_one, mul_one] using haP) hax hw

/-- The quadratic relation obtained from the sum and product relations. -/
private lemma ql_square (x y : K) (a b c : ℤ)
    (hs : x + y = -(b : K)) (hp : x * y = (a : K) * c) :
    x * x = -(b : K) * x - (a : K) * c := by
  calc
    x * x = (x + y) * x - x * y := by ring
    _ = -(b : K) * x - (a : K) * c := by rw [hs, hp]

set_option maxHeartbeats 1600000 in
open Polynomial in
private lemma ql_integral (x : K) (a b c : ℤ)
    (hxx : x * x = -(b : K) * x - (a : K) * c) :
    IsIntegral ℤ x := by
  refine ⟨(X - C (-b)) * X + C (a * c), ?_, ?_⟩
  · have hd : degree (C (a * c)) <
        degree ((X - C (-b)) * X) := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_mul, degree_X_sub_C, degree_X]
      decide
    exact ((monic_X_sub_C (-b)).mul monic_X).add_of_left hd
  · change Polynomial.eval₂ (algebraMap ℤ K) x
        ((X - C (-b)) * X + C (a * c)) = 0
    simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    rw [map_neg, map_mul]
    change (x - -(b : K)) * x + (a : K) * (c : K) = 0
    rw [sub_mul, hxx]
    ring

/-- Membership in the restricted image of an ideal is membership of
an integral representative in that ideal. -/
private lemma ql_image_mem (I : Ideal (𝓞 K)) (z : K) :
    z ∈ (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap (I : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ ↔
    ∃ u : 𝓞 K, u ∈ I ∧ algebraMap (𝓞 K) K u = z := by
  constructor <;> rintro ⟨u, hu, he⟩ <;> exact ⟨u, hu, he⟩

set_option maxHeartbeats 1600000 in
/-- A primitive quadratic lattice is the image of an ideal of the
maximal order exactly when its associated order is the maximal order. -/
lemma lattice_ideal_iff (x y : K) (a b c : ℤ) (ha : 0 < a)
    (hprim : ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d)
    (hs : x + y = -(b : K)) (hp : x * y = (a : K) * c) :
    (∃ I : Ideal (𝓞 K),
      Λ a x = (Submodule.map (Algebra.ofId (𝓞 K) K).toLinearMap (I : Submodule (𝓞 K) (𝓞 K))).restrictScalars ℤ) ↔
    Λ 1 x = (integralClosure ℤ K).toSubmodule := by
  have hxx := ql_square x y a b c hs hp
  have hxint : IsIntegral ℤ x := ql_integral x a b c hxx
  have hxO : x ∈ (integralClosure ℤ K).toSubmodule := hxint
  have h1O : (1 : K) ∈ (integralClosure ℤ K).toSubmodule :=
    (integralClosure ℤ K).one_mem
  have hLO : Λ 1 x ≤ (integralClosure ℤ K).toSubmodule := by
    apply ql_le
    · simpa only [Int.cast_one] using h1O
    · exact hxO
  have haO : (a : K) ∈ (integralClosure ℤ K).toSubmodule := by
    simpa only [mul_one] using ql_zmul a h1O
  have hMO : Λ a x ≤ (integralClosure ℤ K).toSubmodule :=
    ql_le haO hxO
  constructor
  · rintro ⟨I, hI⟩
    have hstable (r : 𝓞 K) {z : K} (hz : z ∈ Λ a x) :
        algebraMap (𝓞 K) K r * z ∈ Λ a x := by
      rw [hI] at hz ⊢
      obtain ⟨u, hu, rfl⟩ := (ql_image_mem I z).mp hz
      apply (ql_image_mem I _).mpr
      exact ⟨r * u, I.mul_mem_left r hu, map_mul (algebraMap (𝓞 K) K) r u⟩
    have hprod := lattice_product x y a b c ha hprim hs hp
    have hPstable (r : 𝓞 K) {t : K} (ht : t ∈ Λ a x * Λ a y) :
        algebraMap (𝓞 K) K r * t ∈ Λ a x * Λ a y := by
      refine Submodule.mul_induction_on ht ?_ ?_
      · intros
        rw [← mul_assoc]
        apply Submodule.mul_mem_mul
        · apply hstable
          assumption
        · assumption
      · intros
        rw [mul_add]
        apply (Λ a x * Λ a y).add_mem <;> assumption
    have haK : (a : K) ≠ 0 := by
      exact_mod_cast ha.ne'
    have hLstable (r : 𝓞 K) {z : K} (hz : z ∈ Λ 1 x) :
        algebraMap (𝓞 K) K r * z ∈ Λ 1 x := by
      have haz : (a : K) * z ∈ Λ a x * Λ a y := by
        rw [hprod]
        exact ql_scale.mpr ⟨z, hz, rfl⟩
      have hr := hPstable r haz
      rw [hprod] at hr
      obtain ⟨w, hw, he⟩ := ql_scale.mp hr
      have he' : w = algebraMap (𝓞 K) K r * z := by
        apply mul_left_cancel₀ haK
        rw [he, mul_left_comm]
      exact he' ▸ hw
    apply le_antisymm hLO
    intro z hz
    let r : 𝓞 K := ⟨z, hz⟩
    have hr := hLstable r (ql_one x)
    rw [mul_one] at hr
    exact hr
  · intro hL
    have hax : x * (a : K) ∈ Λ a x := by
      rw [mul_comm]
      exact ql_zmul a (ql_right a x)
    have hxxM : x * x ∈ Λ a x := by
      rw [hxx]
      apply (Λ a x).sub_mem
      · rw [neg_mul]
        exact (Λ a x).neg_mem (ql_zmul b (ql_right a x))
      · rw [mul_comm]
        exact ql_zmul c (ql_left a x)
    have hxstable {z : K} (hz : z ∈ Λ a x) : x * z ∈ Λ a x :=
      ql_mul_mem x hax hxxM hz
    have hstable (r : 𝓞 K) {z : K} (hz : z ∈ Λ a x) :
        algebraMap (𝓞 K) K r * z ∈ Λ a x := by
      have hr : algebraMap (𝓞 K) K r ∈ Λ 1 x := by
        rw [hL]
        exact r.property
      rw [mul_comm]
      apply ql_mul_mem (a := 1) (x := x) (M := Λ a x) z _ _ hr
      · simpa only [Int.cast_one, mul_one] using hz
      · rw [mul_comm]
        exact hxstable hz
    let I : Ideal (𝓞 K) :=
      { carrier := {u : 𝓞 K | algebraMap (𝓞 K) K u ∈ Λ a x}
        zero_mem' := by
          change algebraMap (𝓞 K) K 0 ∈ Λ a x
          rw [map_zero]
          exact (Λ a x).zero_mem
        add_mem' := by
          intro u v hu hv
          change algebraMap (𝓞 K) K (u + v) ∈ Λ a x
          rw [map_add]
          exact (Λ a x).add_mem hu hv
        smul_mem' := by
          intro r u hu
          change algebraMap (𝓞 K) K (r * u) ∈ Λ a x
          rw [map_mul]
          exact hstable r hu }
    refine ⟨I, ?_⟩
    ext z
    rw [ql_image_mem]
    constructor
    · intro hz
      let u : 𝓞 K := ⟨z, hMO hz⟩
      exact ⟨u, hz, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
end
end NumberField.Quadratic
