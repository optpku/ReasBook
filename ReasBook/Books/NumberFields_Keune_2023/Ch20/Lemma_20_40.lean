/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_40_Idele
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleClassGroup
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Lemma 20.25 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain
open NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

/-- Weak approximation at finitely many finite places and all infinite places. -/
theorem exists_mixed_approx (K : Type u) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (F : (p : HeightOneSpectrum (𝓞 K)) → Set (p.adicCompletion K))
    (A : (v : InfinitePlace K) → Set v.Completion)
    (hFo : ∀ p ∈ S, IsOpen (F p)) (hFn : ∀ p ∈ S, (F p).Nonempty)
    (hAo : ∀ v, IsOpen (A v)) (hAn : ∀ v, (A v).Nonempty) :
    ∃ x : K, (∀ p ∈ S, algebraMap K (p.adicCompletion K) x ∈ F p) ∧
      ∀ v, algebraMap K v.Completion x ∈ A v := by
  classical
  let I := Sum (InfinitePlace K) (↥S)
  let w : I → AbsoluteValue K ℝ := Sum.elim (fun v ↦ v.1) (fun p ↦ NumberField.HeightOneSpectrum.adicAbv K p.1)
  have hw (i : I) : (w i).IsNontrivial := by
    cases i with
    | inl v => exact v.isNontrivial
    | inr p =>
      obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff (p.1.asIdeal : Submodule (𝓞 K) (𝓞 K))).mp p.1.ne_bot
      refine ⟨(a : K), RingOfIntegers.coe_ne_zero_iff.mpr ha0, ne_of_lt ?_⟩
      exact (FinitePlace.norm_embedding p.1 (a : K)).symm ▸
        (FinitePlace.norm_lt_one_iff_mem K p.1 a).mpr ha
  have hmix (v : InfinitePlace K) (p : ↥S) : ¬ v.1.IsEquiv (NumberField.HeightOneSpectrum.adicAbv K p.1) := by
    intro h
    have h2 : 1 < v.1 (2 : K) := by
      change 1 < v ((2 : ℕ) : K)
      rw [v.map_natCast]; norm_num
    have q := h.one_lt_iff.mp h2
    exact (not_lt_of_ge (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K p.1 2)) q
  have hpair : Pairwise (fun i j ↦ ¬ (w i).IsEquiv (w j)) := by
    intro i j hij hab
    cases i with
    | inl v =>
      cases j with
      | inl v' => exact hij (congrArg Sum.inl ((eq_iff_isEquiv (K := K)).mpr hab))
      | inr p => exact hmix v p hab
    | inr p =>
      cases j with
      | inl v => exact hmix v p hab.symm
      | inr q =>
        have hpq : p.1 ≠ q.1 := fun h ↦ hij (congrArg Sum.inr (Subtype.ext h))
        obtain ⟨a, ha, hq⟩ : ∃ a : 𝓞 K, a ∈ p.1.asIdeal ∧ a ∉ q.1.asIdeal := by
          by_contra! he
          exact hpq (HeightOneSpectrum.ext (p.1.isMaximal.eq_of_le q.1.isPrime.ne_top he))
        have h1 : (w (Sum.inr p)) (a : K) < 1 := by
          change NumberField.HeightOneSpectrum.adicAbv K p.1 (a : K) < 1
          rw [← FinitePlace.norm_embedding]
          exact (FinitePlace.norm_lt_one_iff_mem K p.1 a).mpr ha
        have h2 : (w (Sum.inr q)) (a : K) = 1 := by
          change NumberField.HeightOneSpectrum.adicAbv K q.1 (a : K) = 1
          rw [← FinitePlace.norm_embedding]
          exact (FinitePlace.norm_eq_one_iff_notMem K q.1 a).mpr hq
        exact (hab.lt_one_iff.mp h1).ne h2
  let e (p : ↥S) : WithAbs (w (Sum.inr p)) →+* p.1.adicCompletion K :=
    (FinitePlace.embedding p.1).comp (WithAbs.equiv (w (Sum.inr p))).toRingHom
  have he (p : ↥S) : Continuous (e p) := by
    apply (AddMonoidHomClass.isometry_of_norm (e p) ?_).continuous
    intro z
    exact FinitePlace.norm_embedding p.1 ((WithAbs.equiv (w (Sum.inr p))) z)
  have hed (p : ↥S) : DenseRange (e p) := by
    have h : DenseRange (FinitePlace.embedding p.1) := p.1.denseRange_algebraMap K
    change DenseRange (FinitePlace.embedding p.1 ∘ WithAbs.equiv (w (Sum.inr p)))
    rw [DenseRange, (WithAbs.equiv (w (Sum.inr p))).surjective.range_comp]
    exact h
  let U (i : I) : Set (WithAbs (w i)) := by
    cases i with
    | inl v => exact (fun a : WithAbs v.1 ↦ (a : v.Completion)) ⁻¹' A v
    | inr p => exact e p ⁻¹' F p
  have hUo (i : I) : IsOpen (U i) := by
    cases i with
    | inl v => exact (hAo v).preimage (Completion.continuous_coe v)
    | inr p => exact (hFo p p.property).preimage (he p)
  have hUn (i : I) : (U i).Nonempty := by
    cases i with
    | inl v => exact (Completion.denseRange_coe v).exists_mem_open (hAo v) (hAn v)
    | inr p => exact (hed p).exists_mem_open (hFo p p.property) (hFn p p.property)
  obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi hw hpair).exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun i _ ↦ hUo i)) (Set.pi_nonempty_iff.mpr fun i ↦ (hUn i).elim fun u hu ↦ ⟨u, fun _ ↦ hu⟩)
  exact ⟨x, fun p hp ↦ hx (Sum.inr ⟨p, hp⟩) (Set.mem_univ _), fun v ↦ hx (Sum.inl v) (Set.mem_univ _)⟩

theorem oneModIdeleSubgroup_sup_principalIdeleSubgroup (𝔪 : Modulus K) :
    𝔪.oneModIdeleSubgroup ⊔ principalIdeleSubgroup K = ⊤ := by
  classical
  apply top_unique
  intro x _
  have hf : {p : HeightOneSpectrum (𝓞 K) | 0 < 𝔪.finiteExponent p}.Finite := by
    apply (Ideal.finite_factors (show 𝔪.finitePart ≠ 0 from 𝔪.finitePart_ne_bot)).subset
    intro p hp
    exact (Associates.count_ne_zero_iff_dvd 𝔪.finitePart_ne_bot p.irreducible).mp
      (Nat.ne_of_gt hp)
  let s := hf.toFinset
  let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
    {a | Valued.v ((x : AdeleRing (𝓞 K) K).2 p * a - 1) ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))}
  let A (v : InfinitePlace K) : Set v.Completion :=
    {a | (x : AdeleRing (𝓞 K) K).1 v * a ≠ 0 ∧
      ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv
        ((x : AdeleRing (𝓞 K) K).1 v * a)}
  have hFo (p : HeightOneSpectrum (𝓞 K)) : IsOpen (F p) := by
    let B : Set (p.adicCompletion K) := {a | Valued.v a ≤ WithZero.exp (-(𝔪.finiteExponent p : ℤ))}
    obtain ⟨b, hb⟩ := p.valuedAdicCompletion_surjective K (WithZero.exp (-(𝔪.finiteExponent p : ℤ)))
    have hb0 : b ≠ 0 := by intro h; rw [h, Valuation.map_zero] at hb; exact WithZero.exp_ne_zero hb.symm
    have hBall : B = Homeomorph.mulLeft₀ b hb0 ''
        (p.adicCompletionIntegers K : Set (p.adicCompletion K)) := by
      ext z
      simp only [Set.mem_image, Set.mem_setOf_eq, B]
      constructor
      · intro hz
        refine ⟨b⁻¹ * z, ?_, ?_⟩
        · rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
          rw [Valuation.map_mul, Valuation.map_inv, hb,
            inv_mul_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero))]
          exact hz
        · change b * (b⁻¹ * z) = z
          rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
      · rintro ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers] at hw
        change Valued.v (b * w) ≤ _
        rw [Valuation.map_mul, ← hb]
        simpa only [mul_one] using mul_le_mul_right hw (Valued.v b)
    have hB : IsOpen B := hBall ▸ (Homeomorph.mulLeft₀ b hb0).isOpenMap _ (Valued.isOpen_valuationSubring _)
    exact hB.preimage ((continuous_const.mul continuous_id).sub continuous_const)
  have hFn (p : HeightOneSpectrum (𝓞 K)) : (F p).Nonempty := by
    refine ⟨(↑x⁻¹ : AdeleRing (𝓞 K) K).2 p, ?_⟩
    have h : (x : AdeleRing (𝓞 K) K).2 p * (↑x⁻¹ : AdeleRing (𝓞 K) K).2 p = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.2 p) x.val_inv
    change Valued.v ((x : AdeleRing (𝓞 K) K).2 p * (↑x⁻¹ : AdeleRing (𝓞 K) K).2 p - 1) ≤ _
    rw [h, sub_self, map_zero]; exact zero_le
  have hAo (v : InfinitePlace K) : IsOpen (A v) := by
    let f : v.Completion → v.Completion := fun a ↦ (x : AdeleRing (𝓞 K) K).1 v * a
    have hF : Continuous f := continuous_const.mul continuous_id
    have hne : IsOpen {a | f a ≠ 0} := (isOpen_ne (x := (0 : v.Completion))).preimage hF
    apply hne.inter
    change IsOpen {a | ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv (f a)}
    by_cases hv : v.IsReal
    · have eq : {a | ∀ hv' : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv' (f a)} =
        {a | 0 < Completion.extensionEmbeddingOfIsReal hv (f a)} := by
        ext a
        exact ⟨fun h ↦ h hv, fun h _ ↦ h⟩
      rw [eq]
      exact isOpen_lt continuous_const
        ((Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp hF)
    · have eq : {a | ∀ hv' : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv' (f a)} = Set.univ :=
        Set.eq_univ_of_forall fun _ hv' ↦ (hv hv').elim
      rw [eq]
      exact isOpen_univ
  have hAn (v : InfinitePlace K) : (A v).Nonempty := by
    refine ⟨(↑x⁻¹ : AdeleRing (𝓞 K) K).1 v, ?_⟩
    have h : (x : AdeleRing (𝓞 K) K).1 v * (↑x⁻¹ : AdeleRing (𝓞 K) K).1 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K ↦ z.1 v) x.val_inv
    change _ ≠ 0 ∧ ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv _
    rw [h]; exact ⟨one_ne_zero, fun hv ↦ by simp⟩
  obtain ⟨a, haF, haA⟩ := exists_mixed_approx K s F A
    (fun p _ ↦ hFo p) (fun p _ ↦ hFn p) hAo hAn
  have ha0 : a ≠ 0 := by
    intro ha
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    apply (haA v).1
    rw [ha, map_zero, mul_zero]
  let α : Kˣ := Units.mk0 a ha0
  have hy : x * principalIdele K α ∈ 𝔪.oneModIdeleSubgroup := by
    refine 𝔪.mem_oneModIdeleSubgroup_iff.mpr ⟨?_, ?_⟩
    · intro p hp
      exact haF p (hf.mem_toFinset.mpr hp)
    · intro v _ hv
      exact (haA v).2 hv
  rw [Subgroup.mem_sup]
  refine ⟨x * principalIdele K α, hy, principalIdele K α⁻¹, ⟨α⁻¹, rfl⟩, ?_⟩
  rw [map_inv, mul_inv_cancel_right]

/-- Componentwise form of `J^𝔪(K) ∩ K^× = K^1_𝔪`: the principal idèle `principalIdele K α` lies
in the congruence idèle subgroup `J^𝔪(K)` exactly when the unit `α` lies in `K^1_𝔪`. -/
theorem mem_oneModIdeleSubgroup_principalIdele (𝔪 : Modulus K) {α : Kˣ} :
    principalIdele K α ∈ 𝔪.oneModIdeleSubgroup ↔ α ∈ 𝔪.oneModSubgroup := by
  rw [mem_oneModIdeleSubgroup_iff]
  change (∀ p : HeightOneSpectrum (𝓞 K), 0 < 𝔪.finiteExponent p →
    Valued.v (algebraMap K (p.adicCompletion K) (α : K) - 1) ≤
      WithZero.exp (-(𝔪.finiteExponent p : ℤ))) ∧
    (∀ v ∈ 𝔪.infinitePart, ∀ hv : v.IsReal,
      0 < Completion.extensionEmbeddingOfIsReal hv (algebraMap K v.Completion (α : K))) ↔ _
  refine and_congr (forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_)
    (forall_congr' fun v ↦ imp_congr_right fun _ ↦ forall_congr' fun hv ↦ ?_)
  · rw [show algebraMap K (p.adicCompletion K) (α : K) - 1 =
        algebraMap K (p.adicCompletion K) ((α : K) - 1) by rw [map_sub, map_one]]
    have he : Valued.v (algebraMap K (p.adicCompletion K) ((α : K) - 1)) =
        p.valuation K ((α : K) - 1) := p.valuedAdicCompletion_eq_valuation' ((α : K) - 1)
    rw [he]
  · change 0 < Completion.extensionEmbeddingOfIsReal hv
      (↑((WithAbs.equiv v.1).symm (α : K)) : v.Completion) ↔ _
    rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply]

theorem oneModIdeleSubgroup_inf_principalIdeleSubgroup (𝔪 : Modulus K) :
    𝔪.oneModIdeleSubgroup ⊓ principalIdeleSubgroup K =
      𝔪.oneModSubgroup.map (principalIdele K) := by
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨a, rfl⟩ := hx'
    exact ⟨a, (mem_oneModIdeleSubgroup_principalIdele 𝔪).mp hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(mem_oneModIdeleSubgroup_principalIdele 𝔪).mpr ha, ⟨a, rfl⟩⟩

/-- Every idèle class has a representative in the congruence idèle subgroup: the projection
`J^𝔪(K) → C(K)` obtained by restricting the quotient map `J(K) →* C(K) = J(K)/K^×` to `J^𝔪(K)`
is surjective, i.e. `Subgroup.map (IdeleClassGroup.mk K) J^𝔪(K) = ⊤`. -/
theorem oneModIdeleSubgroup_mk_surjective (𝔪 : Modulus K) :
    Function.Surjective
      ((NumberField.IdeleClassGroup.mk K).comp 𝔪.oneModIdeleSubgroup.subtype) := by
  intro y
  obtain ⟨x, rfl⟩ := NumberField.IdeleClassGroup.mk_surjective K y
  have hx : x ∈ 𝔪.oneModIdeleSubgroup ⊔ principalIdeleSubgroup K := by
    rw [oneModIdeleSubgroup_sup_principalIdeleSubgroup]; exact Subgroup.mem_top x
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
  refine ⟨⟨a, ha⟩, ?_⟩
  change (NumberField.IdeleClassGroup.mk K) a = (NumberField.IdeleClassGroup.mk K) (a * b)
  rw [map_mul, show NumberField.IdeleClassGroup.mk K b = 1 from (QuotientGroup.eq_one_iff b).mpr hb]
  exact (mul_one ((NumberField.IdeleClassGroup.mk K) a)).symm

end Modulus

end NumberField
