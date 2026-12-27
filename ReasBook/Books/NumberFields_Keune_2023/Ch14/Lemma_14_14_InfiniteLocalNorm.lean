/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_28_IndexGroup
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm
public import NumberFields_Keune_2023.Ch20.Lemma_20_40
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

namespace InfinitePlace

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def oneUnits (v : InfinitePlace K) : Subgroup (v.Completion)ˣ where
  carrier :=
    {x | ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)}
  mul_mem' := by
    intro x y hx hy hv
    change 0 < Completion.extensionEmbeddingOfIsReal hv ((x : v.Completion) * y)
    rw [map_mul]
    exact mul_pos (hx hv) (hy hv)
  one_mem' := by intro hv; simp
  inv_mem' := by
    intro x hx hv
    change 0 < Completion.extensionEmbeddingOfIsReal hv (↑x⁻¹ : v.Completion)
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hx hv)

/-- Membership in `K_𝔭^1`: a unit `x` of `K_𝔭` lies in `K_𝔭^1` exactly when `0 < σ_𝔭 x` for the
real embedding `σ_𝔭` attached to `v`; the condition is vacuous when `v` is complex. -/
theorem mem_oneUnits_iff {v : InfinitePlace K} {x : (v.Completion)ˣ} :
    x ∈ oneUnits v ↔
      ∀ hv : v.IsReal, 0 < Completion.extensionEmbeddingOfIsReal hv (x : v.Completion) := Iff.rfl

def oneUnitsInK (v : InfinitePlace K) : Subgroup Kˣ :=
  (oneUnits v).comap (Units.map (algebraMap K (v.Completion)))

/-- Membership in `K_𝔭^1 ∩ K^×`: a unit `α` of `K` lies in `K_𝔭^1 ∩ K^×` exactly when its image
`algebraMap K v.Completion α` in the completion is positive at the real place `v`. -/
theorem mem_oneUnitsInK_iff {v : InfinitePlace K} {α : Kˣ} :
    α ∈ oneUnitsInK v ↔ ∀ hv : v.IsReal,
      0 < Completion.extensionEmbeddingOfIsReal hv (algebraMap K (v.Completion) (α : K)) := Iff.rfl

/-- The model local norm in the case of two real places: the identity of `ℝ`, read through the
identifications `w.Completion ≃+* ℝ` and `v.Completion ≃+* ℝ`. -/
def normOfIsRealOfIsReal (v : InfinitePlace K) (w : InfinitePlace L) (hv : v.IsReal)
    (hw : w.IsReal) : (w.Completion)ˣ →* (v.Completion)ˣ :=
  Units.map ((Completion.ringEquivRealOfIsReal hv).symm.toRingHom.toMonoidHom.comp
    (Completion.ringEquivRealOfIsReal hw).toRingHom.toMonoidHom)

/-- The model local norm in the ramified real case, where `L_𝔮 = ℂ` lies over `K_𝔭 = ℝ`: the
complex norm square `z ↦ z z̄ = Complex.normSq z`, read through `w.Completion ≃+* ℂ` and
`v.Completion ≃+* ℝ`. -/
def normOfIsRealOfIsComplex (v : InfinitePlace K) (w : InfinitePlace L) (hv : v.IsReal)
    (hw : w.IsComplex) : (w.Completion)ˣ →* (v.Completion)ˣ :=
  Units.map ((Completion.ringEquivRealOfIsReal hv).symm.toRingHom.toMonoidHom.comp
    (Complex.normSq.toMonoidHom.comp
      (Completion.ringEquivComplexOfIsComplex hw).toRingHom.toMonoidHom))

/-- The canonical inclusion of completions is an isomorphism at complex places. -/
def complexCompletionEquiv (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsComplex) (hw : w.IsComplex) :
    v.Completion ≃+* w.Completion := by
  let e := Completion.ringEquivComplexOfIsComplex hv
  let e' := Completion.ringEquivComplexOfIsComplex hw
  let f : ℂ →+* ℂ := e'.toRingHom.comp
    ((LiesOver.completionMap (v := v) (w := w)).comp e.symm.toRingHom)
  have hf : Continuous f :=
    (Completion.isometryEquivComplexOfIsComplex hw).isometry.continuous.comp
      ((LiesOver.continuous_completionMap (v := v) (w := w)).comp
        (Completion.isometryEquivComplexOfIsComplex hv).symm.isometry.continuous)
  have hs : Function.Surjective f := by
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hf with h | h
    · rw [h]
      exact Function.surjective_id
    · rw [h]
      intro z
      exact ⟨star z, by simp⟩
  apply RingEquiv.ofBijective (LiesOver.completionMap (v := v) (w := w))
  refine ⟨(LiesOver.completionMap (v := v) (w := w)).injective, ?_⟩
  intro y
  obtain ⟨x,hx⟩ := hs (e' y)
  exact ⟨e.symm x,e'.injective hx⟩

/-- The local norm for complex places is the inverse to the canonical inclusion. -/
def normOfIsComplexOfIsComplex (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsComplex) (hw : w.IsComplex) :
    (w.Completion)ˣ →* (v.Completion)ˣ :=
  Units.map (complexCompletionEquiv v w hv hw).symm.toRingHom.toMonoidHom

open scoped Classical in

def localNorm (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    (w.Completion)ˣ →* (v.Completion)ˣ :=
  if hv : v.IsReal then
    if hw : w.IsReal then normOfIsRealOfIsReal v w hv hw
    else normOfIsRealOfIsComplex v w hv (not_isReal_iff_isComplex.mp hw)
  else
    normOfIsComplexOfIsComplex v w (not_isReal_iff_isComplex.mp hv)
      (LiesOver.isComplex_of_isComplex_under w (not_isReal_iff_isComplex.mp hv))

/-- The local norm on two real places is the identity of `ℝ`, read through the identifications of
`v.Completion` and `w.Completion` with `ℝ`. -/
theorem localNorm_of_isReal_of_isReal (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsReal) (hw : w.IsReal) :
    localNorm v w = normOfIsRealOfIsReal v w hv hw := by
  classical
  simp [localNorm,hv,hw]

/-- The local norm on a complex place `w` over a real place `v` is the complex norm square
`z ↦ z z̄`, read through the identifications of `w.Completion` with `ℂ` and of `v.Completion` with
`ℝ`; this is the ramified case `L_𝔮 = ℂ`, `K_𝔭 = ℝ`. -/
theorem localNorm_of_isReal_of_isComplex (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsReal) (hw : w.IsComplex) :
    localNorm v w = normOfIsRealOfIsComplex v w hv hw := by
  classical
  simp [localNorm,hv,not_isReal_iff_isComplex.mpr hw]

/-- The local norm on two complex places is the identity of `ℂ`, read through the identifications
of `v.Completion` and `w.Completion` with `ℂ`. -/
theorem localNorm_of_isComplex (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1]
    (hv : v.IsComplex) (hw : w.IsComplex) :
    localNorm v w = normOfIsComplexOfIsComplex v w hv hw := by
  classical
  simp [localNorm,not_isReal_iff_isComplex.mpr hv]

def localNormSubgroup (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    Subgroup (v.Completion)ˣ :=
  (localNorm v w).range

abbrev localNormQuotient (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] : Type u :=
  (v.Completion)ˣ ⧸ localNormSubgroup v w

theorem oneUnits_le_localNormSubgroup (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] : oneUnits v ≤ localNormSubgroup v w := by
  classical
  intro a ha
  by_cases hv : v.IsReal
  · by_cases hw : w.IsReal
    · rw [localNormSubgroup, localNorm_of_isReal_of_isReal v w hv hw]
      let e := (Completion.ringEquivRealOfIsReal hw).trans (Completion.ringEquivRealOfIsReal hv).symm
      exact ⟨(Units.mapEquiv e.toMulEquiv).symm a, (Units.mapEquiv e.toMulEquiv).apply_symm_apply a⟩
    · have hc := not_isReal_iff_isComplex.mp hw
      rw [localNormSubgroup, localNorm_of_isReal_of_isComplex v w hv hc]
      let t := Completion.ringEquivRealOfIsReal hv (a : v.Completion)
      have ht : 0 < t := ha hv
      have hs : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
      let z : ℂˣ := Units.mk0 (Real.sqrt t : ℂ) hs
      refine ⟨(Units.mapEquiv (Completion.ringEquivComplexOfIsComplex hc).toMulEquiv).symm z, ?_⟩
      apply Units.ext
      apply (Completion.ringEquivRealOfIsReal hv).injective
      change (Completion.ringEquivRealOfIsReal hv) ((Completion.ringEquivRealOfIsReal hv).symm
        (Complex.normSq ((Completion.ringEquivComplexOfIsComplex hc)
          (((Units.mapEquiv (Completion.ringEquivComplexOfIsComplex hc).toMulEquiv).symm z : (w.Completion)ˣ) : w.Completion)))) = t
      rw [RingEquiv.apply_symm_apply]
      have hz := congrArg (fun u : ℂˣ => (u : ℂ)) ((Units.mapEquiv (Completion.ringEquivComplexOfIsComplex hc).toMulEquiv).apply_symm_apply z)
      change (Completion.ringEquivComplexOfIsComplex hc) _ = (z : ℂ) at hz
      rw [hz]
      change Complex.normSq (Real.sqrt t : ℂ) = t
      rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt ht.le]
  · have hv' := not_isReal_iff_isComplex.mp hv
    have hw := LiesOver.isComplex_of_isComplex_under w hv'
    rw [localNormSubgroup, localNorm_of_isComplex v w hv' hw]
    let e := (complexCompletionEquiv v w hv' hw).symm
    exact ⟨(Units.mapEquiv e.toMulEquiv).symm a, (Units.mapEquiv e.toMulEquiv).apply_symm_apply a⟩

/-- In the real-to-complex case the norm image is precisely the positive units. -/
theorem localNormSubgroup_eq_oneUnits_of_real_complex (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsReal) (hw : w.IsComplex) :
    localNormSubgroup v w = oneUnits v := by
  apply le_antisymm _ (oneUnits_le_localNormSubgroup v w)
  rintro a ⟨b,rfl⟩ hv'
  rw [localNorm_of_isReal_of_isComplex v w hv hw]
  change 0 < (Completion.ringEquivRealOfIsReal hv) ((Completion.ringEquivRealOfIsReal hv).symm
    (Complex.normSq ((Completion.ringEquivComplexOfIsComplex hw) (b : w.Completion))))
  rw [RingEquiv.apply_symm_apply, Complex.normSq_pos]
  exact (map_ne_zero _).mpr b.ne_zero

/-- With equal archimedean types the local norm is onto. -/
theorem localNormSubgroup_eq_top_of_same_type (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (h : v.IsReal ↔ w.IsReal) : localNormSubgroup v w = ⊤ := by
  apply top_unique
  intro a ha
  classical
  by_cases hv : v.IsReal
  · rw [localNormSubgroup, localNorm_of_isReal_of_isReal v w hv (h.mp hv)]
    let e := (Completion.ringEquivRealOfIsReal (h.mp hv)).trans (Completion.ringEquivRealOfIsReal hv).symm
    exact ⟨(Units.mapEquiv e.toMulEquiv).symm a,(Units.mapEquiv e.toMulEquiv).apply_symm_apply a⟩
  · have hv' := not_isReal_iff_isComplex.mp hv
    have hw := LiesOver.isComplex_of_isComplex_under w hv'
    rw [localNormSubgroup, localNorm_of_isComplex v w hv' hw]
    let e := (complexCompletionEquiv v w hv' hw).symm
    exact ⟨(Units.mapEquiv e.toMulEquiv).symm a,(Units.mapEquiv e.toMulEquiv).apply_symm_apply a⟩

/-- A global norm is positive when a real place ramifies in the Galois extension. -/
theorem norm_pos_of_real_complex [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsReal) (hw : w.IsComplex) (α : Lˣ) :
    0 < v.embedding_of_isReal hv (Algebra.norm K (α : L)) := by
  classical
  let m : Modulus K := ⟨⊤,top_ne_bot,{v}⟩
  have hp : ∀ w' ∈ (m.induce L).infinitePart, ∀ hw' : w'.IsReal,
      0 < w'.embedding_of_isReal hw' (α : L) := by
    intro w' hm hr
    obtain ⟨v', hv', hlo⟩ := (Modulus.mem_induce_infinitePart m L).mp hm
    have he : v' = v := hv'
    subst v'
    letI : w'.1.LiesOver v.1 := hlo
    have heq := (LiesOver.comap_eq w v).trans (LiesOver.comap_eq w' v).symm
    obtain ⟨σ,hσ⟩ := exists_smul_eq_of_comap_eq heq
    have hreal := (isReal_smul_iff (σ := σ) (w := w)).mp (hσ.symm ▸ hr)
    exact ((not_isReal_iff_isComplex.mpr hw) hreal).elim
  exact Modulus.normUnit_realPos_core m hp v (by simp [m]) hv

open Classical in
/-- Weak approximation permits a negative sign at one real place and positive signs at all others. -/
theorem exists_unit_negative_at_one_realPlace (w : InfinitePlace L) (hw : w.IsReal) :
    ∃ a : Lˣ, ∀ v : InfinitePlace L, ∀ hv : v.IsReal,
      if v = w then v.embedding_of_isReal hv (a : L) < 0
      else 0 < v.embedding_of_isReal hv (a : L) := by
  classical
  let A (v : InfinitePlace L) : Set v.Completion :=
    {x | x ≠ 0 ∧ ∀ hv : v.IsReal,
      if v = w then Completion.extensionEmbeddingOfIsReal hv x < 0
      else 0 < Completion.extensionEmbeddingOfIsReal hv x}
  have ho (v : InfinitePlace L) : IsOpen (A v) := by
    apply (isOpen_ne (x := (0 : v.Completion))).inter
    by_cases hv : v.IsReal
    · have hc := (Completion.isometry_extensionEmbeddingOfIsReal hv).continuous
      by_cases he : v = w
      · convert isOpen_lt hc continuous_const using 1
        ext x
        exact ⟨fun h ↦ by simpa [he] using h hv, fun h _ ↦ by simpa [he] using h⟩
      · convert isOpen_lt continuous_const hc using 1
        ext x
        exact ⟨fun h ↦ by simpa [he] using h hv, fun h _ ↦ by simpa [he] using h⟩
    · convert isOpen_univ (X := v.Completion) using 1
      ext x
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ h ↦ (hv h).elim⟩
  have hn (v : InfinitePlace L) : (A v).Nonempty := by
    by_cases h : v = w
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, fun _ ↦ by simp [h]⟩
    · exact ⟨1, one_ne_zero, fun _ ↦ by simp [h]⟩
  obtain ⟨a,_,ha⟩  := Modulus.exists_mixed_approx L ∅ (fun _ ↦ Set.univ) A
    (by simp) (by simp) ho hn
  have ha0 : a ≠ 0 := fun h ↦ (ha w).1 (by rw [h,map_zero])
  refine ⟨Units.mk0 a ha0,fun v hv ↦ ?_⟩
  have h := (ha v).2 hv
  change (if v = w then Completion.extensionEmbeddingOfIsReal hv
    (↑((WithAbs.equiv v.1).symm a) : v.Completion) < 0 else
    0 < Completion.extensionEmbeddingOfIsReal hv (↑((WithAbs.equiv v.1).symm a) : v.Completion)) at h
  rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply] at h
  exact h

/-- If the place remains real, the global norm has a negative value. -/
theorem exists_negative_norm_of_real_real [IsGalois K L] (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] (hv : v.IsReal) (hw : w.IsReal) :
    ∃ a : Lˣ, v.embedding_of_isReal hv (Algebra.norm K (a : L)) < 0 := by
  classical
  obtain ⟨a,ha⟩ := exists_unit_negative_at_one_realPlace w hw
  refine ⟨a,?_⟩
  let f (σ : Gal(L/K)) := w.embedding_of_isReal hw (σ (a : L))
  have hcomp (x : K) : w.embedding_of_isReal hw (algebraMap K L x) = v.embedding_of_isReal hv x := by
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply,embedding_of_isReal_apply]
    have he := LiesOver.comap_eq w v
    have hr : (w.comap (algebraMap K L)).IsReal := he.symm ▸ hv
    have h := comap_embedding_of_isReal (algebraMap K L) hr
    rw [he] at h
    exact (RingHom.congr_fun h x).symm
  have hneg : f 1 < 0 := by simpa [f] using ha w hw
  have hpos (σ : Gal(L/K)) (hσ : σ ≠ 1) : 0 < f σ := by
    let w' : InfinitePlace L := w.comap σ.toRingHom
    have hr : w'.IsReal := (isReal_comap_iff (f := σ.toRingEquiv)).mpr hw
    have hemb : w'.embedding = w.embedding.comp σ.toRingHom := comap_embedding_of_isReal σ.toRingHom hr
    have hne : w' ≠ w := by
      intro he
      apply hσ
      apply AlgEquiv.ext
      intro x
      apply w.embedding.injective
      have h := RingHom.congr_fun hemb x
      rw [he] at h
      exact h.symm
    have h := ha w' hr
    rw [if_neg hne] at h
    have he : w'.embedding_of_isReal hr (a : L) = f σ := by
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply,hemb]
      exact (embedding_of_isReal_apply hw (σ (a : L))).symm
    rwa [he] at h
  rw [← hcomp, Algebra.norm_eq_prod_automorphisms, map_prod]
  change (∏ σ : Gal(L/K), f σ) < 0
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : Gal(L/K)))]
  exact mul_neg_of_pos_of_neg (Finset.prod_pos fun σ hσ ↦ hpos σ (Finset.ne_of_mem_erase hσ)) hneg

theorem exists_localNorm_eq_of_norm (v : InfinitePlace K) (w : InfinitePlace L)
    [w.1.LiesOver v.1] [IsGalois K L] (α : Lˣ) : ∃ β : (w.Completion)ˣ,
      localNorm v w β =
        Units.map (algebraMap K (v.Completion)) (Units.map (Algebra.norm K) α) := by
  classical
  let a : (v.Completion)ˣ := Units.map (algebraMap K v.Completion).toMonoidHom (Units.map (Algebra.norm K) α)
  change a ∈ localNormSubgroup v w
  by_cases hv : v.IsReal
  · by_cases hw : w.IsReal
    · rw [localNormSubgroup_eq_top_of_same_type v w (iff_of_true hv hw)]
      exact Subgroup.mem_top _
    · rw [localNormSubgroup_eq_oneUnits_of_real_complex v w hv (not_isReal_iff_isComplex.mp hw)]
      intro hv'
      change 0 < Completion.extensionEmbeddingOfIsReal hv' (algebraMap K v.Completion (Algebra.norm K (α : L)))
      change 0 < Completion.extensionEmbeddingOfIsReal hv'
        (↑((WithAbs.equiv v.1).symm (Algebra.norm K (α : L))) : v.Completion)
      rw [Completion.extensionEmbeddingOfIsReal_coe, (WithAbs.equiv v.1).apply_symm_apply]
      exact norm_pos_of_real_complex v w hv (not_isReal_iff_isComplex.mp hw) α
  · rw [localNormSubgroup_eq_top_of_same_type v w (iff_of_false hv
      (fun h => hv (LiesOver.isReal_of_isReal_over w h)))]
    exact Subgroup.mem_top _

end InfinitePlace

end NumberField
