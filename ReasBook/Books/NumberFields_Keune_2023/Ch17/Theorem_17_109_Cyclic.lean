/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_111
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_LocalIndex
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public noncomputable section
universe u
open scoped IsMulCommutative BigOperators
open IntermediateField Set Topology Filter IsLocalRing Module
namespace NumberField.Ramification.LocalFormula
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]
local notation "U[" K "]" => unitFiltration O[K]
open NumberFieldText.Ch17 _root_.LocalField.NFArtin Restriction
variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 800000 in
open ValuativeRel in
lemma units_countable : SecondCountableTopology Eˣ := by
  letI := IsTopologicalAddGroup.rightUniformSpace E
  letI := isUniformAddGroup_of_addCommGroup (G := E)
  letI : (Valued.v (R := E)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := E).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
          MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI := Valued.toNontriviallyNormedField E (ValueGroupWithZero E)
  letI : ProperSpace E := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace E
  exact (IsOpenUnits.isOpenEmbedding_unitsVal (M:=E)).isEmbedding.secondCountableTopology

set_option maxHeartbeats 800000 in
open ValuativeRel in
lemma cont_norm : Continuous (Algebra.norm F : E →* F) := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : (Valued.v (R := F)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := F).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
          MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI := Valued.toNontriviallyNormedField F (ValueGroupWithZero F)
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  letI := IsTopologicalAddGroup.rightUniformSpace E
  letI := isUniformAddGroup_of_addCommGroup (G := E)
  letI : ContinuousSMul F E := ⟨by
    simp_rw [Algebra.smul_def]
    exact (_root_.LocalField.NFArithmetic.continuous_map.comp continuous_fst).mul continuous_snd⟩
  let f : F →ₗ[F] E := Algebra.linearMap F E
  have hf : Function.Injective f := (algebraMap F E).injective
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hf)
  apply he.isEmbedding.continuous_iff.mpr
  change Continuous (fun x : E => algebraMap F E (Algebra.norm F x))
  simp_rw [Algebra.norm_eq_prod_automorphisms]
  exact continuous_finsetProd _ (fun σ _ => σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional)

set_option maxHeartbeats 800000 in
lemma open_norm [IsCyclic Gal(E/F)] :
    IsOpen (Algebra.normGroup F E : Set Fˣ) := by
  letI := IsTopologicalAddGroup.rightUniformSpace E
  letI := isUniformAddGroup_of_addCommGroup (G := E)
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : LocallyCompactSpace Fˣ := IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
  letI : LocallyCompactSpace Eˣ := IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
  letI := units_countable E
  let f := Units.map (Algebra.norm F : E →* F)
  have hf : Continuous f := by
    apply IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.continuous_iff.mpr
    exact (cont_norm F E).comp Units.continuous_val
  letI : Finite (Fˣ ⧸ f.range) := Nat.finite_of_card_ne_zero (by
    change Nat.card (Fˣ ⧸ Algebra.normGroup F E) ≠ 0
    rw [NFHasse.local_index,IsGalois.card_aut_eq_finrank]
    exact finrank_pos.ne')
  exact NFHasse.open_range f hf

set_option maxHeartbeats 800000 in
/-- A norm group of a cyclic extension contains a whole level of the unit
filtration, including in equal characteristic. -/
lemma cyclic_deep [IsCyclic Gal(E/F)] : ∃ t : ℤ, U[F] t ≤ Algebra.normGroup F E := by
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI := ValuativeRel.isRankLeOne_iff_mulArchimedean.mp
    (inferInstance : ValuativeRel.IsRankLeOne F)
  have ho : IsOpen (Units.val '' (Algebra.normGroup F E : Set Fˣ)) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (open_norm F E)
  have h1 : (1:F) ∈ Units.val '' (Algebra.normGroup F E : Set Fˣ) :=
    ⟨1,Subgroup.one_mem _,rfl⟩
  obtain ⟨b,hb,hd⟩ := (IsValuativeTopology.hasBasis_nhds' (1:F)).mem_iff.mp (ho.mem_nhds h1)
  letI := field_dvr F
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O[F]
  let c := v₀ F (π:F)
  have hc : c ≠ 0 := by
    have h0 : (π:F) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
    simp [c,h0]
  have hcl : c < 1 := (Valuation.Integer.not_isUnit_iff_valuation_lt_one
    (v:=v₀ F) (x:=(π : (v₀ F).integer))).mp hπ.not_isUnit
  have hi : 1 < c⁻¹ := (one_lt_inv₀ (zero_lt_iff.mpr hc)).mpr hcl
  obtain ⟨k,hk⟩ := MulArchimedean.arch b⁻¹ hi
  let n := k+1
  have hn : c ^ n < b := by
    have h : b⁻¹ < (c⁻¹) ^ n :=
      hk.trans_lt (by rw [show n = k+1 from rfl,pow_succ]
                      exact lt_mul_of_one_lt_right
                        (zero_lt_iff.mpr (pow_ne_zero k (inv_ne_zero hc))) hi)
    rw [inv_pow] at h
    exact (inv_lt_inv₀ (zero_lt_iff.mpr hb) (zero_lt_iff.mpr (pow_ne_zero n hc))).mp h
  refine ⟨(n:ℤ),?_⟩
  intro x hx
  obtain ⟨-,a,ha,hx'⟩ := (NormSteps.mem_level n x).mp hx
  rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at ha
  obtain ⟨y,rfl⟩ := ha
  have hxv : v₀ F ((x:F)-1) < b := by
    rw [hx',add_sub_cancel_left]
    change v₀ F ((π:F)^n * (y:F)) < b
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_right (zero_lt_iff.mpr (pow_ne_zero n hc)).le y.property).trans_lt hn
  obtain ⟨z,hz,he⟩ := hd hxv
  exact (Units.ext he : z = x) ▸ hz

set_option maxHeartbeats 800000 in
/-- The field cut out by one complex character is cyclic over the base. -/
lemma cyclic_quotient (χ : Gal(E/F) →* ℂˣ) :
    IsCyclic Gal((fixedField χ.ker)/F) := by
  let e := (IsGalois.normalAutEquivQuotient χ.ker).symm.trans
    (QuotientGroup.quotientKerEquivRange χ)
  let f : χ.range →* ℂ := (Units.coeHom ℂ).comp χ.range.subtype
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Units.ext h)
  letI : IsCyclic χ.range := isCyclic_of_injective_ringHom f hf
  exact isCyclic_of_injective e.toMonoidHom e.injective

local notation "T[" A "," B "]" => fun (y : ℝ) ↦
  ramificationGroupAt A B (psi (herbrandPhiHomeomorph A B) y)

set_option maxHeartbeats 800000 in
/-- The restriction theorem at a real upper level, stated as the kernel
test needed for a character. This uses the characteristic-free tower formula. -/
lemma upper_ker (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (fixedField H)]
    [TopologicalSpace (fixedField H)] [IsNonarchimedeanLocalField (fixedField H)] (y : ℝ) :
    (T[F,E]) y ≤ H ↔ (T[F,fixedField H]) y = ⊥ := by
  let K := fixedField H
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  letI : (v₀ F).HasExtension (v₀ K) := automatic
  letI : (v₀ K).HasExtension (v₀ E) := automatic
  let x := psi (herbrandPhiHomeomorph F E) y
  have he : herbrandPhi K E x = psi (herbrandPhiHomeomorph F K) y := by
    apply (herbrandPhi_strictMono F K).injective
    rw [← composition F E H]
    exact (herbrandPhiHomeomorph_symm_apply F E y).trans (herbrandPhiHomeomorph_symm_apply F K y).symm
  let f : Gal(E/F) →* Gal(K/F) := AlgEquiv.restrictNormalHom K
  have hker : f.ker = H := (IntermediateField.restrictNormalHom_ker K).trans
    (fixingSubgroup_fixedField H)
  have hm (σ : Gal(E/F)) : σ ∈ ramificationGroupAt F E x ⊔ H ↔
      f σ ∈ (T[F,K]) y := by
    have h := lift_mem F E H σ x
    rw [he] at h
    exact h
  constructor
  · intro h
    apply bot_unique
    intro τ hτ
    obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective E (F:=F) (K₁:=K) τ
    have hs := (hm σ).mpr hτ
    rw [show ramificationGroupAt F E x ⊔ H = H from sup_of_le_right h] at hs
    exact MonoidHom.mem_ker.mp (show σ ∈ f.ker from hker.symm ▸ hs)
  · intro h σ hσ
    have hs := (hm σ).mp ((show ramificationGroupAt F E x ≤ ramificationGroupAt F E x ⊔ H from le_sup_left) hσ)
    rw [h] at hs
    rw [← hker]
    exact MonoidHom.mem_ker.mpr hs

lemma cyclic_index [IsCyclic Gal(E/F)] :
    (Algebra.normGroup F E).index = finrank F E :=
  (NFHasse.local_index (F:=F) (E:=E)).trans (IsGalois.card_aut_eq_finrank F E)

set_option maxHeartbeats 800000 in
/-- An upper group in a cyclic extension vanishes exactly at the levels
whose principal units lie in the norm group. -/
lemma cyclic_trivial [IsCyclic Gal(E/F)] (i : ℤ) (hi : -1 ≤ i) :
    (T[F,E]) (i:ℝ) = ⊥ ↔ U[F] i ≤ Algebra.normGroup F E := by
  letI : (v₀ F).HasExtension (v₀ E) := automatic
  let L := NormChain.layer F E i
  let N := Algebra.normGroup F E
  have hn : N ≤ L := le_sup_right
  have hp : 0 < L.index := NormChain.layer_pos_of_index F E (cyclic_index F E) i
  have he := NormChain.exact_size_of_index F E _ (inverse_int_rel F E)
    (cyclic_index F E) (cyclic_deep F E) i hi
  have h : Nat.card (ramificationFiltration F E (inverseHerbrandInt F E i)) = N.relIndex L := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [he,mul_comm,Subgroup.relIndex_mul_index hn]
    exact (cyclic_index F E).symm
  change ramificationGroupAt F E _ = ⊥ ↔ _
  rw [real_level F E _ (inverse_int_rel F E) i hi,← Subgroup.card_eq_one,h,Subgroup.relIndex_eq_one]
  exact ⟨fun ht => le_trans le_sup_left ht,fun ht => sup_le ht le_rfl⟩

end NumberField.Ramification.LocalFormula
