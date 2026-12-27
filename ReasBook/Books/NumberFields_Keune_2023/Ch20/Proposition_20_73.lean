/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_73_Local
public import NumberFields_Keune_2023.Ch20.Theorem_20_50
public import NumberFields_Keune_2023.Ch20.Definition_20_70
public import NumberFields_Keune_2023.Ch20.Remark_20_54_IdeleExtension
public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import Mathlib.RingTheory.Norm.Defs

/-! # Proposition 20.37 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors BigOperators WithZero IsMulCommutative
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The finite coordinate of an idèle, as a unit of the completion. -/
def finiteIdeleUnit (x : IdeleGroup K) (p : HeightOneSpectrum (𝓞 K)) :
    (p.adicCompletion K)ˣ where
  val := x.val.2 p
  inv := x.inv.2 p
  val_inv := by exact congrArg (fun a : AdeleRing (𝓞 K) K => a.2 p) x.val_inv
  inv_val := by exact congrArg (fun a : AdeleRing (𝓞 K) K => a.2 p) x.inv_val

/-- The infinite coordinate of an idèle, as a unit of the completion. -/
def infiniteIdeleUnit (x : IdeleGroup K) (v : InfinitePlace K) : v.Completionˣ where
  val := x.val.1 v
  inv := x.inv.1 v
  val_inv := by exact congrArg (fun a : AdeleRing (𝓞 K) K => a.1 v) x.val_inv
  inv_val := by exact congrArg (fun a : AdeleRing (𝓞 K) K => a.1 v) x.inv_val

/-- Norm on units of two finite completions, using the chosen local embedding. -/
def finiteCompletionNorm (e : IdeleExtension K L)
    (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    (hq : q.asIdeal.LiesOver p.asIdeal) : (q.adicCompletion L)ˣ →* (p.adicCompletion K)ˣ :=
  letI := (e.finiteComponent p q hq).toAlgebra
  Units.map (Algebra.norm (p.adicCompletion K))

/-- Norm on units of two infinite completions, using their canonical embedding. -/
def infiniteCompletionNorm (v : InfinitePlace K) (w : InfinitePlace L) [w.1.LiesOver v.1] :
    w.Completionˣ →* v.Completionˣ :=
  letI := (LiesOver.completionMap (v := v) (w := w)).toAlgebra
  Units.map (Algebra.norm v.Completion)

set_option maxHeartbeats 1650000 in
/-- A relative idèle norm multiplies the genuine local field norms on every
fiber, and agrees with the field norm on principal idèles. -/
structure IsRelativeIdeleNorm (e : IdeleExtension K L) (N : IdeleGroup L →* IdeleGroup K) : Prop where
  finite_embedding_continuous : ∀ p q hq, Continuous (e.finiteComponent p q hq)
  finite_embedding_on_field : ∀ p q hq (a : K),
    e.finiteComponent p q hq (algebraMap K _ a) = algebraMap K _ a
  finite_apply : ∀ x p,
    finiteIdeleUnit (N x) p =
      ∏ᶠ q : {q : HeightOneSpectrum (𝓞 L) // q.asIdeal.LiesOver p.asIdeal},
        finiteCompletionNorm e p q.val q.property (finiteIdeleUnit x q.val)
  infinite_apply : ∀ x v,
    infiniteIdeleUnit (N x) v =
      ∏ᶠ w : {w : InfinitePlace L // w.1.LiesOver v.1},
        letI := w.property
        infiniteCompletionNorm v w.val (infiniteIdeleUnit x w.val)
  principal_apply : ∀ a : Lˣ, N (principalIdele L a) = principalIdele K (Units.map (Algebra.norm K) a)

namespace IdeleNormDescent
open Modulus AdeleDescent
open InfinitePlace.Completion

variable {j : IdeleExtension K L} {N : IdeleGroup L →* IdeleGroup K}

/-- Continuity and the values on the dense field determine every local embedding. -/
theorem finiteComponent_eq (hN : IsRelativeIdeleNorm j N) (p : FinPl K) (q : FinPl L)
    (h : q.asIdeal.LiesOver p.asIdeal) : j.finiteComponent p q h = finMap p q := by
  apply RingHom.ext
  intro a
  refine congrFun ((p.denseRange_algebraMap K).equalizer
    (hN.finite_embedding_continuous p q h) (finMap_spec p q).1 ?_) a
  funext b
  simp only [Function.comp_apply,hN.finite_embedding_on_field,(finMap_spec p q).2]
  exact IsScalarTower.algebraMap_apply K L (q.adicCompletion L) b

theorem finite_formula (hN : IsRelativeIdeleNorm j N) (x : IdeleGroup L) (p : FinPl K) :
    finiteIdeleUnit (N x) p = ∏ᶠ q : Fiber p L,
      letI := q.property
      finNorm p q.val (finiteIdeleUnit x q.val) := by
  rw [hN.finite_apply]
  apply finprod_congr
  intro q
  letI := q.property
  unfold finiteCompletionNorm
  rw [finiteComponent_eq hN p q.val q.property]
  rfl

lemma ord_ideal (x : IdeleGroup K) (p : FinPl K) :
    ordI p (ideleToIdeal K x) = NFUnram.ord p (finiteIdeleUnit x p) := by
  change Multiplicative.ofAdd (FractionalIdeal.count K p (ideleToIdeal K x).val) = _
  rw [ideleToIdeal_count,ideleExponent_add_valuation]
  rfl

set_option maxHeartbeats 1650000 in
/-- The idèle norm is compatible with the relative norm of fractional ideals. -/
theorem norm_ideal (hN : IsRelativeIdeleNorm j N) (x : IdeleGroup L) :
    ideleToIdeal K (N x) = relNorm K L (ideleToIdeal L x) := by
  classical
  apply (FractionalIdeal.countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext p
  rw [FractionalIdeal.countEquiv_apply,FractionalIdeal.countEquiv_apply]
  apply Multiplicative.ofAdd.injective
  change ordI p (ideleToIdeal K (N x)) = ordI p (relNorm K L (ideleToIdeal L x))
  letI := finite_fiber p L
  letI := Fintype.ofFinite (Fiber p L)
  rw [ord_ideal,ordI_relNorm,finite_formula hN,finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype,map_prod]
  apply Finset.prod_congr rfl
  intro q _
  letI := q.property
  rw [ord_ideal]
  exact norm_ord p q.val _

set_option maxHeartbeats 1650000 in
/-- Lift the ray idèles component by component at a sufficiently deep
level, using units upstairs at every finite place. -/
lemma ray_le_norm (hN : IsRelativeIdeleNorm j N) (m : Modulus K)
    (hm : m.infinitePart = Set.univ)
    (hl : ∀ (p : FinPl K) (q : FinPl L) [hq : q.asIdeal.LiesOver p.asIdeal] (a : (p.adicCompletion K)ˣ),
      Valued.v a.val = 1 →
      (0 < m.finiteExponent p → Valued.v (a.val - 1) ≤ WithZero.exp (-(m.finiteExponent p : ℤ))) →
      a ∈ (finNorm p q).range) :
    m.rayIdeleSubgroup ≤ N.range := by
  intro x hx
  obtain ⟨hf,hu,hi⟩ := (mem_rayIdeleSubgroup_iff m).mp hx
  have hu' (p : FinPl K) : Valued.v (finiteIdeleUnit x p).val = 1 := by
    rcases Nat.eq_zero_or_pos (m.finiteExponent p) with h|h
    · exact hu p h
    · exact value_one_of_congruence m ⟨x,m.rayIdeleSubgroup_le_oneModIdeleSubgroup hx⟩ h
  let F (p : FinPl K) (q : Fiber p L) :=
    @finNorm K L _ _ _ _ _ p q.val q.property
  obtain ⟨a,ha,ha'⟩ := glue (B:=fun q : FinPl L => (q.adicCompletion L)ˣ)
    (fun (p : FinPl K) (q : FinPl L) => q.asIdeal.LiesOver p.asIdeal)
    (above_fin L) (below_fin K) F (finiteIdeleUnit x)
    (fun p q => by
      letI := q.property
      exact hl p q.val _ (hu' p) (hf p))
  have ha0 (q : FinPl L) : Valued.v (a q).val = 1 := by
    let p := q.under (𝓞 K)
    letI : q.asIdeal.LiesOver p.asIdeal := over_fin K q
    rcases ha' p ⟨q,inferInstance⟩ with h|h
    · rw [show a q = 1 from h,Units.val_one,map_one]
    · rw [← norm_mem_unit p q,show finNorm p q (a q) = finiteIdeleUnit x p from h]
      exact hu' p
  obtain ⟨b,hb,_⟩ := glue (B:=fun w : InfinitePlace L => w.Completionˣ)
    (fun (v : InfinitePlace K) (w : InfinitePlace L) => w.1.LiesOver v.1)
    (above_inf L) (below_inf K)
    (fun v w => letI := w.property; archNorm v w.val) (infiniteIdeleUnit x)
    (fun v w => by
      letI := w.property
      exact local_inf v w.val _ (hi v (hm.symm ▸ Set.mem_univ v)))
  obtain ⟨y,hy,hz⟩ := assemble a b ha0
  refine ⟨y,Units.ext (Prod.ext (funext fun v => ?_) (DFunLike.ext _ _ fun p => ?_))⟩
  · suffices infiniteIdeleUnit (N y) v = infiniteIdeleUnit x v from congrArg Units.val this
    rw [hN.infinite_apply]
    refine Eq.trans ?_ (hb v)
    exact finprod_congr fun w => congrArg _ (Units.ext (hz w.val))
  · suffices finiteIdeleUnit (N y) p = finiteIdeleUnit x p from congrArg Units.val this
    rw [finite_formula hN]
    refine Eq.trans ?_ (ha p)
    exact finprod_congr fun q => congrArg (F p q) (Units.ext (hy q.val))

set_option maxHeartbeats 1650000 in
/-- Represent a class by an idèle whose norm is congruent to one at the
prescribed level. -/
lemma norm_representative (hN : IsRelativeIdeleNorm j N) (m : Modulus K)
    (y : IdeleClassGroup L) :
    ∃ a : IdeleGroup L, IdeleClassGroup.mk L a = y ∧
      ideleToIdeal L a ∈ (m.induce L).coprimeSubgroup ∧ N a ∈ m.oneModIdeleSubgroup := by
  classical
  obtain ⟨d,hd,hi,hf⟩ := lift_level m L
  obtain ⟨a,ha⟩ := d.oneModIdeleSubgroup_mk_surjective y
  have hlow : a.val ∈ (m.induce L).oneModIdeleSubgroup := congruence_mono hd a.2
  refine ⟨a.val,ha,(m.induce L).ideleToIdeal_mem_coprimeSubgroup ⟨_,hlow⟩,?_⟩
  obtain ⟨hfin,hinf⟩ := (mem_oneModIdeleSubgroup_iff d).mp a.2
  apply (mem_oneModIdeleSubgroup_iff m).mpr
  constructor
  · intro p hp
    change Valued.v ((finiteIdeleUnit (N a.val) p).val - 1) ≤ _
    apply (mem_localRayUnits_iff_of_pos p hp _).mp
    rw [finite_formula hN]
    refine finprod_induction (fun x => x ∈ localRayUnits p (m.finiteExponent p))
      (Subgroup.one_mem _) (fun _ _ hx hy => Subgroup.mul_mem _ hx hy) ?_
    intro q
    letI := q.property
    have hq : 0 < d.finiteExponent q.val := (finiteExponent_pos_iff_dvd d _).mpr
      (((finiteExponent_pos_iff_dvd (m.induce L) _).mp ((exponent_induce m p q.val q.property).mpr hp)).trans hd.1)
    exact hf p q.val hp (finiteIdeleUnit a.val q.val) (hfin _ hq)
  · intro v _
    change infiniteIdeleUnit (N a.val) v ∈ infiniteRayUnits v
    rw [hN.infinite_apply]
    refine finprod_induction (fun x => x ∈ infiniteRayUnits v) (Subgroup.one_mem _)
      (fun _ _ hx hy => Subgroup.mul_mem _ hx hy) ?_
    intro w
    letI := w.property
    exact arch_norm_positive v w.val (infiniteIdeleUnit a.val w.val)
      (hinf w.val (hi.symm ▸ Set.mem_univ _))

set_option maxHeartbeats 1650000 in
/-- For the other inclusion choose a lifting of an ideal that is
identically one at the places over the modulus and at infinity. -/
lemma norm_lift (hN : IsRelativeIdeleNorm j N) (m : Modulus K)
    (I : (m.induce L).coprimeSubgroup) :
    ∃ a : IdeleGroup L, ideleToIdeal L a = I.val ∧ N a ∈ m.oneModIdeleSubgroup := by
  obtain ⟨a,ha,hf,hi⟩ := exists_idele_of_ideal L I.val
  refine ⟨a,ha,(m.mem_oneModIdeleSubgroup_iff).mpr ⟨?_,?_⟩⟩
  · intro p hp
    have h : finiteIdeleUnit (N a) p = 1 := by
      rw [finite_formula hN]
      apply finprod_eq_one_of_forall_eq_one
      intro q
      have he : finiteIdeleUnit a q.val = 1 := Units.ext
        (hf q.val (I.2 q.val ((exponent_induce m p q.val q.property).mpr hp)))
      rw [he,map_one]
    change Valued.v ((finiteIdeleUnit (N a) p).val - 1) ≤ _
    rw [h,Units.val_one,sub_self,map_zero]
    exact zero_le
  · intro v _ hv
    have h : infiniteIdeleUnit (N a) v = 1 := by
      rw [hN.infinite_apply]
      apply finprod_eq_one_of_forall_eq_one
      intro w
      have he : infiniteIdeleUnit a w.val = 1 := Units.ext (hi w.val)
      rw [he,map_one]
    change 0 < extensionEmbeddingOfIsReal hv (infiniteIdeleUnit (N a) v).val
    rw [h,Units.val_one,map_one]
    exact zero_lt_one

variable {Nclass : IdeleClassGroup L →* IdeleClassGroup K}

set_option maxHeartbeats 1650000 in
lemma norm_preimage
    (hclass : Nclass.comp (IdeleClassGroup.mk L) = (IdeleClassGroup.mk K).comp N)
    (m : Modulus K) (h : m.rayIdeleSubgroup ≤ N.range) :
    principalIdeleSubgroup K ⊔ m.rayIdeleSubgroup ≤ Nclass.range.comap (IdeleClassGroup.mk K) := by
  apply sup_le
  · rintro _ ⟨a,rfl⟩
    change IdeleClassGroup.mk K (principalIdele K a) ∈ Nclass.range
    rw [IdeleClassGroup.mk_principalIdele]
    exact Nclass.range.one_mem
  · intro a ha
    obtain ⟨b,rfl⟩ := h ha
    exact ⟨IdeleClassGroup.mk L b,DFunLike.congr_fun hclass b⟩

theorem norm_open
    (hclass : Nclass.comp (IdeleClassGroup.mk L) = (IdeleClassGroup.mk K).comp N)
    (m : Modulus K) (h : m.rayIdeleSubgroup ≤ N.range) :
    IsOpen (Nclass.range : Set (IdeleClassGroup K)) := by
  apply (QuotientGroup.isQuotientMap_mk (principalIdeleSubgroup K)).isOpen_preimage.mp
  exact (isOpen_ideleSubgroup_iff_exists_rayIdeleSubgroup K
    (Nclass.range.comap (IdeleClassGroup.mk K))).mpr
      ⟨m,le_trans le_sup_right (norm_preimage hclass m h)⟩

set_option maxHeartbeats 1650000 in
/-- Pull the ideal-theoretic kernel back through the ray comparison. -/
lemma norm_of_relative (hN : IsRelativeIdeleNorm j N)
    (hclass : Nclass.comp (IdeleClassGroup.mk L) = (IdeleClassGroup.mk K).comp N)
    (m : Modulus K) (hW : m.rayIdeleSubgroup ≤ N.range) (x : m.oneModIdeleSubgroup)
    (hx : m.ideleToIdealMap x ∈ m.relativeRaySubgroup L) :
    IdeleClassGroup.mk K x.val ∈ Nclass.range := by
  obtain ⟨b,hb,c,hc,he⟩ := Subgroup.mem_sup.mp hx
  obtain ⟨I,hI,hbI⟩ := (show b.val ∈ (m.induce L).coprimeSubgroup.map (relNorm K L) from hb)
  obtain ⟨a,ha,ha'⟩ := norm_lift hN m ⟨I,hI⟩
  let u := x.val / N a
  have hu : u ∈ m.oneModIdeleSubgroup := m.oneModIdeleSubgroup.div_mem x.2 ha'
  have hid : m.ideleToIdealMap ⟨u,hu⟩ = c := by
    apply Subtype.ext
    change ideleToIdeal K (x.val / N a) = c.val
    have hxbc : b.val * c.val = ideleToIdeal K x.val := congrArg Subtype.val he
    rw [map_div,norm_ideal hN,ha,hbI,← hxbc,mul_div_cancel_left]
  have hray : u ∈ principalIdeleSubgroup K ⊔ m.rayIdeleSubgroup := by
    apply (m.ideleClassToRay_eq_one u).mp
    rw [m.ideleClassToRay_mk ⟨u,hu⟩,hid]
    exact (QuotientGroup.eq_one_iff c).mpr hc
  have h1 : IdeleClassGroup.mk K u ∈ Nclass.range := norm_preimage hclass m hW hray
  have h2 : IdeleClassGroup.mk K (N a) ∈ Nclass.range :=
    ⟨IdeleClassGroup.mk L a,DFunLike.congr_fun hclass a⟩
  have h := Nclass.range.mul_mem h1 h2
  rwa [← map_mul,show u * N a = x.val from div_mul_cancel _ _] at h

set_option maxHeartbeats 1650000 in
/-- At a common modulus the finite-level Artin compatibility suffices for
both directions of the idèle class kernel formula. -/
theorem ker_at_level [IsAbelianGalois K L]
    (hN : IsRelativeIdeleNorm j N)
    (hclass : Nclass.comp (IdeleClassGroup.mk L) = (IdeleClassGroup.mk K).comp N)
    (m : Modulus K) (hW : m.rayIdeleSubgroup ≤ N.range)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : m.IsArtinMapFor L φ)
    (T : IdeleClassGroup K →* Gal(L/K))
    (hT : ∀ x : m.oneModIdeleSubgroup,
      T (IdeleClassGroup.mk K x.val) = φ (ideleToIdeal K x.val)) :
    T.ker = Nclass.range := by
  have hker := m.ker_artinOnCoprime_eq_relativeRaySubgroup L φ hφ
  apply le_antisymm
  · intro y hy
    obtain ⟨x,hx⟩ := m.oneModIdeleSubgroup_mk_surjective y
    change IdeleClassGroup.mk K x.val = y at hx
    subst y
    apply norm_of_relative hN hclass m hW x
    rw [← hker]
    change φ (ideleToIdeal K x.val) = 1
    rw [← hT x]
    exact hy
  · rintro _ ⟨y,rfl⟩
    obtain ⟨a,rfl,ha,hNa⟩ := norm_representative hN m y
    change T (Nclass (IdeleClassGroup.mk L a)) = 1
    rw [show Nclass (IdeleClassGroup.mk L a) = IdeleClassGroup.mk K (N a) from
      DFunLike.congr_fun hclass a,hT ⟨N a,hNa⟩]
    suffices m.ideleToIdealMap ⟨N a,hNa⟩ ∈ (φ.comp m.coprimeSubgroup.subtype).ker from this
    rw [hker]
    apply (show m.normSubgroup L ≤ m.relativeRaySubgroup L from le_sup_left)
    exact ⟨ideleToIdeal L a,ha,(norm_ideal hN a).symm⟩

end IdeleNormDescent

open IdeleNormDescent

set_option maxHeartbeats 1650000 in
/-- For an abelian subextension of Kᵃᵇ, the kernel of reciprocity restricted
to that field is the image of the idèle class norm. The level comparison
identifies reciprocity with the actual finite-level Artin map. -/
theorem ideleGlobalReciprocity_restrict_ker_eq_norm_range
    (E : IntermediateField K (maximalAbelianExtension K))
    [NumberField E] [FiniteDimensional K E] [IsAbelianGalois K E]
    (e : GlobalArtinIsomorphism K) (m : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (E ≃ₐ[K] E))
    (hφ : m.IsFor E φ) (hφsurj : Function.Surjective φ)
    (hfrob : ∀ (p : HeightOneSpectrum (𝓞 K)), Algebra.IsUnramifiedIn (𝓞 E) p.asIdeal →
      ∀ q : Ideal.primesOver p.asIdeal (𝓞 E), ∀ x : 𝓞 E, ∃ y : 𝓞 E,
        (y : E) = φ (HeightOneSpectrum.primeIdealUnit K (R := 𝓞 K) p) (x : E) ∧
        y - x ^ Ideal.absNorm p.asIdeal ∈ q.val)
    (hArtin : ∀ x : m.oneModIdeleSubgroup,
      AlgEquiv.restrictNormalHom E (ideleGlobalReciprocity e (IdeleClassGroup.mk K x.val)) =
        φ (ideleToIdeal K x.val))
    (j : IdeleExtension K E) (N : IdeleGroup E →* IdeleGroup K) (hN : IsRelativeIdeleNorm j N)
    (Nclass : IdeleClassGroup E →* IdeleClassGroup K)
    (hclass : Nclass.comp (IdeleClassGroup.mk E) = (IdeleClassGroup.mk K).comp N) :
    ((AlgEquiv.restrictNormalHom E).comp (ideleGlobalReciprocity e)).ker = Nclass.range ∧
      IsOpen (Nclass.range : Set (IdeleClassGroup K)) := by
  have h := artin_of_residue m φ hφ hφsurj hfrob
  obtain ⟨n,hmn,hn,hi,hl⟩ := norm_level m φ h
  have hW := ray_le_norm hN n hi hl
  refine ⟨ker_at_level hN hclass n hW φ hn _ ?_,norm_open hclass n hW⟩
  intro x
  exact hArtin ⟨x.val,Modulus.congruence_mono hmn x.2⟩

end NumberField
