/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch10.Corollary_10_117
public import NumberFields_Keune_2023.Ch10.Theorem_10_112
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public noncomputable section
universe u
open IsDedekindDomain Filter
open scoped NumberField Topology WithZero
namespace NumberField.Modulus.NFLocalRay
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

lemma local_finite : FiniteDimensional (p.adicCompletion K) (q.adicCompletion L) := by
  letI := HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  exact HeightOneSpectrum.finiteDimensional_of_dense_global_image (K := K)
    (E := p.adicCompletion K) (q.denseRange_algebraMap L)

set_option maxHeartbeats 1600000 in
lemma norm_continuous : Continuous
    (Algebra.norm (p.adicCompletion K) : q.adicCompletion L →* p.adicCompletion K) := by
  letI := HeightOneSpectrum.completionRankOne (K := K) p
  letI := Valued.toNontriviallyNormedField (p.adicCompletion K) ℤᵐ⁰
  letI := local_finite p q
  letI := HeightOneSpectrum.isGalois_adicCompletion_of_dense (K := K) (L := L) p q
  let F := p.adicCompletion K
  let E := q.adicCompletion L
  let f : F →ₗ[F] E := Algebra.linearMap F E
  have hf : Function.Injective f := (algebraMap F E).injective
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hf)
  apply he.isEmbedding.continuous_iff.mpr
  change Continuous (fun x : E => algebraMap F E (Algebra.norm F x))
  simp_rw [Algebra.norm_eq_prod_automorphisms]
  exact continuous_finsetProd _ (fun σ _ =>
    HeightOneSpectrum.continuous_adicCompletion_algEquiv (K := K) (L := L) p q σ)

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma approximate_norm (x : q.adicCompletion L) (U : Set (p.adicCompletion K))
    (ho : IsOpen U) (hx : Algebra.norm (p.adicCompletion K) x ∈ U) :
    ∃ b : L, algebraMap K (p.adicCompletion K) (Algebra.norm K b) ∈ U := by
  letI : Algebra.IsIntegral (𝓞 K) (𝓞 L) := IsIntegralClosure.isIntegral_algebra (𝓞 K) L
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : p.asIdeal.IsMaximal := p.isMaximal
  let I := completionPrimesAbove K L p
  let e : I ≃ p.asIdeal.primesOver (𝓞 L) :=
    { toFun := fun r => ⟨r.val.asIdeal, r.property⟩
      invFun := fun Q => ⟨⟨Q.val, Q.property.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.property⟩, Q.property⟩
      left_inv := fun r => by cases r; rfl
      right_inv := fun Q => rfl }
  letI : Fintype I := Fintype.ofEquiv _ e.symm
  let F := p.adicCompletion K
  let n := Algebra.norm F x
  have aux (r : HeightOneSpectrum (𝓞 L)) (hr : r.asIdeal.LiesOver p.asIdeal) :
      ∃ a : Algebra F (r.adicCompletion L), letI := a
        ContinuousSMul F (r.adicCompletion L) ∧ IsScalarTower K F (r.adicCompletion L) ∧
        ∃ y : r.adicCompletion L, Algebra.norm F y = if r = q then n else 1 := by
    by_cases heq : r = q
    · subst r
      exact ⟨inferInstance,inferInstance,inferInstance,x,by rw [if_pos rfl]⟩
    obtain ⟨a,ha,hb⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p r
    exact ⟨a,ha,hb,1,by rw [if_neg heq,map_one]⟩
  have all (r : I) := aux r.val r.property.2
  choose a ha using all
  letI : ∀ r : I, Algebra F (r.val.adicCompletion L) := a
  letI : ∀ r : I, ContinuousSMul F (r.val.adicCompletion L) := fun r => (ha r).1
  letI : ∀ r : I, IsScalarTower K F (r.val.adicCompletion L) := fun r => (ha r).2.1
  choose y hy using fun r => (ha r).2.2
  let Z := ∀ r : I, r.val.adicCompletion L
  let g (z : Z) := ∏ r : I, Algebra.norm F (z r)
  have hc : Continuous g := by
    refine continuous_finsetProd _ fun r _ => ?_
    letI : r.val.asIdeal.LiesOver p.asIdeal := r.property.2
    exact (norm_continuous p r.val).comp (continuous_apply r)
  have hgy : g y = n := by
    let i : I := ⟨q,q.isPrime,inferInstance⟩
    unfold g
    rw [Fintype.prod_eq_single i]
    · exact (hy i).trans (if_pos rfl)
    · intro r hr
      exact (hy r).trans (if_neg (fun h => hr (Subtype.ext h)))
  have hd := HeightOneSpectrum.denseRange_diagonal_adicCompletion (L := L)
    (fun r : I => r.val) Subtype.val_injective
  obtain ⟨b,hb⟩ := hd.exists_mem_open (ho.preimage hc) ⟨y,show g y ∈ U by rwa [hgy]⟩
  exact ⟨b,by rw [(HeightOneSpectrum.norm_trace_eq_adicCompletion_prod_sum K L p b).1]; exact hb⟩

end NumberField.Modulus.NFLocalRay
