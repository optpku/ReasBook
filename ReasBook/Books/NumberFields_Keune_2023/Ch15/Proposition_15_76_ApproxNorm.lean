/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76_Mixed

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFLocal
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma approximate_pair (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    (m : Modulus L) (hm : ¬ q.asIdeal ∣ m.finitePart)
    (x : (q.adicCompletion L)ˣ) (s t : ℕ) :
    ∃ a ∈ m.oneModSubgroup, algebraMap L (q.adicCompletion L) (a : L) ∈ closeSet q s x ∧
      algebraMap K (p.adicCompletion K) (Algebra.norm K (a : L)) ∈
        closeSet p t (Units.map (Algebra.norm (p.adicCompletion K)) x) := by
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
  let n := Units.map (Algebra.norm F) x
  let i : I := ⟨q,q.isPrime,inferInstance⟩
  let X (r : HeightOneSpectrum (𝓞 L)) : r.adicCompletion L :=
    if h : r = q then h.symm ▸ x.val else 1
  have aux (r : HeightOneSpectrum (𝓞 L)) (hr : r.asIdeal.LiesOver p.asIdeal) :
      ∃ a : Algebra F (r.adicCompletion L), letI := a
        ContinuousSMul F (r.adicCompletion L) ∧ IsScalarTower K F (r.adicCompletion L) ∧
        Algebra.norm F (X r) = if r = q then n.val else 1 := by
    by_cases h : r = q
    · subst r
      refine ⟨inferInstance,inferInstance,inferInstance,?_⟩
      simp only [X,dif_pos rfl,if_pos rfl]
      rfl
    obtain ⟨a,ha,hb⟩ := HeightOneSpectrum.exists_adicCompletion_algebra (K := K) (L := L) p r
    exact ⟨a,ha,hb,by simp [X,h]⟩
  choose a ha using fun r : I => aux r.val r.property.2
  letI : ∀ r : I, Algebra F (r.val.adicCompletion L) := a
  letI : ∀ r : I, ContinuousSMul F (r.val.adicCompletion L) := fun r => (ha r).1
  letI : ∀ r : I, IsScalarTower K F (r.val.adicCompletion L) := fun r => (ha r).2.1
  let Z := ∀ r : I, r.val.adicCompletion L
  let g (z : Z) := ∏ r : I, Algebra.norm F (z r)
  let y : Z := fun r => X r.val
  have hc : Continuous g := by
    refine continuous_finsetProd _ fun r _ => ?_
    letI : r.val.asIdeal.LiesOver p.asIdeal := r.property.2
    exact (norm_cont p r.val).comp (continuous_apply r)
  have he : g y = n.val := by
    unfold g
    rw [Fintype.prod_eq_single i]
    · exact (ha i).2.2.trans (if_pos rfl)
    · intro r hr
      exact (ha r).2.2.trans (if_neg (fun h => hr (Subtype.ext h)))
  have hy (r : I) (hr : 0 < m.finiteExponent r.val) : y r = 1 := by
    have h : r.val ≠ q := fun h => hm (h ▸ (finiteExponent_pos_iff_dvd m r.val).mp hr)
    exact dif_neg h
  let U : Set Z := (fun z : Z => z i) ⁻¹' closeSet q s x ∩ g ⁻¹' closeSet p t n
  have hu : U ∈ 𝓝 y := by
    refine inter_mem ((continuous_apply i).continuousAt.preimage_mem_nhds
      ((close_open q s x).mem_nhds ?_)) (hc.continuousAt.preimage_mem_nhds
      ((close_open p t n).mem_nhds ?_))
    · change X q ∈ closeSet q s x
      simp only [X,dif_pos rfl]
      exact close_self q s x
    · rw [he]
      exact close_self p t n
  obtain ⟨b,hb,h1,h2⟩ := simultaneous m I y hy U hu
  refine ⟨b,hb,h1,?_⟩
  rw [(HeightOneSpectrum.norm_trace_eq_adicCompletion_prod_sum K L p (b : L)).1]
  exact h2

end NumberField.NFLocal
