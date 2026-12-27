/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_76_NormContinuity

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

open InfinitePlace
set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Approximate a tuple at all places over p while retaining the other
finite congruences and the signs at every real place in the modulus. -/
lemma simultaneous (m : Modulus K) (S : Set (HeightOneSpectrum (𝓞 K))) [Fintype S]
    (x : ∀ q : S, q.val.adicCompletion K) (hx : ∀ q : S, 0 < m.finiteExponent q.val → x q = 1)
    (U : Set (∀ q : S, q.val.adicCompletion K)) (hu : U ∈ 𝓝 x) :
    ∃ a ∈ m.oneModSubgroup, (fun q : S => algebraMap K (q.val.adicCompletion K) (a : K)) ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hu
  obtain ⟨J,_,t,ht,hsub⟩ := hu
  let T := (Set.toFinite S).toFinset ∪ (exponentSupport_finite m).toFinset
  let F (p : HeightOneSpectrum (𝓞 K)) : Set (p.adicCompletion K) :=
    (if hp : p ∈ S then interior (t ⟨p,hp⟩) else Set.univ) ∩
      {z : p.adicCompletion K | 0 < m.finiteExponent p →
        Valued.v (z - 1) ≤ WithZero.exp (-(m.finiteExponent p : ℤ))}
  let A (v : InfinitePlace K) : Set v.Completion :=
    {z | z ≠ 0} ∩ {z | ∀ hv : v.IsReal, v ∈ m.infinitePart →
      0 < Completion.extensionEmbeddingOfIsReal hv
        (algebraMap K v.Completion (↑(1 : Kˣ)) * z)}
  have ho (p : HeightOneSpectrum (𝓞 K)) (_ : p ∈ T) : IsOpen (F p) := by
    refine IsOpen.inter ?_ ?_
    · split
      · exact isOpen_interior
      · exact isOpen_univ
    · by_cases hp : 0 < m.finiteExponent p
      · simp only [hp,true_implies]
        exact (openValBall p _).preimage (continuous_id.sub continuous_const)
      · simp [hp]
  have hn (p : HeightOneSpectrum (𝓞 K)) (_ : p ∈ T) : (F p).Nonempty := by
    by_cases hp : p ∈ S
    · refine ⟨x ⟨p,hp⟩,?_,?_⟩
      · rw [dif_pos hp]
        exact mem_interior_iff_mem_nhds.mpr (ht ⟨p,hp⟩)
      · intro h
        rw [hx _ h]
        simp
    · exact ⟨1,by simp [F,hp]⟩
  have hao (v : InfinitePlace K) : IsOpen (A v) :=
    (isOpen_ne_fun continuous_id continuous_const).inter (openInfiniteCongruence m v 1)
  have han (v : InfinitePlace K) : (A v).Nonempty := ⟨1, by simp [A]⟩
  obtain ⟨y,hy,hA⟩ := exists_mixed_approx K T F A ho hn hao han
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have h0 : y ≠ 0 := fun h => (hA v).1 (by rw [h,map_zero])
  refine ⟨Units.mk0 y h0,⟨?_,?_⟩,hsub ?_⟩
  · intro p hp
    have he := (hy p (Finset.mem_union_right _ ((exponentSupport_finite m).mem_toFinset.mpr hp))).2 hp
    rw [← map_one (algebraMap K (p.adicCompletion K)), ← map_sub] at he
    have hu : Valued.v (algebraMap K (p.adicCompletion K) (y - 1)) =
        p.valuation K (y - 1) := p.valuedAdicCompletion_eq_valuation' _
    rw [hu] at he
    exact he
  · intro w hw hr
    have h := (hA w).2 hr hw
    rw [sign_mem_completion, Units.val_one, one_mul] at h
    exact h
  · intro q _
    have h := (hy q.val (Finset.mem_union_left _ ((Set.toFinite S).mem_toFinset.mpr q.property))).1
    rw [dif_pos q.property] at h
    exact interior_subset h

end NumberField.NFLocal
